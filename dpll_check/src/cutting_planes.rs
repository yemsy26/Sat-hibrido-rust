//! Solver nativo de Planos de Corte Pseudo-Booleanos (estilo RoundingSat) con
//! certificación directa VeriPB 3.0.2 (`pol` + `d` + `s` + `soli` + `conclusion BOUNDS`).
//!
//! Opera directamente sobre restricciones lineales $\sum a_i \ell_i \ge d$ en `u128` sin
//! bit-blasting a CNF: resuelve instancias exponenciales para resolución pura (ej. Palomar
//! sin simetría, mochilas con pesos grandes, sumas exactas) y certifica directamente contra
//! el `.opb` original con `veripb --opb`.

use crate::opb::{self, Problem};
use std::cmp::Reverse;
use std::collections::{BinaryHeap, HashMap, HashSet};
use std::io::{self, Write};
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Instant;

const NO_REASON: usize = usize::MAX;
/// Límite seguro de coeficiente durante análisis para impedir desbordamiento en `u128`.
const COEFF_SOFT_CAP: u128 = 1_u128 << 58;
const INIT_CLEANUP_CONFLICTS: u64 = 2000;
const PROOF_FLUSH_AT: usize = 192 * 1024;
const DEFAULT_LNS_SEED: u64 = 0x9e37_79b9_7f4a_7c15;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SearchResult {
    Sat,
    Unsat,
    Stopped,
    BudgetExceeded,
}

#[derive(Clone, Copy, Debug)]
enum PolOp {
    Id(u64),
    Lit(u32),
    Weaken(u32),
    Add,
    Mul(u64),
    MulBig(u32),
    Div(u64),
    DivBig(u32),
    Sat,
}

#[derive(Clone, Debug)]
struct PbConstraint {
    /// Términos `(coeficiente > 0, lit)` ordenados descendentemente por coeficiente.
    terms: Vec<(u128, u32)>,
    degree: u128,
    slack: i128,
    proof_id: u64,
    learned: bool,
    lbd: u32,
    used: bool,
    deleted: bool,
}

/// Estadísticas del solver de planos de corte.
#[derive(Clone, Copy, Debug, Default)]
pub struct CpStats {
    pub conflicts: u64,
    pub decisions: u64,
    pub propagations: u64,
    pub restarts: u64,
    pub learned: u64,
    pub deleted: u64,
    pub proof_lines: u64,
    /// Cota inferior dual válida calculada sobre las restricciones originales (en nivel 0).
    pub lower_bound: Option<i128>,
    /// Telemetría de LNS en optimización OPB.
    pub lns_iters: u64,
    pub lns_improved: u64,
    pub lns_sub_unsat: u64,
    pub lns_sub_budget: u64,
    pub lns_first_ms: Option<f64>,
}

#[derive(Clone, Debug)]
pub enum CpOutcome {
    Sat(Vec<bool>),
    Unsat,
    Optimum { model: Vec<bool>, cost: i128 },
    Stopped { best: Option<(Vec<bool>, i128)>, lower_bound: Option<i128> },
}

/// Resultado de una sonda OPB de factibilidad con rastreo del DAG de derivación para `--core`.
#[derive(Clone, Debug)]
pub enum OpbCoreProbe {
    /// Demostrado UNSAT; devuelve los índices 1-based de `problem.constraints` usados en la refutación.
    Unsat(Vec<usize>),
    /// Satisfacible.
    Sat,
    /// Presupuesto de tiempo o conflictos agotado (inconcluyente).
    Unknown,
}

/// Escritor de trazas VeriPB 3.0.2 nativas para OPB (`pol`, `soli`, `del id`, `conclusion`).
pub struct OpbProofWriter<W: Write> {
    sink: W,
    buf: Vec<u8>,
    next_id: u64,
    lines: u64,
    error: Option<io::Error>,
}

impl<W: Write> OpbProofWriter<W> {
    pub fn new(sink: W, input_constraints: usize) -> Self {
        let mut writer = Self {
            sink,
            buf: Vec::with_capacity(PROOF_FLUSH_AT + 16 * 1024),
            next_id: input_constraints as u64 + 1,
            lines: 0,
            error: None,
        };
        writer.write_bytes(b"pseudo-Boolean proof version 3.0\nf ");
        writer.write_u64(input_constraints as u64);
        writer.write_bytes(b";\n");
        writer
    }

    #[inline]
    fn write_bytes(&mut self, bytes: &[u8]) {
        self.buf.extend_from_slice(bytes);
    }

    #[inline]
    fn write_u64(&mut self, mut value: u64) {
        let mut digits = [0_u8; 20];
        let mut start = digits.len();
        loop {
            start -= 1;
            digits[start] = b'0' + (value % 10) as u8;
            value /= 10;
            if value == 0 {
                break;
            }
        }
        self.buf.extend_from_slice(&digits[start..]);
    }

    #[inline]
    fn write_u128(&mut self, mut value: u128) {
        if value <= u64::MAX as u128 {
            self.write_u64(value as u64);
            return;
        }
        let mut digits = [0_u8; 39];
        let mut start = digits.len();
        loop {
            start -= 1;
            digits[start] = b'0' + (value % 10) as u8;
            value /= 10;
            if value == 0 {
                break;
            }
        }
        self.buf.extend_from_slice(&digits[start..]);
    }

    #[inline]
    fn write_i128(&mut self, value: i128) {
        if value < 0 {
            self.buf.push(b'-');
        }
        self.write_u128(value.unsigned_abs());
    }

    #[inline]
    fn maybe_drain(&mut self) {
        if self.buf.len() >= PROOF_FLUSH_AT {
            self.drain();
        }
    }

    fn drain(&mut self) {
        if self.buf.is_empty() {
            return;
        }
        if self.error.is_none() {
            if let Err(e) = self.sink.write_all(&self.buf) {
                self.error = Some(e);
            }
        }
        self.buf.clear();
    }

    fn emit_pol(&mut self, ops: &[PolOp], big_nums: &[u128]) -> u64 {
        let id = self.next_id;
        self.next_id += 1;
        self.lines += 1;
        self.write_bytes(b"pol");
        for &op in ops {
            match op {
                PolOp::Id(cid) => {
                    self.buf.push(b' ');
                    self.write_u64(cid);
                }
                PolOp::Lit(lit) => {
                    if lit & 1 == 1 {
                        self.write_bytes(b" ~x");
                    } else {
                        self.write_bytes(b" x");
                    }
                    self.write_u64(u64::from((lit >> 1) + 1));
                }
                PolOp::Weaken(var) => {
                    self.write_bytes(b" x");
                    self.write_u64(u64::from(var + 1));
                    self.write_bytes(b" w");
                }
                PolOp::Add => self.write_bytes(b" +"),
                PolOp::Mul(m) => {
                    self.buf.push(b' ');
                    self.write_u64(m);
                    self.write_bytes(b" *");
                }
                PolOp::MulBig(idx) => {
                    self.buf.push(b' ');
                    self.write_u128(big_nums[idx as usize]);
                    self.write_bytes(b" *");
                }
                PolOp::Div(d) => {
                    self.buf.push(b' ');
                    self.write_u64(d);
                    self.write_bytes(b" d");
                }
                PolOp::DivBig(idx) => {
                    self.buf.push(b' ');
                    self.write_u128(big_nums[idx as usize]);
                    self.write_bytes(b" d");
                }
                PolOp::Sat => self.write_bytes(b" s"),
            }
        }
        // VeriPB exige al menos un operador si solo hay un ID en la pila.
        if ops.len() == 1 {
            self.write_bytes(b" 1 *");
        }
        self.write_bytes(b";\n");
        self.maybe_drain();
        id
    }

    fn emit_soli(&mut self, model: &[bool], vars: usize) -> u64 {
        let id = self.next_id;
        self.next_id += 1;
        self.lines += 1;
        self.write_bytes(b"soli");
        for v in 1..=vars {
            if model.get(v).copied().unwrap_or(false) {
                self.write_bytes(b" x");
            } else {
                self.write_bytes(b" ~x");
            }
            self.write_u64(v as u64);
        }
        self.write_bytes(b";\n");
        self.maybe_drain();
        id
    }

    fn emit_delete_ids(&mut self, ids: &[u64]) {
        for chunk in ids.chunks(64) {
            self.lines += 1;
            self.write_bytes(b"del id");
            for &id in chunk {
                self.buf.push(b' ');
                self.write_u64(id);
            }
            self.write_bytes(b";\n");
            self.maybe_drain();
        }
    }

    pub fn lines(&self) -> u64 {
        self.lines
    }

    pub fn finish(mut self, has_objective: bool, optimum: Option<i128>, refuted: bool) -> io::Result<W> {
        self.write_bytes(b"output NONE;\n");
        if refuted {
            match (has_objective, optimum) {
                (false, _) => self.write_bytes(b"conclusion UNSAT : -1;\n"),
                (true, None) => self.write_bytes(b"conclusion BOUNDS INF : -1 INF;\n"),
                (true, Some(cost)) => {
                    self.write_bytes(b"conclusion BOUNDS ");
                    self.write_i128(cost);
                    self.write_bytes(b" : -1 ");
                    self.write_i128(cost);
                    self.write_bytes(b";\n");
                }
            }
        } else {
            self.write_bytes(b"conclusion NONE;\n");
        }
        self.write_bytes(b"end pseudo-Boolean proof;\n");
        self.drain();
        if let Some(err) = self.error {
            return Err(err);
        }
        self.sink.flush()?;
        Ok(self.sink)
    }
}

/// Normaliza `sum a_i * lit_i >= degree` a términos con coeficientes positivos `u128` sobre
/// literales distintos (`lit = ((var - 1) << 1) | neg`) y grado `u128`.
/// Devuelve `(terms, degree, max_coeff_exceeded_degree)`.
fn normalize_raw(terms: &[(i64, i32)], degree: i128, vars: usize) -> (Vec<(u128, u32)>, u128, bool) {
    // Acumular peso neto sobre la variable positiva x_v: a*(~x_v) = a - a*x_v.
    let mut net: Vec<(usize, i128)> = Vec::with_capacity(terms.len());
    let mut rhs = degree;
    for &(coeff, lit) in terms {
        if coeff == 0 {
            continue;
        }
        let v = lit.unsigned_abs() as usize - 1;
        debug_assert!(v < vars);
        let c = i128::from(coeff);
        if lit > 0 {
            net.push((v, c));
        } else {
            net.push((v, -c));
            rhs -= c;
        }
    }
    net.sort_unstable_by_key(|&(v, _)| v);
    let mut merged: Vec<(usize, i128)> = Vec::with_capacity(net.len());
    for (v, c) in net {
        if let Some(last) = merged.last_mut() {
            if last.0 == v {
                last.1 += c;
                continue;
            }
        }
        merged.push((v, c));
    }
    let mut out: Vec<(u128, u32)> = Vec::with_capacity(merged.len());
    for (v, c) in merged {
        if c == 0 {
            continue;
        }
        if c > 0 {
            out.push((c as u128, (v as u32) << 1));
        } else {
            let mag = c.unsigned_abs();
            rhs += c.abs(); // -mag * x_v = -mag + mag * ~x_v  =>  rhs += mag
            out.push((mag, ((v as u32) << 1) | 1));
        }
    }
    if rhs <= 0 {
        return (Vec::new(), 0, false);
    }
    let deg = rhs as u128;
    let mut needs_sat = false;
    for (w, _) in &mut out {
        if *w > deg {
            *w = deg;
            needs_sat = true;
        }
    }
    out.sort_unstable_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
    (out, deg, needs_sat)
}

fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

fn ceil_div(a: u128, b: u128) -> u128 {
    debug_assert!(b > 0);
    if a == 0 { 0 } else { (a - 1) / b + 1 }
}

/// Restricción de trabajo densa usada durante el análisis de conflictos por Planos de Corte.
struct WorkingConstraint {
    /// Peso con signo por variable: `> 0` => `+w * x_v`, `< 0` => `|w| * ~x_v`, `0` => ausente.
    coeffs: Vec<i128>,
    active: Vec<usize>,
    degree: u128,
    ops: Vec<PolOp>,
    big_nums: Vec<u128>,
    trace: bool,
    r_terms_buf: Vec<(u128, u32)>,
    r_weaken_buf: Vec<(u32, u128, bool)>,
}

impl WorkingConstraint {
    fn new(vars: usize, trace: bool) -> Self {
        Self {
            coeffs: vec![0; vars],
            active: Vec::new(),
            degree: 0,
            ops: Vec::new(),
            big_nums: Vec::new(),
            trace,
            r_terms_buf: Vec::new(),
            r_weaken_buf: Vec::new(),
        }
    }

    #[inline]
    fn push_mul(&mut self, m: u128) {
        if let Ok(v) = u64::try_from(m) {
            self.ops.push(PolOp::Mul(v));
        } else {
            let idx = self.big_nums.len() as u32;
            self.big_nums.push(m);
            self.ops.push(PolOp::MulBig(idx));
        }
    }

    #[inline]
    fn push_div(&mut self, d: u128) {
        if let Ok(v) = u64::try_from(d) {
            self.ops.push(PolOp::Div(v));
        } else {
            let idx = self.big_nums.len() as u32;
            self.big_nums.push(d);
            self.ops.push(PolOp::DivBig(idx));
        }
    }

    fn clear(&mut self) {
        for &v in &self.active {
            self.coeffs[v] = 0;
        }
        self.active.clear();
        self.degree = 0;
        self.ops.clear();
        self.big_nums.clear();
    }

    fn load(&mut self, c: &PbConstraint) {
        self.clear();
        self.degree = c.degree;
        for &(w, lit) in &c.terms {
            let v = (lit >> 1) as usize;
            self.coeffs[v] = if lit & 1 == 0 { w as i128 } else { -(w as i128) };
            self.active.push(v);
        }
        if self.trace {
            self.ops.push(PolOp::Id(c.proof_id));
        }
    }

    #[inline]
    fn lit_of(&self, v: usize) -> Option<(u128, u32)> {
        let c = self.coeffs[v];
        if c == 0 {
            None
        } else if c > 0 {
            Some((c as u128, (v as u32) << 1))
        } else {
            Some((c.unsigned_abs(), ((v as u32) << 1) | 1))
        }
    }

    fn max_coeff(&self) -> u128 {
        self.active.iter().map(|&v| self.coeffs[v].unsigned_abs()).max().unwrap_or(0)
    }

    /// Calcula el slack bajo la asignación parcial `trail[0..limit]` (todo lo demás es libre).
    fn slack_at(&self, vals: &[i8], assign_pos: &[usize], limit: usize) -> i128 {
        let mut lhs: i128 = 0;
        for &v in &self.active {
            if let Some((w, lit)) = self.lit_of(v) {
                let falsified = vals[lit as usize] == -1 && assign_pos[v] < limit;
                if !falsified {
                    lhs += w as i128;
                }
            }
        }
        lhs - self.degree as i128
    }

    /// Debilita el literal en variable `v` en `amount` (`0 < amount <= |coeffs[v]|`).
    fn weaken_var(&mut self, v: usize, amount: u128) {
        let c = self.coeffs[v];
        debug_assert!(c != 0 && amount > 0 && amount <= c.unsigned_abs());
        let lit = if c > 0 { (v as u32) << 1 } else { ((v as u32) << 1) | 1 };
        let new_mag = c.unsigned_abs() - amount;
        self.coeffs[v] = if new_mag == 0 {
            0
        } else if c > 0 {
            new_mag as i128
        } else {
            -(new_mag as i128)
        };
        self.degree = self.degree.saturating_sub(amount);
        if self.trace {
            if new_mag == 0 {
                self.ops.push(PolOp::Weaken(v as u32));
            } else {
                self.ops.push(PolOp::Lit(lit ^ 1));
                if amount > 1 {
                    self.push_mul(amount);
                }
                self.ops.push(PolOp::Add);
            }
        }
    }

    fn compact_active(&mut self) {
        self.active.retain(|&v| self.coeffs[v] != 0);
    }

    fn saturate(&mut self) {
        let mut changed = false;
        let deg = self.degree;
        for &v in &self.active {
            let c = self.coeffs[v];
            if c.unsigned_abs() > deg {
                self.coeffs[v] = if c > 0 { deg as i128 } else { -(deg as i128) };
                changed = true;
            }
        }
        if changed && self.trace {
            self.ops.push(PolOp::Sat);
        }
    }

    fn divide(&mut self, div: u128) {
        if div <= 1 {
            return;
        }
        for &v in &self.active {
            let c = self.coeffs[v];
            if c != 0 {
                let mag = ceil_div(c.unsigned_abs(), div);
                self.coeffs[v] = if c > 0 { mag as i128 } else { -(mag as i128) };
            }
        }
        self.degree = ceil_div(self.degree, div);
        if self.trace {
            self.push_div(div);
        }
    }

    /// Reduce coeficientes grandes dividiendo por `div`, debilitando antes los literales
    /// no falsificados módulo `div` para garantizar que la contradicción bajo `trail[0..limit]` se conserva.
    fn shrink_preserving_conflict(&mut self, div: u128, vals: &[i8], assign_pos: &[usize], limit: usize) {
        if div <= 1 {
            return;
        }
        self.compact_active();
        for idx in 0..self.active.len() {
            let v = self.active[idx];
            if let Some((w, lit)) = self.lit_of(v) {
                let falsified = vals[lit as usize] == -1 && assign_pos[v] < limit;
                if !falsified {
                    let rem = w % div;
                    if rem != 0 {
                        self.weaken_var(v, rem);
                    }
                }
            }
        }
        self.compact_active();
        self.divide(div);
        self.saturate();
    }

    /// Combina `self = self + mult * R'` donde `R'` es la razón `reason` debilitada y dividida por `div`.
    fn resolve_with_reason(
        &mut self,
        reason: &PbConstraint,
        pivot_lit: u32,
        pivot_coeff_in_w: u128,
        pivot_coeff_in_r: u128,
        vals: &[i8],
        assign_pos: &[usize],
        limit: usize,
    ) {
        let b = pivot_coeff_in_r;
        // 1) Construir R' debilitando literales no falsificados antes de `limit` (salvo `pivot_lit`)
        //    módulo `b`, luego dividiendo por `b`.
        self.r_terms_buf.clear();
        self.r_weaken_buf.clear();
        let mut r_deg = reason.degree;
        if b > 1 {
            for &(w, lit) in &reason.terms {
                if lit == pivot_lit {
                    self.r_terms_buf.push((w, lit));
                    continue;
                }
                let v = (lit >> 1) as usize;
                let falsified = vals[lit as usize] == -1 && assign_pos[v] < limit;
                if !falsified {
                    let rem = w % b;
                    if rem != 0 {
                        let remain = w - rem;
                        r_deg = r_deg.saturating_sub(rem);
                        if self.trace {
                            self.r_weaken_buf.push((lit ^ 1, rem, remain == 0));
                        }
                        if remain > 0 {
                            self.r_terms_buf.push((remain, lit));
                        }
                        continue;
                    }
                }
                self.r_terms_buf.push((w, lit));
            }
            for (w, _) in &mut self.r_terms_buf {
                *w = ceil_div(*w, b);
            }
            r_deg = ceil_div(r_deg, b);
        } else {
            self.r_terms_buf.extend_from_slice(&reason.terms);
        }
        // Protección anti-overflow en `u128` antes de sumar `a * R'`.
        let max_r = self.r_terms_buf.iter().map(|&(w, _)| w).max().unwrap_or(1).max(r_deg);
        let mut a = pivot_coeff_in_w;
        if a.saturating_mul(max_r) > (1_u128 << 110) || self.max_coeff() > COEFF_SOFT_CAP {
            let div = (a >> 48).max(self.max_coeff() >> 52).max(2);
            self.shrink_preserving_conflict(div, vals, assign_pos, limit);
            let pv = (pivot_lit >> 1) as usize;
            a = self.coeffs[pv].unsigned_abs();
            if a == 0 {
                return;
            }
        }
        // 2) Emitir `R'` en `ops` (usando `x_v w` en eliminaciones completas `w < b`).
        if self.trace {
            self.ops.push(PolOp::Id(reason.proof_id));
            for i in 0..self.r_weaken_buf.len() {
                let (wlit, amt, full_drop) = self.r_weaken_buf[i];
                if full_drop {
                    self.ops.push(PolOp::Weaken(wlit >> 1));
                } else {
                    self.ops.push(PolOp::Lit(wlit));
                    if amt > 1 {
                        self.push_mul(amt);
                    }
                    self.ops.push(PolOp::Add);
                }
            }
            if b > 1 {
                self.push_div(b);
            }
            if a > 1 {
                self.push_mul(a);
            }
            self.ops.push(PolOp::Add);
        }
        // 3) Sumar `a * R'` en `self` con cancelación exacta `k*x + k*~x = k`.
        let mut new_deg = self.degree as i128 + (a * r_deg) as i128;
        for idx in 0..self.r_terms_buf.len() {
            let (w_r, lit) = self.r_terms_buf[idx];
            let add_mag = a * w_r;
            let v = (lit >> 1) as usize;
            let cur = self.coeffs[v];
            if cur == 0 {
                self.coeffs[v] = if lit & 1 == 0 { add_mag as i128 } else { -(add_mag as i128) };
                self.active.push(v);
            } else {
                let cur_neg = cur < 0;
                let r_neg = lit & 1 == 1;
                let cur_mag = cur.unsigned_abs();
                if cur_neg == r_neg {
                    let sum = cur_mag + add_mag;
                    self.coeffs[v] = if cur_neg { -(sum as i128) } else { sum as i128 };
                } else {
                    let cancel = cur_mag.min(add_mag);
                    new_deg -= cancel as i128;
                    if cur_mag > add_mag {
                        let rem = cur_mag - add_mag;
                        self.coeffs[v] = if cur_neg { -(rem as i128) } else { rem as i128 };
                    } else if add_mag > cur_mag {
                        let rem = add_mag - cur_mag;
                        self.coeffs[v] = if r_neg { -(rem as i128) } else { rem as i128 };
                    } else {
                        self.coeffs[v] = 0;
                    }
                }
            }
        }
        self.degree = new_deg.max(0) as u128;
        self.compact_active();
        self.saturate();
    }

    /// Debilita todos los literales restantes cuando `sum(coeffs) < degree` para obtener `0 >= k`.
    fn weaken_all_to_contradiction(&mut self) {
        self.compact_active();
        for idx in 0..self.active.len() {
            let v = self.active[idx];
            let mag = self.coeffs[v].unsigned_abs();
            if mag > 0 {
                self.weaken_var(v, mag);
            }
        }
        self.compact_active();
    }

    /// Simplifica por GCD de coeficientes (fortalece `degree = ceil(degree / g)`).
    fn simplify_gcd(&mut self) {
        self.compact_active();
        if self.active.is_empty() {
            return;
        }
        let mut g = 0_u128;
        for &v in &self.active {
            g = gcd_u128(g, self.coeffs[v].unsigned_abs());
            if g == 1 {
                return;
            }
        }
        if g > 1 {
            self.divide(g);
            self.saturate();
        }
    }

    fn export_terms(&self) -> Vec<(u128, u32)> {
        let mut terms: Vec<(u128, u32)> = self.active.iter()
            .filter_map(|&v| self.lit_of(v))
            .collect();
        terms.sort_unstable_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
        terms
    }
}

struct CpSolver {
    vars: usize,
    constraints: Vec<PbConstraint>,
    /// Lista de ocurrencias por literal: `(cid, coeff)` donde aparece ese literal.
    occ: Vec<Vec<(usize, u128)>>,
    vals: Vec<i8>,
    levels: Vec<usize>,
    reasons: Vec<usize>,
    assign_pos: Vec<usize>,
    phases: Vec<u8>,
    scores: Vec<f64>,
    var_inc: f64,
    trail: Vec<u32>,
    trail_limits: Vec<usize>,
    head: usize,
    root_unsat: bool,
    stats: CpStats,
    luby: (u64, u64),
    next_restart: u64,
    next_cleanup: u64,
    cleanup_step: u64,
    learned_count: usize,
    work: WorkingConstraint,
    asserting_buf: Vec<(usize, u128)>,
    lbd_buf: Vec<usize>,
    /// Rastreo opcional de padres de derivación (activo solo en sondas `--core`).
    track_deps: bool,
    dep_parents: Vec<Vec<usize>>,
    final_conflict_deps: Vec<usize>,
}

impl CpSolver {
    fn new(vars: usize, trace: bool) -> Self {
        Self {
            vars,
            constraints: Vec::new(),
            occ: vec![Vec::new(); 2 * vars],
            vals: vec![0; 2 * vars],
            levels: vec![0; vars],
            reasons: vec![NO_REASON; vars],
            assign_pos: vec![usize::MAX; vars],
            phases: vec![1; vars], // Por defecto falso (favorece minimización de objetivos positivos).
            scores: vec![0.0; vars],
            var_inc: 1.0,
            trail: Vec::with_capacity(vars),
            trail_limits: Vec::new(),
            head: 0,
            root_unsat: false,
            stats: CpStats::default(),
            luby: (1, 1),
            next_restart: 100,
            next_cleanup: INIT_CLEANUP_CONFLICTS,
            cleanup_step: INIT_CLEANUP_CONFLICTS,
            learned_count: 0,
            work: WorkingConstraint::new(vars, trace),
            asserting_buf: Vec::new(),
            lbd_buf: Vec::new(),
            track_deps: false,
            dep_parents: Vec::new(),
            final_conflict_deps: Vec::new(),
        }
    }

    #[inline]
    fn level(&self) -> usize {
        self.trail_limits.len()
    }

    fn assign(&mut self, lit: u32, reason: usize) {
        let v = (lit >> 1) as usize;
        debug_assert_eq!(self.vals[lit as usize], 0);
        self.vals[lit as usize] = 1;
        self.vals[(lit ^ 1) as usize] = -1;
        self.levels[v] = self.level();
        self.reasons[v] = reason;
        self.assign_pos[v] = self.trail.len();
        self.phases[v] = (lit & 1) as u8;
        self.trail.push(lit);
    }

    fn backjump(&mut self, target_level: usize) {
        if target_level >= self.level() {
            return;
        }
        let keep = self.trail_limits[target_level];
        // Restaurar slacks de literales que ya habían sido propagados (`keep..self.head`).
        let propagated_end = self.head.min(self.trail.len());
        for idx in keep..propagated_end {
            let neg_lit = self.trail[idx] ^ 1;
            for &(cid, w) in &self.occ[neg_lit as usize] {
                if !self.constraints[cid].deleted {
                    self.constraints[cid].slack += w as i128;
                }
            }
        }
        for idx in keep..self.trail.len() {
            let lit = self.trail[idx];
            let v = (lit >> 1) as usize;
            self.vals[lit as usize] = 0;
            self.vals[(lit ^ 1) as usize] = 0;
            self.reasons[v] = NO_REASON;
            self.assign_pos[v] = usize::MAX;
        }
        self.trail.truncate(keep);
        self.trail_limits.truncate(target_level);
        self.head = keep;
    }

    fn bump_var(&mut self, v: usize) {
        self.scores[v] += self.var_inc;
        if self.scores[v] > 1e100 {
            for s in &mut self.scores {
                *s *= 1e-100;
            }
            self.var_inc *= 1e-100;
        }
    }

    fn decay_scores(&mut self) {
        self.var_inc /= 0.95;
    }

    /// Añade una restricción PB ya normalizada y saturada al solver.
    /// Devuelve `Some(cid)` si entra inmediatamente en conflicto.
    fn add_constraint(
        &mut self,
        terms: Vec<(u128, u32)>,
        degree: u128,
        proof_id: u64,
        learned: bool,
        lbd: u32,
    ) -> Option<usize> {
        if degree == 0 {
            return None;
        }
        // Calcular slack bajo los literales YA propagados (`0..self.head`).
        let mut lhs: i128 = 0;
        for &(w, lit) in &terms {
            let v = (lit >> 1) as usize;
            let falsified_propagated = self.vals[lit as usize] == -1 && self.assign_pos[v] < self.head;
            if !falsified_propagated {
                lhs += w as i128;
            }
        }
        let slack = lhs - degree as i128;
        let cid = self.constraints.len();
        for &(w, lit) in &terms {
            self.occ[lit as usize].push((cid, w));
        }
        self.constraints.push(PbConstraint {
            terms,
            degree,
            slack,
            proof_id,
            learned,
            lbd,
            used: true,
            deleted: false,
        });
        if self.track_deps {
            self.dep_parents.push(Vec::new());
        }
        if learned {
            self.learned_count += 1;
            self.stats.learned += 1;
        }
        if slack < 0 {
            return Some(cid);
        }
        // Comprobar si la nueva restricción ya dispara propagaciones en el estado actual.
        let max_c = self.constraints[cid].terms.first().map_or(0, |&(w, _)| w);
        if (max_c as i128) > slack {
            let len = self.constraints[cid].terms.len();
            for i in 0..len {
                let (w, lit) = self.constraints[cid].terms[i];
                if (w as i128) <= slack {
                    break;
                }
                if self.vals[lit as usize] == 0 {
                    self.assign(lit, cid);
                }
            }
        }
        None
    }

    fn propagate(&mut self) -> Option<usize> {
        while self.head < self.trail.len() {
            let lit = self.trail[self.head];
            self.head += 1;
            self.stats.propagations += 1;
            let falsified = lit ^ 1;
            let occ_len = self.occ[falsified as usize].len();
            let mut conflict: Option<usize> = None;
            for idx in 0..occ_len {
                let (cid, w) = self.occ[falsified as usize][idx];
                if self.constraints[cid].deleted {
                    continue;
                }
                self.constraints[cid].slack -= w as i128;
                let slack = self.constraints[cid].slack;
                if slack < 0 {
                    if conflict.is_none() {
                        conflict = Some(cid);
                    }
                    // Seguimos actualizando el resto de ocurrencias de `falsified` para mantener
                    // el invariante exacto de `slack` al hacer `backjump`.
                    continue;
                }
                if conflict.is_some() {
                    continue;
                }
                let max_c = self.constraints[cid].terms.first().map_or(0, |&(c, _)| c);
                if (max_c as i128) > slack {
                    let tlen = self.constraints[cid].terms.len();
                    for ti in 0..tlen {
                        let (cw, clit) = self.constraints[cid].terms[ti];
                        if (cw as i128) <= slack {
                            break;
                        }
                        if self.vals[clit as usize] == 0 {
                            self.assign(clit, cid);
                        }
                    }
                }
            }
            if conflict.is_some() {
                return conflict;
            }
        }
        None
    }

    /// Analiza un conflicto mediante planos de corte (RoundingSat).
    /// Devuelve `None` si derivó contradicción global (`0 >= 1` UNSAT), o `Some(backjump_level)`.
    fn analyze_and_learn<W: Write>(
        &mut self,
        conflict_cid: usize,
        mut proof: Option<&mut OpbProofWriter<W>>,
    ) -> Option<usize> {
        let mut used_cids: Vec<usize> = if self.track_deps { vec![conflict_cid] } else { Vec::new() };
        self.work.load(&self.constraints[conflict_cid]);
        self.constraints[conflict_cid].used = true;
        for idx in 0..self.work.active.len() {
            let v = self.work.active[idx];
            self.bump_var(v);
        }
        let cur_lvl = self.level();
        // Caso especial: ya es contradictorio sin usar asignaciones (`sum_coeffs < degree`).
        let sum_all: u128 = self.work.active.iter().map(|&v| self.work.coeffs[v].unsigned_abs()).sum();
        if sum_all < self.work.degree {
            self.work.weaken_all_to_contradiction();
            if let Some(log) = proof.as_deref_mut() {
                log.emit_pol(&self.work.ops, &self.work.big_nums);
            }
            if self.track_deps {
                self.final_conflict_deps = used_cids;
            }
            self.root_unsat = true;
            return None;
        }
        let mut p = self.trail.len();
        loop {
            // Comprobar si `work` es asertiva para `cur_lvl > 0` antes de resolver `trail[p - 1]`.
            if cur_lvl > 0 {
                if let Some(bt_level) = self.check_asserting(cur_lvl, p) {
                    // Simplificar por GCD y aprender restricción PB.
                    self.work.simplify_gcd();
                    let terms = self.work.export_terms();
                    let deg = self.work.degree;
                    let total_w: u128 = terms.iter().map(|&(w, _)| w).sum();
                    if total_w < deg {
                        self.work.weaken_all_to_contradiction();
                        if let Some(log) = proof.as_deref_mut() {
                            log.emit_pol(&self.work.ops, &self.work.big_nums);
                        }
                        if self.track_deps {
                            self.final_conflict_deps = used_cids;
                        }
                        self.root_unsat = true;
                        return None;
                    }
                    let lbd = self.compute_lbd(&terms);
                    let pid = if let Some(log) = proof.as_deref_mut() {
                        log.emit_pol(&self.work.ops, &self.work.big_nums)
                    } else {
                        0
                    };
                    self.decay_scores();
                    self.backjump(bt_level);
                    let new_cid = self.constraints.len();
                    // Al añadir tras `backjump(bt_level)`, dispara propagación o conflicto inmediato.
                    let next_confl = self.add_constraint(terms, deg, pid, true, lbd);
                    if self.track_deps && new_cid < self.dep_parents.len() {
                        self.dep_parents[new_cid] = used_cids;
                    }
                    if let Some(next_confl) = next_confl {
                        // Conflicto inmediato en `bt_level`: continuar análisis en el nivel inferior.
                        return self.analyze_and_learn(next_confl, proof);
                    }
                    return Some(bt_level);
                }
            }
            if p == 0 {
                // Todos los literales del trail han sido resueltos: contradicción global en nivel 0.
                self.work.weaken_all_to_contradiction();
                if let Some(log) = proof.as_deref_mut() {
                    log.emit_pol(&self.work.ops, &self.work.big_nums);
                }
                if self.track_deps {
                    self.final_conflict_deps = used_cids;
                }
                self.root_unsat = true;
                return None;
            }
            p -= 1;
            let q = self.trail[p];
            let v = (q >> 1) as usize;
            // Solo necesitamos resolver si `~q` aparece en `work` (está falsificado por `q`).
            let Some((a, wlit)) = self.work.lit_of(v) else {
                continue;
            };
            if wlit != (q ^ 1) {
                continue;
            }
            let reason_cid = self.reasons[v];
            if reason_cid == NO_REASON {
                // `q` es una decisión; puede ocurrir si `cur_lvl` bajó al resolver más allá de un nivel.
                // Si aún estamos falsificados bajo `trail[0..p]`, continuamos retrocediendo; si no,
                // ya debería haber disparado `check_asserting` arriba.
                if self.work.slack_at(&self.vals, &self.assign_pos, p) < 0 {
                    continue;
                }
                // Forzar aserción en `levels[v] - 1`.
                let bt = self.levels[v].saturating_sub(1);
                self.work.simplify_gcd();
                let terms = self.work.export_terms();
                let deg = self.work.degree;
                let lbd = self.compute_lbd(&terms);
                let pid = if let Some(log) = proof.as_deref_mut() {
                    log.emit_pol(&self.work.ops, &self.work.big_nums)
                } else {
                    0
                };
                self.decay_scores();
                self.backjump(bt);
                let new_cid = self.constraints.len();
                let next_confl = self.add_constraint(terms, deg, pid, true, lbd);
                if self.track_deps && new_cid < self.dep_parents.len() {
                    self.dep_parents[new_cid] = used_cids;
                }
                if let Some(next_confl) = next_confl {
                    return self.analyze_and_learn(next_confl, proof);
                }
                return Some(bt);
            }
            self.constraints[reason_cid].used = true;
            if self.track_deps {
                used_cids.push(reason_cid);
            }
            // Buscar el coeficiente `b` de `q` en su razón `reason_cid` sin clonar la restricción.
            let b = self.constraints[reason_cid].terms.iter()
                .find(|&&(_, lit)| lit == q)
                .map(|&(w, _)| w)
                .expect("La razon siempre contiene el literal propagado");
            let rlen = self.constraints[reason_cid].terms.len();
            for ti in 0..rlen {
                let lit = self.constraints[reason_cid].terms[ti].1;
                self.bump_var((lit >> 1) as usize);
            }
            let reason_ref = &self.constraints[reason_cid];
            self.work.resolve_with_reason(reason_ref, q, a, b, &self.vals, &self.assign_pos, p);
            // Comprobar contradicción global temprana (`sum_coeffs < degree`).
            let sum_now: u128 = self.work.active.iter().map(|&u| self.work.coeffs[u].unsigned_abs()).sum();
            if sum_now < self.work.degree {
                self.work.weaken_all_to_contradiction();
                if let Some(log) = proof.as_deref_mut() {
                    log.emit_pol(&self.work.ops, &self.work.big_nums);
                }
                if self.track_deps {
                    self.final_conflict_deps = used_cids;
                }
                self.root_unsat = true;
                return None;
            }
        }
    }

    /// Comprueba si `work` es asertiva al desasignar todo lo que está por encima de algún `bt_level < cur_lvl`.
    /// Devuelve `Some(bt_level)` con el menor nivel donde `work` ya propaga (o entra en conflicto).
    fn check_asserting(&mut self, cur_lvl: usize, limit: usize) -> Option<usize> {
        // Primero comprobar si al quitar TODO el nivel `cur_lvl`, `work` propaga o entra en conflicto.
        let mut lhs_below_cur: i128 = 0;
        let mut max_coeff_at_or_above: u128 = 0;
        self.asserting_buf.clear();
        for &v in &self.work.active {
            let Some((w, lit)) = self.work.lit_of(v) else { continue };
            let assigned_here = self.vals[lit as usize] != 0 && self.assign_pos[v] < limit;
            if assigned_here && self.levels[v] < cur_lvl {
                if self.vals[lit as usize] == -1 {
                    self.asserting_buf.push((self.levels[v], w));
                } else {
                    lhs_below_cur += w as i128;
                }
            } else {
                // Libre o en `cur_lvl`: al retroceder debajo de `cur_lvl` queda libre.
                lhs_below_cur += w as i128;
                max_coeff_at_or_above = max_coeff_at_or_above.max(w);
            }
        }
        let slack_below_cur = lhs_below_cur - self.work.degree as i128;
        if slack_below_cur >= max_coeff_at_or_above as i128 {
            return None;
        }
        // Es asertiva (o incluso conflictiva debajo de `cur_lvl`)!
        // Encontrar el nivel más bajo `bt < cur_lvl` donde sigue propagando o entrando en conflicto.
        self.asserting_buf.sort_unstable_by(|a, b| b.0.cmp(&a.0));
        let mut bt = self.asserting_buf.first().map_or(0, |&(lvl, _)| lvl);
        // Intentar bajar `bt` aún más mientras `slack < max_unassigned_coeff`.
        let mut slack = slack_below_cur;
        let mut max_free = max_coeff_at_or_above;
        let mut idx = 0;
        while idx < self.asserting_buf.len() {
            let lvl = self.asserting_buf[idx].0;
            if lvl == 0 {
                break;
            }
            let mut next_slack = slack;
            let mut next_max = max_free;
            let mut j = idx;
            while j < self.asserting_buf.len() && self.asserting_buf[j].0 == lvl {
                let w = self.asserting_buf[j].1;
                next_slack += w as i128;
                next_max = next_max.max(w);
                j += 1;
            }
            if next_slack < next_max as i128 {
                slack = next_slack;
                max_free = next_max;
                idx = j;
                bt = if idx < self.asserting_buf.len() { self.asserting_buf[idx].0 } else { 0 };
            } else {
                break;
            }
        }
        Some(bt)
    }

    fn compute_lbd(&mut self, terms: &[(u128, u32)]) -> u32 {
        self.lbd_buf.clear();
        for &(_, lit) in terms {
            let v = (lit >> 1) as usize;
            if self.vals[lit as usize] != 0 && self.levels[v] > 0 {
                self.lbd_buf.push(self.levels[v]);
            }
        }
        self.lbd_buf.sort_unstable();
        self.lbd_buf.dedup();
        self.lbd_buf.len().max(1) as u32
    }

    fn reduce_database<W: Write>(&mut self, mut proof: Option<&mut OpbProofWriter<W>>) {
        self.cleanup_step = (self.cleanup_step + 500).min(16_000);
        self.next_cleanup = self.stats.conflicts + self.cleanup_step;
        let mut locked = vec![false; self.constraints.len()];
        for &lit in &self.trail {
            let r = self.reasons[(lit >> 1) as usize];
            if r != NO_REASON {
                locked[r] = true;
            }
        }
        let mut cands: Vec<usize> = Vec::new();
        for (cid, c) in self.constraints.iter_mut().enumerate() {
            if !c.learned || c.deleted || locked[cid] || c.lbd <= 2 {
                c.used = false;
                continue;
            }
            if c.used {
                c.used = false;
                continue;
            }
            cands.push(cid);
        }
        if cands.len() < 128 {
            return;
        }
        cands.sort_unstable_by(|&a, &b| {
            self.constraints[b].lbd.cmp(&self.constraints[a].lbd)
                .then_with(|| self.constraints[b].terms.len().cmp(&self.constraints[a].terms.len()))
        });
        let remove = cands.len() / 2;
        let mut del_ids: Vec<u64> = Vec::with_capacity(remove);
        for &cid in &cands[..remove] {
            self.constraints[cid].deleted = true;
            if self.constraints[cid].proof_id != 0 {
                del_ids.push(self.constraints[cid].proof_id);
            }
            self.learned_count = self.learned_count.saturating_sub(1);
            self.stats.deleted += 1;
        }
        if let Some(log) = proof.as_deref_mut() {
            if !del_ids.is_empty() {
                log.emit_delete_ids(&del_ids);
            }
        }
        // Purgar ocurrencias borradas de forma perezosa cuando crece el vector.
        for list in &mut self.occ {
            list.retain(|&(cid, _)| !self.constraints[cid].deleted);
        }
    }

    fn decide(&mut self) -> Option<u32> {
        let mut best_var: Option<usize> = None;
        let mut best_score = -1.0_f64;
        for v in 0..self.vars {
            if self.vals[v << 1] == 0 && self.scores[v] > best_score {
                best_score = self.scores[v];
                best_var = Some(v);
            }
        }
        let v = best_var?;
        self.stats.decisions += 1;
        Some(((v as u32) << 1) | u32::from(self.phases[v]))
    }

    fn search<W: Write>(
        &mut self,
        mut proof: Option<&mut OpbProofWriter<W>>,
        stop: Option<&AtomicBool>,
        conflict_limit: Option<u64>,
    ) -> SearchResult {
        if self.root_unsat {
            return SearchResult::Unsat;
        }
        let target_conflicts = conflict_limit.map(|lim| self.stats.conflicts.saturating_add(lim));
        loop {
            if stop.is_some_and(|s| s.load(Ordering::Acquire)) {
                return SearchResult::Stopped;
            }
            if target_conflicts.is_some_and(|cap| self.stats.conflicts >= cap) {
                return SearchResult::BudgetExceeded;
            }
            if let Some(confl) = self.propagate() {
                self.stats.conflicts += 1;
                if self.analyze_and_learn(confl, proof.as_deref_mut()).is_none() {
                    return SearchResult::Unsat;
                }
                continue;
            }
            if self.stats.conflicts >= self.next_cleanup && self.learned_count >= 512 {
                self.reduce_database(proof.as_deref_mut());
            }
            if self.stats.conflicts >= self.next_restart && self.level() > 0 {
                self.backjump(0);
                self.stats.restarts += 1;
                let (u, v) = self.luby;
                self.luby = if u & u.wrapping_neg() == v { (u + 1, 1) } else { (u, 2 * v) };
                self.next_restart = self.stats.conflicts + 100 * v;
            }
            let Some(lit) = self.decide() else {
                return SearchResult::Sat;
            };
            self.trail_limits.push(self.trail.len());
            self.assign(lit, NO_REASON);
        }
    }

    fn extract_model(&self) -> Vec<bool> {
        let mut model = vec![false; self.vars + 1];
        for v in 0..self.vars {
            model[v + 1] = self.vals[v << 1] == 1;
        }
        model
    }
}

/// Estado incremental para heurística primal (voraz + reparación + búsqueda local 1-flip / 2-swap)
/// ejecutada antes de la búsqueda de Planos de Corte en instancias OPB con objetivo.
struct PrimalState<'a> {
    vars: usize,
    constraints: &'a [PbConstraint],
    occ: &'a [Vec<(usize, u128)>],
    obj_coeff: &'a [i128],
    obj_const: i128,
    fixed: &'a [Option<bool>],
    assign: Vec<bool>,
    /// `margin[cid] = lhs[cid] - degree[cid]`; factible si y solo si `>= 0`.
    margin: Vec<i128>,
    violated: usize,
    cost: i128,
}

impl<'a> PrimalState<'a> {
    fn new(
        solver: &'a CpSolver,
        obj_coeff: &'a [i128],
        obj_const: i128,
        fixed: &'a [Option<bool>],
        init: Vec<bool>,
    ) -> Self {
        let vars = solver.vars;
        let constraints = &solver.constraints;
        let mut margin = Vec::with_capacity(constraints.len());
        let mut violated = 0usize;
        for c in constraints {
            let mut lhs: i128 = 0;
            for &(w, lit) in &c.terms {
                let v = (lit >> 1) as usize;
                let sat = init[v] == (lit & 1 == 0);
                if sat {
                    lhs = lhs.saturating_add(w as i128);
                }
            }
            let m = lhs.saturating_sub(c.degree as i128);
            if m < 0 {
                violated += 1;
            }
            margin.push(m);
        }
        let mut cost = obj_const;
        for v in 0..vars {
            if init[v] {
                cost = cost.saturating_add(obj_coeff[v]);
            }
        }
        Self {
            vars,
            constraints,
            occ: &solver.occ,
            obj_coeff,
            obj_const,
            fixed,
            assign: init,
            margin,
            violated,
            cost,
        }
    }

    fn reset(&mut self, init: &[bool]) {
        self.assign.copy_from_slice(init);
        self.violated = 0;
        for (cid, c) in self.constraints.iter().enumerate() {
            let mut lhs: i128 = 0;
            for &(w, lit) in &c.terms {
                let v = (lit >> 1) as usize;
                let sat = self.assign[v] == (lit & 1 == 0);
                if sat {
                    lhs = lhs.saturating_add(w as i128);
                }
            }
            let m = lhs.saturating_sub(c.degree as i128);
            if m < 0 {
                self.violated += 1;
            }
            self.margin[cid] = m;
        }
        let mut cost = self.obj_const;
        for v in 0..self.vars {
            if self.assign[v] {
                cost = cost.saturating_add(self.obj_coeff[v]);
            }
        }
        self.cost = cost;
    }

    #[inline]
    fn flip_delta_cost(&self, v: usize) -> i128 {
        if self.assign[v] {
            -self.obj_coeff[v]
        } else {
            self.obj_coeff[v]
        }
    }

    fn flip(&mut self, v: usize) {
        let old_val = self.assign[v];
        let old_lit = ((v as u32) << 1) | u32::from(!old_val);
        let new_lit = old_lit ^ 1;
        for &(cid, w) in &self.occ[old_lit as usize] {
            let prev = self.margin[cid];
            let next = prev.saturating_sub(w as i128);
            if prev >= 0 && next < 0 {
                self.violated += 1;
            }
            self.margin[cid] = next;
        }
        for &(cid, w) in &self.occ[new_lit as usize] {
            let prev = self.margin[cid];
            let next = prev.saturating_add(w as i128);
            if prev < 0 && next >= 0 {
                self.violated -= 1;
            }
            self.margin[cid] = next;
        }
        self.assign[v] = !old_val;
        self.cost = self.cost.saturating_add(if !old_val {
            self.obj_coeff[v]
        } else {
            -self.obj_coeff[v]
        });
    }

    /// Comprueba en O(deg(v)) si voltear `v` mantiene todas las restricciones factibles.
    #[inline]
    fn flip_keeps_feasible(&self, v: usize) -> bool {
        if self.violated != 0 || self.fixed[v].is_some() {
            return false;
        }
        let old_lit = ((v as u32) << 1) | u32::from(!self.assign[v]);
        for &(cid, w) in &self.occ[old_lit as usize] {
            if self.margin[cid] < w as i128 {
                return false;
            }
        }
        true
    }

    /// Reparación voraz acotada: intenta reducir el déficit total de restricciones violadas.
    fn repair(&mut self, stop: Option<&AtomicBool>) -> bool {
        if self.violated == 0 {
            return true;
        }
        let max_steps = (self.vars * 3).clamp(32, 2000);
        let mut flips = vec![0u32; self.vars];
        for step in 0..max_steps {
            if self.violated == 0 {
                return true;
            }
            if step & 31 == 0 && stop.is_some_and(|s| s.load(Ordering::Acquire)) {
                return false;
            }
            // Elegir la restricción más violada y evaluar las variables libres que la alivian.
            let Some((target_cid, _)) = self
                .margin
                .iter()
                .enumerate()
                .filter(|&(_, &m)| m < 0)
                .min_by_key(|&(_, &m)| m)
            else {
                return true;
            };
            let mut best_v: Option<usize> = None;
            let mut best_score = f64::NEG_INFINITY;
            for &(_, lit) in &self.constraints[target_cid].terms {
                let v = (lit >> 1) as usize;
                if self.fixed[v].is_some() {
                    continue;
                }
                let lit_sat = self.assign[v] == (lit & 1 == 0);
                if lit_sat {
                    continue;
                }
                // Evaluar cambio neto en déficit total si volteamos `v`.
                let old_lit = ((v as u32) << 1) | u32::from(!self.assign[v]);
                let new_lit = old_lit ^ 1;
                let mut deficit_gain: f64 = 0.0;
                for &(cid, w) in &self.occ[new_lit as usize] {
                    if self.margin[cid] < 0 {
                        let def = (-self.margin[cid]) as f64;
                        deficit_gain += (w as f64).min(def);
                    }
                }
                for &(cid, w) in &self.occ[old_lit as usize] {
                    let next = self.margin[cid].saturating_sub(w as i128);
                    if next < 0 {
                        let before_def = if self.margin[cid] < 0 { (-self.margin[cid]) as f64 } else { 0.0 };
                        deficit_gain -= (-next) as f64 - before_def;
                    }
                }
                if deficit_gain <= 0.0 {
                    continue;
                }
                let penalty = self.flip_delta_cost(v).max(0) as f64;
                let tabu = 1.0 + 0.5 * f64::from(flips[v]);
                let score = deficit_gain / ((penalty + 1.0) * tabu);
                if score > best_score {
                    best_score = score;
                    best_v = Some(v);
                }
            }
            let Some(v) = best_v else {
                break;
            };
            flips[v] = flips[v].saturating_add(1);
            self.flip(v);
        }
        self.violated == 0
    }

    /// Cobertura voraz global estilo Chvátal con evaluación perezosa en montículo binario
    /// (`O(nnz log N)`), opcionalmente ponderada por precios duales de fila y sesgo de columna,
    /// seguida de poda de redundancia en orden decreciente de ahorro.
    /// Solo aplica cuando el punto de partida tiene violaciones reparables de forma monótona.
    fn greedy_cover_chvatal(
        &mut self,
        row_weights: Option<&[f64]>,
        col_bonus: Option<&[f64]>,
        stop: Option<&AtomicBool>,
    ) -> bool {
        if self.violated == 0 {
            return true;
        }
        // Solo usar la ruta monótona cuando los candidatos que alivian filas no deterioran otras.
        let mut eligible = vec![false; self.vars];
        let mut eligible_count = 0usize;
        for v in 0..self.vars {
            if self.fixed[v].is_some() {
                continue;
            }
            let old_lit = ((v as u32) << 1) | u32::from(!self.assign[v]);
            if self.occ[old_lit as usize].is_empty() {
                eligible[v] = true;
                eligible_count += 1;
            }
        }
        if eligible_count == 0 {
            return false;
        }

        let eval_score = |st: &PrimalState<'_>, v: usize| -> f64 {
            let new_lit = ((v as u32) << 1) | u32::from(st.assign[v]);
            let mut gain = 0.0_f64;
            for &(cid, w) in &st.occ[new_lit as usize] {
                if st.margin[cid] < 0 {
                    let eff = (w as f64).min((-st.margin[cid]) as f64);
                    let rw = row_weights.map_or(1.0, |rw| rw[cid]);
                    gain += eff * rw;
                }
            }
            if gain <= 0.0 {
                return 0.0;
            }
            let pen = st.flip_delta_cost(v).max(0) as f64;
            let base = if pen <= 0.0 { 1e12 + gain } else { gain / pen };
            let bonus = col_bonus.map_or(1.0, |cb| cb[v]);
            let s = base * bonus;
            if s.is_finite() && s > 0.0 { s } else { 0.0 }
        };

        let mut heap: BinaryHeap<(u64, Reverse<usize>)> = BinaryHeap::with_capacity(eligible_count);
        for v in 0..self.vars {
            if !eligible[v] {
                continue;
            }
            let s = eval_score(self, v);
            if s > 0.0 {
                heap.push((s.to_bits(), Reverse(v)));
            }
        }

        let mut flipped = vec![false; self.vars];
        let mut steps = 0usize;
        while self.violated > 0 {
            if steps & 63 == 0 && stop.is_some_and(|s| s.load(Ordering::Acquire)) {
                return false;
            }
            let Some((_, Reverse(v))) = heap.pop() else {
                break;
            };
            if flipped[v] {
                continue;
            }
            let cur = eval_score(self, v);
            if cur <= 0.0 {
                continue;
            }
            let cur_bits = cur.to_bits();
            if let Some(&(next_bits, _)) = heap.peek() {
                if cur_bits < next_bits {
                    heap.push((cur_bits, Reverse(v)));
                    continue;
                }
            }
            flipped[v] = true;
            self.flip(v);
            steps += 1;
        }
        if self.violated != 0 {
            return false;
        }
        // Poda de redundancia: eliminar variables costosas innecesarias en orden decreciente de ahorro.
        let mut redundant: Vec<(u128, usize)> = Vec::new();
        for v in 0..self.vars {
            if self.fixed[v].is_none() {
                let d = self.flip_delta_cost(v);
                if d < 0 {
                    redundant.push((d.unsigned_abs(), v));
                }
            }
        }
        redundant.sort_unstable_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
        for (_, v) in redundant {
            if self.flip_keeps_feasible(v) {
                self.flip(v);
            }
        }
        true
    }

    /// Añade codiciosamente variables favorables en el orden dado mientras siga factible.
    fn greedy_pack(&mut self, order: &[usize]) {
        if self.violated != 0 {
            return;
        }
        for &v in order {
            if self.fixed[v].is_some() {
                continue;
            }
            if self.flip_delta_cost(v) < 0 && self.flip_keeps_feasible(v) {
                self.flip(v);
            }
        }
    }

    /// Búsqueda local determinista acotada: 1-flip, 2-swap y 1-drop + rellenado voraz.
    fn local_search(
        &mut self,
        ratio_order: &[usize],
        stop: Option<&AtomicBool>,
        steps: &mut usize,
    ) {
        const MAX_STEPS: usize = 250_000;
        if self.violated != 0 {
            return;
        }
        // 1-flip exhaustivo inicial en orden de ratio.
        self.greedy_pack(ratio_order);

        // Bucle 2-swap: sustituir una variable seleccionada (delta > 0) por una o más
        // deseleccionadas (delta < 0) con ganancia neta negativa.
        let max_candidates = self.vars.min(256);
        let mut improved = true;
        let mut rounds = 0usize;
        while improved && rounds < 64 && *steps < MAX_STEPS {
            if stop.is_some_and(|s| s.load(Ordering::Acquire)) {
                return;
            }
            improved = false;
            rounds += 1;
            let mut in_vars: Vec<usize> = Vec::new();
            let mut out_vars: Vec<usize> = Vec::new();
            for &v in ratio_order {
                if self.fixed[v].is_some() {
                    continue;
                }
                let d = self.flip_delta_cost(v);
                if d > 0 {
                    in_vars.push(v);
                } else if d < 0 {
                    out_vars.push(v);
                }
            }
            // Priorizar variables en la frontera (peor ratio entre seleccionadas, mejor entre libres).
            in_vars.reverse();
            in_vars.truncate(max_candidates);
            out_vars.truncate(max_candidates);

            'swap_round: for &u in &in_vars {
                let du = self.flip_delta_cost(u);
                if du <= 0 {
                    continue;
                }
                for &v in &out_vars {
                    *steps += 1;
                    if *steps >= MAX_STEPS {
                        break 'swap_round;
                    }
                    let dv = self.flip_delta_cost(v);
                    if du + dv >= 0 {
                        continue;
                    }
                    self.flip(u);
                    self.flip(v);
                    if self.violated == 0 {
                        improved = true;
                        // Aprovechar cualquier holgura sobrante con 1-flips rápidos.
                        self.greedy_pack(ratio_order);
                        break 'swap_round;
                    }
                    self.flip(v);
                    self.flip(u);
                }
            }
        }

        // Perturbación ligera determinista: quitar 1 variable seleccionada cerca de la frontera
        // y rellenar codiciosamente; conserva cualquier mejora estricta (ideal para mochilas).
        if self.vars <= 1024 && *steps < MAX_STEPS {
            let mut best_assign = self.assign.clone();
            let mut best_cost = self.cost;
            let mut in_boundary: Vec<usize> = ratio_order
                .iter()
                .rev()
                .copied()
                .filter(|&v| self.fixed[v].is_none() && self.flip_delta_cost(v) > 0)
                .take(self.vars.min(80))
                .collect();
            for u in in_boundary.drain(..) {
                if *steps >= MAX_STEPS || stop.is_some_and(|s| s.load(Ordering::Acquire)) {
                    break;
                }
                *steps += self.vars;
                self.reset(&best_assign);
                self.flip(u);
                if self.violated != 0 {
                    continue;
                }
                for &v in ratio_order {
                    if v == u || self.fixed[v].is_some() {
                        continue;
                    }
                    if self.flip_delta_cost(v) < 0 && self.flip_keeps_feasible(v) {
                        self.flip(v);
                    }
                }
                if self.violated == 0 && self.cost < best_cost {
                    best_cost = self.cost;
                    best_assign.copy_from_slice(&self.assign);
                }
            }
            self.reset(&best_assign);
        }
    }

    fn to_model(&self) -> Vec<bool> {
        let mut model = vec![false; self.vars + 1];
        model[1..=self.vars].copy_from_slice(&self.assign);
        model
    }
}

/// Busca una solución factible inicial de bajo coste antes de iniciar Planos de Corte.
/// Devuelve `Some((model_1_indexed, cost))` verificado contra `problem`, o `None` si no logra
/// una asignación factible dentro del presupuesto.
fn find_initial_incumbent(
    problem: &Problem,
    solver: &CpSolver,
    obj_terms: &[(i64, i32)],
    hint_seed: Option<&[bool]>,
    hint_incumbent: Option<(Vec<bool>, i128)>,
    stop: Option<&AtomicBool>,
) -> Option<(Vec<bool>, i128)> {
    let vars = solver.vars;
    if vars == 0 || solver.constraints.is_empty() || stop.is_some_and(|s| s.load(Ordering::Acquire)) {
        return hint_incumbent;
    }

    // Respetar asignaciones ya fijadas en nivel 0.
    let mut fixed = vec![None; vars];
    for v in 0..vars {
        let val = solver.vals[v << 1];
        if val == 1 {
            fixed[v] = Some(true);
        } else if val == -1 {
            fixed[v] = Some(false);
        }
    }

    // Coeficiente neto por variable y constante del objetivo.
    let mut obj_coeff = vec![0i128; vars];
    let mut obj_const: i128 = 0;
    for &(c, lit) in obj_terms {
        let v = lit.unsigned_abs() as usize - 1;
        if v >= vars || c == 0 {
            continue;
        }
        let ci = i128::from(c);
        if lit > 0 {
            obj_coeff[v] = obj_coeff[v].saturating_add(ci);
        } else {
            obj_coeff[v] = obj_coeff[v].saturating_sub(ci);
            obj_const = obj_const.saturating_add(ci);
        }
    }

    let favorable: Vec<bool> = (0..vars)
        .map(|v| fixed[v].unwrap_or(obj_coeff[v] < 0))
        .collect();
    let safe_start: Vec<bool> = (0..vars)
        .map(|v| fixed[v].unwrap_or(obj_coeff[v] >= 0))
        .collect();

    // Calcular ordenamientos voraces: por ratio mejora/consumo normalizado y por ganancia pura.
    let mut state = PrimalState::new(solver, &obj_coeff, obj_const, &fixed, safe_start.clone());
    let mut ratio_scores: Vec<(f64, u128, usize)> = Vec::with_capacity(vars);
    let mut raw_ratio_scores: Vec<(f64, u128, usize)> = Vec::with_capacity(vars);
    let mut gain_order: Vec<usize> = (0..vars).collect();
    for v in 0..vars {
        let gain = obj_coeff[v].unsigned_abs();
        let fav = obj_coeff[v] < 0;
        // Literal que deja de cumplirse al poner `v` en su valor favorable.
        let lost_lit = ((v as u32) << 1) | u32::from(fav);
        let mut norm_usage = 0.0_f64;
        let mut raw_usage = 0.0_f64;
        for &(cid, w) in &solver.occ[lost_lit as usize] {
            let avail = state.margin[cid].max(1) as f64;
            norm_usage += (w as f64) / avail;
            raw_usage += w as f64;
        }
        let r_norm = if gain == 0 {
            -1.0
        } else if norm_usage <= 0.0 {
            f64::INFINITY
        } else {
            (gain as f64) / norm_usage
        };
        let r_raw = if gain == 0 {
            -1.0
        } else if raw_usage <= 0.0 {
            f64::INFINITY
        } else {
            (gain as f64) / raw_usage
        };
        ratio_scores.push((r_norm, gain, v));
        raw_ratio_scores.push((r_raw, gain, v));
    }
    let cmp_desc = |a: &(f64, u128, usize), b: &(f64, u128, usize)| {
        b.0.total_cmp(&a.0).then_with(|| b.1.cmp(&a.1)).then_with(|| a.2.cmp(&b.2))
    };
    ratio_scores.sort_unstable_by(cmp_desc);
    raw_ratio_scores.sort_unstable_by(cmp_desc);
    gain_order.sort_unstable_by(|&a, &b| {
        obj_coeff[b]
            .unsigned_abs()
            .cmp(&obj_coeff[a].unsigned_abs())
            .then_with(|| a.cmp(&b))
    });
    let ratio_order: Vec<usize> = ratio_scores.iter().map(|&(_, _, v)| v).collect();
    let raw_ratio_order: Vec<usize> = raw_ratio_scores.iter().map(|&(_, _, v)| v).collect();

    let mut best: Option<(Vec<bool>, i128)> = hint_incumbent;
    let mut steps = 0usize;

    let mut consider = |st: &mut PrimalState<'_>, refine: bool| {
        if st.violated != 0 {
            return;
        }
        if refine {
            st.local_search(&ratio_order, stop, &mut steps);
        }
        if st.violated != 0 {
            return;
        }
        let model = st.to_model();
        if !opb::satisfies(problem, &model) {
            return;
        }
        let cost = opb::evaluate(obj_terms, &model);
        if best.as_ref().is_none_or(|&(_, prev)| cost < prev) {
            best = Some((model, cost));
        }
    };

    // Candidato 1: arranque seguro (opuesto al objetivo) + empaquetado por ratio normalizado.
    if state.violated == 0 || state.repair(stop) {
        state.greedy_pack(&ratio_order);
        consider(&mut state, true);
    }

    // Candidato 2: arranque seguro + empaquetado por ratio bruto (si difiere del normalizado).
    if raw_ratio_order != ratio_order && !stop.is_some_and(|s| s.load(Ordering::Acquire)) {
        state.reset(&safe_start);
        if state.violated == 0 || state.repair(stop) {
            state.greedy_pack(&raw_ratio_order);
            consider(&mut state, true);
        }
    }

    // Candidato 3: arranque seguro + empaquetado por ganancia pura (útil con ítems grandes).
    if !stop.is_some_and(|s| s.load(Ordering::Acquire)) {
        state.reset(&safe_start);
        if state.violated == 0 || state.repair(stop) {
            state.greedy_pack(&gain_order);
            consider(&mut state, true);
        }
    }

    // Candidato 4: todo favorable + cobertura voraz Chvátal (si aplica) o reparación voraz.
    if !stop.is_some_and(|s| s.load(Ordering::Acquire)) {
        state.reset(&favorable);
        if state.violated == 0 || state.greedy_cover_chvatal(None, None, stop) || state.repair(stop) {
            consider(&mut state, true);
        }
    }

    // Candidato 5: punto de partida desde el hint (reparación si era infactible + búsqueda local).
    if let Some(seed) = hint_seed.filter(|s| s.len() > vars) {
        if !stop.is_some_and(|s| s.load(Ordering::Acquire)) {
            let hint_start: Vec<bool> = (0..vars)
                .map(|v| fixed[v].unwrap_or(seed[v + 1]))
                .collect();
            state.reset(&hint_start);
            if state.violated == 0 || state.repair(stop) {
                consider(&mut state, true);
            }
        }
    }

    best
}

/// Refina la solución incumbente inicial aprovechando el certificado dual LP recién calculado
/// (precios sombra `multipliers`, costes reducidos `reduced_costs` y primal fraccional `primal_lp`):
/// - En empaquetado/mochilas densas: orden por eficiencia subrogada `|c_j| / sum_i (lam_i * w_{i,j})`
///   y orden por `primal_lp` + búsqueda local.
/// - En cobertura: Chvátal ponderado por multiplicadores duales (estilo CFT) y guiado por `primal_lp`.
/// Toda solución candidata se valida estrictamente contra `opb::satisfies`.
fn refine_incumbent_with_dual(
    problem: &Problem,
    solver: &CpSolver,
    obj_terms: &[(i64, i32)],
    dual_cert: &DualCertificate,
    current_best: Option<(Vec<bool>, i128)>,
    stop: Option<&AtomicBool>,
) -> Option<(Vec<bool>, i128)> {
    let vars = solver.vars;
    if vars == 0 || solver.constraints.is_empty() || stop.is_some_and(|s| s.load(Ordering::Acquire)) {
        return current_best;
    }

    let mut fixed = vec![None; vars];
    for v in 0..vars {
        let val = solver.vals[v << 1];
        if val == 1 {
            fixed[v] = Some(true);
        } else if val == -1 {
            fixed[v] = Some(false);
        }
    }
    let mut obj_coeff = vec![0i128; vars];
    let mut obj_const: i128 = 0;
    for &(c, lit) in obj_terms {
        let v = lit.unsigned_abs() as usize - 1;
        if v >= vars || c == 0 {
            continue;
        }
        let ci = i128::from(c);
        if lit > 0 {
            obj_coeff[v] = obj_coeff[v].saturating_add(ci);
        } else {
            obj_coeff[v] = obj_coeff[v].saturating_sub(ci);
            obj_const = obj_const.saturating_add(ci);
        }
    }
    let favorable: Vec<bool> = (0..vars).map(|v| fixed[v].unwrap_or(obj_coeff[v] < 0)).collect();
    let safe_start: Vec<bool> = (0..vars).map(|v| fixed[v].unwrap_or(obj_coeff[v] >= 0)).collect();

    // Construir mapa de pesos duales por restricción original y consumo subrogado por variable.
    let m = solver.constraints.len();
    let mut row_w = vec![0.0_f64; m];
    let mut max_lam = 0.0_f64;
    for &(cid, l_u) in &dual_cert.multipliers {
        if cid < m && l_u > 0 {
            let lf = l_u as f64;
            row_w[cid] = lf;
            if lf > max_lam {
                max_lam = lf;
            }
        }
    }
    if max_lam <= 0.0 {
        return current_best;
    }
    for rw in &mut row_w {
        *rw = (*rw / max_lam) + 1e-3;
    }

    let mut surr_usage = vec![0.0_f64; vars];
    for &(cid, l_u) in &dual_cert.multipliers {
        if cid >= m || l_u == 0 {
            continue;
        }
        let lf = (l_u as f64) / max_lam;
        for &(w, lit) in &solver.constraints[cid].terms {
            let v = (lit >> 1) as usize;
            let fav = obj_coeff[v] < 0;
            // Literal perdido cuando `v` pasa al lado favorable.
            let lost_lit = ((v as u32) << 1) | u32::from(fav);
            if lit == lost_lit {
                surr_usage[v] += lf * (w as f64);
            }
        }
    }

    let mut best = current_best;
    let mut steps = 0usize;
    let mut state = PrimalState::new(solver, &obj_coeff, obj_const, &fixed, safe_start.clone());

    let mut consider = |st: &mut PrimalState<'_>, order: &[usize]| {
        if st.violated != 0 {
            return;
        }
        st.local_search(order, stop, &mut steps);
        if st.violated != 0 {
            return;
        }
        let model = st.to_model();
        if !opb::satisfies(problem, &model) {
            return;
        }
        let cost = opb::evaluate(obj_terms, &model);
        if best.as_ref().is_none_or(|&(_, prev)| cost < prev) {
            best = Some((model, cost));
        }
    };

    // Orden 1: eficiencia subrogada dual (`|c_v| / sum_i lam_i w_{i,v}`) — óptimo para MKP densas.
    let mut surr_scores: Vec<(f64, i128, usize)> = Vec::with_capacity(vars);
    let mut lp_scores: Vec<(f64, i128, usize)> = Vec::with_capacity(vars);
    for v in 0..vars {
        let gain = obj_coeff[v].unsigned_abs() as f64;
        let fav = obj_coeff[v] < 0;
        let rc_fav = if fav { -dual_cert.reduced_costs[v] } else { dual_cert.reduced_costs[v] };
        let ratio = if gain <= 0.0 {
            -1.0
        } else if surr_usage[v] <= 1e-12 {
            1e15 + gain
        } else {
            gain / surr_usage[v]
        };
        surr_scores.push((ratio, rc_fav, v));
        let lp_pref = if let Some(lp) = &dual_cert.primal_lp {
            let xv = lp[v];
            if fav { xv } else { 1.0 - xv }
        } else {
            0.5
        };
        lp_scores.push((lp_pref, rc_fav, v));
    }
    surr_scores.sort_unstable_by(|a, b| b.0.total_cmp(&a.0).then_with(|| b.1.cmp(&a.1)).then_with(|| a.2.cmp(&b.2)));
    lp_scores.sort_unstable_by(|a, b| b.0.total_cmp(&a.0).then_with(|| b.1.cmp(&a.1)).then_with(|| a.2.cmp(&b.2)));
    let surr_order: Vec<usize> = surr_scores.iter().map(|&(_, _, v)| v).collect();
    let lp_order: Vec<usize> = lp_scores.iter().map(|&(_, _, v)| v).collect();

    if state.violated == 0 {
        state.greedy_pack(&surr_order);
        consider(&mut state, &surr_order);
        if !stop.is_some_and(|s| s.load(Ordering::Acquire)) {
            state.reset(&safe_start);
            state.greedy_pack(&lp_order);
            consider(&mut state, &surr_order);
        }
    }

    // Candidatos de cobertura ponderada por multiplicadores duales (estilo CFT) y por `primal_lp`.
    if !stop.is_some_and(|s| s.load(Ordering::Acquire)) {
        state.reset(&favorable);
        if state.violated > 0 && state.greedy_cover_chvatal(Some(&row_w), None, stop) {
            consider(&mut state, &surr_order);
        }
    }
    if let Some(lp) = &dual_cert.primal_lp {
        if !stop.is_some_and(|s| s.load(Ordering::Acquire)) {
            let col_bonus: Vec<f64> = (0..vars)
                .map(|v| {
                    let xv = lp[v].clamp(0.0, 1.0);
                    let want_on = obj_coeff[v] >= 0;
                    let p = if want_on { xv } else { 1.0 - xv };
                    0.35 + 1.3 * p
                })
                .collect();
            state.reset(&favorable);
            if state.violated > 0 && state.greedy_cover_chvatal(Some(&row_w), Some(&col_bonus), stop) {
                consider(&mut state, &surr_order);
            }
        }
    }

    best
}

/// Multiplicación exacta 128x128 -> (hi, lo) para comparar ratios `ga/wa` vs `gb/wb` sin overflow ni flotantes.
#[inline]
fn mul_u128_wide(a: u128, b: u128) -> (u128, u128) {
    let a_lo = a & 0xFFFF_FFFF_FFFF_FFFF;
    let a_hi = a >> 64;
    let b_lo = b & 0xFFFF_FFFF_FFFF_FFFF;
    let b_hi = b >> 64;
    let p0 = a_lo * b_lo;
    let p1 = a_lo * b_hi;
    let p2 = a_hi * b_lo;
    let p3 = a_hi * b_hi;
    let mid = (p0 >> 64) + (p1 & 0xFFFF_FFFF_FFFF_FFFF) + (p2 & 0xFFFF_FFFF_FFFF_FFFF);
    let hi = p3 + (p1 >> 64) + (p2 >> 64) + (mid >> 64);
    let lo = (mid << 64) | (p0 & 0xFFFF_FFFF_FFFF_FFFF);
    (hi, lo)
}

/// Compara exactamente `ga / wa` frente a `gb / wb` (con `wa > 0`, `wb > 0`).
#[inline]
fn cmp_ratio(ga: u128, wa: u128, gb: u128, wb: u128) -> std::cmp::Ordering {
    match (ga.checked_mul(wb), gb.checked_mul(wa)) {
        (Some(l), Some(r)) => l.cmp(&r),
        _ => mul_u128_wide(ga, wb).cmp(&mul_u128_wide(gb, wa)),
    }
}

/// Calcula `ceil(g * r / w)` de forma exacta (o una cota inferior válida si hay overflow extremo).
/// Garantía: nunca devuelve un valor mayor que `ceil(g * r / w)`.
#[inline]
fn mul_div_ceil_sound(g: u128, r: u128, w: u128) -> Option<u128> {
    if g == 0 || r == 0 {
        return Some(0);
    }
    if let Some(prod) = g.checked_mul(r) {
        return Some(ceil_div(prod, w));
    }
    let q = g / w;
    let rem = g % w;
    let base = q.checked_mul(r)?;
    if let Some(prod_rem) = rem.checked_mul(r) {
        return base.checked_add(ceil_div(prod_rem, w));
    }
    // Respaldo conservador: `floor(g / w) * r <= ceil(g * r / w)` (nunca sobreestima).
    Some(base)
}

/// División entera exacta con redondeo hacia arriba (`ceil(n / d)`) para `d > 0`.
#[inline]
fn div_ceil_i128(n: i128, d: i128) -> Option<i128> {
    debug_assert!(d > 0);
    let q = n / d;
    let r = n % d;
    if r > 0 {
        q.checked_add(1)
    } else {
        Some(q)
    }
}

/// Certificado dual entero exacto de la relajación lineal: representa la combinación válida
/// `denom * (-obj) + sum_{(cid, l_i)} l_i * orig_cid` en aritmética entera exacta `i128`.
///
/// Sirve simultáneamente para:
/// 1. Garantizar la cota inferior dual `lower_bound = ceil(N / denom)` en nivel 0.
/// 2. Inyectar un corte PB certificado en VeriPB (`pol`) que ejecuta fijación exacta por
///    coste reducido en nivel 0 y poda dinámica por cota dual durante toda la búsqueda.
#[derive(Clone, Debug)]
struct DualCertificate {
    denom: u128,
    multipliers: Vec<(usize, u128)>,
    reduced_costs: Vec<i128>,
    rhs_base: i128,
    lower_bound: i128,
    /// Estimación primal fraccional LP (`0.0..=1.0` por variable) para guiar heurísticas y LNS.
    primal_lp: Option<Vec<f64>>,
}

/// Construye y certifica un `DualCertificate` a partir de multiplicadores enteros exactos
/// `(cid, l_i > 0)` y denominador entero `denom > 0`.
/// Garantía: toda la aritmética es comprobada en `i128` (cero coma flotante).
fn build_dual_certificate(
    solver: &CpSolver,
    raw_multipliers: &[(usize, u128)],
    raw_denom: u128,
    obj_coeff: &[i128],
    obj_const: i128,
    is_fixed: &[bool],
    fixed_val: &[bool],
) -> Option<DualCertificate> {
    if raw_denom == 0 || raw_multipliers.is_empty() {
        return None;
    }
    // Reducir `raw_denom` y `l_i` por su GCD común para mantener coeficientes compactos.
    let mut g = raw_denom;
    for &(_, l) in raw_multipliers {
        if l > 0 {
            g = gcd_u128(g, l);
            if g == 1 {
                break;
            }
        }
    }
    let denom = raw_denom / g;
    let denom_i = i128::try_from(denom).ok()?;
    let mut multipliers: Vec<(usize, u128)> = Vec::with_capacity(raw_multipliers.len());
    for &(cid, l) in raw_multipliers {
        let reduced = l / g;
        if reduced > 0 {
            multipliers.push((cid, reduced));
        }
    }
    if multipliers.is_empty() {
        return None;
    }

    let vars = solver.vars;
    let mut a = vec![0i128; vars];
    let mut k_dual: i128 = 0;

    for &(cid, l_u) in &multipliers {
        let l_int = i128::try_from(l_u).ok()?;
        let c = &solver.constraints[cid];
        let mut neg_sum: i128 = 0;
        for &(w, lit) in &c.terms {
            let wi = i128::try_from(w).ok()?;
            let lw = l_int.checked_mul(wi)?;
            let v = (lit >> 1) as usize;
            if lit & 1 == 0 {
                a[v] = a[v].checked_add(lw)?;
            } else {
                a[v] = a[v].checked_sub(lw)?;
                neg_sum = neg_sum.checked_add(wi)?;
            }
        }
        let di = i128::try_from(c.degree).ok()?;
        let diff = neg_sum.checked_sub(di)?;
        let term_k = l_int.checked_mul(diff)?;
        k_dual = k_dual.checked_add(term_k)?;
    }

    let base_const = denom_i.checked_mul(obj_const)?.checked_sub(k_dual)?;
    let mut reduced_costs = vec![0i128; vars];
    let mut acc = base_const;
    let mut rhs_base = base_const;

    for v in 0..vars {
        let dc = denom_i.checked_mul(obj_coeff[v])?;
        let rc = dc.checked_sub(a[v])?;
        reduced_costs[v] = rc;
        if rc > 0 {
            rhs_base = rhs_base.checked_add(rc)?;
        }
        let contrib = if is_fixed[v] {
            if fixed_val[v] { rc } else { 0 }
        } else {
            rc.min(0)
        };
        acc = acc.checked_add(contrib)?;
    }

    let lower_bound = div_ceil_i128(acc, denom_i)?;
    Some(DualCertificate {
        denom,
        multipliers,
        reduced_costs,
        rhs_base,
        lower_bound,
        primal_lp: None,
    })
}

fn try_scale_dual_certificate(
    solver: &CpSolver,
    orig_cids: &[usize],
    obj_coeff: &[i128],
    obj_const: i128,
    is_fixed: &[bool],
    fixed_val: &[bool],
    lambdas: &[f64],
    denom: u128,
) -> Option<DualCertificate> {
    let scale = denom as f64;
    let mut mults: Vec<(usize, u128)> = Vec::new();
    let mut g = denom;
    for (&cid, &lam) in orig_cids.iter().zip(lambdas) {
        if !lam.is_finite() || lam <= 0.0 {
            continue;
        }
        let scaled = (lam * scale).round();
        if !scaled.is_finite() || scaled >= (1_u128 << 56) as f64 {
            return None;
        }
        if scaled > 0.0 {
            let m = scaled as u128;
            g = gcd_u128(g, m);
            mults.push((cid, m));
        }
    }
    if mults.is_empty() {
        return None;
    }
    let eff_denom = denom / g;
    if g > 1 {
        for (_, m) in &mut mults {
            *m /= g;
        }
    }
    build_dual_certificate(
        solver, &mults, eff_denom, obj_coeff, obj_const, is_fixed, fixed_val,
    )
}

/// Certifica en aritmética entera exacta (`i128`, cero coma flotante) un vector de multiplicadores
/// duales no negativos `lambdas[i] >= 0` (uno por restricción en `orig_cids`).
///
/// Garantía matemática: para cualquier `lambdas >= 0` (incluso inexactos o ruidosos), el
/// `DualCertificate` devuelto jamás excede el coste óptimo entero del problema original.
fn certify_dual_multipliers(
    solver: &CpSolver,
    orig_cids: &[usize],
    obj_coeff: &[i128],
    obj_const: i128,
    is_fixed: &[bool],
    fixed_val: &[bool],
    lambdas: &[f64],
) -> Option<DualCertificate> {
    let mut max_lambda = 0.0_f64;
    for &lam in lambdas {
        if lam.is_finite() && lam > max_lambda {
            max_lambda = lam;
        }
    }
    if max_lambda <= 0.0 {
        return None;
    }

    // Elegir escala inicial adaptativa a `max_lambda` para conservar ~9 dígitos significativos
    // tanto con multiplicadores muy pequeños (mochilas con pesos grandes) como grandes,
    // reduciendo progresivamente sólo si se produce desbordamiento en `i128`.
    let target_scale = (1.0e9_f64 / max_lambda).clamp(1.0, (1_u64 << 40) as f64);
    let mut denom: u128 = 1_u128 << (target_scale.log2().floor().clamp(0.0, 40.0) as u32);
    while denom >= 1 {
        if let Some(cert) = try_scale_dual_certificate(
            solver, orig_cids, obj_coeff, obj_const, is_fixed, fixed_val, lambdas, denom,
        ) {
            return Some(cert);
        }
        if denom == 1 {
            break;
        }
        denom >>= 4;
        if denom == 0 {
            denom = 1;
        }
    }
    None
}

/// Inyecta el corte PB derivado de `cert` + `soli_id` para `best_cost` en nivel 0:
/// `denom * (-obj >= -(best_cost - 1)) + sum l_i * orig_i`, emitido como paso `pol` válido en VeriPB.
///
/// Efecto triple exacto y certificable:
/// 1. Si `cert.lower_bound >= best_cost`, genera contradicción inmediata en nivel 0 (demuestra óptimo).
/// 2. Fija automáticamente en nivel 0 toda variable libre cuyo coste reducido cumpla
///    `|r_v| > denom * (best_cost - 1) - N` (reduced cost fixing exacto).
/// 3. Permanece activo en `CpSolver` para podar dinámicamente cualquier rama cuya suma de costes
///    reducidos desfavorables supere la holgura restante (`slack < 0`).
///
/// Devuelve `true` si ya demostró contradicción global (óptimo alcanzado).
fn inject_dual_cut<W: Write>(
    solver: &mut CpSolver,
    cert: &DualCertificate,
    best_cost: i128,
    soli_id: u64,
    mut proof: Option<&mut OpbProofWriter<W>>,
) -> bool {
    if cert.multipliers.is_empty() {
        return false;
    }
    let Ok(denom_i) = i128::try_from(cert.denom) else {
        return false;
    };
    let Some(d_target) = best_cost.checked_sub(1).and_then(|t| denom_i.checked_mul(t)) else {
        return false;
    };
    let Some(raw_deg) = cert.rhs_base.checked_sub(d_target) else {
        return false;
    };
    if raw_deg <= 0 {
        return false;
    }
    let mut deg = raw_deg as u128;

    let mut terms: Vec<(u128, u32)> = Vec::new();
    for (v, &rc) in cert.reduced_costs.iter().enumerate() {
        if rc > 0 {
            terms.push((rc as u128, ((v as u32) << 1) | 1));
        } else if rc < 0 {
            terms.push((rc.unsigned_abs(), (v as u32) << 1));
        }
    }

    let trace = proof.is_some();
    let mut big_nums: Vec<u128> = Vec::new();
    let push_mul = |ops: &mut Vec<PolOp>, big: &mut Vec<u128>, m: u128| {
        if let Ok(v) = u64::try_from(m) {
            ops.push(PolOp::Mul(v));
        } else {
            let idx = big.len() as u32;
            big.push(m);
            ops.push(PolOp::MulBig(idx));
        }
    };
    let push_div = |ops: &mut Vec<PolOp>, big: &mut Vec<u128>, d: u128| {
        if let Ok(v) = u64::try_from(d) {
            ops.push(PolOp::Div(v));
        } else {
            let idx = big.len() as u32;
            big.push(d);
            ops.push(PolOp::DivBig(idx));
        }
    };
    let mut ops: Vec<PolOp> = if trace {
        let mut ops = Vec::with_capacity(2 + 3 * cert.multipliers.len() + 6);
        ops.push(PolOp::Id(soli_id));
        if cert.denom > 1 {
            push_mul(&mut ops, &mut big_nums, cert.denom);
        }
        for &(cid, l_i) in &cert.multipliers {
            ops.push(PolOp::Id(solver.constraints[cid].proof_id));
            if l_i > 1 {
                push_mul(&mut ops, &mut big_nums, l_i);
            }
            ops.push(PolOp::Add);
        }
        ops
    } else {
        Vec::new()
    };

    // Simplificar por GCD de los coeficientes de la izquierda (mantiene validez exacta en VeriPB `d`).
    if !terms.is_empty() {
        let mut g = terms[0].0;
        for &(w, _) in &terms[1..] {
            g = gcd_u128(g, w);
            if g == 1 {
                break;
            }
        }
        if g > 1 {
            for (w, _) in &mut terms {
                *w /= g;
            }
            deg = ceil_div(deg, g);
            if trace {
                push_div(&mut ops, &mut big_nums, g);
            }
        }
    }

    // Saturar coeficientes `w > deg` (`PolOp::Sat`).
    let mut sat_changed = false;
    for (w, _) in &mut terms {
        if *w > deg {
            *w = deg;
            sat_changed = true;
        }
    }
    if sat_changed && trace {
        ops.push(PolOp::Sat);
    }

    // Si los coeficientes aún exceden `COEFF_SOFT_CAP`, reducir mediante división segura (`d`).
    if deg > COEFF_SOFT_CAP {
        let div = ceil_div(deg, COEFF_SOFT_CAP);
        for (w, _) in &mut terms {
            *w = ceil_div(*w, div);
        }
        deg = ceil_div(deg, div);
        if trace {
            push_div(&mut ops, &mut big_nums, div);
        }
        let mut sat2 = false;
        for (w, _) in &mut terms {
            if *w > deg {
                *w = deg;
                sat2 = true;
            }
        }
        if sat2 && trace {
            ops.push(PolOp::Sat);
        }
    }

    terms.sort_unstable_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
    let pid = if let Some(log) = proof.as_deref_mut() {
        log.emit_pol(&ops, &big_nums)
    } else {
        0
    };

    if let Some(confl) = solver.add_constraint(terms, deg, pid, false, 1) {
        if solver.analyze_and_learn(confl, proof.as_deref_mut()).is_none() {
            return true;
        }
    }
    if let Some(confl) = solver.propagate() {
        if solver.analyze_and_learn(confl, proof).is_none() {
            return true;
        }
    }
    false
}

/// Representación dispersa equilibrada de la relajación LP conjunta `A x >= B, 0 <= x <= 1`
/// sobre las variables libres de nivel 0 (usada únicamente para hallar multiplicadores duales).
struct DualLpData {
    n_free: usize,
    m: usize,
    c: Vec<f64>,
    rows: Vec<Vec<(usize, f64)>>,
    rhs: Vec<f64>,
    row_scales: Vec<f64>,
}

impl DualLpData {
    fn build(
        solver: &CpSolver,
        orig_cids: &[usize],
        obj_coeff: &[i128],
        is_fixed: &[bool],
        fixed_val: &[bool],
    ) -> Option<Self> {
        let vars = solver.vars;
        let mut var_to_col = vec![usize::MAX; vars];
        let mut c = Vec::new();
        for v in 0..vars {
            if !is_fixed[v] {
                var_to_col[v] = c.len();
                c.push(obj_coeff[v] as f64);
            }
        }
        let n_free = c.len();
        let m = orig_cids.len();
        if n_free == 0 || m < 2 {
            return None;
        }
        let mut rows = Vec::with_capacity(m);
        let mut rhs = Vec::with_capacity(m);
        let mut row_scales = Vec::with_capacity(m);
        for &cid in orig_cids {
            let con = &solver.constraints[cid];
            let mut b = con.degree as f64;
            let mut entries: Vec<(usize, f64)> = Vec::with_capacity(con.terms.len());
            let mut max_abs = 0.0_f64;
            for &(w, lit) in &con.terms {
                let wf = w as f64;
                let v = (lit >> 1) as usize;
                let pos = lit & 1 == 0;
                if is_fixed[v] {
                    if fixed_val[v] == pos {
                        b -= wf;
                    }
                } else {
                    let col = var_to_col[v];
                    let a_val = if pos {
                        wf
                    } else {
                        b -= wf;
                        -wf
                    };
                    max_abs = max_abs.max(a_val.abs());
                    entries.push((col, a_val));
                }
            }
            let scale = if max_abs > 0.0 { max_abs } else { 1.0 };
            for (_, val) in &mut entries {
                *val /= scale;
            }
            rows.push(entries);
            rhs.push(b / scale);
            row_scales.push(scale);
        }
        Some(Self { n_free, m, c, rows, rhs, row_scales })
    }
}

/// Simplex Dual acotado (`0 <= x_j <= 1`, `s_i >= 0`) para obtener multiplicadores duales
/// óptimos o casi óptimos en instancias pequeñas/medianas (`m * (n + m) <= 350_000`).
/// Siempre arranca dual-factible sin Fase 1 y mejora monótonamente la cota dual.
fn solve_dual_simplex_multipliers(lp: &DualLpData, stop: Option<&AtomicBool>) -> Option<(Vec<f64>, Vec<f64>, bool)> {
    const MAX_TABLEAU_CELLS: usize = 350_000;
    const MAX_PIVOTS: usize = 1500;
    const MAX_FLOPS: usize = 30_000_000;
    const VIOL_EPS: f64 = 1e-7;
    const PIV_EPS: f64 = 1e-9;

    let (n, m) = (lp.n_free, lp.m);
    let cols = n + m;
    if m == 0 || n == 0 || m.saturating_mul(cols) > MAX_TABLEAU_CELLS {
        return None;
    }

    // Estado de cada variable `0..cols`: 0 = AtLower (0), 1 = AtUpper (1, solo j < n), 2 = Basic.
    let mut state = vec![0u8; cols];
    let mut rc = vec![0.0_f64; cols];
    for j in 0..n {
        rc[j] = lp.c[j];
        if lp.c[j] < 0.0 {
            state[j] = 1; // AtUpper: x_j = 1, rc[j] <= 0 (dual-factible).
        }
    }

    // Tableau fila-mayor `T[r * cols + k]` para `s_i - sum_j A_{i,j} x_j = -B_i`.
    let mut tab = vec![0.0_f64; m * cols];
    let mut val = vec![0.0_f64; m];
    let mut basis = vec![0usize; m];
    for i in 0..m {
        basis[i] = n + i;
        state[n + i] = 2;
        let row_off = i * cols;
        tab[row_off + n + i] = 1.0;
        let mut lhs = 0.0_f64;
        for &(col, a_ij) in &lp.rows[i] {
            tab[row_off + col] = -a_ij;
            if state[col] == 1 {
                lhs += a_ij;
            }
        }
        val[i] = lhs - lp.rhs[i];
    }

    let mut flops: usize = 0;
    let mut degen_streak: usize = 0;
    let mut best_rc_slacks: Option<Vec<f64>> = None;
    let mut lp_optimal = false;

    for pivot in 0..MAX_PIVOTS {
        if (pivot & 15 == 0 && stop.is_some_and(|s| s.load(Ordering::Acquire))) || flops >= MAX_FLOPS {
            break;
        }
        // Elegir fila básica con mayor violación de cota (o regla de Bland si hay degeneración).
        let use_bland = degen_streak >= 40;
        let mut leave_row: Option<usize> = None;
        let mut leave_to_lower = true;
        let mut best_viol = VIOL_EPS;
        for r in 0..m {
            let b = basis[r];
            if val[r] < -VIOL_EPS {
                let v = -val[r];
                if use_bland {
                    leave_row = Some(r);
                    leave_to_lower = true;
                    break;
                }
                if v > best_viol {
                    best_viol = v;
                    leave_row = Some(r);
                    leave_to_lower = true;
                }
            } else if b < n && val[r] > 1.0 + VIOL_EPS {
                let v = val[r] - 1.0;
                if use_bland {
                    leave_row = Some(r);
                    leave_to_lower = false;
                    break;
                }
                if v > best_viol {
                    best_viol = v;
                    leave_row = Some(r);
                    leave_to_lower = false;
                }
            }
        }
        let Some(r) = leave_row else {
            // Óptimo LP alcanzado.
            lp_optimal = true;
            break;
        };

        // Ratio test dual sobre variables no básicas.
        let sign = if leave_to_lower { 1.0 } else { -1.0 };
        let row_off = r * cols;
        let mut enter_col: Option<usize> = None;
        let mut best_ratio = f64::INFINITY;
        let mut best_abs_a = 0.0_f64;
        for k in 0..cols {
            let st = state[k];
            if st == 2 {
                continue;
            }
            let a_eff = sign * tab[row_off + k];
            let ratio = if st == 0 {
                if a_eff >= -PIV_EPS {
                    continue;
                }
                rc[k].max(0.0) / (-a_eff)
            } else {
                if a_eff <= PIV_EPS {
                    continue;
                }
                (-rc[k]).max(0.0) / a_eff
            };
            let abs_a = a_eff.abs();
            let tol = 1e-12 * (1.0 + best_ratio.min(1e12));
            let better = if use_bland {
                ratio + tol < best_ratio
            } else {
                ratio + tol < best_ratio || ((ratio - best_ratio).abs() <= tol && abs_a > best_abs_a)
            };
            if better {
                best_ratio = ratio;
                best_abs_a = abs_a;
                enter_col = Some(k);
            }
        }
        let Some(e) = enter_col else {
            // Relajación LP infactible (dual no acotado): dejar que Planos de Corte refute.
            break;
        };

        if best_ratio <= 1e-12 {
            degen_streak += 1;
        } else {
            degen_streak = 0;
        }

        // Ejecutar pivote dual.
        let piv = tab[row_off + e];
        if !piv.is_finite() || piv.abs() < PIV_EPS {
            break;
        }
        let inv_piv = 1.0 / piv;
        for k in 0..cols {
            tab[row_off + k] *= inv_piv;
        }
        tab[row_off + e] = 1.0;

        let b = basis[r];
        let new_b_bound = if leave_to_lower { 0.0 } else { 1.0 };
        let old_e_bound = if state[e] == 1 { 1.0 } else { 0.0 };
        let delta_b = new_b_bound - val[r];
        let delta_e = -delta_b * inv_piv;
        val[r] = old_e_bound + delta_e;

        for i in 0..m {
            if i == r {
                continue;
            }
            let i_off = i * cols;
            let factor = tab[i_off + e];
            if factor.abs() <= 1e-15 {
                tab[i_off + e] = 0.0;
                continue;
            }
            val[i] -= factor * delta_e;
            for k in 0..cols {
                tab[i_off + k] -= factor * tab[row_off + k];
            }
            tab[i_off + e] = 0.0;
        }
        flops += m * cols;

        let rc_e = rc[e];
        if rc_e.abs() > 1e-15 {
            for k in 0..cols {
                rc[k] -= rc_e * tab[row_off + k];
            }
        }
        rc[e] = 0.0;

        state[b] = if leave_to_lower { 0 } else { 1 };
        state[e] = 2;
        basis[r] = e;

        // Comprobar integridad numérica básica de los costes reducidos.
        if !val[r].is_finite() || !rc[b].is_finite() {
            break;
        }
        if pivot & 31 == 31 {
            best_rc_slacks = Some(
                (0..m)
                    .map(|i| rc[n + i].max(0.0) / lp.row_scales[i])
                    .collect(),
            );
        }
    }

    let mut primal_x = vec![0.0_f64; n];
    for j in 0..n {
        if state[j] == 1 {
            primal_x[j] = 1.0;
        }
    }
    for r in 0..m {
        let b = basis[r];
        if b < n && val[r].is_finite() {
            primal_x[b] = val[r].clamp(0.0, 1.0);
        }
    }
    let final_lambdas: Vec<f64> = (0..m)
        .map(|i| {
            let v = rc[n + i];
            if v.is_finite() && v > 0.0 {
                v / lp.row_scales[i]
            } else {
                0.0
            }
        })
        .collect();
    if final_lambdas.iter().any(|&v| v > 0.0) {
        Some((final_lambdas, primal_x, lp_optimal))
    } else {
        best_rc_slacks.map(|lams| (lams, primal_x, lp_optimal))
    }
}

const MAX_DUAL_CUTS: usize = 1600;

/// Optimizador dual persistente en formato CSR plano basado en PDHG/PDLP (equilibrado Ruiz,
/// reinicios conjuntos ergódicos, adaptación de peso primal y pulido exacto por ascenso de
/// coordenadas 1D), más separación de planos de corte globalmente válidos (cubiertas elevadas
/// de mochila, cortes de división 1-fila y cortes Chvátal-Gomory 0-1/2 para cobertura).
///
/// Garantía de exactitud: las iteraciones en `f64` sólo proponen multiplicadores `lam >= 0` y
/// estimaciones primales `x*`; toda cota `lower_bound` emitida se certifica exclusivamente en
/// aritmética entera exacta `i128` (`certify_dual_multipliers`) sobre restricciones globalmente
/// válidas de `solver.constraints`, por lo que nunca supera el óptimo entero real.
struct DualRefiner {
    vars: usize,
    n_free: usize,
    var_to_col: Vec<usize>,
    obj_coeff: Vec<i128>,
    obj_const: i128,
    fixed_obj_const: f64,
    is_fixed: Vec<bool>,
    fixed_val: Vec<bool>,
    /// `cid` en `solver.constraints` correspondiente a cada fila `0..m`.
    cids: Vec<usize>,
    orig_rows: usize,
    /// Representación CSR plana de las restricciones en espacio original y equilibrado Ruiz.
    row_ptr: Vec<usize>,
    col_idx: Vec<u32>,
    raw_vals: Vec<f64>,
    raw_rhs: Vec<f64>,
    scaled_vals: Vec<f64>,
    scaled_rhs: Vec<f64>,
    raw_c: Vec<f64>,
    sc: Vec<f64>,
    dr: Vec<f64>,
    dc: Vec<f64>,
    ub: Vec<f64>,
    norm_a: f64,
    omega: f64,
    /// Estado persistente de PDLP entre rebanadas de refinamiento.
    x: Vec<f64>,
    y: Vec<f64>,
    x_avg: Vec<f64>,
    y_avg: Vec<f64>,
    x_rst: Vec<f64>,
    y_rst: Vec<f64>,
    k_avg: usize,
    total_iters: usize,
    /// Mejor vector dual en espacio original y mejor estimación primal.
    best_lam: Vec<f64>,
    best_dual_f64: f64,
    best_primal_x: Vec<f64>,
    best_lb: i128,
    /// Buffers reutilizables para evitar asignaciones por iteración.
    aty_buf: Vec<f64>,
    x_bar_buf: Vec<f64>,
    rc_buf: Vec<f64>,
    bps_buf: Vec<(f64, f64)>,
    /// Estado de separación progresiva de planos de corte globalmente válidos.
    seen_cuts: HashSet<u64>,
    cuts_added: usize,
    slices_run: usize,
    stalled_slices: usize,
    cuts_exhausted: bool,
}

impl DualRefiner {
    fn new(
        solver: &CpSolver,
        orig_cids: &[usize],
        obj_coeff: Vec<i128>,
        obj_const: i128,
        fixed_obj_const: i128,
        is_fixed: Vec<bool>,
        fixed_val: Vec<bool>,
        initial_lb: i128,
    ) -> Option<Self> {
        let vars = solver.vars;
        let mut var_to_col = vec![usize::MAX; vars];
        let mut raw_c = Vec::new();
        for v in 0..vars {
            if !is_fixed[v] {
                var_to_col[v] = raw_c.len();
                raw_c.push(obj_coeff[v] as f64);
            }
        }
        let n_free = raw_c.len();
        let m = orig_cids.len();
        if n_free == 0 || m < 2 {
            return None;
        }

        let est_nnz: usize = orig_cids.iter().map(|&cid| solver.constraints[cid].terms.len()).sum();
        let mut row_ptr = Vec::with_capacity(m + 1);
        let mut col_idx = Vec::with_capacity(est_nnz);
        let mut raw_vals = Vec::with_capacity(est_nnz);
        let mut raw_rhs = Vec::with_capacity(m);
        row_ptr.push(0);

        for &cid in orig_cids {
            let con = &solver.constraints[cid];
            let mut b = con.degree as f64;
            for &(w, lit) in &con.terms {
                let wf = w as f64;
                let v = (lit >> 1) as usize;
                let pos = lit & 1 == 0;
                if is_fixed[v] {
                    if fixed_val[v] == pos {
                        b -= wf;
                    }
                } else {
                    let col = var_to_col[v];
                    let a_val = if pos {
                        wf
                    } else {
                        b -= wf;
                        -wf
                    };
                    col_idx.push(col as u32);
                    raw_vals.push(a_val);
                }
            }
            raw_rhs.push(b);
            row_ptr.push(col_idx.len());
        }
        if col_idx.is_empty() {
            return None;
        }

        // Equilibrado diagonal Ruiz (5 pasadas) sobre la matriz CSR.
        let mut dr = vec![1.0_f64; m];
        let mut dc = vec![1.0_f64; n_free];
        let mut cmax = vec![0.0_f64; n_free];
        for _ in 0..5 {
            cmax.fill(0.0);
            for i in 0..m {
                let start = row_ptr[i];
                let end = row_ptr[i + 1];
                let dri = dr[i];
                let mut rmax = 0.0_f64;
                for p in start..end {
                    let col = col_idx[p] as usize;
                    let v = (dri * raw_vals[p] * dc[col]).abs();
                    if v > rmax {
                        rmax = v;
                    }
                    if v > cmax[col] {
                        cmax[col] = v;
                    }
                }
                if rmax > 1e-12 {
                    dr[i] /= rmax.sqrt();
                }
            }
            for j in 0..n_free {
                if cmax[j] > 1e-12 {
                    dc[j] /= cmax[j].sqrt();
                }
            }
        }

        let nnz = col_idx.len();
        let mut scaled_vals = vec![0.0_f64; nnz];
        let mut scaled_rhs = vec![0.0_f64; m];
        for i in 0..m {
            let dri = dr[i];
            scaled_rhs[i] = raw_rhs[i] * dri;
            for p in row_ptr[i]..row_ptr[i + 1] {
                let col = col_idx[p] as usize;
                scaled_vals[p] = dri * raw_vals[p] * dc[col];
            }
        }
        let sc: Vec<f64> = (0..n_free).map(|j| raw_c[j] * dc[j]).collect();
        let ub: Vec<f64> = (0..n_free).map(|j| 1.0 / dc[j]).collect();

        let mut refiner = Self {
            vars,
            n_free,
            var_to_col,
            obj_coeff,
            obj_const,
            fixed_obj_const: fixed_obj_const as f64,
            is_fixed,
            fixed_val,
            cids: orig_cids.to_vec(),
            orig_rows: m,
            row_ptr,
            col_idx,
            raw_vals,
            raw_rhs,
            scaled_vals,
            scaled_rhs,
            raw_c,
            sc,
            dr,
            dc,
            ub,
            norm_a: 1.0,
            omega: 1.0,
            x: vec![0.0; n_free],
            y: vec![0.0; m],
            x_avg: vec![0.0; n_free],
            y_avg: vec![0.0; m],
            x_rst: vec![0.0; n_free],
            y_rst: vec![0.0; m],
            k_avg: 0,
            total_iters: 0,
            best_lam: vec![0.0; m],
            best_dual_f64: f64::NEG_INFINITY,
            best_primal_x: vec![0.5; n_free],
            best_lb: initial_lb,
            aty_buf: vec![0.0; n_free],
            x_bar_buf: vec![0.0; n_free],
            rc_buf: vec![0.0; n_free],
            bps_buf: Vec::with_capacity(64),
            seen_cuts: HashSet::new(),
            cuts_added: 0,
            slices_run: 0,
            stalled_slices: 0,
            cuts_exhausted: false,
        };
        refiner.estimate_spectral_norm(12);
        let c_norm = refiner.sc.iter().map(|v| v * v).sum::<f64>().sqrt() + 1e-9;
        let b_norm = refiner.scaled_rhs.iter().map(|v| v * v).sum::<f64>().sqrt() + 1e-9;
        refiner.omega = (c_norm / b_norm).clamp(1e-3, 1e3);
        Some(refiner)
    }

    fn estimate_spectral_norm(&mut self, power_iters: usize) {
        let n = self.n_free;
        let m = self.cids.len();
        let inv_sqrt_n = 1.0 / (n as f64).sqrt();
        let mut v = vec![inv_sqrt_n; n];
        let mut av = vec![0.0_f64; m];
        let mut atv = vec![0.0_f64; n];
        let mut norm = 1.0_f64;
        for _ in 0..power_iters {
            for i in 0..m {
                let mut sum = 0.0_f64;
                for p in self.row_ptr[i]..self.row_ptr[i + 1] {
                    sum += self.scaled_vals[p] * v[self.col_idx[p] as usize];
                }
                av[i] = sum;
            }
            atv.fill(0.0);
            for i in 0..m {
                let avi = av[i];
                if avi != 0.0 {
                    for p in self.row_ptr[i]..self.row_ptr[i + 1] {
                        atv[self.col_idx[p] as usize] += self.scaled_vals[p] * avi;
                    }
                }
            }
            let nrm = atv.iter().map(|z| z * z).sum::<f64>().sqrt();
            if !nrm.is_finite() || nrm <= 1e-12 {
                break;
            }
            norm = nrm.sqrt();
            let inv = 1.0 / nrm;
            for j in 0..n {
                v[j] = atv[j] * inv;
            }
        }
        self.norm_a = norm.max(1e-6);
    }

    fn eval_lagrangian_raw(&mut self, lam: &[f64]) -> f64 {
        let n = self.n_free;
        let m = self.cids.len();
        self.rc_buf.copy_from_slice(&self.raw_c);
        let mut val = self.fixed_obj_const;
        for i in 0..m {
            let li = lam[i];
            if li > 0.0 {
                val += li * self.raw_rhs[i];
                for p in self.row_ptr[i]..self.row_ptr[i + 1] {
                    self.rc_buf[self.col_idx[p] as usize] -= li * self.raw_vals[p];
                }
            }
        }
        for j in 0..n {
            if self.rc_buf[j] < 0.0 {
                val += self.rc_buf[j];
            }
        }
        val
    }

    /// Pulido exacto por ascenso de coordenadas 1D: maximiza exactamente `L(lam)` respecto a cada
    /// fila `i` de ancho manejable manteniendo el resto fijo (`L` es monótonamente no decreciente).
    fn coord_ascent_polish(&mut self, lam: &mut [f64], stop: Option<&AtomicBool>) {
        let m = self.cids.len();
        self.rc_buf.copy_from_slice(&self.raw_c);
        for i in 0..m {
            let li = lam[i];
            if li > 0.0 {
                for p in self.row_ptr[i]..self.row_ptr[i + 1] {
                    self.rc_buf[self.col_idx[p] as usize] -= li * self.raw_vals[p];
                }
            }
        }
        for i in 0..m {
            if (i & 1023 == 0) && stop.is_some_and(|s| s.load(Ordering::Acquire)) {
                break;
            }
            let start = self.row_ptr[i];
            let end = self.row_ptr[i + 1];
            let width = end - start;
            if width == 0 || width > 512 {
                continue;
            }
            let old_l = lam[i];
            let mut slope = self.raw_rhs[i];
            self.bps_buf.clear();
            for p in start..end {
                let col = self.col_idx[p] as usize;
                let a = self.raw_vals[p];
                let rj = self.rc_buf[col] + old_l * a;
                if a > 0.0 {
                    if rj <= 0.0 {
                        slope -= a;
                    } else {
                        self.bps_buf.push((rj / a, a));
                    }
                } else if a < 0.0 {
                    if rj < 0.0 {
                        slope -= a;
                        self.bps_buf.push((rj / a, -a));
                    }
                }
            }
            let new_l = if slope <= 0.0 {
                0.0
            } else {
                self.bps_buf.sort_unstable_by(|a, b| a.0.total_cmp(&b.0));
                let mut chosen = 0.0_f64;
                for &(tau, delta) in &self.bps_buf {
                    slope -= delta;
                    chosen = tau;
                    if slope <= 0.0 {
                        break;
                    }
                }
                if chosen.is_finite() && chosen > 0.0 { chosen } else { 0.0 }
            };
            let dl = new_l - old_l;
            if dl.abs() > 1e-15 {
                lam[i] = new_l;
                for p in start..end {
                    let col = self.col_idx[p] as usize;
                    self.rc_buf[col] -= dl * self.raw_vals[p];
                }
            }
        }
    }

    fn map_primal_full(&self) -> Vec<f64> {
        let mut full = vec![0.0_f64; self.vars];
        for v in 0..self.vars {
            if self.is_fixed[v] {
                full[v] = if self.fixed_val[v] { 1.0 } else { 0.0 };
            } else {
                let col = self.var_to_col[v];
                full[v] = self.best_primal_x.get(col).copied().unwrap_or(0.5).clamp(0.0, 1.0);
            }
        }
        full
    }

    /// Ejecuta hasta `max_iters` (y `max_work` accesos `nnz`) de PDHG/PDLP con reinicio conjunto
    /// cada 80 iteraciones, pulido exacto por coordenadas y certificación entera exacta en `i128`.
    /// Devuelve `(Option<DualCertificate>, f64_progressed)`.
    fn run_pdlp_slice(
        &mut self,
        solver: &CpSolver,
        max_iters: usize,
        max_work: usize,
        force_polish: bool,
        stop: Option<&AtomicBool>,
    ) -> (Option<DualCertificate>, bool) {
        let n = self.n_free;
        let m = self.cids.len();
        let nnz = self.col_idx.len();
        if nnz == 0 || m < 2 {
            return (None, false);
        }
        let prev_best_f64 = self.best_dual_f64;
        let step = 0.92 / self.norm_a;
        let mut work = 0usize;
        let mut cand_lam = vec![0.0_f64; m];
        let mut has_cand = false;
        let mut improved_f64 = false;

        for step_idx in 0..max_iters {
            if (step_idx & 15 == 0 && stop.is_some_and(|s| s.load(Ordering::Acquire)))
                || (step_idx >= 16 && work >= max_work)
            {
                break;
            }
            let tau = step / self.omega;
            let sigma = step * self.omega;

            self.aty_buf.fill(0.0);
            for i in 0..m {
                let yi = self.y[i];
                if yi > 0.0 {
                    for p in self.row_ptr[i]..self.row_ptr[i + 1] {
                        self.aty_buf[self.col_idx[p] as usize] += self.scaled_vals[p] * yi;
                    }
                }
            }
            for j in 0..n {
                let x_old = self.x[j];
                let xn = (x_old - tau * (self.sc[j] - self.aty_buf[j])).clamp(0.0, self.ub[j]);
                self.x[j] = xn;
                self.x_bar_buf[j] = 2.0 * xn - x_old;
            }
            for i in 0..m {
                let mut ax = 0.0_f64;
                for p in self.row_ptr[i]..self.row_ptr[i + 1] {
                    ax += self.scaled_vals[p] * self.x_bar_buf[self.col_idx[p] as usize];
                }
                let yn = self.y[i] + sigma * (self.scaled_rhs[i] - ax);
                self.y[i] = if yn.is_finite() && yn > 0.0 { yn } else { 0.0 };
            }

            self.k_avg += 1;
            self.total_iters += 1;
            let inv_k = 1.0 / (self.k_avg as f64);
            for j in 0..n {
                self.x_avg[j] += inv_k * (self.x[j] - self.x_avg[j]);
            }
            for i in 0..m {
                self.y_avg[i] += inv_k * (self.y[i] - self.y_avg[i]);
            }
            work += 2 * nnz + n + m;

            // Reinicio conjunto ergódico + adaptación de peso primal `omega` (PDLP).
            if self.k_avg >= 80 {
                let mut dx2 = 0.0_f64;
                for j in 0..n {
                    let d = self.x_avg[j] - self.x_rst[j];
                    dx2 += d * d;
                }
                let mut dy2 = 0.0_f64;
                for i in 0..m {
                    let d = self.y_avg[i] - self.y_rst[i];
                    dy2 += d * d;
                }
                let dx = dx2.sqrt();
                let dy = dy2.sqrt();
                if dx > 1e-12 && dy > 1e-12 {
                    let next_omega = (0.5 * (dy / dx).ln() + 0.5 * self.omega.ln()).exp();
                    if next_omega.is_finite() {
                        self.omega = next_omega.clamp(1e-4, 1e4);
                    }
                }
                self.x.copy_from_slice(&self.x_avg);
                self.y.copy_from_slice(&self.y_avg);
                self.x_rst.copy_from_slice(&self.x_avg);
                self.y_rst.copy_from_slice(&self.y_avg);
                self.k_avg = 0;
                self.x_avg.fill(0.0);
                self.y_avg.fill(0.0);

                for i in 0..m {
                    cand_lam[i] = self.y[i] * self.dr[i];
                }
                has_cand = true;
                let val = self.eval_lagrangian_raw(&cand_lam);
                if val.is_finite() && val > self.best_dual_f64 + 1e-6 {
                    self.best_dual_f64 = val;
                    self.best_lam.copy_from_slice(&cand_lam);
                    for j in 0..n {
                        self.best_primal_x[j] = (self.x[j] * self.dc[j]).clamp(0.0, 1.0);
                    }
                    improved_f64 = true;
                } else {
                    // Actualizar estimación primal fraccional aunque `val` oscile levemente.
                    for j in 0..n {
                        self.best_primal_x[j] = (self.x[j] * self.dc[j]).clamp(0.0, 1.0);
                    }
                }
            }
        }

        // Evaluar iterado/promedio final si no coincidió con múltiplo de 80.
        if self.k_avg > 0 {
            for i in 0..m {
                cand_lam[i] = self.y_avg[i] * self.dr[i];
            }
            has_cand = true;
            let val = self.eval_lagrangian_raw(&cand_lam);
            if val.is_finite() && val > self.best_dual_f64 + 1e-6 {
                self.best_dual_f64 = val;
                self.best_lam.copy_from_slice(&cand_lam);
                for j in 0..n {
                    self.best_primal_x[j] = (self.x_avg[j] * self.dc[j]).clamp(0.0, 1.0);
                }
                improved_f64 = true;
            }
        }

        // Pulido exacto por ascenso de coordenadas 1D sobre `best_lam` y, tras cortes nuevos o sin
        // mejora bruta, sobre el último promedio ergódico `cand_lam` (ya repartido sobre los cortes).
        let run_polish = improved_f64 || force_polish || self.slices_run <= 2 || self.stalled_slices <= 1;
        if run_polish && !stop.is_some_and(|s| s.load(Ordering::Acquire)) {
            let mut polished = self.best_lam.clone();
            self.coord_ascent_polish(&mut polished, stop);
            let pol_val = self.eval_lagrangian_raw(&polished);
            if pol_val.is_finite() && pol_val > self.best_dual_f64 + 1e-9 {
                self.best_dual_f64 = pol_val;
                self.best_lam = polished;
                improved_f64 = true;
            }
            if has_cand
                && (force_polish || !improved_f64)
                && !stop.is_some_and(|s| s.load(Ordering::Acquire))
            {
                let mut pol_cand = cand_lam;
                self.coord_ascent_polish(&mut pol_cand, stop);
                let cand_val = self.eval_lagrangian_raw(&pol_cand);
                if cand_val.is_finite() && cand_val > self.best_dual_f64 + 1e-9 {
                    self.best_dual_f64 = cand_val;
                    self.best_lam = pol_cand;
                    improved_f64 = true;
                }
            }
        }

        let f64_progressed = self.best_dual_f64.is_finite()
            && (!prev_best_f64.is_finite() || self.best_dual_f64 > prev_best_f64 + 0.05);

        if self.slices_run > 0 {
            if !improved_f64 || !self.best_dual_f64.is_finite() {
                return (None, f64_progressed);
            }
            // Evitar el coste de certificar en `i128` si la cota flotante ni siquiera puede mejorar `best_lb`.
            let optimistic_ceil = (self.best_dual_f64 - 1e-6).ceil() as i128;
            if optimistic_ceil <= self.best_lb {
                return (None, f64_progressed);
            }
        }
        let Some(mut cert) = certify_dual_multipliers(
            solver,
            &self.cids,
            &self.obj_coeff,
            self.obj_const,
            &self.is_fixed,
            &self.fixed_val,
            &self.best_lam,
        ) else {
            return (None, f64_progressed);
        };
        cert.primal_lp = Some(self.map_primal_full());
        if cert.lower_bound > self.best_lb {
            self.best_lb = cert.lower_bound;
            (Some(cert), true)
        } else if self.slices_run == 0 {
            (Some(cert), f64_progressed)
        } else {
            (None, f64_progressed)
        }
    }

    /// Añade al sistema CSR las nuevas restricciones de corte globalmente válidas ya cargadas en
    /// `solver`, conservando intacto el equilibrado Ruiz y el estado caliente `(x, y)` de las filas
    /// existentes para que PDLP continúe sin perturbar la convergencia previa.
    fn append_cut_rows(&mut self, solver: &CpSolver, new_cids: &[usize]) {
        if new_cids.is_empty() {
            return;
        }
        for &cid in new_cids {
            let con = &solver.constraints[cid];
            let mut b = con.degree as f64;
            let start = self.col_idx.len();
            let mut rmax = 0.0_f64;
            for &(w, lit) in &con.terms {
                let wf = w as f64;
                let v = (lit >> 1) as usize;
                let pos = lit & 1 == 0;
                if self.is_fixed[v] {
                    if self.fixed_val[v] == pos {
                        b -= wf;
                    }
                } else {
                    let col = self.var_to_col[v];
                    let a_val = if pos {
                        wf
                    } else {
                        b -= wf;
                        -wf
                    };
                    let scaled_col = (a_val * self.dc[col]).abs();
                    if scaled_col > rmax {
                        rmax = scaled_col;
                    }
                    self.col_idx.push(col as u32);
                    self.raw_vals.push(a_val);
                }
            }
            let end = self.col_idx.len();
            if end == start {
                continue;
            }
            let dri = if rmax > 1e-12 { 1.0 / rmax } else { 1.0 };
            for p in start..end {
                let col = self.col_idx[p] as usize;
                self.scaled_vals.push(dri * self.raw_vals[p] * self.dc[col]);
            }
            self.raw_rhs.push(b);
            self.scaled_rhs.push(b * dri);
            self.dr.push(dri);
            self.row_ptr.push(end);
            self.cids.push(cid);
            self.y.push(0.0);
            self.y_avg.push(0.0);
            self.y_rst.push(0.0);
            self.best_lam.push(0.0);
        }
        self.estimate_spectral_norm(6);
    }

    fn cut_hash(terms: &[(u128, u32)], deg: u128) -> u64 {
        let mut h: u64 = 0xcbf2_9ce4_8422_2325 ^ (deg as u64);
        for &(w, lit) in terms {
            h ^= (w as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ u64::from(lit);
            h = h.wrapping_mul(0x0100_0000_01b3);
        }
        h
    }

    /// Separa cortes globalmente válidos a partir de las restricciones originales y la estimación
    /// primal fraccional `best_primal_x`:
    /// 1. Cubiertas elevadas de mochila (`weaken` + `Div(M)`): exactas y certificables en 1 paso `pol`.
    /// 2. Cortes de división directa 1-fila (`Div(d)` + `Sat`) en restricciones ponderadas.
    /// 3. Cortes Chvátal-Gomory 0-1/2 (`sum_{i in S} r_i`, `Div(2)`) por cancelación voraz de paridad
    ///    en restricciones de cobertura unitarias.
    ///
    /// Devuelve `(nuevos_cids, contradiccion_nivel_0)`.
    fn separate_and_add_cuts<W: Write>(
        &mut self,
        solver: &mut CpSolver,
        mut proof: Option<&mut OpbProofWriter<W>>,
        max_new: usize,
        stop: Option<&AtomicBool>,
    ) -> (Vec<usize>, bool) {
        if self.cuts_added >= MAX_DUAL_CUTS || max_new == 0 {
            return (Vec::new(), false);
        }
        let budget = max_new.min(MAX_DUAL_CUTS - self.cuts_added);
        let x_full = self.map_primal_full();
        let lit_val = |lit: u32| -> f64 {
            let xv = x_full[(lit >> 1) as usize];
            if lit & 1 == 0 { xv } else { 1.0 - xv }
        };

        struct CutCandidate {
            viol: f64,
            terms: Vec<(u128, u32)>,
            deg: u128,
            ops: Vec<PolOp>,
            big_nums: Vec<u128>,
        }

        let trace = proof.is_some();
        let mut candidates: Vec<CutCandidate> = Vec::new();
        let push_mul = |ops: &mut Vec<PolOp>, big: &mut Vec<u128>, m: u128| {
            if let Ok(v) = u64::try_from(m) {
                ops.push(PolOp::Mul(v));
            } else {
                let idx = big.len() as u32;
                big.push(m);
                ops.push(PolOp::MulBig(idx));
            }
        };
        let push_div = |ops: &mut Vec<PolOp>, big: &mut Vec<u128>, d: u128| {
            if let Ok(v) = u64::try_from(d) {
                ops.push(PolOp::Div(v));
            } else {
                let idx = big.len() as u32;
                big.push(d);
                ops.push(PolOp::DivBig(idx));
            }
        };

        // 1. Cubiertas elevadas (y división 1-fila) sobre restricciones originales ponderadas.
        let mut unit_cover_rows: Vec<(f64, usize)> = Vec::new();
        let mut var_to_unit_rows: HashMap<u32, Vec<usize>> = HashMap::new();
        let mut unit_row_slack: HashMap<usize, f64> = HashMap::new();

        for row_idx in 0..self.orig_rows {
            if (row_idx & 255 == 0) && stop.is_some_and(|s| s.load(Ordering::Acquire)) {
                break;
            }
            let cid = self.cids[row_idx];
            let con = &solver.constraints[cid];
            if con.deleted || con.terms.len() < 3 || con.terms.len() > 256 {
                continue;
            }
            // Detectar filas de cobertura unitaria (`+1 x_j >= 1`) para cortes 0-1/2.
            if con.degree == 1 && con.terms.iter().all(|&(w, lit)| w == 1 && lit & 1 == 0) {
                let lhs: f64 = con.terms.iter().map(|&(_, lit)| x_full[(lit >> 1) as usize]).sum();
                let sl = (lhs - 1.0).max(0.0);
                if sl < 0.22 {
                    unit_cover_rows.push((sl, cid));
                    unit_row_slack.insert(cid, sl);
                    for &(_, lit) in &con.terms {
                        if x_full[(lit >> 1) as usize] > 0.05 {
                            var_to_unit_rows.entry(lit).or_default().push(cid);
                        }
                    }
                }
                continue;
            }

            // Sólo restricciones con pesos variados (`max_w > 1`) y grado > 1 admiten cubiertas no triviales.
            let max_w = con.terms[0].0;
            if max_w <= 1 || con.degree <= 1 {
                continue;
            }
            let mut sum_w: u128 = 0;
            let mut sum_overflow = false;
            for &(w, _) in &con.terms {
                match sum_w.checked_add(w) {
                    Some(s) => sum_w = s,
                    None => {
                        sum_overflow = true;
                        break;
                    }
                }
            }
            if sum_overflow || sum_w <= con.degree {
                continue;
            }
            let cap = sum_w - con.degree;
            // Ordenar literales por `lit_val` creciente (más cercanos a falso primero) para formar cubierta violada.
            let mut items: Vec<(f64, u128, u32)> = con
                .terms
                .iter()
                .map(|&(w, lit)| (lit_val(lit), w, lit))
                .collect();
            items.sort_unstable_by(|a, b| a.0.total_cmp(&b.0).then_with(|| b.1.cmp(&a.1)));

            let mut wsum: u128 = 0;
            let mut cover_len = 0usize;
            for &( _, w, _ ) in &items {
                wsum = wsum.saturating_add(w);
                cover_len += 1;
                if wsum > cap {
                    break;
                }
            }
            if wsum <= cap || cover_len < 2 {
                continue;
            }
            // Minimizar cubierta eliminando primero los literales con mayor `lit_val`.
            let mut cover: Vec<(f64, u128, u32)> = items[..cover_len].to_vec();
            cover.sort_unstable_by(|a, b| b.0.total_cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
            let mut minimal: Vec<(u128, u32)> = Vec::with_capacity(cover.len());
            for (_, w, lit) in cover {
                if wsum - w > cap {
                    wsum -= w;
                } else {
                    minimal.push((w, lit));
                }
            }
            if minimal.len() < 2 {
                continue;
            }
            let m_div = minimal.iter().map(|&(w, _)| w).max().unwrap_or(1);
            if m_div <= 1 || wsum <= cap || wsum - cap > m_div {
                continue;
            }
            let mut in_cover: HashSet<u32> = HashSet::with_capacity(minimal.len());
            for &(_, lit) in &minimal {
                in_cover.insert(lit);
            }

            // Construir cubierta elevada exacta por debilitamiento + división `Div(m_div)`.
            let mut cut_terms: Vec<(u128, u32)> = Vec::with_capacity(minimal.len() + 8);
            let mut new_deg: u128 = 1;
            let mut lhs_val = 0.0_f64;
            for &(_, lit) in &minimal {
                cut_terms.push((1, lit));
                lhs_val += lit_val(lit);
            }
            let mut ops: Vec<PolOp> = Vec::new();
            let mut big_nums: Vec<u128> = Vec::new();
            if trace {
                ops.push(PolOp::Id(con.proof_id));
            }
            for &(w, lit) in &con.terms {
                if in_cover.contains(&lit) {
                    continue;
                }
                let q = w / m_div;
                let r = w % m_div;
                if q == 0 {
                    if trace {
                        ops.push(PolOp::Weaken(lit >> 1));
                    }
                } else {
                    if r > 0 && trace {
                        ops.push(PolOp::Lit(lit ^ 1));
                        if r > 1 {
                            push_mul(&mut ops, &mut big_nums, r);
                        }
                        ops.push(PolOp::Add);
                    }
                    cut_terms.push((q, lit));
                    new_deg = new_deg.saturating_add(q);
                    lhs_val += (q as f64) * lit_val(lit);
                }
            }
            let viol = (new_deg as f64) - lhs_val;
            if viol > 0.04 {
                if trace {
                    push_div(&mut ops, &mut big_nums, m_div);
                }
                let mut sat_needed = false;
                for (w, _) in &mut cut_terms {
                    if *w > new_deg {
                        *w = new_deg;
                        sat_needed = true;
                    }
                }
                if sat_needed && trace {
                    ops.push(PolOp::Sat);
                }
                cut_terms.sort_unstable_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
                let hash = Self::cut_hash(&cut_terms, new_deg);
                if !self.seen_cuts.contains(&hash) {
                    candidates.push(CutCandidate { viol, terms: cut_terms, deg: new_deg, ops, big_nums });
                }
            }

            // 1b. Corte MIR / división directa 1-fila (`Div(d)` + `Sat`) sobre pesos fraccionales clave.
            let mut tried_divs = [0u128; 2];
            let mut n_divs = 0usize;
            for &(lv, w, _) in &items {
                if lv > 0.05 && lv < 0.95 && w > 1 && w < con.degree && !tried_divs[..n_divs].contains(&w) {
                    tried_divs[n_divs] = w;
                    n_divs += 1;
                    if n_divs == 2 {
                        break;
                    }
                }
            }
            for &d in &tried_divs[..n_divs] {
                let d_deg = ceil_div(con.degree, d);
                if d_deg <= 1 {
                    continue;
                }
                let mut lhs_d = 0.0_f64;
                let mut sat_d = false;
                for &(w, lit) in &con.terms {
                    let cw = ceil_div(w, d);
                    let sw = if cw > d_deg {
                        sat_d = true;
                        d_deg
                    } else {
                        cw
                    };
                    lhs_d += (sw as f64) * lit_val(lit);
                }
                let viol_d = (d_deg as f64) - lhs_d;
                if viol_d > 0.08 {
                    let mut d_terms: Vec<(u128, u32)> = con
                        .terms
                        .iter()
                        .map(|&(w, lit)| (ceil_div(w, d).min(d_deg), lit))
                        .collect();
                    d_terms.sort_unstable_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
                    let hash = Self::cut_hash(&d_terms, d_deg);
                    if !self.seen_cuts.contains(&hash) {
                        let mut d_ops = Vec::new();
                        let mut d_big = Vec::new();
                        if trace {
                            d_ops.push(PolOp::Id(con.proof_id));
                            push_div(&mut d_ops, &mut d_big, d);
                            if sat_d {
                                d_ops.push(PolOp::Sat);
                            }
                        }
                        candidates.push(CutCandidate {
                            viol: viol_d,
                            terms: d_terms,
                            deg: d_deg,
                            ops: d_ops,
                            big_nums: d_big,
                        });
                    }
                }
            }
        }

        // 2. Cortes Chvátal-Gomory 0-1/2 sobre restricciones de cobertura unitaria (`sum_{S} r_i`, `Div(2)`).
        if unit_cover_rows.len() >= 3 && candidates.len() < budget {
            unit_cover_rows.sort_unstable_by(|a, b| a.0.total_cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
            let mut local_seen: HashSet<u64> = HashSet::new();
            let scan_limit = unit_cover_rows.len().min(1200);
            for &(_, start_cid) in &unit_cover_rows[..scan_limit] {
                if candidates.len() >= budget * 2 {
                    break;
                }
                let mut used_rows: Vec<usize> = vec![start_cid];
                let mut used_set: HashSet<usize> = HashSet::from([start_cid]);
                let mut cnt: HashMap<u32, u128> = HashMap::new();
                for &(_, lit) in &solver.constraints[start_cid].terms {
                    *cnt.entry(lit).or_insert(0) += 1;
                }
                let mut odd_w: f64 = cnt
                    .iter()
                    .filter(|&(_, &c)| (c & 1) == 1)
                    .map(|(&lit, _)| x_full[(lit >> 1) as usize])
                    .sum();
                let mut tot_sl = *unit_row_slack.get(&start_cid).unwrap_or(&0.0);

                for _step in 0..6 {
                    let mut nbrs: HashSet<usize> = HashSet::new();
                    for (&lit, &c) in &cnt {
                        if (c & 1) == 1 && x_full[(lit >> 1) as usize] > 0.05 {
                            if let Some(rows_for_lit) = var_to_unit_rows.get(&lit) {
                                for &r2 in rows_for_lit {
                                    if !used_set.contains(&r2) {
                                        nbrs.insert(r2);
                                    }
                                }
                            }
                        }
                    }
                    if nbrs.is_empty() {
                        break;
                    }
                    let mut best_r: Option<usize> = None;
                    let mut best_score = f64::INFINITY;
                    let mut nbr_list: Vec<usize> = nbrs.into_iter().collect();
                    nbr_list.sort_unstable();
                    for r2 in nbr_list {
                        let sl2 = *unit_row_slack.get(&r2).unwrap_or(&1.0);
                        if tot_sl + sl2 >= 0.92 {
                            continue;
                        }
                        let mut delta = 0.0_f64;
                        for &(_, lit) in &solver.constraints[r2].terms {
                            let xv = x_full[(lit >> 1) as usize];
                            if xv > 1e-6 {
                                if cnt.get(&lit).copied().unwrap_or(0) & 1 == 1 {
                                    delta -= xv;
                                } else {
                                    delta += xv;
                                }
                            }
                        }
                        let sc_val = odd_w + delta + sl2;
                        if sc_val < best_score {
                            best_score = sc_val;
                            best_r = Some(r2);
                        }
                    }
                    let Some(r_pick) = best_r else { break };
                    used_rows.push(r_pick);
                    used_set.insert(r_pick);
                    tot_sl += *unit_row_slack.get(&r_pick).unwrap_or(&0.0);
                    for &(_, lit) in &solver.constraints[r_pick].terms {
                        *cnt.entry(lit).or_insert(0) += 1;
                    }
                    odd_w = cnt
                        .iter()
                        .filter(|&(_, &c)| (c & 1) == 1)
                        .map(|(&lit, _)| x_full[(lit >> 1) as usize])
                        .sum();

                    if (used_rows.len() & 1) == 1 && used_rows.len() >= 3 {
                        let rhs_cut = ((used_rows.len() + 1) / 2) as u128;
                        let mut lhs = 0.0_f64;
                        for (&lit, &c) in &cnt {
                            lhs += (ceil_div(c, 2) as f64) * x_full[(lit >> 1) as usize];
                        }
                        let viol = (rhs_cut as f64) - lhs;
                        if viol > 0.06 {
                            let mut cut_terms: Vec<(u128, u32)> = cnt
                                .iter()
                                .map(|(&lit, &c)| (ceil_div(c, 2).min(rhs_cut), lit))
                                .collect();
                            let sat_needed = cnt.values().any(|&c| ceil_div(c, 2) > rhs_cut);
                            cut_terms.sort_unstable_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
                            let hash = Self::cut_hash(&cut_terms, rhs_cut);
                            if !self.seen_cuts.contains(&hash) && local_seen.insert(hash) {
                                let mut ops = Vec::new();
                                if trace {
                                    ops.push(PolOp::Id(solver.constraints[used_rows[0]].proof_id));
                                    for &rcid in &used_rows[1..] {
                                        ops.push(PolOp::Id(solver.constraints[rcid].proof_id));
                                        ops.push(PolOp::Add);
                                    }
                                    ops.push(PolOp::Div(2));
                                    if sat_needed {
                                        ops.push(PolOp::Sat);
                                    }
                                }
                                candidates.push(CutCandidate {
                                    viol,
                                    terms: cut_terms,
                                    deg: rhs_cut,
                                    ops,
                                    big_nums: Vec::new(),
                                });
                            }
                            break;
                        }
                    }
                }
            }
        }

        if candidates.is_empty() {
            return (Vec::new(), false);
        }
        candidates.sort_unstable_by(|a, b| b.viol.total_cmp(&a.viol));

        solver.backjump(0);
        let mut added_cids: Vec<usize> = Vec::new();
        for cand in candidates {
            if added_cids.len() >= budget {
                break;
            }
            let hash = Self::cut_hash(&cand.terms, cand.deg);
            if !self.seen_cuts.insert(hash) {
                continue;
            }
            let pid = if let Some(log) = proof.as_deref_mut() {
                log.emit_pol(&cand.ops, &cand.big_nums)
            } else {
                0
            };
            let new_cid = solver.constraints.len();
            if let Some(confl) = solver.add_constraint(cand.terms, cand.deg, pid, false, 1) {
                if solver.analyze_and_learn(confl, proof.as_deref_mut()).is_none() {
                    return (added_cids, true);
                }
            }
            if let Some(confl) = solver.propagate() {
                if solver.analyze_and_learn(confl, proof.as_deref_mut()).is_none() {
                    return (added_cids, true);
                }
            }
            added_cids.push(new_cid);
            self.cuts_added += 1;
        }
        self.append_cut_rows(solver, &added_cids);
        (added_cids, false)
    }

    fn is_exhausted(&self) -> bool {
        self.stalled_slices >= 5 && (self.cuts_exhausted || self.cuts_added >= MAX_DUAL_CUTS)
    }

    /// Rebanada progresiva durante el bucle de búsqueda/LNS: alterna rondas de PDLP con
    /// separación periódica de cortes globalmente válidos y recertifica `lower_bound` en `i128`.
    /// Devuelve `(Option<DualCertificate mejorado>, contradiccion_nivel_0)`.
    fn progressive_step<W: Write>(
        &mut self,
        solver: &mut CpSolver,
        mut proof: Option<&mut OpbProofWriter<W>>,
        stop: Option<&AtomicBool>,
    ) -> (Option<DualCertificate>, bool) {
        if stop.is_some_and(|s| s.load(Ordering::Acquire)) {
            return (None, false);
        }
        self.slices_run += 1;
        let mut cuts_added_now = false;
        // Separar cortes globalmente válidos periódicamente tras estabilizar el LP inicial.
        let should_separate = !self.cuts_exhausted
            && self.cuts_added < MAX_DUAL_CUTS
            && self.total_iters >= 240
            && (self.slices_run == 1 || self.slices_run % 2 == 0)
            && self.stalled_slices < 5;
        if should_separate {
            let max_new = if self.cuts_added == 0 { 360 } else { 200 };
            let (added, unsat) = self.separate_and_add_cuts(solver, proof.as_deref_mut(), max_new, stop);
            if unsat {
                return (None, true);
            }
            if added.is_empty() {
                self.cuts_exhausted = true;
            } else {
                cuts_added_now = true;
                self.stalled_slices = 0;
            }
        }
        let (cert, f64_progressed) = self.run_pdlp_slice(solver, 240, 36_000_000, cuts_added_now, stop);
        if cert.is_some() {
            self.stalled_slices = 0;
        } else if !cuts_added_now && !f64_progressed {
            self.stalled_slices += 1;
        }
        (cert, false)
    }
}

/// Calcula una cota inferior dual matemáticamente válida para `min: obj_terms` sobre las
/// restricciones originales cargadas en `solver` (antes de añadir cortes de objetivo) y
/// respetando las asignaciones forzadas en nivel 0.
///
/// Combina:
/// 1. Cota de caja con variables fijadas en nivel 0 (`base_lb`).
/// 2. Relajación LP fraccional exacta de Dantzig (en aritmética entera `u128`/`i128` con redondeo
///    hacia arriba por integralidad del objetivo) sobre cada restricción original saturada.
/// 3. Relajación LP conjunta sobre todas las restricciones originales (Simplex Dual acotado y/o
///    ascenso subgradiente lagrangiano) certificada exactamente en aritmética entera `i128`.
///
/// Garantía: para cualquier asignación binaria factible `x`, `lower_bound <= obj(x)`.
fn compute_root_lower_bound(
    solver: &CpSolver,
    obj_terms: &[(i64, i32)],
    upper_bound: Option<i128>,
    stop: Option<&AtomicBool>,
) -> (Option<i128>, Option<DualCertificate>, Option<DualRefiner>) {
    let vars = solver.vars;
    let mut obj_coeff = vec![0i128; vars];
    let mut obj_const: i128 = 0;
    for &(c, lit) in obj_terms {
        if c == 0 {
            continue;
        }
        let v = lit.unsigned_abs() as usize - 1;
        if v >= vars {
            return (None, None, None);
        }
        let ci = i128::from(c);
        let next_v = if lit > 0 {
            obj_coeff[v].checked_add(ci)
        } else {
            let Some(next_c) = obj_const.checked_add(ci) else {
                return (None, None, None);
            };
            obj_const = next_c;
            obj_coeff[v].checked_sub(ci)
        };
        let Some(val) = next_v else {
            return (None, None, None);
        };
        obj_coeff[v] = val;
    }

    // Asignación más favorable respetando asignaciones forzadas en nivel 0.
    let mut fav = vec![false; vars];
    let mut is_fixed = vec![false; vars];
    let mut fixed_val = vec![false; vars];
    let mut base_lb = obj_const;
    let mut fixed_obj_const = obj_const;
    for v in 0..vars {
        let val = solver.vals[v << 1];
        if val == 1 {
            fav[v] = true;
            is_fixed[v] = true;
            fixed_val[v] = true;
            let Some(b) = base_lb.checked_add(obj_coeff[v]) else { return (None, None, None); };
            let Some(f) = fixed_obj_const.checked_add(obj_coeff[v]) else { return (None, None, None); };
            base_lb = b;
            fixed_obj_const = f;
        } else if val == -1 {
            fav[v] = false;
            is_fixed[v] = true;
            fixed_val[v] = false;
        } else if obj_coeff[v] < 0 {
            fav[v] = true;
            let Some(b) = base_lb.checked_add(obj_coeff[v]) else { return (None, None, None); };
            base_lb = b;
        }
    }

    let mut best_lb = base_lb;
    let mut best_cert: Option<DualCertificate> = None;
    let mut orig_cids: Vec<usize> = Vec::new();
    let mut cover: Vec<(u128, u128)> = Vec::new();
    for (cid, c) in solver.constraints.iter().enumerate() {
        if c.learned || c.deleted || c.degree == 0 {
            continue;
        }
        orig_cids.push(cid);
        let mut lhs_fav: u128 = 0;
        cover.clear();
        let mut overflowed = false;
        for &(w, lit) in &c.terms {
            let v = (lit >> 1) as usize;
            let lit_sat = fav[v] == (lit & 1 == 0);
            if lit_sat {
                match lhs_fav.checked_add(w) {
                    Some(sum) => lhs_fav = sum,
                    None => {
                        overflowed = true;
                        break;
                    }
                }
            } else if !is_fixed[v] {
                // Voltear `v` desde `fav[v]` cubre `w` de déficit a costa de `|obj_coeff[v]| >= 0`.
                cover.push((obj_coeff[v].unsigned_abs(), w));
            }
        }
        if overflowed || lhs_fav >= c.degree {
            continue;
        }
        let deficit = c.degree - lhs_fav;
        // Ordenar por ratio creciente `penalización / peso` de forma exacta (Dantzig LP).
        cover.sort_unstable_by(|&(ga, wa), &(gb, wb)| cmp_ratio(ga, wa, gb, wb));

        let mut rem = deficit;
        let mut penalty: u128 = 0;
        let mut feasible_lp = true;
        let mut break_item: Option<(u128, u128)> = None;
        for &(g, w) in &cover {
            if rem == 0 {
                break;
            }
            break_item = Some((g, w));
            if w <= rem {
                rem -= w;
                match penalty.checked_add(g) {
                    Some(p) => penalty = p,
                    None => {
                        feasible_lp = false;
                        break;
                    }
                }
            } else {
                match mul_div_ceil_sound(g, rem, w).and_then(|frac| penalty.checked_add(frac)) {
                    Some(p) => {
                        penalty = p;
                        rem = 0;
                    }
                    None => {
                        feasible_lp = false;
                    }
                }
                break;
            }
        }
        if !feasible_lp || rem > 0 {
            continue;
        }
        if let Ok(pen_i128) = i128::try_from(penalty) {
            if let Some(cand_lb) = base_lb.checked_add(pen_i128) {
                if cand_lb > best_lb {
                    best_lb = cand_lb;
                }
                if let Some((g_star, w_star)) = break_item {
                    if g_star > 0 && w_star > 0
                        && best_cert.as_ref().is_none_or(|prev| cand_lb > prev.lower_bound)
                    {
                        if let Some(cert) = build_dual_certificate(
                            solver,
                            &[(cid, g_star)],
                            w_star,
                            &obj_coeff,
                            obj_const,
                            &is_fixed,
                            &fixed_val,
                        ) {
                            if cert.lower_bound > best_lb {
                                best_lb = cert.lower_bound;
                            }
                            if best_cert.as_ref().is_none_or(|prev| cert.lower_bound > prev.lower_bound) {
                                best_cert = Some(cert);
                            }
                        }
                    }
                }
            }
        }
    }

    // Relajación dual conjunta cuando hay múltiples restricciones acopladas.
    let mut refiner_out: Option<DualRefiner> = None;
    if orig_cids.len() >= 2 && !stop.is_some_and(|s| s.load(Ordering::Acquire)) {
        let mut simplex_optimal = false;
        if let Some(lp) = DualLpData::build(solver, &orig_cids, &obj_coeff, &is_fixed, &fixed_val) {
            let map_primal = |x_free: &[f64]| -> Vec<f64> {
                let mut full = vec![0.0_f64; vars];
                let mut col = 0usize;
                for v in 0..vars {
                    if is_fixed[v] {
                        full[v] = if fixed_val[v] { 1.0 } else { 0.0 };
                    } else {
                        full[v] = x_free.get(col).copied().unwrap_or(0.5).clamp(0.0, 1.0);
                        col += 1;
                    }
                }
                full
            };
            if let Some((lambdas, x_free, lp_opt)) = solve_dual_simplex_multipliers(&lp, stop) {
                simplex_optimal = lp_opt;
                if let Some(mut cert) = certify_dual_multipliers(
                    solver, &orig_cids, &obj_coeff, obj_const, &is_fixed, &fixed_val, &lambdas,
                ) {
                    cert.primal_lp = Some(map_primal(&x_free));
                    if cert.lower_bound > best_lb {
                        best_lb = cert.lower_bound;
                    }
                    if best_cert.as_ref().is_none_or(|prev| cert.lower_bound > prev.lower_bound) {
                        best_cert = Some(cert);
                    }
                }
            }
        }
        // En instancias grandes (donde el tableau del Simplex Dual no aplica o no completó
        // el óptimo LP), ejecutar el optimizador PDLP disperso con pulido exacto por coordenadas
        // y conservarlo vivo para refinamiento progresivo y separación de cortes durante la búsqueda.
        if !simplex_optimal
            && upper_bound.is_none_or(|ub| best_lb < ub)
            && !stop.is_some_and(|s| s.load(Ordering::Acquire))
        {
            if let Some(mut refiner) = DualRefiner::new(
                solver,
                &orig_cids,
                obj_coeff,
                obj_const,
                fixed_obj_const,
                is_fixed,
                fixed_val,
                best_lb,
            ) {
                // Rebanada inicial rápida en raíz (no retrasa la búsqueda primal/LNS).
                if let (Some(cert), _) = refiner.run_pdlp_slice(solver, 320, 45_000_000, true, stop) {
                    if cert.lower_bound > best_lb {
                        best_lb = cert.lower_bound;
                    }
                    if best_cert.as_ref().is_none_or(|prev| cert.lower_bound > prev.lower_bound) {
                        best_cert = Some(cert);
                    } else if let Some(prev) = best_cert.as_mut() {
                        if prev.primal_lp.is_none() {
                            prev.primal_lp = cert.primal_lp;
                        }
                    }
                }
                refiner_out = Some(refiner);
            }
        }
    }

    (Some(best_lb), best_cert, refiner_out)
}

/// Cota inferior dual independiente para problemas OPB (útil también en la ruta CNF con `--cnf`).
pub fn objective_lower_bound(problem: &Problem) -> Option<i128> {
    let obj_terms = problem.objective.as_ref()?;
    let vars = problem.variables as usize;
    let mut solver = CpSolver::new(vars, false);
    for c in &problem.constraints {
        let (terms, deg, _) = normalize_raw(&c.terms, i128::from(c.degree), vars);
        if deg == 0 {
            continue;
        }
        if solver.add_constraint(terms, deg, 0, false, 1).is_some() {
            return None;
        }
    }
    if solver.propagate().is_some() {
        return None;
    }
    compute_root_lower_bound(&solver, obj_terms, None, None).0
}

/// Generador pseudoaleatorio determinista (SplitMix64) sin dependencias externas para LNS.
struct LnsRng(u64);

impl LnsRng {
    fn new(seed: u64) -> Self {
        let mut s = seed.wrapping_add(0x9e37_79b9_7f4a_7c15);
        s = (s ^ (s >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        s = (s ^ (s >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        Self(s ^ (s >> 31))
    }

    #[inline]
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    #[inline]
    fn gen_range(&mut self, bound: usize) -> usize {
        if bound <= 1 {
            0
        } else {
            (self.next_u64() as usize) % bound
        }
    }

    #[inline]
    fn next_f64(&mut self) -> f64 {
        ((self.next_u64() >> 11) as f64) * (1.0 / ((1_u64 << 53) as f64))
    }

    fn shuffle<T>(&mut self, slice: &mut [T]) {
        for i in (1..slice.len()).rev() {
            let j = self.gen_range(i + 1);
            slice.swap(i, j);
        }
    }
}

enum LnsSubOutcome {
    Improved(Vec<bool>, i128),
    Unsat,
    BudgetExceeded,
    Stopped(Option<(Vec<bool>, i128)>),
}

/// Motor LNS (Large Neighborhood Search) determinista y aislado para optimización OPB grande.
///
/// Jamás modifica las restricciones aprendidas del solver principal ni emite pasos de prueba
/// dentro de subproblemas restringidos: un `Unsat` o límite de conflictos en un vecindario
/// nunca concluye optimalidad, ni `UNSAT` global, ni altera `lower_bound`.
struct LnsEngine {
    vars: usize,
    orig_count: usize,
    avg_row_len: f64,
    is_cover_like: bool,
    is_pack_like: bool,
    obj_coeff: Vec<i128>,
    /// Restricciones originales en las que aparece cada variable.
    var_cids: Vec<Vec<usize>>,
    /// Términos originales `(cid, w, lit)` por variable (inmune a cortes aprendidos / `soli`).
    orig_var_terms: Vec<Vec<(usize, u128, u32)>>,
    /// Ocurrencias originales `(cid, w)` por literal (solo `0..orig_count`).
    orig_lit_occ: Vec<Vec<(usize, u128)>>,
    /// Grupos cortos de igualdad detectados automáticamente (`sum a_i l_i = d`, tamaño 2..=32).
    eq_groups: Vec<Vec<usize>>,
    var_eq_group: Vec<Option<usize>>,
    /// Margen `lhs - degree` de cada restricción original bajo el punto de trabajo actual.
    margins: Vec<i128>,
    margin_overflowed: Vec<bool>,
    dual_ref_fixed_sum: Option<i128>,
    dual_ref_valid: bool,
    margins_version: u64,
    /// Incumbente de trabajo para escape de óptimos locales (ruin-and-recreate / multi-trayectoria);
    /// jamás se emite a VeriPB ni reemplaza `best` salvo mejora estricta validada.
    work: Option<(Vec<bool>, i128)>,
    work_version: u64,
    work_iters_left: usize,
    work_stagnant: usize,
    kick_count: usize,
    /// Estructuras reutilizables por iteración.
    var_stamp: Vec<u32>,
    cid_stamp: Vec<u32>,
    cur_var_stamp: u32,
    cur_cid_stamp: u32,
    var_to_local: Vec<usize>,
    /// Buffers reutilizables para proyección `O(K)` de restricciones y destrucción tentativa `O(1)`.
    proj_mark: Vec<u32>,
    cur_proj_mark: u32,
    proj_touched: Vec<usize>,
    proj_lhs_freed: Vec<i128>,
    proj_terms: Vec<Vec<(u128, u32)>>,
    delta_mark: Vec<u32>,
    cur_delta_mark: u32,
    delta_val: Vec<i128>,
    /// Control adaptativo del tamaño de vecindario `cur_k` (en variables libres).
    cur_k: f64,
    k_initialized: bool,
    sub_conflict_budget: u64,
    stagnant_iters: usize,
    total_iters: usize,
    iters_run: u64,
    improved_global: u64,
    sub_unsat: u64,
    sub_budget: u64,
    strategy_score: [f64; 5],
    /// Contador de intentos fallidos recientes por variable (anti-repetición determinista).
    var_tries: Vec<u32>,
    /// Variables maestras/activadoras detectadas (`w_0 >= 2 * w_1` en alguna restricción original).
    master_cids: Vec<Vec<usize>>,
    rng: LnsRng,
}

impl LnsEngine {
    fn new(solver: &CpSolver, orig_count: usize, obj_terms: &[(i64, i32)], seed: u64) -> Self {
        let vars = solver.vars;
        let mut obj_coeff = vec![0i128; vars];
        for &(c, lit) in obj_terms {
            if c == 0 {
                continue;
            }
            let v = lit.unsigned_abs() as usize - 1;
            if v >= vars {
                continue;
            }
            let ci = i128::from(c);
            if lit > 0 {
                obj_coeff[v] = obj_coeff[v].saturating_add(ci);
            } else {
                obj_coeff[v] = obj_coeff[v].saturating_sub(ci);
            }
        }

        let mut var_cids = vec![Vec::new(); vars];
        let mut orig_var_terms = vec![Vec::new(); vars];
        let mut orig_lit_occ = vec![Vec::new(); 2 * vars];
        let mut master_cids = vec![Vec::new(); vars];
        let mut orig_nnz = 0usize;
        for cid in 0..orig_count {
            let c = &solver.constraints[cid];
            orig_nnz += c.terms.len();
            if c.terms.len() >= 3 && c.terms[0].0 >= c.terms[1].0.saturating_mul(2) {
                let mv = (c.terms[0].1 >> 1) as usize;
                master_cids[mv].push(cid);
            }
            for &(w, lit) in &c.terms {
                let v = (lit >> 1) as usize;
                orig_var_terms[v].push((cid, w, lit));
                orig_lit_occ[lit as usize].push((cid, w));
                if var_cids[v].last().copied() != Some(cid) {
                    var_cids[v].push(cid);
                }
            }
        }
        let avg_row_len = (orig_nnz as f64) / (orig_count.max(1) as f64);
        let mut pos_obj = 0usize;
        let mut neg_obj = 0usize;
        let mut cover_monotone = 0usize;
        for v in 0..vars {
            if obj_coeff[v] > 0 {
                pos_obj += 1;
                if orig_lit_occ[(v << 1) | 1].is_empty() && !orig_lit_occ[v << 1].is_empty() {
                    cover_monotone += 1;
                }
            } else if obj_coeff[v] < 0 {
                neg_obj += 1;
            }
        }
        let is_cover_like = pos_obj >= 8 && pos_obj >= neg_obj.saturating_mul(2) && cover_monotone * 4 >= pos_obj * 3;
        let is_pack_like = neg_obj >= 8 && neg_obj >= pos_obj.saturating_mul(2);

        // Detectar pares consecutivos que representan igualdades cortas (`=` en `.opb`).
        let mut eq_groups: Vec<Vec<usize>> = Vec::new();
        let mut var_eq_group: Vec<Option<usize>> = vec![None; vars];
        let mut cid = 0usize;
        while cid + 1 < orig_count {
            let a = &solver.constraints[cid];
            let b = &solver.constraints[cid + 1];
            let len = a.terms.len();
            if (2..=32).contains(&len) && b.terms.len() == len {
                let sum_w = a.terms.iter().try_fold(0u128, |acc, &(w, _)| acc.checked_add(w));
                if sum_w.is_some_and(|sw| a.degree.checked_add(b.degree) == Some(sw)) {
                    let mut ta: Vec<(u128, u32)> = a.terms.iter().map(|&(w, l)| (w, l ^ 1)).collect();
                    let mut tb: Vec<(u128, u32)> = b.terms.clone();
                    ta.sort_unstable();
                    tb.sort_unstable();
                    if ta == tb {
                        let gid = eq_groups.len();
                        let mut members: Vec<usize> = a.terms.iter().map(|&(_, l)| (l >> 1) as usize).collect();
                        members.sort_unstable();
                        members.dedup();
                        for &v in &members {
                            let replace = match var_eq_group[v] {
                                None => true,
                                Some(prev) => members.len() < eq_groups[prev].len(),
                            };
                            if replace {
                                var_eq_group[v] = Some(gid);
                            }
                        }
                        eq_groups.push(members);
                        cid += 2;
                        continue;
                    }
                }
            }
            cid += 1;
        }

        Self {
            vars,
            orig_count,
            avg_row_len,
            is_cover_like,
            is_pack_like,
            obj_coeff,
            var_cids,
            orig_var_terms,
            orig_lit_occ,
            eq_groups,
            var_eq_group,
            margins: vec![0; orig_count],
            margin_overflowed: vec![false; orig_count],
            dual_ref_fixed_sum: None,
            dual_ref_valid: false,
            margins_version: 0,
            work: None,
            work_version: 1,
            work_iters_left: 0,
            work_stagnant: 0,
            kick_count: 0,
            var_stamp: vec![0; vars],
            cid_stamp: vec![0; orig_count],
            cur_var_stamp: 0,
            cur_cid_stamp: 0,
            var_to_local: vec![usize::MAX; vars],
            proj_mark: vec![0; orig_count],
            cur_proj_mark: 0,
            proj_touched: Vec::with_capacity(orig_count.min(512)),
            proj_lhs_freed: vec![0; orig_count],
            proj_terms: vec![Vec::new(); orig_count],
            delta_mark: vec![0; orig_count],
            cur_delta_mark: 0,
            delta_val: vec![0; orig_count],
            cur_k: 48.0,
            k_initialized: false,
            sub_conflict_budget: 250,
            stagnant_iters: 0,
            total_iters: 0,
            iters_run: 0,
            improved_global: 0,
            sub_unsat: 0,
            sub_budget: 0,
            strategy_score: [1.0; 5],
            var_tries: vec![0; vars],
            master_cids,
            rng: LnsRng::new(seed),
        }
    }

    fn next_var_stamp(&mut self) -> u32 {
        self.cur_var_stamp = self.cur_var_stamp.wrapping_add(1);
        if self.cur_var_stamp == 0 {
            self.var_stamp.fill(0);
            self.cur_var_stamp = 1;
        }
        self.cur_var_stamp
    }

    fn next_cid_stamp(&mut self) -> u32 {
        self.cur_cid_stamp = self.cur_cid_stamp.wrapping_add(1);
        if self.cur_cid_stamp == 0 {
            self.cid_stamp.fill(0);
            self.cur_cid_stamp = 1;
        }
        self.cur_cid_stamp
    }

    fn next_proj_mark(&mut self) -> u32 {
        self.cur_proj_mark = self.cur_proj_mark.wrapping_add(1);
        if self.cur_proj_mark == 0 {
            self.proj_mark.fill(0);
            self.cur_proj_mark = 1;
        }
        self.cur_proj_mark
    }

    fn next_delta_mark(&mut self) -> u32 {
        self.cur_delta_mark = self.cur_delta_mark.wrapping_add(1);
        if self.cur_delta_mark == 0 {
            self.delta_mark.fill(0);
            self.cur_delta_mark = 1;
        }
        self.cur_delta_mark
    }

    #[inline]
    fn temp_margin(&self, dm: u32, cid: usize) -> i128 {
        if self.delta_mark[cid] == dm {
            self.margins[cid].saturating_add(self.delta_val[cid])
        } else {
            self.margins[cid]
        }
    }

    #[inline]
    fn adjust_delta(&mut self, dm: u32, cid: usize, d: i128) -> i128 {
        if self.delta_mark[cid] != dm {
            self.delta_mark[cid] = dm;
            self.delta_val[cid] = d;
        } else {
            self.delta_val[cid] = self.delta_val[cid].saturating_add(d);
        }
        self.margins[cid].saturating_add(self.delta_val[cid])
    }

    /// Calcula límites tratables `[min_k, max_k]` y tamaño inicial de vecindario según tamaño y densidad.
    fn neighborhood_bounds(&self, n_free: usize) -> (usize, usize, f64) {
        if n_free <= 350 {
            let max_k = ((n_free * 30) / 100).max(1);
            let min_k = ((n_free * 10) / 100).max(8).min(max_k);
            let init_k = ((n_free as f64) * 0.12).clamp(min_k as f64, max_k as f64);
            return (min_k, max_k, init_k);
        }
        if self.avg_row_len <= 3.5 {
            // Grafos / MIS dispersos: subproblemas grandes se resuelven rápido.
            let max_k = ((n_free * 25) / 100).min(450).max(32);
            let min_k = 32.min(max_k);
            (min_k, max_k, 140.0_f64.clamp(min_k as f64, max_k as f64))
        } else if self.avg_row_len <= 20.0 {
            // Cobertura / asignación dispersa: ventana quirúrgica de 20..220 variables.
            let max_k = ((n_free * 20) / 100).min(220).max(20);
            let min_k = 20.min(max_k);
            (min_k, max_k, 68.0_f64.clamp(min_k as f64, max_k as f64))
        } else {
            // Mochilas multidimensionales densas: mantener el subproblema compacto (16..112 vars).
            let max_k = ((n_free * 15) / 100).min(112).max(16);
            let min_k = 16.min(max_k);
            (min_k, max_k, 40.0_f64.clamp(min_k as f64, max_k as f64))
        }
    }

    fn invalidate_dual_cache(&mut self) {
        self.dual_ref_valid = false;
    }

    fn refresh_margins(
        &mut self,
        solver: &CpSolver,
        ref_model: &[bool],
        dual_cert: Option<&DualCertificate>,
        version: u64,
    ) {
        let margins_stale = self.margins_version != version;
        if !margins_stale && self.dual_ref_valid {
            return;
        }
        if margins_stale {
            for cid in 0..self.orig_count {
                let c = &solver.constraints[cid];
                let mut lhs: i128 = 0;
                let mut ovf = false;
                for &(w, lit) in &c.terms {
                    let v = (lit >> 1) as usize;
                    if ref_model[v + 1] == (lit & 1 == 0) {
                        match i128::try_from(w).ok().and_then(|wi| lhs.checked_add(wi)) {
                            Some(s) => lhs = s,
                            None => {
                                ovf = true;
                                lhs = lhs.saturating_add(w as i128);
                            }
                        }
                    }
                }
                match i128::try_from(c.degree).ok().and_then(|di| lhs.checked_sub(di)) {
                    Some(m) if !ovf => {
                        self.margins[cid] = m;
                        self.margin_overflowed[cid] = false;
                    }
                    _ => {
                        self.margins[cid] = lhs.saturating_sub(c.degree as i128);
                        self.margin_overflowed[cid] = true;
                    }
                }
            }
            self.margins_version = version;
        }
        self.dual_ref_fixed_sum = dual_cert.and_then(|cert| {
            let mut total: i128 = 0;
            for (v, &rc) in cert.reduced_costs.iter().enumerate() {
                if rc == 0 {
                    continue;
                }
                let (w, pos) = if rc > 0 { (rc as u128, false) } else { (rc.unsigned_abs(), true) };
                if ref_model[v + 1] == pos {
                    let wi = i128::try_from(w).ok()?;
                    total = total.checked_add(wi)?;
                }
            }
            Some(total)
        });
        self.dual_ref_valid = true;
    }

    /// Selecciona la estrategia de vecindario combinando exploración garantizada y peso adaptativo.
    fn pick_strategy(&mut self) -> usize {
        self.total_iters += 1;
        if self.total_iters <= 10 || self.total_iters % 7 == 0 {
            return (self.total_iters - 1) % 5;
        }
        let total: f64 = self.strategy_score.iter().sum();
        let mut r = self.rng.next_f64() * total;
        for s in 0..5 {
            r -= self.strategy_score[s];
            if r <= 0.0 {
                return s;
            }
        }
        4
    }

    /// Añade `v` al vecindario libre y, si pertenece a un grupo de igualdad corto, completa
    /// socios del grupo para evitar variables libres bloqueadas de antemano.
    #[allow(clippy::too_many_arguments)]
    fn add_var_with_closure(
        &mut self,
        v: usize,
        stamp: u32,
        root_free: &[bool],
        best: &[bool],
        dual_cert: Option<&DualCertificate>,
        freed: &mut Vec<usize>,
        limit: usize,
        use_eq_closure: bool,
    ) {
        if freed.len() >= limit || !root_free[v] || self.var_stamp[v] == stamp {
            return;
        }
        if use_eq_closure {
            if let Some(gid) = self.var_eq_group[v] {
                let glen = self.eq_groups[gid].len();
                // Si el grupo de igualdad es pequeño, no abrirlo con una sola variable huérfana.
                if freed.len() + 2 > limit {
                    return;
                }
                self.var_stamp[v] = stamp;
                freed.push(v);
                if glen <= 10 {
                    for idx in 0..glen {
                        if freed.len() >= limit {
                            break;
                        }
                        let u = self.eq_groups[gid][idx];
                        if root_free[u] && self.var_stamp[u] != stamp {
                            self.var_stamp[u] = stamp;
                            freed.push(u);
                        }
                    }
                } else {
                    // Grupo grande (ej. asignación con >10 destinos): liberar el valor activo actual
                    // y una muestra de hasta 5 alternativas prometedoras.
                    for idx in 0..glen {
                        if freed.len() >= limit {
                            break;
                        }
                        let u = self.eq_groups[gid][idx];
                        if root_free[u] && self.var_stamp[u] != stamp && best[u + 1] {
                            self.var_stamp[u] = stamp;
                            freed.push(u);
                        }
                    }
                    let mut alts: Vec<(f64, usize)> = Vec::new();
                    for idx in 0..glen {
                        let u = self.eq_groups[gid][idx];
                        if root_free[u] && self.var_stamp[u] != stamp {
                            let rc_score = dual_cert.map_or(0.0, |c| c.reduced_costs[u].unsigned_abs() as f64);
                            let obj_s = self.obj_coeff[u] as f64;
                            let tries_pen = 1.0 + 0.35 * f64::from(self.var_tries[u].min(30));
                            let key = (rc_score + obj_s.abs() * 0.01 + 1.0) * tries_pen * (0.4 + 1.2 * self.rng.next_f64());
                            alts.push((key, u));
                        }
                    }
                    alts.sort_unstable_by(|a, b| a.0.total_cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
                    for &(_, u) in alts.iter().take(5) {
                        if freed.len() >= limit {
                            break;
                        }
                        self.var_stamp[u] = stamp;
                        freed.push(u);
                    }
                }
                return;
            }
        }
        self.var_stamp[v] = stamp;
        freed.push(v);
    }

    /// A1-a: Vecindario quirúrgico de cierre de bloqueadores para empaquetado/mochilas densas.
    /// Elige 1..3 ítems no seleccionados de alto potencial (sesgados por frontera LP / ganancia / pocos bloqueadores),
    /// libera suficientes ítems seleccionados de baja eficiencia en CADA fila bloqueante para desbloquearlos,
    /// y añade los ítems no seleccionados de mayor eficiencia que quedan desbloqueados por esas mismas holguras.
    #[allow(clippy::too_many_arguments)]
    fn build_packing_blocker_neighborhood(
        &mut self,
        solver: &CpSolver,
        free_list: &[usize],
        root_free: &[bool],
        best: &[bool],
        dual_cert: Option<&DualCertificate>,
        stamp: u32,
        cap: usize,
        freed: &mut Vec<usize>,
    ) {
        let lp = dual_cert.and_then(|c| c.primal_lp.as_deref());
        let rc_scale = dual_cert.map_or(1.0, |c| (c.denom as f64).max(1.0));
        let dm = self.next_delta_mark();

        // Muestrear candidatos no seleccionados (`obj_coeff < 0, best == false`) en O(min(N, 320)).
        let sample_n = free_list.len().min(320);
        let mut seeds: Vec<(f64, usize)> = Vec::with_capacity(64);
        let start = self.rng.gen_range(free_list.len().max(1));
        let stride = if free_list.len() > sample_n { (free_list.len() / sample_n).max(1) } else { 1 };
        for s in 0..sample_n {
            let v = free_list[(start + s * stride) % free_list.len()];
            if self.obj_coeff[v] >= 0 || best[v + 1] || self.var_stamp[v] == stamp {
                continue;
            }
            let lost_lit = ((v as u32) << 1) | 1; // ~x_v se vuelve falso al activar x_v
            let mut n_block = 0usize;
            for &(cid, w) in &self.orig_lit_occ[lost_lit as usize] {
                if self.margins[cid] < w as i128 {
                    n_block += 1;
                }
            }
            if n_block == 0 || n_block > 12 {
                continue;
            }
            let gain = self.obj_coeff[v].unsigned_abs() as f64;
            let lp_w = lp.map_or(1.0, |x| 0.25 + 2.5 * x[v]);
            let rc_w = dual_cert.map_or(1.0, |c| {
                let r = (c.reduced_costs[v] as f64) / rc_scale;
                if r < 0.0 { 2.0 + (-r).ln_1p() } else { 1.0 / (1.0 + r * 0.15) }
            });
            let block_pen = 1.0 / (n_block as f64).sqrt();
            let tries_pen = 1.0 / (1.0 + 0.35 * f64::from(self.var_tries[v].min(24)));
            let score = gain * lp_w * rc_w * block_pen * tries_pen * (0.5 + self.rng.next_f64());
            seeds.push((score, v));
        }
        if seeds.is_empty() {
            return;
        }
        seeds.sort_unstable_by(|a, b| b.0.total_cmp(&a.0).then_with(|| a.1.cmp(&b.1)));

        let mut relieved_cids: Vec<usize> = Vec::with_capacity(64);
        let cstamp = self.next_cid_stamp();
        let max_seeds = (cap / 16).clamp(1, 3);
        let in_budget = ((cap * 55) / 100).max(6);

        for &(_, sv) in seeds.iter().take(max_seeds) {
            if freed.len() >= in_budget {
                break;
            }
            self.var_stamp[sv] = stamp;
            freed.push(sv);

            let lost_lit = ((sv as u32) << 1) | 1;
            let mut blockers: Vec<(usize, i128)> = Vec::new();
            for &(cid, w) in &self.orig_lit_occ[lost_lit as usize] {
                let deficit = (w as i128).saturating_sub(self.temp_margin(dm, cid));
                if deficit > 0 {
                    blockers.push((cid, deficit));
                }
            }
            // Contar solapamiento de ítems activos a través de las filas bloqueantes de `sv`.
            let bstamp = self.next_cid_stamp();
            for &(cid, _) in &blockers {
                self.cid_stamp[cid] = bstamp;
            }
            for &(cid, mut need) in &blockers {
                if freed.len() >= in_budget {
                    break;
                }
                let mut helpers: Vec<(f64, usize, u128)> = Vec::new();
                for &(w_u, lit_u) in &solver.constraints[cid].terms {
                    let u = (lit_u >> 1) as usize;
                    if u == sv || !root_free[u] || !best[u + 1] || self.var_stamp[u] == stamp {
                        continue;
                    }
                    // `u` seleccionado: al quitarlo (`1 -> 0`), `~x_u` pasa a verdadero y libera `w_u`.
                    if lit_u & 1 == 0 {
                        continue;
                    }
                    let mut overlap = 0usize;
                    for &(ocid, _) in &self.orig_lit_occ[lit_u as usize] {
                        if self.cid_stamp[ocid] == bstamp {
                            overlap += 1;
                        }
                    }
                    let cost_u = (self.obj_coeff[u].unsigned_abs() as f64) + 1.0;
                    let lp_drop = lp.map_or(1.0, |x| 0.25 + 2.5 * (1.0 - x[u]));
                    let rc_drop = dual_cert.map_or(1.0, |c| {
                        let r = (c.reduced_costs[u] as f64) / rc_scale;
                        if r > 0.0 { 2.0 + r.ln_1p() } else { 1.0 / (1.0 + (-r) * 0.12) }
                    });
                    let tries_pen = 1.0 / (1.0 + 0.25 * f64::from(self.var_tries[u].min(24)));
                    let s = ((w_u as f64) * (1.0 + 0.8 * (overlap.saturating_sub(1) as f64)) * lp_drop * rc_drop * tries_pen / cost_u)
                        * (0.55 + 0.9 * self.rng.next_f64());
                    helpers.push((s, u, w_u));
                }
                helpers.sort_unstable_by(|a, b| b.0.total_cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
                // Liberar ítems suficientes para cubrir `>= 1.4 * need` (al menos 2 candidatos para intercambio).
                let target_slack = need.saturating_add(need / 2);
                let mut freed_here = 0usize;
                for &(_, u, w_u) in &helpers {
                    if freed.len() >= in_budget {
                        break;
                    }
                    self.var_stamp[u] = stamp;
                    freed.push(u);
                    // Simular bajada tentativa `u: 1 -> 0` para desbloquear nuevos candidatos.
                    let gain_lit = ((u as u32) << 1) | 1;
                    let occ_len = self.orig_lit_occ[gain_lit as usize].len();
                    for idx in 0..occ_len {
                        let (rcid, rw) = self.orig_lit_occ[gain_lit as usize][idx];
                        self.adjust_delta(dm, rcid, rw as i128);
                        if self.cid_stamp[rcid] != cstamp {
                            self.cid_stamp[rcid] = cstamp;
                            relieved_cids.push(rcid);
                        }
                    }
                    need = need.saturating_sub(w_u as i128);
                    freed_here += 1;
                    if freed_here >= 2 && target_slack.saturating_sub(w_u as i128) <= 0 && need <= 0 {
                        break;
                    }
                    if freed_here >= 4 && need <= 0 {
                        break;
                    }
                }
            }
        }

        // Recolectar ítems no seleccionados en las filas aliviadas que ahora caben (0 o 1 bloqueador).
        let mut unlocked: Vec<(f64, usize)> = Vec::new();
        let mut seen_cand: Vec<usize> = Vec::new();
        for &rcid in &relieved_cids {
            for &(_, lit) in &solver.constraints[rcid].terms {
                let v = (lit >> 1) as usize;
                if !root_free[v] || best[v + 1] || self.obj_coeff[v] >= 0 || self.var_stamp[v] == stamp {
                    continue;
                }
                seen_cand.push(v);
            }
        }
        seen_cand.sort_unstable();
        seen_cand.dedup();
        for v in seen_cand {
            let lost_lit = ((v as u32) << 1) | 1;
            let mut rem_block = 0usize;
            for &(cid, w) in &self.orig_lit_occ[lost_lit as usize] {
                if self.temp_margin(dm, cid) < w as i128 {
                    rem_block += 1;
                    if rem_block > 1 {
                        break;
                    }
                }
            }
            if rem_block > 1 {
                continue;
            }
            let gain = self.obj_coeff[v].unsigned_abs() as f64;
            let lp_w = lp.map_or(1.0, |x| 0.3 + 2.2 * x[v]);
            let rc_w = dual_cert.map_or(1.0, |c| {
                let r = (c.reduced_costs[v] as f64) / rc_scale;
                if r < 0.0 { 2.0 + (-r).ln_1p() } else { 1.0 / (1.0 + r * 0.15) }
            });
            let unlock_bonus = if rem_block == 0 { 3.0 } else { 1.0 };
            let score = gain * lp_w * rc_w * unlock_bonus * (0.6 + 0.8 * self.rng.next_f64());
            unlocked.push((score, v));
        }
        unlocked.sort_unstable_by(|a, b| b.0.total_cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
        for &(_, v) in &unlocked {
            if freed.len() >= cap {
                break;
            }
            if self.var_stamp[v] != stamp {
                self.var_stamp[v] = stamp;
                freed.push(v);
            }
        }
    }

    /// A1-b: Destrucción de clúster acoplado de ítems seleccionados (`Drop-d-and-Unlock-Repack`).
    /// Parte de una fila ajustada (preferentemente con multiplicador dual positivo), quita `d` ítems
    /// activos de menor eficiencia compartiendo filas ajustadas y libera los mejores ítems
    /// no seleccionados que pasan a ser factibles en esas mismas filas.
    #[allow(clippy::too_many_arguments)]
    fn build_packing_cluster_drop_neighborhood(
        &mut self,
        solver: &CpSolver,
        root_free: &[bool],
        best: &[bool],
        dual_cert: Option<&DualCertificate>,
        stamp: u32,
        cap: usize,
        freed: &mut Vec<usize>,
    ) {
        let lp = dual_cert.and_then(|c| c.primal_lp.as_deref());
        let rc_scale = dual_cert.map_or(1.0, |c| (c.denom as f64).max(1.0));
        let dm = self.next_delta_mark();

        // Elegir una fila semilla ajustada (o con multiplicador dual activo dentro de `orig_count`).
        let seed_cid = if let Some(cert) = dual_cert {
            if !cert.multipliers.is_empty() && self.rng.gen_range(4) != 0 {
                let mut best_c: Option<usize> = None;
                for _ in 0..6 {
                    let cand = cert.multipliers[self.rng.gen_range(cert.multipliers.len())].0;
                    if cand < self.orig_count
                        && best_c.is_none_or(|prev| self.margins[cand] < self.margins[prev])
                    {
                        best_c = Some(cand);
                    }
                }
                best_c.unwrap_or_else(|| self.rng.gen_range(self.orig_count.max(1)))
            } else {
                self.rng.gen_range(self.orig_count.max(1))
            }
        } else {
            self.rng.gen_range(self.orig_count.max(1))
        };
        if seed_cid >= self.orig_count {
            return;
        }

        let target_drops = ((cap * 42) / 100).clamp(4, 24);
        let mut active_pool: Vec<(f64, usize)> = Vec::new();
        let cstamp = self.next_cid_stamp();
        let mut row_queue: Vec<usize> = vec![seed_cid];
        self.cid_stamp[seed_cid] = cstamp;
        let mut relieved_cids: Vec<usize> = Vec::new();

        let mut drops = 0usize;
        let mut qhead = 0usize;
        while drops < target_drops && freed.len() < cap && qhead < row_queue.len() && qhead < 10 {
            let cid = row_queue[qhead];
            qhead += 1;
            active_pool.clear();
            for &(w_u, lit_u) in &solver.constraints[cid].terms {
                let u = (lit_u >> 1) as usize;
                if !root_free[u] || !best[u + 1] || self.obj_coeff[u] >= 0 || self.var_stamp[u] == stamp || lit_u & 1 == 0 {
                    continue;
                }
                let cost_u = (self.obj_coeff[u].unsigned_abs() as f64) + 1.0;
                let lp_drop = lp.map_or(1.0, |x| 0.25 + 2.5 * (1.0 - x[u]));
                let rc_drop = dual_cert.map_or(1.0, |c| {
                    let r = (c.reduced_costs[u] as f64) / rc_scale;
                    if r > 0.0 { 2.0 + r.ln_1p() } else { 1.0 / (1.0 + (-r) * 0.12) }
                });
                let tries_pen = 1.0 / (1.0 + 0.3 * f64::from(self.var_tries[u].min(24)));
                let s = ((w_u as f64) * lp_drop * rc_drop * tries_pen / cost_u) * (0.5 + self.rng.next_f64());
                active_pool.push((s, u));
            }
            active_pool.sort_unstable_by(|a, b| b.0.total_cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
            let take_row = (target_drops - drops).min((active_pool.len() / 2).clamp(2, 8));
            for &(_, u) in active_pool.iter().take(take_row) {
                if drops >= target_drops || freed.len() >= cap {
                    break;
                }
                self.var_stamp[u] = stamp;
                freed.push(u);
                drops += 1;
                let gain_lit = ((u as u32) << 1) | 1;
                let occ_len = self.orig_lit_occ[gain_lit as usize].len();
                for idx in 0..occ_len {
                    let (rcid, rw) = self.orig_lit_occ[gain_lit as usize][idx];
                    self.adjust_delta(dm, rcid, rw as i128);
                    relieved_cids.push(rcid);
                    if self.cid_stamp[rcid] != cstamp && row_queue.len() < 12 {
                        let deg = solver.constraints[rcid].degree.max(1) as f64;
                        if (self.margins[rcid].max(0) as f64) / deg <= 0.06 {
                            self.cid_stamp[rcid] = cstamp;
                            row_queue.push(rcid);
                        }
                    }
                }
            }
        }
        relieved_cids.sort_unstable();
        relieved_cids.dedup();

        // Buscar todos los ítems no seleccionados tocados que ahora quedan factibles (0 bloqueadores).
        let mut seen_cand: Vec<usize> = Vec::new();
        for &rcid in &relieved_cids {
            for &(_, lit) in &solver.constraints[rcid].terms {
                let v = (lit >> 1) as usize;
                if !root_free[v] || best[v + 1] || self.obj_coeff[v] >= 0 || self.var_stamp[v] == stamp {
                    continue;
                }
                seen_cand.push(v);
            }
        }
        seen_cand.sort_unstable();
        seen_cand.dedup();
        let mut unlocked: Vec<(f64, usize)> = Vec::new();
        for v in seen_cand {
            let lost_lit = ((v as u32) << 1) | 1;
            let mut rem_block = 0usize;
            for &(cid, w) in &self.orig_lit_occ[lost_lit as usize] {
                if self.temp_margin(dm, cid) < w as i128 {
                    rem_block += 1;
                    if rem_block > 1 {
                        break;
                    }
                }
            }
            if rem_block > 1 {
                continue;
            }
            let gain = self.obj_coeff[v].unsigned_abs() as f64;
            let lp_w = lp.map_or(1.0, |x| 0.3 + 2.5 * x[v]);
            let rc_w = dual_cert.map_or(1.0, |c| {
                let r = (c.reduced_costs[v] as f64) / rc_scale;
                if r < 0.0 { 2.0 + (-r).ln_1p() } else { 1.0 / (1.0 + r * 0.15) }
            });
            let unlock_bonus = if rem_block == 0 { 4.0 } else { 1.0 };
            unlocked.push((gain * lp_w * rc_w * unlock_bonus * (0.6 + 0.8 * self.rng.next_f64()), v));
        }
        unlocked.sort_unstable_by(|a, b| b.0.total_cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
        for &(_, v) in &unlocked {
            if freed.len() >= cap {
                break;
            }
            if self.var_stamp[v] != stamp {
                self.var_stamp[v] = stamp;
                freed.push(v);
            }
        }
    }

    /// A2: Vecindario quirúrgico de cobertura por expansión bipartita en 2 saltos (`Destroy-Hole-Recreate`).
    /// - Si `bipartite_cluster == true`: expande un clúster conectado de conjuntos activos (`u_1 -> fila crítica -> w no activo -> fila crítica -> u_2`)
    ///   exponiendo intercambios exactos `k-por-m` (2-por-1, 3-por-2, 5-por-3).
    /// - Si `bipartite_cluster == false`: elimina los conjuntos activos de peor relación `coste / filas_críticas`
    ///   (sesgados por `rc > 0` / `primal_lp` bajo) y reconstruye la cobertura exacta sobre el hueco `U`.
    #[allow(clippy::too_many_arguments)]
    fn build_covering_hole_neighborhood(
        &mut self,
        solver: &CpSolver,
        free_list: &[usize],
        root_free: &[bool],
        best: &[bool],
        dual_cert: Option<&DualCertificate>,
        stamp: u32,
        cap: usize,
        bipartite_cluster: bool,
        freed: &mut Vec<usize>,
    ) {
        let lp = dual_cert.and_then(|c| c.primal_lp.as_deref());
        let rc_scale = dual_cert.map_or(1.0, |c| (c.denom as f64).max(1.0));
        let dm = self.next_delta_mark();

        // Muestrear conjuntos activos (`best == true, obj_coeff > 0`) evaluando coste / cobertura crítica.
        let sample_n = free_list.len().min(420);
        let start = self.rng.gen_range(free_list.len().max(1));
        let stride = if free_list.len() > sample_n { (free_list.len() / sample_n).max(1) } else { 1 };
        let mut active_cands: Vec<(f64, usize)> = Vec::with_capacity(128);
        for s in 0..sample_n {
            let u = free_list[(start + s * stride) % free_list.len()];
            if !best[u + 1] || self.obj_coeff[u] <= 0 || self.var_stamp[u] == stamp {
                continue;
            }
            let pos_lit = (u as u32) << 1;
            let mut crit = 0usize;
            for &(cid, w) in &self.orig_lit_occ[pos_lit as usize] {
                if self.margins[cid] < w as i128 {
                    crit += 1;
                }
            }
            let cost_u = self.obj_coeff[u] as f64;
            let lp_drop = lp.map_or(1.0, |x| 0.25 + 2.5 * (1.0 - x[u]));
            let rc_drop = dual_cert.map_or(1.0, |c| {
                let r = (c.reduced_costs[u] as f64) / rc_scale;
                if r > 0.0 { 1.8 + r.ln_1p() } else { 1.0 / (1.0 + (-r) * 0.1) }
            });
            let tries_pen = 1.0 / (1.0 + 0.3 * f64::from(self.var_tries[u].min(24)));
            let eff_bad = cost_u / (crit as f64 + 0.6);
            let score = eff_bad * lp_drop * rc_drop * tries_pen * (0.5 + self.rng.next_f64());
            active_cands.push((score, u));
        }
        if active_cands.is_empty() {
            return;
        }
        active_cands.sort_unstable_by(|a, b| b.0.total_cmp(&a.0).then_with(|| a.1.cmp(&b.1)));

        let target_drops = (cap / 5).clamp(4, 20);
        let hole_stamp = self.next_cid_stamp();
        let mut hole_rows: Vec<usize> = Vec::with_capacity(48);
        let mut dropped_count = 0usize;

        let mut drop_active = |eng: &mut LnsEngine, u: usize, hole_rows: &mut Vec<usize>, dropped: &mut usize| {
            eng.var_stamp[u] = stamp;
            freed.push(u);
            *dropped += 1;
            let pos_lit = (u as u32) << 1;
            let occ_len = eng.orig_lit_occ[pos_lit as usize].len();
            for idx in 0..occ_len {
                let (cid, w) = eng.orig_lit_occ[pos_lit as usize][idx];
                let nm = eng.adjust_delta(dm, cid, -(w as i128));
                if nm < 0 && eng.cid_stamp[cid] != hole_stamp {
                    eng.cid_stamp[cid] = hole_stamp;
                    hole_rows.push(cid);
                }
            }
        };

        if bipartite_cluster {
            // Sembrar 1 conjunto activo costoso y expandir por saltos bipartitos:
            // fila descubierta -> conjunto alternativo barato -> otra fila crítica -> otro conjunto activo caro.
            let seed_u = active_cands[0].1;
            drop_active(self, seed_u, &mut hole_rows, &mut dropped_count);

            let mut alt_cursor = 1usize;
            let mut cursor = 0usize;
            while dropped_count < target_drops && hole_rows.len() < (cap / 2).max(16) {
                let mut added_next = false;
                while cursor < hole_rows.len() && dropped_count < target_drops {
                    let hr = hole_rows[cursor];
                    cursor += 1;
                    // Elegir los mejores 2 conjuntos NO activos que cubren `hr`.
                    let mut bridges: Vec<(f64, usize)> = Vec::new();
                    for &(_, lit) in &solver.constraints[hr].terms {
                        if lit & 1 != 0 {
                            continue;
                        }
                        let wv = (lit >> 1) as usize;
                        if !root_free[wv] || best[wv + 1] || self.var_stamp[wv] == stamp {
                            continue;
                        }
                        let cw = (self.obj_coeff[wv].max(1)) as f64;
                        let lp_w = lp.map_or(1.0, |x| 0.35 + 2.0 * x[wv]);
                        bridges.push((lp_w / cw * (0.7 + 0.6 * self.rng.next_f64()), wv));
                    }
                    bridges.sort_unstable_by(|a, b| b.0.total_cmp(&a.0).then_with(|| a.1.cmp(&b.1)));

                    for &(_, wv) in bridges.iter().take(2) {
                        if dropped_count >= target_drops {
                            break;
                        }
                        // Buscar otra fila crítica cubierta por `wv` y soltar su conjunto activo más costoso.
                        let mut next_u: Option<(f64, usize)> = None;
                        let w_pos = (wv as u32) << 1;
                        let w_occ_len = self.orig_lit_occ[w_pos as usize].len();
                        for idx in 0..w_occ_len {
                            let (r2, _) = self.orig_lit_occ[w_pos as usize][idx];
                            if self.cid_stamp[r2] == hole_stamp || self.temp_margin(dm, r2) > 0 {
                                continue;
                            }
                            for &(_, lit2) in &solver.constraints[r2].terms {
                                if lit2 & 1 != 0 {
                                    continue;
                                }
                                let u2 = (lit2 >> 1) as usize;
                                if !root_free[u2] || !best[u2 + 1] || self.obj_coeff[u2] <= 0 || self.var_stamp[u2] == stamp {
                                    continue;
                                }
                                let lp_d = lp.map_or(1.0, |x| 0.3 + 2.0 * (1.0 - x[u2]));
                                let sc = (self.obj_coeff[u2] as f64) * lp_d * (0.7 + 0.6 * self.rng.next_f64());
                                if next_u.is_none_or(|(bs, _)| sc > bs) {
                                    next_u = Some((sc, u2));
                                }
                            }
                        }
                        if let Some((_, u2)) = next_u {
                            drop_active(self, u2, &mut hole_rows, &mut dropped_count);
                            added_next = true;
                        }
                    }
                }
                if !added_next {
                    // Si el componente se agotó, sembrar otro conjunto activo costoso para continuar.
                    while alt_cursor < active_cands.len() && self.var_stamp[active_cands[alt_cursor].1] == stamp {
                        alt_cursor += 1;
                    }
                    if alt_cursor < active_cands.len() {
                        let next_seed = active_cands[alt_cursor].1;
                        alt_cursor += 1;
                        drop_active(self, next_seed, &mut hole_rows, &mut dropped_count);
                    } else {
                        break;
                    }
                }
            }
        } else {
            // Destrucción directa de los conjuntos activos de peor eficiencia (coste/críticas) + vecinos.
            let max_hole = (cap / 2).max(16);
            for &(_, u) in &active_cands {
                if dropped_count >= target_drops || hole_rows.len() >= max_hole {
                    break;
                }
                if self.var_stamp[u] != stamp {
                    drop_active(self, u, &mut hole_rows, &mut dropped_count);
                }
            }
        }

        if hole_rows.is_empty() {
            return;
        }

        // Recolectar TODOS los conjuntos no activos que cubren al menos una fila del hueco `hole_rows`.
        let mut cover_count: Vec<(usize, u32)> = Vec::new();
        for &hr in &hole_rows {
            for &(_, lit) in &solver.constraints[hr].terms {
                if lit & 1 != 0 {
                    continue;
                }
                let wv = (lit >> 1) as usize;
                if !root_free[wv] || best[wv + 1] || self.var_stamp[wv] == stamp {
                    continue;
                }
                cover_count.push((wv, 1));
            }
        }
        cover_count.sort_unstable_by_key(|&(v, _)| v);
        let mut merged: Vec<(usize, u32)> = Vec::with_capacity(cover_count.len());
        for (v, c) in cover_count {
            if let Some(last) = merged.last_mut() {
                if last.0 == v {
                    last.1 += c;
                    continue;
                }
            }
            merged.push((v, c));
        }

        // Si TODOS los candidatos caben en `cap`, añadirlos todos para optimización EXACTA del hueco.
        if freed.len() + merged.len() <= cap {
            for (v, _) in merged {
                self.var_stamp[v] = stamp;
                freed.push(v);
            }
            return;
        }

        // Garantizar primero al menos los 2 mejores cubridores de cada fila del hueco.
        for &hr in &hole_rows {
            if freed.len() >= cap {
                break;
            }
            let mut row_best: Vec<(f64, usize)> = Vec::new();
            for &(_, lit) in &solver.constraints[hr].terms {
                if lit & 1 != 0 {
                    continue;
                }
                let wv = (lit >> 1) as usize;
                if !root_free[wv] || best[wv + 1] || self.var_stamp[wv] == stamp {
                    continue;
                }
                let cnt = merged.binary_search_by_key(&wv, |&(u, _)| u).map_or(1, |i| merged[i].1) as f64;
                let cw = (self.obj_coeff[wv].max(1)) as f64;
                let lp_w = lp.map_or(1.0, |x| 0.35 + 2.2 * x[wv]);
                row_best.push(((cnt * cnt * lp_w) / cw, wv));
            }
            row_best.sort_unstable_by(|a, b| b.0.total_cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
            for &(_, wv) in row_best.iter().take(2) {
                if freed.len() >= cap {
                    break;
                }
                if self.var_stamp[wv] != stamp {
                    self.var_stamp[wv] = stamp;
                    freed.push(wv);
                }
            }
        }

        // Rellenar el resto hasta `cap` priorizando conjuntos que cubren múltiples filas del hueco a bajo coste.
        let mut ranked: Vec<(f64, usize)> = Vec::with_capacity(merged.len());
        for (wv, cnt) in merged {
            if self.var_stamp[wv] == stamp {
                continue;
            }
            let cw = (self.obj_coeff[wv].max(1)) as f64;
            let lp_w = lp.map_or(1.0, |x| 0.35 + 2.2 * x[wv]);
            let rc_w = dual_cert.map_or(1.0, |c| {
                let r = (c.reduced_costs[wv] as f64) / rc_scale;
                if r <= 0.0 { 2.0 } else { 1.0 / (1.0 + r * 0.25) }
            });
            let c_f = cnt as f64;
            let score = ((c_f * c_f) / cw) * lp_w * rc_w * (0.75 + 0.5 * self.rng.next_f64());
            ranked.push((score, wv));
        }
        ranked.sort_unstable_by(|a, b| b.0.total_cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
        for &(_, wv) in &ranked {
            if freed.len() >= cap {
                break;
            }
            if self.var_stamp[wv] != stamp {
                self.var_stamp[wv] = stamp;
                freed.push(wv);
            }
        }
    }

    fn select_neighborhood(
        &mut self,
        strategy: usize,
        solver: &CpSolver,
        free_list: &[usize],
        root_free: &[bool],
        best: &[bool],
        dual_cert: Option<&DualCertificate>,
        target_k: usize,
        max_k: usize,
    ) -> Vec<usize> {
        let stamp = self.next_var_stamp();
        let cap = target_k.min(max_k);
        let mut freed: Vec<usize> = Vec::with_capacity(cap);
        let mut keep_surgical = false;

        match strategy {
            // Estrategia 0: frontera LP (`primal_lp` + `reduced_costs`) con selección parcial O(N)
            // y acoplamiento de bloqueadores en mochilas densas.
            0 => {
                let stag = (self.stagnant_iters as f64).min(30.0);
                let tabu_w = 0.25 + 0.08 * stag;
                if let Some(cert) = dual_cert {
                    let lp = cert.primal_lp.as_deref();
                    let rc_scale = (cert.denom as f64).max(1.0);
                    let mut scored: Vec<(f64, usize)> = Vec::with_capacity(free_list.len());
                    for &v in free_list {
                        let bv = if best[v + 1] { 1.0 } else { 0.0 };
                        let rc_norm = (cert.reduced_costs[v].unsigned_abs() as f64) / rc_scale;
                        let mismatch = (cert.reduced_costs[v] > 0 && best[v + 1])
                            || (cert.reduced_costs[v] < 0 && !best[v + 1]);
                        let lp_disc = lp.map_or(0.0, |x| {
                            let d = (x[v] - bv).abs();
                            let frac = 1.0 - (2.0 * x[v] - 1.0).abs();
                            2.5 * d + 1.5 * frac
                        });
                        let rc_score = if mismatch {
                            2.0 + rc_norm.ln_1p()
                        } else {
                            1.0 / (1.0 + rc_norm * 0.5)
                        };
                        let tries_pen = 1.0 + tabu_w * f64::from(self.var_tries[v].min(30));
                        let noise = 0.45 + (1.1 + 0.04 * stag) * self.rng.next_f64();
                        scored.push((((lp_disc + rc_score) / tries_pen) * noise, v));
                    }
                    let take = (cap * 3).min(scored.len());
                    if take > 0 && take < scored.len() {
                        scored.select_nth_unstable_by(take, |a, b| b.0.total_cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
                        scored.truncate(take);
                    }
                    scored.sort_unstable_by(|a, b| b.0.total_cmp(&a.0).then_with(|| a.1.cmp(&b.1)));

                    // En mochilas densas grandes, asegurar pares acoplados: para cada semilla de la frontera
                    // no seleccionada, arrastrar 1-2 ítems seleccionados de la frontera en sus filas bloqueantes.
                    if self.is_pack_like && self.avg_row_len > 20.0 && free_list.len() > 350 {
                        for &(_, v) in &scored {
                            if freed.len() >= cap {
                                break;
                            }
                            if self.var_stamp[v] == stamp {
                                continue;
                            }
                            self.var_stamp[v] = stamp;
                            freed.push(v);
                            if !best[v + 1] && self.obj_coeff[v] < 0 {
                                let lost_lit = ((v as u32) << 1) | 1;
                                let occ_len = self.orig_lit_occ[lost_lit as usize].len();
                                for idx in 0..occ_len {
                                    if freed.len() >= cap {
                                        break;
                                    }
                                    let (cid, w) = self.orig_lit_occ[lost_lit as usize][idx];
                                    if self.margins[cid] >= w as i128 {
                                        continue;
                                    }
                                    // Elegir el ítem seleccionado más cerca de la frontera LP en `cid`.
                                    let mut best_u: Option<(f64, usize)> = None;
                                    for &(_, lit_u) in &solver.constraints[cid].terms {
                                        let u = (lit_u >> 1) as usize;
                                        if lit_u & 1 == 0 || !root_free[u] || !best[u + 1] || self.var_stamp[u] == stamp {
                                            continue;
                                        }
                                        let u_sc = lp.map_or(1.0, |x| 1.2 - x[u])
                                            + (cert.reduced_costs[u].max(0) as f64 / rc_scale).ln_1p();
                                        let key = u_sc * (0.7 + 0.6 * self.rng.next_f64());
                                        if best_u.is_none_or(|(bk, _)| key > bk) {
                                            best_u = Some((key, u));
                                        }
                                    }
                                    if let Some((_, u)) = best_u {
                                        self.var_stamp[u] = stamp;
                                        freed.push(u);
                                    }
                                }
                            }
                        }
                    } else {
                        for &(_, v) in &scored {
                            if freed.len() >= cap {
                                break;
                            }
                            self.add_var_with_closure(v, stamp, root_free, best, dual_cert, &mut freed, cap, true);
                        }
                    }
                } else {
                    let mut scored: Vec<(f64, usize)> = free_list
                        .iter()
                        .map(|&v| {
                            let c = self.obj_coeff[v];
                            let unfav = (c > 0 && best[v + 1]) || (c < 0 && !best[v + 1]);
                            let base = if unfav { 2.0 } else { 1.0 } * ((c.unsigned_abs() as f64).ln_1p() + 1.0);
                            let tries_pen = 1.0 + tabu_w * f64::from(self.var_tries[v].min(30));
                            ((base / tries_pen) * (0.5 + self.rng.next_f64()), v)
                        })
                        .collect();
                    let take = (cap * 2).min(scored.len());
                    if take > 0 && take < scored.len() {
                        scored.select_nth_unstable_by(take, |a, b| b.0.total_cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
                        scored.truncate(take);
                    }
                    scored.sort_unstable_by(|a, b| b.0.total_cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
                    for &(_, v) in &scored {
                        if freed.len() >= cap {
                            break;
                        }
                        self.add_var_with_closure(v, stamp, root_free, best, dual_cert, &mut freed, cap, true);
                    }
                }
            }

            // Estrategia 1: expansión acoplada por restricciones compartidas / ajustadas (BFS).
            1 => {
                let cstamp = self.next_cid_stamp();
                let mut queue: Vec<usize> = Vec::with_capacity(64);
                let mut tight_cids: Vec<usize> = Vec::new();
                for cid in 0..self.orig_count {
                    let c = &solver.constraints[cid];
                    if c.terms.len() <= 1 {
                        continue;
                    }
                    let deg = c.degree.max(1) as f64;
                    let rel = (self.margins[cid].max(0) as f64) / deg;
                    if self.margins[cid] <= 0 || rel <= 0.12 {
                        tight_cids.push(cid);
                    }
                }
                let mut restarts = 0usize;
                while freed.len() < cap && restarts < 10 {
                    restarts += 1;
                    let seed_cid = if !tight_cids.is_empty() && self.rng.gen_range(4) != 0 {
                        tight_cids[self.rng.gen_range(tight_cids.len())]
                    } else if self.orig_count > 0 {
                        self.rng.gen_range(self.orig_count)
                    } else {
                        break;
                    };
                    if self.cid_stamp[seed_cid] != cstamp {
                        self.cid_stamp[seed_cid] = cstamp;
                        queue.push(seed_cid);
                    }
                    let mut qhead = 0usize;
                    while qhead < queue.len() && freed.len() < cap {
                        let cid = queue[qhead];
                        qhead += 1;
                        let c = &solver.constraints[cid];
                        let prev_len = freed.len();
                        if c.terms.len() <= cap / 2 + 4 {
                            let mut local_vars: Vec<usize> = c
                                .terms
                                .iter()
                                .map(|&(_, l)| (l >> 1) as usize)
                                .filter(|&v| root_free[v] && self.var_stamp[v] != stamp)
                                .collect();
                            self.rng.shuffle(&mut local_vars);
                            for v in local_vars {
                                if freed.len() >= cap {
                                    break;
                                }
                                self.add_var_with_closure(v, stamp, root_free, best, dual_cert, &mut freed, cap, true);
                            }
                        } else {
                            if c.terms.len() >= 2 && c.terms[0].0 >= c.terms[1].0.saturating_mul(2) {
                                let master_v = (c.terms[0].1 >> 1) as usize;
                                self.add_var_with_closure(master_v, stamp, root_free, best, dual_cert, &mut freed, cap, true);
                            }
                            let lp = dual_cert.and_then(|dc| dc.primal_lp.as_deref());
                            let mut cands_in: Vec<(f64, usize)> = Vec::new();
                            let mut cands_out: Vec<(f64, usize)> = Vec::new();
                            for &(_, l) in &c.terms {
                                let v = (l >> 1) as usize;
                                if root_free[v] && self.var_stamp[v] != stamp {
                                    let rc_s = dual_cert.map_or(1.0, |dc| (dc.reduced_costs[v].unsigned_abs() as f64) + 1.0);
                                    let lp_near = lp.map_or(1.0, |x| 0.3 + (2.0 * x[v] - 1.0).abs());
                                    let key = rc_s * lp_near * (0.4 + 1.6 * self.rng.next_f64());
                                    if best[v + 1] {
                                        cands_in.push((key, v));
                                    } else {
                                        cands_out.push((key, v));
                                    }
                                }
                            }
                            cands_in.sort_unstable_by(|a, b| a.0.total_cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
                            cands_out.sort_unstable_by(|a, b| a.0.total_cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
                            let take_n = (cap / 2).max(8).min(cap.saturating_sub(freed.len()));
                            let take_in = (take_n / 2).min(cands_in.len());
                            let take_out = (take_n - take_in).min(cands_out.len());
                            for &(_, v) in cands_in.iter().take(take_in) {
                                self.add_var_with_closure(v, stamp, root_free, best, dual_cert, &mut freed, cap, true);
                            }
                            for &(_, v) in cands_out.iter().take(take_out) {
                                self.add_var_with_closure(v, stamp, root_free, best, dual_cert, &mut freed, cap, true);
                            }
                        }
                        for idx in prev_len..freed.len() {
                            let v = freed[idx];
                            let n_inc = self.var_cids[v].len();
                            if n_inc == 0 {
                                continue;
                            }
                            let start = self.rng.gen_range(n_inc);
                            let mut pushed = 0usize;
                            for step in 0..n_inc.min(8) {
                                let ncid = self.var_cids[v][(start + step) % n_inc];
                                if self.cid_stamp[ncid] == cstamp {
                                    continue;
                                }
                                if self.margins[ncid] <= 0 || solver.constraints[ncid].terms.len() <= 32 {
                                    self.cid_stamp[ncid] = cstamp;
                                    queue.push(ncid);
                                    pushed += 1;
                                    if pushed >= 2 {
                                        break;
                                    }
                                }
                            }
                        }
                    }
                }
            }

            // Estrategia 2: destrucción quirúrgica adaptada a la estructura:
            // - Empaquetado/mochilas (A1-a): cierre de bloqueadores con desbloqueo exacto.
            // - Cobertura (A2-b): eliminación de conjuntos de peor coste/cobertura crítica y reconstrucción del hueco.
            // - General / maestros / igualdades: destrucción por coste desfavorable + bloqueadores/maestros.
            2 => {
                if self.is_pack_like && self.eq_groups.is_empty() {
                    self.build_packing_blocker_neighborhood(
                        solver, free_list, root_free, best, dual_cert, stamp, cap, &mut freed,
                    );
                    keep_surgical = freed.len() >= 10;
                } else if self.is_cover_like && self.eq_groups.is_empty() {
                    self.build_covering_hole_neighborhood(
                        solver, free_list, root_free, best, dual_cert, stamp, cap, false, &mut freed,
                    );
                    keep_surgical = freed.len() >= 10;
                } else {
                    let mut unfav: Vec<(f64, usize)> = Vec::new();
                    for &v in free_list {
                        let c = self.obj_coeff[v];
                        let bad = (c > 0 && best[v + 1]) || (c < 0 && !best[v + 1]);
                        if bad {
                            let gain = (c.unsigned_abs() as f64) + 1.0;
                            let rc_pen = dual_cert.map_or(1.0, |dc| ((dc.reduced_costs[v].unsigned_abs() as f64) + 1.0).powf(0.35));
                            let tries_pen = 1.0 + 0.5 * f64::from(self.var_tries[v].min(30));
                            let master_bonus = if !self.master_cids[v].is_empty() { 2.5 } else { 1.0 };
                            let score = (gain * master_bonus / (rc_pen * tries_pen)) * (0.35 + 1.3 * self.rng.next_f64());
                            unfav.push((score, v));
                        }
                    }
                    let take = (cap * 2).min(unfav.len());
                    if take > 0 && take < unfav.len() {
                        unfav.select_nth_unstable_by(take, |a, b| b.0.total_cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
                        unfav.truncate(take);
                    }
                    unfav.sort_unstable_by(|a, b| b.0.total_cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
                    for &(_, v) in &unfav {
                        if freed.len() >= cap {
                            break;
                        }
                        self.add_var_with_closure(v, stamp, root_free, best, dual_cert, &mut freed, cap, true);

                        if !self.master_cids[v].is_empty() {
                            let mut alt_masters: Vec<usize> = free_list
                                .iter()
                                .copied()
                                .filter(|&u| u != v && !self.master_cids[u].is_empty() && self.var_stamp[u] != stamp)
                                .collect();
                            self.rng.shuffle(&mut alt_masters);
                            let mut active_masters = vec![v];
                            for m_alt in alt_masters.into_iter().take(2) {
                                if freed.len() >= cap {
                                    break;
                                }
                                self.add_var_with_closure(m_alt, stamp, root_free, best, dual_cert, &mut freed, cap, false);
                                active_masters.push(m_alt);
                            }
                            for &mcid in &self.master_cids[v].clone() {
                                if freed.len() >= cap {
                                    break;
                                }
                                let mc = &solver.constraints[mcid];
                                let mut clients: Vec<usize> = mc
                                    .terms
                                    .iter()
                                    .skip(1)
                                    .map(|&(_, l)| (l >> 1) as usize)
                                    .filter(|&u| root_free[u] && best[u + 1])
                                    .collect();
                                self.rng.shuffle(&mut clients);
                                for u in clients {
                                    if freed.len() >= cap {
                                        break;
                                    }
                                    if let Some(gid) = self.var_eq_group[u] {
                                        self.add_var_with_closure(u, stamp, root_free, best, dual_cert, &mut freed, cap, false);
                                        for idx in 0..self.eq_groups[gid].len() {
                                            if freed.len() >= cap {
                                                break;
                                            }
                                            let peer = self.eq_groups[gid][idx];
                                            if !root_free[peer] || self.var_stamp[peer] == stamp {
                                                continue;
                                            }
                                            let touches_active = self.var_cids[peer].iter().any(|&pcid| {
                                                let pc = &solver.constraints[pcid];
                                                pc.terms.first().is_some_and(|&(_, ml)| {
                                                    let mv = (ml >> 1) as usize;
                                                    active_masters.contains(&mv) || self.var_stamp[mv] == stamp
                                                })
                                            });
                                            if touches_active {
                                                self.var_stamp[peer] = stamp;
                                                freed.push(peer);
                                            }
                                        }
                                    } else {
                                        self.add_var_with_closure(u, stamp, root_free, best, dual_cert, &mut freed, cap, true);
                                    }
                                }
                            }
                            continue;
                        }

                        let lost_lit = ((v as u32) << 1) | u32::from(!best[v + 1]);
                        let mut blockers: Vec<usize> = Vec::new();
                        for &(cid, w) in &self.orig_lit_occ[lost_lit as usize] {
                            if self.margins[cid] < w as i128 {
                                blockers.push(cid);
                            }
                        }
                        self.rng.shuffle(&mut blockers);
                        let per_blocker = if blockers.len() >= 6 { 2 } else { 4 };
                        for cid in blockers.into_iter().take(16) {
                            if freed.len() >= cap {
                                break;
                            }
                            let bc = &solver.constraints[cid];
                            if bc.terms.len() >= 2 && bc.terms[0].0 >= bc.terms[1].0.saturating_mul(2) {
                                let master_v = (bc.terms[0].1 >> 1) as usize;
                                self.add_var_with_closure(master_v, stamp, root_free, best, dual_cert, &mut freed, cap, true);
                            }
                            let mut helpers: Vec<(f64, usize)> = Vec::new();
                            for &(w_u, lit_u) in &bc.terms {
                                let u = (lit_u >> 1) as usize;
                                if u == v || !root_free[u] || self.var_stamp[u] == stamp {
                                    continue;
                                }
                                let sat = best[u + 1] == (lit_u & 1 == 0);
                                if !sat {
                                    let delta_cost = if best[u + 1] { -self.obj_coeff[u] } else { self.obj_coeff[u] };
                                    let pen = (delta_cost.max(0) as f64) + 1.0;
                                    let rc_w = dual_cert.map_or(1.0, |dc| (dc.reduced_costs[u].unsigned_abs() as f64) + 1.0);
                                    let tries_pen = 1.0 + 0.3 * f64::from(self.var_tries[u].min(25));
                                    let ratio = (w_u as f64) / (pen * rc_w.powf(0.25) * tries_pen);
                                    helpers.push((ratio * (0.4 + 1.2 * self.rng.next_f64()), u));
                                }
                            }
                            helpers.sort_unstable_by(|a, b| b.0.total_cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
                            for &(_, u) in helpers.iter().take(per_blocker) {
                                if freed.len() >= cap {
                                    break;
                                }
                                self.add_var_with_closure(u, stamp, root_free, best, dual_cert, &mut freed, cap, true);
                            }
                        }
                    }
                }
            }

            // Estrategia 3: destrucción en clúster bipartito (A2-a cobertura 2-hop / A1-b clúster drop-repack).
            3 => {
                if self.is_cover_like {
                    self.build_covering_hole_neighborhood(
                        solver, free_list, root_free, best, dual_cert, stamp, cap, true, &mut freed,
                    );
                    keep_surgical = freed.len() >= 10;
                } else if self.is_pack_like {
                    self.build_packing_cluster_drop_neighborhood(
                        solver, root_free, best, dual_cert, stamp, cap, &mut freed,
                    );
                    keep_surgical = freed.len() >= 10;
                } else {
                    // Problema general / mixto: intentar cobertura bipartita si hay activos de coste > 0.
                    self.build_covering_hole_neighborhood(
                        solver, free_list, root_free, best, dual_cert, stamp, cap, true, &mut freed,
                    );
                }
            }

            // Estrategia 4: selección aleatoria diversificada O(cap) sin barajar todo `free_list`.
            _ => {
                let use_eq = self.rng.gen_range(4) != 0;
                let max_draws = cap.saturating_mul(4).min(free_list.len().saturating_mul(2));
                for _ in 0..max_draws {
                    if freed.len() >= cap {
                        break;
                    }
                    let v = free_list[self.rng.gen_range(free_list.len())];
                    self.add_var_with_closure(v, stamp, root_free, best, dual_cert, &mut freed, cap, use_eq);
                }
            }
        }

        // Completar solo si el vecindario quedó vacío o demasiado pequeño (nunca contaminar clústeres quirúrgicos).
        let min_fill = if keep_surgical { 0 } else { (cap / 2).max(8).min(cap) };
        if freed.len() < min_fill && !free_list.is_empty() {
            let max_draws = cap.saturating_mul(4);
            for _ in 0..max_draws {
                if freed.len() >= min_fill {
                    break;
                }
                let v = free_list[self.rng.gen_range(free_list.len())];
                if root_free[v] && self.var_stamp[v] != stamp {
                    self.var_stamp[v] = stamp;
                    freed.push(v);
                }
            }
        }
        freed
    }

    /// Construye la restricción de mejora de objetivo proyectada sobre `freed`:
    /// `sum_{v in freed} obj_coeff[v] * (best[v+1] - x_v) >= (best_cost - target_cost) + 1`.
    fn build_projected_obj_cut(
        &self,
        freed: &[usize],
        best: &[bool],
        best_cost: i128,
        target_cost: i128,
    ) -> Option<(Vec<(u128, u32)>, u128)> {
        let mut rhs = best_cost.checked_sub(target_cost)?.checked_add(1)?;
        let mut terms: Vec<(u128, u32)> = Vec::with_capacity(freed.len());
        for (lv, &v) in freed.iter().enumerate() {
            let c = self.obj_coeff[v];
            if c == 0 {
                continue;
            }
            let b_val = best[v + 1];
            let mag = c.unsigned_abs();
            if c > 0 {
                let lit = ((lv as u32) << 1) | 1; // ~x_lv
                if !b_val {
                    rhs = rhs.checked_add(c)?;
                }
                terms.push((mag, lit));
            } else {
                let lit = (lv as u32) << 1; // x_lv
                if b_val {
                    rhs = rhs.checked_add(i128::try_from(mag).ok()?)?;
                }
                terms.push((mag, lit));
            }
        }
        if rhs <= 0 {
            return Some((Vec::new(), 0));
        }
        let deg = rhs as u128;
        for (w, _) in &mut terms {
            if *w > deg {
                *w = deg;
            }
        }
        terms.sort_unstable_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
        Some((terms, deg))
    }

    /// Proyecta el corte dual exacto `cert` para `target_cost` sobre las variables `freed` en `O(K)`
    /// usando la contribución fija cacheada `dual_ref_fixed_sum` (con respaldo exacto `O(N)` si hubo desbordamiento).
    /// Devuelve `Err(())` si demuestra instantáneamente que el vecindario no puede mejorar `target_cost`.
    fn build_projected_dual_cut(
        &self,
        cert: &DualCertificate,
        freed: &[usize],
        best: &[bool],
        target_cost: i128,
    ) -> Result<Option<(Vec<(u128, u32)>, u128)>, ()> {
        let Ok(denom_i) = i128::try_from(cert.denom) else {
            return Ok(None);
        };
        let Some(d_target) = target_cost.checked_sub(1).and_then(|t| denom_i.checked_mul(t)) else {
            return Ok(None);
        };
        let Some(mut rem_deg) = cert.rhs_base.checked_sub(d_target) else {
            return Ok(None);
        };
        let mut terms: Vec<(u128, u32)> = Vec::with_capacity(freed.len());
        let mut max_sum: u128 = 0;

        if let Some(total_ref) = self.dual_ref_fixed_sum {
            let mut freed_ref_sum: i128 = 0;
            for (lv, &v) in freed.iter().enumerate() {
                let rc = cert.reduced_costs[v];
                if rc == 0 {
                    continue;
                }
                let (w, pos) = if rc > 0 { (rc as u128, false) } else { (rc.unsigned_abs(), true) };
                if best[v + 1] == pos {
                    let Some(wi) = i128::try_from(w).ok().and_then(|wi| freed_ref_sum.checked_add(wi)) else {
                        return Ok(None);
                    };
                    freed_ref_sum = wi;
                }
                let sub_lit = ((lv as u32) << 1) | u32::from(!pos);
                terms.push((w, sub_lit));
                max_sum = max_sum.saturating_add(w);
            }
            let Some(outside_fixed) = total_ref.checked_sub(freed_ref_sum) else {
                return Ok(None);
            };
            let Some(next) = rem_deg.checked_sub(outside_fixed) else {
                return Ok(None);
            };
            rem_deg = next;
        } else {
            for (v, &rc) in cert.reduced_costs.iter().enumerate() {
                if rc == 0 {
                    continue;
                }
                let (w, pos) = if rc > 0 { (rc as u128, false) } else { (rc.unsigned_abs(), true) };
                let lv = self.var_to_local[v];
                if lv == usize::MAX {
                    if best[v + 1] == pos {
                        let Some(next) = rem_deg.checked_sub(w as i128) else {
                            return Ok(None);
                        };
                        rem_deg = next;
                    }
                } else {
                    let sub_lit = ((lv as u32) << 1) | u32::from(!pos);
                    terms.push((w, sub_lit));
                    max_sum = max_sum.saturating_add(w);
                }
            }
        }
        if rem_deg <= 0 {
            return Ok(None);
        }
        let mut deg = rem_deg as u128;
        if max_sum < deg {
            return Err(());
        }
        if !terms.is_empty() {
            let mut g = terms[0].0;
            for &(w, _) in &terms[1..] {
                g = gcd_u128(g, w);
                if g == 1 {
                    break;
                }
            }
            if g > 1 {
                for (w, _) in &mut terms {
                    *w /= g;
                }
                deg = ceil_div(deg, g);
            }
        }
        for (w, _) in &mut terms {
            if *w > deg {
                *w = deg;
            }
        }
        if deg > COEFF_SOFT_CAP {
            let div = ceil_div(deg, COEFF_SOFT_CAP);
            for (w, _) in &mut terms {
                *w = ceil_div(*w, div);
            }
            deg = ceil_div(deg, div);
            for (w, _) in &mut terms {
                if *w > deg {
                    *w = deg;
                }
            }
        }
        terms.sort_unstable_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
        Ok(Some((terms, deg)))
    }

    /// Pulido voraz rápido 1-flip sobre el modelo completo tras una mejora de LNS,
    /// actualizando márgenes incrementalmente cuando `changed_from_ref` está disponible y
    /// filtrando factibilidad antes de ordenar para evitar ordenaciones `O(N log N)`.
    #[allow(clippy::too_many_arguments)]
    fn polish_full_model(
        &self,
        problem: &Problem,
        solver: &CpSolver,
        obj_terms: &[(i64, i32)],
        root_free: &[bool],
        ref_and_freed: Option<(&[bool], &[usize])>,
        mut model: Vec<bool>,
        mut cost: i128,
    ) -> (Vec<bool>, i128) {
        let mut margins = if let Some((ref_model, freed)) = ref_and_freed {
            let mut m = self.margins.clone();
            for &v in freed {
                if model[v + 1] != ref_model[v + 1] {
                    let old_lit = ((v as u32) << 1) | u32::from(!ref_model[v + 1]);
                    let new_lit = old_lit ^ 1;
                    for &(cid, w) in &self.orig_lit_occ[old_lit as usize] {
                        m[cid] = m[cid].saturating_sub(w as i128);
                    }
                    for &(cid, w) in &self.orig_lit_occ[new_lit as usize] {
                        m[cid] = m[cid].saturating_add(w as i128);
                    }
                }
            }
            if m.iter().any(|&v| v < 0) {
                return (model, cost);
            }
            m
        } else {
            let mut m = vec![0i128; self.orig_count];
            for cid in 0..self.orig_count {
                let c = &solver.constraints[cid];
                let mut lhs: i128 = 0;
                for &(w, lit) in &c.terms {
                    let v = (lit >> 1) as usize;
                    if model[v + 1] == (lit & 1 == 0) {
                        lhs = lhs.saturating_add(w as i128);
                    }
                }
                m[cid] = lhs.saturating_sub(c.degree as i128);
                if m[cid] < 0 {
                    return (model, cost);
                }
            }
            m
        };

        let mut improved_any = false;
        // Filtrar primero por factibilidad 1-flip usando `orig_lit_occ` (típ. solo 0..15 pasan).
        let mut cands: Vec<(u128, usize)> = Vec::new();
        for v in 0..self.vars {
            if !root_free[v] {
                continue;
            }
            let delta = if model[v + 1] { -self.obj_coeff[v] } else { self.obj_coeff[v] };
            if delta >= 0 {
                continue;
            }
            let old_lit = ((v as u32) << 1) | u32::from(!model[v + 1]);
            let mut ok = true;
            for &(cid, w) in &self.orig_lit_occ[old_lit as usize] {
                if margins[cid] < w as i128 {
                    ok = false;
                    break;
                }
            }
            if ok {
                cands.push((delta.unsigned_abs(), v));
            }
        }
        cands.sort_unstable_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
        for (_, v) in cands {
            let old_lit = ((v as u32) << 1) | u32::from(!model[v + 1]);
            let mut ok = true;
            for &(cid, w) in &self.orig_lit_occ[old_lit as usize] {
                if margins[cid] < w as i128 {
                    ok = false;
                    break;
                }
            }
            if !ok {
                continue;
            }
            let new_lit = old_lit ^ 1;
            for &(cid, w) in &self.orig_lit_occ[old_lit as usize] {
                margins[cid] -= w as i128;
            }
            for &(cid, w) in &self.orig_lit_occ[new_lit as usize] {
                margins[cid] += w as i128;
            }
            model[v + 1] = !model[v + 1];
            improved_any = true;
        }
        if improved_any && opb::satisfies(problem, &model) {
            let new_cost = opb::evaluate(obj_terms, &model);
            if new_cost < cost {
                cost = new_cost;
            }
        }
        (model, cost)
    }

    /// Resuelve un subproblema compacto de LNS sobre las variables `freed` con un presupuesto
    /// estricto de conflictos en un `CpSolver` completamente aislado (`trace = false`).
    ///
    /// Si `min_hamming > 0`, exige una distancia de Hamming mínima respecto a `ref_model` y
    /// acepta coste `< initial_target` (usado para perturbaciones ruin-and-recreate al estancarse).
    #[allow(clippy::too_many_arguments)]
    fn solve_subproblem(
        &mut self,
        problem: &Problem,
        solver: &CpSolver,
        obj_terms: &[(i64, i32)],
        dual_cert: Option<&DualCertificate>,
        root_free: &[bool],
        freed: &[usize],
        ref_model: &[bool],
        ref_cost: i128,
        initial_target: i128,
        min_hamming: usize,
        conflict_budget: u64,
        stop: Option<&AtomicBool>,
    ) -> LnsSubOutcome {
        let k = freed.len();
        if k == 0 {
            return LnsSubOutcome::Unsat;
        }
        for (lv, &v) in freed.iter().enumerate() {
            self.var_to_local[v] = lv;
        }

        // Filtro rápido O(K) con el corte dual antes de construir el sub-solver.
        let dual_proj = if let Some(cert) = dual_cert {
            match self.build_projected_dual_cut(cert, freed, ref_model, initial_target) {
                Ok(cut) => cut,
                Err(()) => {
                    for &v in freed {
                        self.var_to_local[v] = usize::MAX;
                    }
                    return LnsSubOutcome::Unsat;
                }
            }
        } else {
            None
        };

        let mut sub = CpSolver::new(k, false);
        let lp = dual_cert.and_then(|c| c.primal_lp.as_deref());
        let use_dual_phase = min_hamming == 0 && dual_cert.is_some() && self.rng.gen_range(3) != 0;
        let rc_scale = dual_cert.map_or(1.0, |c| (c.denom as f64).max(1.0));
        for (lv, &v) in freed.iter().enumerate() {
            let want_true = if min_hamming > 0 {
                if self.rng.gen_range(5) < 2 { !ref_model[v + 1] } else { ref_model[v + 1] }
            } else if self.is_cover_like && self.obj_coeff[v] > 0 {
                // En cobertura, intentar primero desactivar conjuntos (false) salvo fuerte soporte LP.
                if let Some(x) = lp {
                    x[v] > 0.72 && self.rng.gen_range(3) == 0
                } else {
                    false
                }
            } else if use_dual_phase {
                let base = if let Some(x) = lp {
                    if x[v] > 0.55 {
                        true
                    } else if x[v] < 0.45 {
                        false
                    } else {
                        self.obj_coeff[v] < 0
                    }
                } else {
                    let rc = dual_cert.unwrap().reduced_costs[v];
                    if rc < 0 {
                        true
                    } else if rc > 0 {
                        false
                    } else if self.rng.gen_range(2) == 0 {
                        !ref_model[v + 1]
                    } else {
                        ref_model[v + 1]
                    }
                };
                if self.rng.gen_range(10) == 0 { !base } else { base }
            } else {
                let fav = self.obj_coeff[v] < 0;
                if self.rng.gen_range(4) == 0 { fav } else { ref_model[v + 1] }
            };
            sub.phases[lv] = u8::from(!want_true);
            let prio = if let Some(x) = lp {
                // Priorizar variables fraccionales LP (`x_v ~ 0.5`) y discrepancias con `ref_model`.
                let frac = 1.0 - (2.0 * x[v] - 1.0).abs();
                let disc = (x[v] - if ref_model[v + 1] { 1.0 } else { 0.0 }).abs();
                0.5 + 1.5 * frac + disc
            } else if let Some(cert) = dual_cert {
                let norm_rc = (cert.reduced_costs[v].unsigned_abs() as f64) / rc_scale;
                1.0 / (1.0 + norm_rc)
            } else {
                (self.obj_coeff[v].unsigned_abs() as f64).ln_1p() + 1.0
            };
            sub.scores[lv] = prio * (0.5 + self.rng.next_f64());
        }

        // Proyección O(K * avg_deg) aprovechando `self.margins` exactos de `ref_model`:
        // `rem_deg = lhs_freed(ref_model) - margins[cid]`, evitando escanear filas densas completas.
        let pm = self.next_proj_mark();
        self.proj_touched.clear();
        for (lv, &v) in freed.iter().enumerate() {
            let rv = ref_model[v + 1];
            let terms_v = &self.orig_var_terms[v];
            for &(cid, w, lit) in terms_v {
                if self.proj_mark[cid] != pm {
                    self.proj_mark[cid] = pm;
                    self.proj_touched.push(cid);
                    self.proj_lhs_freed[cid] = 0;
                    self.proj_terms[cid].clear();
                }
                let sub_lit = ((lv as u32) << 1) | (lit & 1);
                self.proj_terms[cid].push((w, sub_lit));
                if rv == (lit & 1 == 0) {
                    self.proj_lhs_freed[cid] = self.proj_lhs_freed[cid].saturating_add(w as i128);
                }
            }
        }

        let mut infeasible = false;
        let touched_len = self.proj_touched.len();
        for ti in 0..touched_len {
            let cid = self.proj_touched[ti];
            let (rem_deg, mut sub_terms, max_sum) = if !self.margin_overflowed[cid]
                && self.proj_lhs_freed[cid] < i128::MAX / 2
            {
                let rd = self.proj_lhs_freed[cid].saturating_sub(self.margins[cid]);
                if rd <= 0 {
                    continue;
                }
                let mut ms: u128 = 0;
                for &(w, _) in &self.proj_terms[cid] {
                    ms = ms.saturating_add(w);
                }
                (rd, std::mem::take(&mut self.proj_terms[cid]), ms)
            } else {
                // Respaldo exacto si la fila tuvo desbordamiento `i128`.
                let c = &solver.constraints[cid];
                let mut rd = c.degree as i128;
                let mut st: Vec<(u128, u32)> = Vec::new();
                let mut ms: u128 = 0;
                for &(w, lit) in &c.terms {
                    let u = (lit >> 1) as usize;
                    let lv = self.var_to_local[u];
                    if lv == usize::MAX {
                        if ref_model[u + 1] == (lit & 1 == 0) {
                            rd -= w as i128;
                        }
                    } else {
                        st.push((w, ((lv as u32) << 1) | (lit & 1)));
                        ms = ms.saturating_add(w);
                    }
                }
                if rd <= 0 {
                    continue;
                }
                (rd, st, ms)
            };
            let deg = rem_deg as u128;
            if max_sum < deg {
                infeasible = true;
                break;
            }
            for (w, _) in &mut sub_terms {
                if *w > deg {
                    *w = deg;
                }
            }
            if sub_terms.len() > 1 {
                sub_terms.sort_unstable_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
            }
            if sub.add_constraint(sub_terms, deg, 0, false, 1).is_some() {
                infeasible = true;
                break;
            }
        }

        if !infeasible {
            if let Some((obj_terms_sub, obj_deg)) =
                self.build_projected_obj_cut(freed, ref_model, ref_cost, initial_target)
            {
                if obj_deg > 0 && sub.add_constraint(obj_terms_sub, obj_deg, 0, false, 1).is_some() {
                    infeasible = true;
                }
            }
        }
        if !infeasible {
            if let Some((d_terms, d_deg)) = dual_proj {
                if d_deg > 0 && sub.add_constraint(d_terms, d_deg, 0, false, 1).is_some() {
                    infeasible = true;
                }
            }
        }
        if !infeasible && min_hamming > 0 {
            let h_deg = (min_hamming.min(k)) as u128;
            let h_terms: Vec<(u128, u32)> = freed
                .iter()
                .enumerate()
                .map(|(lv, &v)| {
                    let flip_lit = ((lv as u32) << 1) | u32::from(ref_model[v + 1]);
                    (1_u128, flip_lit)
                })
                .collect();
            if sub.add_constraint(h_terms, h_deg, 0, false, 1).is_some() {
                infeasible = true;
            }
        }

        if infeasible || sub.propagate().is_some() {
            for &v in freed {
                self.var_to_local[v] = usize::MAX;
            }
            return LnsSubOutcome::Unsat;
        }

        let mut cur_budget = conflict_budget;
        let max_ext_budget = conflict_budget.saturating_mul(2);
        let mut sub_best: Option<(Vec<bool>, i128)> = None;
        let mut cur_target = initial_target;
        let mut final_res = SearchResult::BudgetExceeded;

        while sub.stats.conflicts < cur_budget {
            let rem = cur_budget - sub.stats.conflicts;
            match sub.search::<Vec<u8>>(None, stop, Some(rem)) {
                SearchResult::Sat => {
                    let sub_model = sub.extract_model();
                    let mut full = ref_model.to_vec();
                    for (lv, &v) in freed.iter().enumerate() {
                        full[v + 1] = sub_model[lv + 1];
                    }
                    if !opb::satisfies(problem, &full) {
                        break;
                    }
                    let cand_cost = opb::evaluate(obj_terms, &full);
                    if cand_cost >= cur_target {
                        break;
                    }
                    cur_target = cand_cost;
                    sub_best = Some((full, cand_cost));
                    cur_budget = (sub.stats.conflicts + (conflict_budget / 2).max(60)).min(max_ext_budget);
                    sub.backjump(0);
                    let Some((o_terms, o_deg)) =
                        self.build_projected_obj_cut(freed, ref_model, ref_cost, cur_target)
                    else {
                        break;
                    };
                    if o_deg == 0 || sub.add_constraint(o_terms, o_deg, 0, false, 1).is_some() {
                        final_res = SearchResult::Unsat;
                        break;
                    }
                    if let Some(cert) = dual_cert {
                        match self.build_projected_dual_cut(cert, freed, ref_model, cur_target) {
                            Ok(Some((d_terms, d_deg))) if d_deg > 0 => {
                                if sub.add_constraint(d_terms, d_deg, 0, false, 1).is_some() {
                                    final_res = SearchResult::Unsat;
                                    break;
                                }
                            }
                            Err(()) => {
                                final_res = SearchResult::Unsat;
                                break;
                            }
                            _ => {}
                        }
                    }
                    if sub.propagate().is_some() {
                        final_res = SearchResult::Unsat;
                        break;
                    }
                }
                SearchResult::Unsat => {
                    final_res = SearchResult::Unsat;
                    break;
                }
                SearchResult::BudgetExceeded => {
                    final_res = SearchResult::BudgetExceeded;
                    break;
                }
                SearchResult::Stopped => {
                    for &v in freed {
                        self.var_to_local[v] = usize::MAX;
                    }
                    return LnsSubOutcome::Stopped(sub_best);
                }
            }
        }

        for &v in freed {
            self.var_to_local[v] = usize::MAX;
        }

        if let Some((m, c)) = sub_best {
            let (pm, pc) = self.polish_full_model(problem, solver, obj_terms, root_free, Some((ref_model, freed)), m, c);
            return LnsSubOutcome::Improved(pm, pc);
        }
        match final_res {
            SearchResult::Unsat => LnsSubOutcome::Unsat,
            _ => LnsSubOutcome::BudgetExceeded,
        }
    }

    /// Genera una trayectoria inicial alternativa factible (respetando fijaciones de nivel 0)
    /// mediante empaquetado/reparación voraz perturbada deterministamente sobre restricciones originales.
    #[allow(clippy::too_many_arguments)]
    fn randomized_primal_restart(
        &mut self,
        problem: &Problem,
        solver: &CpSolver,
        obj_terms: &[(i64, i32)],
        dual_cert: Option<&DualCertificate>,
        free_list: &[usize],
        root_free: &[bool],
        best: &(Vec<bool>, i128),
        stop: Option<&AtomicBool>,
    ) -> Option<(Vec<bool>, i128)> {
        let mut assign = vec![false; self.vars];
        for v in 0..self.vars {
            if !root_free[v] {
                assign[v] = solver.vals[v << 1] == 1;
            } else {
                // Arranque seguro (lado opuesto al objetivo) para empaquetado/cobertura diversificado.
                assign[v] = self.obj_coeff[v] >= 0;
            }
        }
        let mut margins = vec![0i128; self.orig_count];
        let mut violated = 0usize;
        for cid in 0..self.orig_count {
            let c = &solver.constraints[cid];
            let mut lhs: i128 = 0;
            for &(w, lit) in &c.terms {
                let v = (lit >> 1) as usize;
                if assign[v] == (lit & 1 == 0) {
                    lhs = lhs.saturating_add(w as i128);
                }
            }
            let m = lhs.saturating_sub(c.degree as i128);
            if m < 0 {
                violated += 1;
            }
            margins[cid] = m;
        }

        // Si el arranque seguro viola restricciones (ej. igualdades `= 1`), partir de `best`
        // perturbando un 20%-30% de variables libres y reparar.
        if violated > 0 {
            for v in 0..self.vars {
                assign[v] = best.0[v + 1];
            }
            let mut pool = free_list.to_vec();
            self.rng.shuffle(&mut pool);
            let ruin_n = ((free_list.len() * (15 + (self.kick_count % 3) * 5)) / 100).clamp(4, 80);
            for &v in pool.iter().take(ruin_n) {
                assign[v] = !assign[v];
            }
            violated = 0;
            for cid in 0..self.orig_count {
                let c = &solver.constraints[cid];
                let mut lhs: i128 = 0;
                for &(w, lit) in &c.terms {
                    let v = (lit >> 1) as usize;
                    if assign[v] == (lit & 1 == 0) {
                        lhs = lhs.saturating_add(w as i128);
                    }
                }
                let m = lhs.saturating_sub(c.degree as i128);
                if m < 0 {
                    violated += 1;
                }
                margins[cid] = m;
            }
            // Reparación voraz acotada sobre `0..orig_count`.
            let max_steps = (self.vars * 2).clamp(64, 600);
            let mut flips = vec![0u32; self.vars];
            for step in 0..max_steps {
                if violated == 0 {
                    break;
                }
                if step & 31 == 0 && stop.is_some_and(|s| s.load(Ordering::Acquire)) {
                    return None;
                }
                let Some((tcid, _)) = margins.iter().enumerate().filter(|&(_, &m)| m < 0).min_by_key(|&(_, &m)| m) else {
                    break;
                };
                let mut best_v: Option<usize> = None;
                let mut best_s = f64::NEG_INFINITY;
                for &(_, lit) in &solver.constraints[tcid].terms {
                    let v = (lit >> 1) as usize;
                    if !root_free[v] || assign[v] == (lit & 1 == 0) {
                        continue;
                    }
                    let old_lit = ((v as u32) << 1) | u32::from(!assign[v]);
                    let new_lit = old_lit ^ 1;
                    let mut gain = 0.0_f64;
                    for &(cid, w) in &solver.occ[new_lit as usize] {
                        if cid < self.orig_count && margins[cid] < 0 {
                            gain += (w as f64).min((-margins[cid]) as f64);
                        }
                    }
                    for &(cid, w) in &solver.occ[old_lit as usize] {
                        if cid < self.orig_count {
                            let next = margins[cid].saturating_sub(w as i128);
                            if next < 0 {
                                let prev_def = if margins[cid] < 0 { (-margins[cid]) as f64 } else { 0.0 };
                                gain -= (-next) as f64 - prev_def;
                            }
                        }
                    }
                    if gain <= 0.0 {
                        continue;
                    }
                    let delta = if assign[v] { -self.obj_coeff[v] } else { self.obj_coeff[v] };
                    let pen = (delta.max(0) as f64) + 1.0;
                    let tabu = 1.0 + 0.6 * f64::from(flips[v]);
                    let s = (gain / (pen * tabu)) * (0.6 + 0.8 * self.rng.next_f64());
                    if s > best_s {
                        best_s = s;
                        best_v = Some(v);
                    }
                }
                let Some(v) = best_v else {
                    break;
                };
                let old_lit = ((v as u32) << 1) | u32::from(!assign[v]);
                let new_lit = old_lit ^ 1;
                for &(cid, w) in &solver.occ[old_lit as usize] {
                    if cid < self.orig_count {
                        let prev = margins[cid];
                        let next = prev.saturating_sub(w as i128);
                        if prev >= 0 && next < 0 {
                            violated += 1;
                        }
                        margins[cid] = next;
                    }
                }
                for &(cid, w) in &solver.occ[new_lit as usize] {
                    if cid < self.orig_count {
                        let prev = margins[cid];
                        let next = prev.saturating_add(w as i128);
                        if prev < 0 && next >= 0 {
                            violated -= 1;
                        }
                        margins[cid] = next;
                    }
                }
                assign[v] = !assign[v];
                flips[v] = flips[v].saturating_add(1);
            }
            if violated > 0 {
                return None;
            }
        } else {
            // Arranque seguro factible: ordenar por ratio/signo dual fuertemente perturbado y empaquetar.
            let mut order: Vec<(f64, usize)> = Vec::with_capacity(free_list.len());
            for &v in free_list {
                let gain = self.obj_coeff[v].unsigned_abs() as f64;
                let fav = self.obj_coeff[v] < 0;
                let lost_lit = ((v as u32) << 1) | u32::from(fav);
                let mut usage = 0.0_f64;
                for &(cid, w) in &solver.occ[lost_lit as usize] {
                    if cid < self.orig_count {
                        usage += (w as f64) / (margins[cid].max(1) as f64);
                    }
                }
                let ratio = if gain <= 0.0 {
                    0.0
                } else if usage <= 0.0 {
                    1e9
                } else {
                    gain / usage
                };
                let dual_boost = match dual_cert {
                    Some(cert) => {
                        let rc = cert.reduced_costs[v];
                        if (rc < 0 && fav) || (rc > 0 && !fav) { 1.4 } else { 0.7 }
                    }
                    None => 1.0,
                };
                // Ruido amplio para abrir cuencas genuinamente distintas en cada reinicio.
                let noise = 0.35 + 1.3 * self.rng.next_f64();
                order.push((ratio * dual_boost * noise, v));
            }
            order.sort_unstable_by(|a, b| b.0.total_cmp(&a.0).then_with(|| a.1.cmp(&b.1)));

            // Dos pasadas: la primera omite aleatoriamente ~18% de candidatos para diversificar el núcleo.
            for pass in 0..2 {
                for &(_, v) in &order {
                    if pass == 0 && self.rng.gen_range(6) == 0 {
                        continue;
                    }
                    let delta = if assign[v] { -self.obj_coeff[v] } else { self.obj_coeff[v] };
                    if delta >= 0 {
                        continue;
                    }
                    let old_lit = ((v as u32) << 1) | u32::from(!assign[v]);
                    let mut ok = true;
                    for &(cid, w) in &solver.occ[old_lit as usize] {
                        if cid < self.orig_count && margins[cid] < w as i128 {
                            ok = false;
                            break;
                        }
                    }
                    if !ok {
                        continue;
                    }
                    let new_lit = old_lit ^ 1;
                    for &(cid, w) in &solver.occ[old_lit as usize] {
                        if cid < self.orig_count {
                            margins[cid] -= w as i128;
                        }
                    }
                    for &(cid, w) in &solver.occ[new_lit as usize] {
                        if cid < self.orig_count {
                            margins[cid] += w as i128;
                        }
                    }
                    assign[v] = !assign[v];
                }
            }
        }

        let mut model = vec![false; self.vars + 1];
        model[1..=self.vars].copy_from_slice(&assign);
        if !opb::satisfies(problem, &model) {
            return None;
        }
        let cost = opb::evaluate(obj_terms, &model);
        // Pulido rápido 1-flip sobre el reinicio antes de empezar LNS.
        let (pm, pc) = self.polish_full_model(problem, solver, obj_terms, root_free, None, model, cost);
        if opb::satisfies(problem, &pm) {
            Some((pm, pc))
        } else {
            None
        }
    }

    /// Intenta abrir una cuenca nueva tras estancamiento: alterna reinicio primal perturbado
    /// y kick exacto por distancia de Hamming, exigiendo proximidad a `best.1` para no
    /// desperdiciar iteraciones en cuencas muy alejadas del incumbente global.
    #[allow(clippy::too_many_arguments)]
    fn try_kick_basin(
        &mut self,
        problem: &Problem,
        solver: &CpSolver,
        obj_terms: &[(i64, i32)],
        dual_cert: Option<&DualCertificate>,
        free_list: &[usize],
        root_free: &[bool],
        best: &(Vec<bool>, i128),
        min_k: usize,
        max_k: usize,
        stop: Option<&AtomicBool>,
    ) -> (Option<(Vec<bool>, i128)>, bool) {
        self.kick_count += 1;

        let gap = dual_cert.map_or(0, |c| best.1.saturating_sub(c.lower_bound).max(0));
        let pct_tol = (best.1.unsigned_abs() / 65).max(3) as i128;
        let base_tol = if gap > 0 {
            (gap / 2).max(4).min(pct_tol.max(12))
        } else {
            pct_tol.max(8)
        };
        let mult = 1 + ((self.kick_count / 3) % 2) as i128;
        let tol = base_tol.saturating_mul(mult).min(pct_tol.saturating_mul(2).max(24));

        // En 1 de cada 2 escapes (solo si no es cobertura enorme donde Chvátal domina), probar reinicio primal.
        if self.kick_count % 2 == 1 && !self.is_cover_like {
            if let Some((m, c)) = self.randomized_primal_restart(
                problem, solver, obj_terms, dual_cert, free_list, root_free, best, stop,
            ) {
                if c < best.1 {
                    return (Some((m, c)), false);
                }
                // Solo aceptar la cuenca de trabajo si su coste está realmente cerca de `best.1`.
                if c <= best.1.saturating_add(tol) {
                    let diff = (0..self.vars).filter(|&v| root_free[v] && m[v + 1] != best.0[v + 1]).count();
                    if diff >= 3 {
                        self.work = Some((m, c));
                        self.work_version = self.work_version.wrapping_add(1);
                        self.work_iters_left = 18;
                        self.work_stagnant = 0;
                        self.sub_conflict_budget = 250;
                        self.var_tries.fill(0);
                        return (None, false);
                    }
                }
            }
        }

        let target_k = ((self.cur_k * 1.35).round() as usize).clamp(min_k, max_k);
        let strategy = self.kick_count % 5;
        let freed = self.select_neighborhood(
            strategy, solver, free_list, root_free, &best.0, dual_cert, target_k, max_k,
        );
        let d_min = (freed.len() / 4).clamp(4, 14);
        let kick_target = best.1.saturating_add(tol).saturating_add(1);

        match self.solve_subproblem(
            problem, solver, obj_terms, dual_cert, root_free, &freed,
            &best.0, best.1, kick_target, d_min, 280, stop,
        ) {
            LnsSubOutcome::Improved(m, c) => {
                if opb::satisfies(problem, &m) {
                    if c < best.1 {
                        return (Some((m, c)), false);
                    }
                    if c <= best.1.saturating_add(tol) {
                        self.work = Some((m, c));
                        self.work_version = self.work_version.wrapping_add(1);
                        self.work_iters_left = 18;
                        self.work_stagnant = 0;
                        self.sub_conflict_budget = 250;
                        self.var_tries.fill(0);
                    }
                }
                (None, false)
            }
            LnsSubOutcome::Stopped(partial) => {
                let glob = partial.filter(|(m, c)| *c < best.1 && opb::satisfies(problem, m));
                (glob, true)
            }
            LnsSubOutcome::Unsat | LnsSubOutcome::BudgetExceeded => (None, false),
        }
    }

    /// Ejecuta una ráfaga de iteraciones LNS. Devuelve `(mejor_solucion_global_si_mejoro, detenido)`.
    #[allow(clippy::too_many_arguments)]
    fn run_burst(
        &mut self,
        problem: &Problem,
        solver: &CpSolver,
        obj_terms: &[(i64, i32)],
        dual_cert: Option<&DualCertificate>,
        best: &(Vec<bool>, i128),
        max_iters: usize,
        stop: Option<&AtomicBool>,
    ) -> (Option<(Vec<bool>, i128)>, bool) {
        let mut root_free = vec![false; self.vars];
        let mut free_list: Vec<usize> = Vec::with_capacity(self.vars);
        for v in 0..self.vars {
            let fixed_root = solver.vals[v << 1] != 0 && solver.levels[v] == 0;
            if !fixed_root {
                root_free[v] = true;
                free_list.push(v);
            }
        }
        let n_free = free_list.len();
        if n_free < 20 {
            return (None, false);
        }

        let (min_k, max_k, init_k) = self.neighborhood_bounds(n_free);
        if !self.k_initialized {
            self.cur_k = init_k;
            self.k_initialized = true;
        } else {
            self.cur_k = self.cur_k.clamp(min_k as f64, max_k as f64);
        }
        // Asegurar que cualquier `work` heredado respeta las fijaciones nuevas en nivel 0.
        if let Some((wm, _)) = &self.work {
            let compatible = (0..self.vars).all(|v| {
                let fixed_root = solver.vals[v << 1] != 0 && solver.levels[v] == 0;
                !fixed_root || wm[v + 1] == (solver.vals[v << 1] == 1)
            });
            if !compatible {
                self.work = None;
                self.work_iters_left = 0;
            }
        }

        for _ in 0..max_iters {
            if stop.is_some_and(|s| s.load(Ordering::Acquire)) {
                return (None, true);
            }

            // Si estamos estancados alrededor de `best`, lanzar una perturbación ruin-and-recreate
            // para abrir una cuenca nueva sin perder jamás el incumbente global `best`.
            if self.work.is_none() && self.stagnant_iters >= 28 && self.stagnant_iters % 24 == 0 {
                self.refresh_margins(solver, &best.0, dual_cert, self.work_version);
                let (direct_win, halted) = self.try_kick_basin(
                    problem, solver, obj_terms, dual_cert, &free_list, &root_free, best, min_k, max_k, stop,
                );
                if direct_win.is_some() || halted {
                    if direct_win.is_some() {
                        self.iters_run += 1;
                        self.improved_global += 1;
                        self.work = None;
                        self.work_iters_left = 0;
                        self.stagnant_iters = 0;
                        self.sub_conflict_budget = 250;
                        self.work_version = self.work_version.wrapping_add(1);
                    }
                    return (direct_win, halted);
                }
            }

            let in_work = self.work.is_some();
            let (ref_model_owned, ref_cost) = match &self.work {
                Some((m, c)) => (m.clone(), *c),
                None => (best.0.clone(), best.1),
            };
            self.refresh_margins(solver, &ref_model_owned, dual_cert, self.work_version);
            let target_k = (self.cur_k.round() as usize).clamp(min_k, max_k);
            let strategy = self.pick_strategy();
            let freed = self.select_neighborhood(
                strategy, solver, &free_list, &root_free, &ref_model_owned, dual_cert, target_k, max_k,
            );
            let budget = self.sub_conflict_budget;
            self.iters_run += 1;
            match self.solve_subproblem(
                problem, solver, obj_terms, dual_cert, &root_free, &freed,
                &ref_model_owned, ref_cost, ref_cost, 0, budget, stop,
            ) {
                LnsSubOutcome::Improved(m, c) => {
                    if c < ref_cost && opb::satisfies(problem, &m) {
                        for t in &mut self.var_tries {
                            *t /= 2;
                        }
                        for score in &mut self.strategy_score {
                            *score = (*score * 0.90).max(1.0);
                        }
                        self.strategy_score[strategy] = (self.strategy_score[strategy] + 2.5).min(12.0);
                        self.sub_conflict_budget = 250;
                        if c < best.1 {
                            self.improved_global += 1;
                            self.work = None;
                            self.work_iters_left = 0;
                            self.stagnant_iters = 0;
                            self.work_version = self.work_version.wrapping_add(1);
                            return (Some((m, c)), false);
                        }
                        self.work = Some((m, c));
                        self.work_version = self.work_version.wrapping_add(1);
                        self.work_stagnant = 0;
                        self.work_iters_left = (self.work_iters_left + 6).min(24);
                    }
                }
                LnsSubOutcome::Unsat => {
                    self.sub_unsat += 1;
                    self.stagnant_iters += 1;
                    self.strategy_score[strategy] = (self.strategy_score[strategy] * 0.90).max(1.0);
                    for &v in &freed {
                        self.var_tries[v] = self.var_tries[v].saturating_add(1);
                    }
                    // Vecindario demasiado pequeño (óptimo local demostrado rápido): CRECER `cur_k`.
                    self.cur_k = (self.cur_k * 1.22 + 2.0).min(max_k as f64);
                    if self.stagnant_iters % 8 == 0 && self.cur_k >= (max_k as f64) - 1.0 {
                        self.cur_k = ((min_k + max_k) as f64) * 0.5;
                    }
                    if in_work {
                        self.work_stagnant += 1;
                        self.work_iters_left = self.work_iters_left.saturating_sub(1);
                        if self.work_iters_left == 0 || self.work_stagnant >= 6 {
                            self.work = None;
                            self.work_stagnant = 0;
                            self.work_version = self.work_version.wrapping_add(1);
                        }
                    }
                }
                LnsSubOutcome::BudgetExceeded => {
                    self.sub_budget += 1;
                    self.stagnant_iters += 1;
                    self.strategy_score[strategy] = (self.strategy_score[strategy] * 0.92).max(1.0);
                    for &v in &freed {
                        self.var_tries[v] = self.var_tries[v].saturating_add(1);
                    }
                    // Subproblema demasiado difícil (agotó conflictos): ENCOGER `cur_k` hacia zona tratable.
                    self.cur_k = (self.cur_k * 0.80).max(min_k as f64);
                    if self.cur_k <= (min_k as f64) + 3.0 && self.stagnant_iters % 4 == 0 {
                        self.sub_conflict_budget = if self.sub_conflict_budget < 750 {
                            (self.sub_conflict_budget.saturating_mul(3) / 2).min(750)
                        } else {
                            250
                        };
                    }
                    if in_work {
                        self.work_stagnant += 1;
                        self.work_iters_left = self.work_iters_left.saturating_sub(1);
                        if self.work_iters_left == 0 || self.work_stagnant >= 6 {
                            self.work = None;
                            self.work_stagnant = 0;
                            self.work_version = self.work_version.wrapping_add(1);
                        }
                    }
                }
                LnsSubOutcome::Stopped(partial) => {
                    let glob = partial.filter(|(m, c)| *c < best.1 && opb::satisfies(problem, m));
                    if glob.is_some() {
                        self.improved_global += 1;
                    }
                    return (glob, true);
                }
            }
        }
        (None, false)
    }
}

/// Registra en el solver principal (nivel 0) una solución incumbente ya comprobada,
/// emitiendo `soli` y el corte dual certificado si procede.
/// Devuelve `true` si se demostró contradicción global (óptimo certificado).
fn accept_incumbent<W: Write>(
    solver: &mut CpSolver,
    neg_obj: &[(i64, i32)],
    dual_cert: Option<&DualCertificate>,
    model: &[bool],
    cost: i128,
    mut proof: Option<&mut OpbProofWriter<W>>,
    on_improved: &mut Option<&mut dyn FnMut(i128)>,
) -> (bool, u64) {
    let vars = solver.vars;
    let Some(target_deg) = cost.checked_sub(1).and_then(i128::checked_neg) else {
        return (false, 0);
    };
    if let Some(cb) = on_improved.as_deref_mut() {
        cb(cost);
    }
    for v in 0..vars {
        solver.phases[v] = u8::from(!model[v + 1]);
    }
    solver.backjump(0);
    let soli_id = if let Some(log) = proof.as_deref_mut() {
        log.emit_soli(model, vars)
    } else {
        0
    };
    let (terms, deg, needs_sat) = normalize_raw(neg_obj, target_deg, vars);
    let pid = if let Some(log) = proof.as_deref_mut() {
        if needs_sat && deg > 0 {
            log.emit_pol(&[PolOp::Id(soli_id), PolOp::Sat], &[])
        } else {
            soli_id
        }
    } else {
        0
    };
    if deg > 0 {
        if let Some(confl) = solver.add_constraint(terms, deg, pid, false, 1) {
            if solver.analyze_and_learn(confl, proof.as_deref_mut()).is_none() {
                return (true, soli_id);
            }
        }
        if let Some(confl) = solver.propagate() {
            if solver.analyze_and_learn(confl, proof.as_deref_mut()).is_none() {
                return (true, soli_id);
            }
        }
    }
    if let Some(cert) = dual_cert {
        if inject_dual_cut(solver, cert, cost, soli_id, proof) {
            return (true, soli_id);
        }
    }
    (false, soli_id)
}

/// Resuelve una sonda de factibilidad OPB con límite estricto de conflictos y rastreo del
/// DAG de derivación: en caso `UNSAT`, devuelve el subconjunto exacto (1-based) de restricciones
/// originales usadas para derivar la contradicción.
pub fn solve_opb_unsat_core_probe(
    problem: &Problem,
    stop: Option<&AtomicBool>,
    conflict_limit: Option<u64>,
) -> OpbCoreProbe {
    let vars = problem.variables as usize;
    let mut solver = CpSolver::new(vars, false);
    solver.track_deps = true;

    let mut orig_input_id: Vec<usize> = Vec::with_capacity(problem.constraints.len());
    let mut initial_conflict: Option<usize> = None;
    for (i, c) in problem.constraints.iter().enumerate() {
        let (terms, deg, _) = normalize_raw(&c.terms, i128::from(c.degree), vars);
        if deg == 0 {
            continue;
        }
        orig_input_id.push(i + 1);
        if let Some(confl) = solver.add_constraint(terms, deg, 0, false, 1) {
            initial_conflict = Some(confl);
            break;
        }
    }
    let orig_count = orig_input_id.len();
    let extract_used = |solver: &CpSolver| -> Vec<usize> {
        let mut visited = vec![false; solver.dep_parents.len()];
        let mut stack: Vec<usize> = solver.final_conflict_deps.clone();
        let mut used_orig: Vec<usize> = Vec::new();
        while let Some(cid) = stack.pop() {
            if cid >= visited.len() || visited[cid] {
                continue;
            }
            visited[cid] = true;
            if cid < orig_count {
                used_orig.push(orig_input_id[cid]);
            } else {
                for &parent in &solver.dep_parents[cid] {
                    if parent < visited.len() && !visited[parent] {
                        stack.push(parent);
                    }
                }
            }
        }
        used_orig.sort_unstable();
        used_orig.dedup();
        used_orig
    };

    if let Some(confl) = initial_conflict {
        solver.analyze_and_learn::<Vec<u8>>(confl, None);
        return OpbCoreProbe::Unsat(extract_used(&solver));
    }
    if let Some(confl) = solver.propagate() {
        solver.analyze_and_learn::<Vec<u8>>(confl, None);
        return OpbCoreProbe::Unsat(extract_used(&solver));
    }
    match solver.search::<Vec<u8>>(None, stop, conflict_limit) {
        SearchResult::Sat => OpbCoreProbe::Sat,
        SearchResult::Unsat => OpbCoreProbe::Unsat(extract_used(&solver)),
        SearchResult::Stopped | SearchResult::BudgetExceeded => OpbCoreProbe::Unknown,
    }
}

/// Resuelve un problema OPB directamente mediante Planos de Corte (sin bit-blasting a CNF),
/// emitiendo opcionalmente una prueba VeriPB 3.0.2 nativa (`veripb --opb`).
pub fn solve_opb<W: Write>(
    problem: &Problem,
    proof: Option<&mut OpbProofWriter<W>>,
    stop: Option<&AtomicBool>,
    on_improved: Option<&mut dyn FnMut(i128)>,
) -> (CpOutcome, CpStats) {
    solve_opb_with_seed(problem, proof, stop, on_improved, DEFAULT_LNS_SEED)
}

/// Variante determinista de [`solve_opb`] con semilla explícita para la búsqueda por vecindarios grandes (LNS).
pub fn solve_opb_with_seed<W: Write>(
    problem: &Problem,
    proof: Option<&mut OpbProofWriter<W>>,
    stop: Option<&AtomicBool>,
    on_improved: Option<&mut dyn FnMut(i128)>,
    seed: u64,
) -> (CpOutcome, CpStats) {
    solve_opb_with_hint(problem, proof, stop, on_improved, seed, &[], &[])
}

/// Variante de [`solve_opb_with_seed`] que acepta literales orientativos (`hint_lits`) para
/// inicializar fases/prioridades y candidatos completos (`hint_candidates`) para evaluar un
/// incumbente inicial factible sin comprometer nunca la corrección ni la prueba VeriPB.
pub fn solve_opb_with_hint<W: Write>(
    problem: &Problem,
    mut proof: Option<&mut OpbProofWriter<W>>,
    stop: Option<&AtomicBool>,
    mut on_improved: Option<&mut dyn FnMut(i128)>,
    seed: u64,
    hint_lits: &[i32],
    hint_candidates: &[Vec<bool>],
) -> (CpOutcome, CpStats) {
    let solve_start = Instant::now();
    let vars = problem.variables as usize;
    let mut solver = CpSolver::new(vars, proof.is_some());
    // Cargar fases iniciales a partir del objetivo si existe (favorece soluciones de bajo coste).
    if let Some(obj) = &problem.objective {
        for &(coeff, lit) in obj {
            let v = lit.unsigned_abs() as usize - 1;
            if v < vars && coeff != 0 {
                // Para minimizar `coeff * lit`, preferir asignar `lit` a falso si `coeff > 0`, verdadero si `coeff < 0`.
                let want_true = (coeff < 0) == (lit > 0);
                solver.phases[v] = u8::from(!want_true);
            }
        }
    }
    // Superponer las fases orientativas del hint y priorizar ligeramente esas variables al decidir.
    for &lit in hint_lits {
        if lit == 0 || lit == i32::MIN {
            continue;
        }
        let v = lit.unsigned_abs() as usize - 1;
        if v < vars {
            solver.phases[v] = u8::from(lit < 0);
            solver.scores[v] += 1.0;
        }
    }
    // Cargar restricciones originales (ID VeriPB = i + 1).
    let mut initial_conflict: Option<usize> = None;
    for (i, c) in problem.constraints.iter().enumerate() {
        let orig_id = i as u64 + 1;
        let (terms, deg, needs_sat) = normalize_raw(&c.terms, i128::from(c.degree), vars);
        if deg == 0 {
            continue;
        }
        let pid = if let Some(log) = proof.as_deref_mut() {
            if needs_sat {
                log.emit_pol(&[PolOp::Id(orig_id), PolOp::Sat], &[])
            } else {
                orig_id
            }
        } else {
            0
        };
        if let Some(confl) = solver.add_constraint(terms, deg, pid, false, 1) {
            initial_conflict = Some(confl);
            break;
        }
    }
    if let Some(confl) = initial_conflict {
        solver.analyze_and_learn(confl, proof.as_deref_mut());
        if let Some(log) = proof.as_deref() {
            solver.stats.proof_lines = log.lines();
        }
        return (CpOutcome::Unsat, solver.stats);
    }
    let orig_count = solver.constraints.len();

    let Some(obj_terms) = &problem.objective else {
        for cand in hint_candidates {
            if cand.len() > vars && opb::satisfies(problem, cand) {
                if let Some(log) = proof.as_deref() {
                    solver.stats.proof_lines = log.lines();
                }
                return (CpOutcome::Sat(cand[..=vars].to_vec()), solver.stats);
            }
        }
        let outcome = match solver.search(proof.as_deref_mut(), stop, None) {
            SearchResult::Sat => CpOutcome::Sat(solver.extract_model()),
            SearchResult::Unsat => CpOutcome::Unsat,
            SearchResult::Stopped | SearchResult::BudgetExceeded => {
                CpOutcome::Stopped { best: None, lower_bound: None }
            }
        };
        if let Some(log) = proof.as_deref() {
            solver.stats.proof_lines = log.lines();
        }
        return (outcome, solver.stats);
    };

    // Optimización directa con mejora iterativa + `soli` en VeriPB 3.0.2 + LNS intercalado.
    let mut best: Option<(Vec<bool>, i128)> = None;
    let neg_obj: Option<Vec<(i64, i32)>> = obj_terms.iter()
        .map(|&(a, l)| a.checked_neg().map(|na| (na, l)))
        .collect();
    let Some(neg_obj) = neg_obj else {
        return (CpOutcome::Stopped { best: None, lower_bound: None }, solver.stats);
    };

    // Propagar asignaciones forzadas en nivel 0 antes de la cota dual y la heurística inicial.
    if let Some(confl) = solver.propagate() {
        solver.analyze_and_learn(confl, proof.as_deref_mut());
        if let Some(log) = proof.as_deref() {
            solver.stats.proof_lines = log.lines();
        }
        return (CpOutcome::Unsat, solver.stats);
    }

    // Evaluar candidatos factibles del hint antes de cualquier heurística: si el hint es factible,
    // el primer incumbente del solver nunca puede tener peor coste que el del hint.
    let mut hint_incumbent: Option<(Vec<bool>, i128)> = None;
    for cand in hint_candidates {
        if cand.len() > vars && opb::satisfies(problem, cand) {
            let cost = opb::evaluate(obj_terms, cand);
            if hint_incumbent.as_ref().is_none_or(|&(_, prev)| cost < prev) {
                hint_incumbent = Some((cand[..=vars].to_vec(), cost));
            }
        }
    }
    let hint_seed = hint_candidates.first().map(Vec::as_slice);

    // Heurística inicial (voraz + Chvátal + hint + búsqueda local acotada) antes de añadir cortes de objetivo.
    let initial_incumbent = find_initial_incumbent(problem, &solver, obj_terms, hint_seed, hint_incumbent, stop);
    let incumbent_ub = initial_incumbent.as_ref().map(|&(_, c)| c);

    // Cota inferior dual válida y certificado entero exacto sobre restricciones originales + nivel 0.
    let (mut best_lb, mut dual_cert, mut dual_refiner) =
        compute_root_lower_bound(&solver, obj_terms, incumbent_ub, stop);
    solver.stats.lower_bound = best_lb;

    // Refinamiento primal guiado por el certificado dual LP (eficiencia subrogada y Chvátal dual CFT).
    let initial_incumbent = if let Some(cert) = dual_cert.as_ref() {
        refine_incumbent_with_dual(problem, &solver, obj_terms, cert, initial_incumbent, stop)
    } else {
        initial_incumbent
    };

    let mut last_soli_id: u64 = 0;
    if let Some((model, cost)) = initial_incumbent {
        if cost.checked_sub(1).and_then(i128::checked_neg).is_some() {
            best = Some((model.clone(), cost));
            let (proved, soli_id) = accept_incumbent(
                &mut solver,
                &neg_obj,
                dual_cert.as_ref(),
                &model,
                cost,
                proof.as_deref_mut(),
                &mut on_improved,
            );
            last_soli_id = soli_id;
            if proved {
                if let Some(log) = proof.as_deref() {
                    solver.stats.proof_lines = log.lines();
                }
                let (m, c) = best.unwrap();
                return (CpOutcome::Optimum { model: m, cost: c }, solver.stats);
            }
        }
    }

    let orig_nnz: usize = solver.constraints[..orig_count].iter().map(|c| c.terms.len()).sum();
    let huge_problem = vars >= 1_000 || orig_nnz >= 10_000;
    let mut lns: Option<LnsEngine> = None;
    let mut bursts_since_dual: usize = 0;
    let mut dual_every: usize = 5;
    let mut global_slice: u64 = if vars >= 4_000 || orig_nnz >= 40_000 {
        16
    } else if huge_problem {
        40
    } else if vars >= 500 || orig_nnz >= 5_000 {
        120
    } else {
        500
    };

    loop {
        let root_free_count = (0..vars)
            .filter(|&v| !(solver.vals[v << 1] != 0 && solver.levels[v] == 0))
            .count();
        let can_lns = best.is_some() && root_free_count >= 24 && best_lb.is_none_or(|lb| best.as_ref().unwrap().1 > lb);
        let slice_limit = can_lns.then_some(global_slice);

        match solver.search(proof.as_deref_mut(), stop, slice_limit) {
            SearchResult::Sat => {
                let model = solver.extract_model();
                debug_assert!(opb::satisfies(problem, &model));
                let cost = opb::evaluate(obj_terms, &model);
                best = Some((model.clone(), cost));
                let (proved, soli_id) = accept_incumbent(
                    &mut solver,
                    &neg_obj,
                    dual_cert.as_ref(),
                    &model,
                    cost,
                    proof.as_deref_mut(),
                    &mut on_improved,
                );
                last_soli_id = soli_id;
                if proved {
                    if let Some(log) = proof.as_deref() {
                        solver.stats.proof_lines = log.lines();
                    }
                    let (m, c) = best.unwrap();
                    return (CpOutcome::Optimum { model: m, cost: c }, solver.stats);
                }
                global_slice = if huge_problem { 32 } else { 500 };
            }
            SearchResult::Unsat => {
                if let Some(log) = proof.as_deref() {
                    solver.stats.proof_lines = log.lines();
                }
                return match best {
                    Some((model, cost)) => (CpOutcome::Optimum { model, cost }, solver.stats),
                    None => (CpOutcome::Unsat, solver.stats),
                };
            }
            SearchResult::BudgetExceeded => {
                let Some(incumbent) = best.clone() else {
                    continue;
                };
                if solver.stats.lns_first_ms.is_none() {
                    solver.stats.lns_first_ms = Some(solve_start.elapsed().as_secs_f64() * 1000.0);
                }
                let engine = lns.get_or_insert_with(|| LnsEngine::new(&solver, orig_count, obj_terms, seed));
                let large_problem = root_free_count >= 100 || (vars >= 150 && root_free_count >= 36);
                let burst_iters = if huge_problem {
                    120
                } else if root_free_count >= 100 {
                    80
                } else if large_problem {
                    32
                } else {
                    8
                };
                let mut cur_incumbent = incumbent;
                let mut any_improved = false;
                let mut pending_global_inject = false;
                let mut halted_now = false;
                let defer_cuts = proof.is_none() && huge_problem;
                let max_chaining = if huge_problem { 64 } else if large_problem { 16 } else { 3 };
                for _ in 0..max_chaining {
                    let (improved, halted) = engine.run_burst(
                        problem,
                        &solver,
                        obj_terms,
                        dual_cert.as_ref(),
                        &cur_incumbent,
                        burst_iters,
                        stop,
                    );
                    solver.stats.lns_iters = engine.iters_run;
                    solver.stats.lns_improved = engine.improved_global;
                    solver.stats.lns_sub_unsat = engine.sub_unsat;
                    solver.stats.lns_sub_budget = engine.sub_budget;
                    halted_now = halted;
                    bursts_since_dual += 1;

                    let mut burst_improved = false;
                    if let Some((new_model, new_cost)) = improved {
                        if new_cost < cur_incumbent.1 && opb::satisfies(problem, &new_model) {
                            burst_improved = true;
                            any_improved = true;
                            best = Some((new_model.clone(), new_cost));
                            cur_incumbent = (new_model.clone(), new_cost);
                            let hit_lb = best_lb.is_some_and(|lb| new_cost <= lb);
                            if defer_cuts && !hit_lb {
                                pending_global_inject = true;
                                if let Some(cb) = on_improved.as_deref_mut() {
                                    cb(new_cost);
                                }
                            } else {
                                pending_global_inject = false;
                                if !halted {
                                    let (proved, soli_id) = accept_incumbent(
                                        &mut solver,
                                        &neg_obj,
                                        dual_cert.as_ref(),
                                        &new_model,
                                        new_cost,
                                        proof.as_deref_mut(),
                                        &mut on_improved,
                                    );
                                    last_soli_id = soli_id;
                                    if proved {
                                        if let Some(log) = proof.as_deref() {
                                            solver.stats.proof_lines = log.lines();
                                        }
                                        let (m, c) = best.unwrap();
                                        return (CpOutcome::Optimum { model: m, cost: c }, solver.stats);
                                    }
                                } else if let Some(cb) = on_improved.as_deref_mut() {
                                    cb(new_cost);
                                }
                            }
                            if halted || hit_lb {
                                break;
                            }
                        }
                    }

                    // Refinamiento dual progresivo seguro (determinista por ráfagas) cuando el
                    // problema grande no cerró el LP en raíz: mejora `lower_bound` y actualiza
                    // costes reducidos / `primal_lp` para LNS sin degradar el ritmo primal.
                    if !halted && bursts_since_dual >= dual_every {
                        let mut retire_refiner = false;
                        if let Some(refiner) = dual_refiner.as_mut() {
                            bursts_since_dual = 0;
                            let (maybe_cert, cut_unsat) =
                                refiner.progressive_step(&mut solver, proof.as_deref_mut(), stop);
                            if cut_unsat {
                                if let Some(log) = proof.as_deref() {
                                    solver.stats.proof_lines = log.lines();
                                }
                                return match best {
                                    Some((m, c)) => (CpOutcome::Optimum { model: m, cost: c }, solver.stats),
                                    None => (CpOutcome::Unsat, solver.stats),
                                };
                            }
                            let mut lb_raised = false;
                            if let Some(new_cert) = maybe_cert {
                                if best_lb.is_none_or(|prev| new_cert.lower_bound > prev) {
                                    lb_raised = true;
                                    best_lb = Some(new_cert.lower_bound);
                                    solver.stats.lower_bound = best_lb;
                                    dual_cert = Some(new_cert);
                                    engine.invalidate_dual_cache();
                                    if best_lb.is_some_and(|lb| lb >= cur_incumbent.1) {
                                        if pending_global_inject {
                                            pending_global_inject = false;
                                            let mut no_cb: Option<&mut dyn FnMut(i128)> = None;
                                            let (proved, soli_id) = accept_incumbent(
                                                &mut solver,
                                                &neg_obj,
                                                dual_cert.as_ref(),
                                                &cur_incumbent.0,
                                                cur_incumbent.1,
                                                proof.as_deref_mut(),
                                                &mut no_cb,
                                            );
                                            last_soli_id = soli_id;
                                            if proved {
                                                if let Some(log) = proof.as_deref() {
                                                    solver.stats.proof_lines = log.lines();
                                                }
                                                let (m, c) = best.unwrap();
                                                return (CpOutcome::Optimum { model: m, cost: c }, solver.stats);
                                            }
                                        } else if (last_soli_id != 0 || proof.is_none())
                                            && inject_dual_cut(
                                                &mut solver,
                                                dual_cert.as_ref().unwrap(),
                                                cur_incumbent.1,
                                                last_soli_id,
                                                proof.as_deref_mut(),
                                            )
                                        {
                                            if let Some(log) = proof.as_deref() {
                                                solver.stats.proof_lines = log.lines();
                                            }
                                            let (m, c) = best.unwrap();
                                            return (CpOutcome::Optimum { model: m, cost: c }, solver.stats);
                                        }
                                    }
                                }
                            }
                            if lb_raised {
                                dual_every = (dual_every + 1).min(8);
                            } else {
                                dual_every = (dual_every * 2).min(48);
                            }
                            retire_refiner = refiner.is_exhausted();
                        }
                        if retire_refiner {
                            dual_refiner = None;
                        }
                    }

                    if !burst_improved || halted {
                        break;
                    }
                }
                if pending_global_inject && !halted_now {
                    let mut no_cb: Option<&mut dyn FnMut(i128)> = None;
                    let (proved, soli_id) = accept_incumbent(
                        &mut solver,
                        &neg_obj,
                        dual_cert.as_ref(),
                        &cur_incumbent.0,
                        cur_incumbent.1,
                        proof.as_deref_mut(),
                        &mut no_cb,
                    );
                    last_soli_id = soli_id;
                    if proved {
                        if let Some(log) = proof.as_deref() {
                            solver.stats.proof_lines = log.lines();
                        }
                        let (m, c) = best.unwrap();
                        return (CpOutcome::Optimum { model: m, cost: c }, solver.stats);
                    }
                }
                if vars >= 4_000 || orig_nnz >= 40_000 {
                    global_slice = 16;
                } else if huge_problem {
                    global_slice = 32;
                } else if any_improved {
                    global_slice = if large_problem { 64 } else { 250 };
                } else if root_free_count >= 100 {
                    global_slice = 64;
                } else if large_problem {
                    global_slice = (global_slice.saturating_mul(2)).min(1024);
                } else {
                    global_slice = (global_slice.saturating_mul(2)).min(16_000);
                }
                if halted_now {
                    if let Some(log) = proof.as_deref() {
                        solver.stats.proof_lines = log.lines();
                    }
                    let lb = match (&best, best_lb) {
                        (Some((_, cost)), Some(lb)) => Some(lb.min(*cost)),
                        (_, lb) => lb,
                    };
                    return (CpOutcome::Stopped { best, lower_bound: lb }, solver.stats);
                }
            }
            SearchResult::Stopped => {
                if let Some(log) = proof.as_deref() {
                    solver.stats.proof_lines = log.lines();
                }
                let lb = match (&best, best_lb) {
                    (Some((_, cost)), Some(lb)) => Some(lb.min(*cost)),
                    (_, lb) => lb,
                };
                return (CpOutcome::Stopped { best, lower_bound: lb }, solver.stats);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Palomar PHP(n+1, n) codificado en OPB: exponencial para resolución pura, polinomial
    /// (milisegundos) para Planos de Corte incluso sin ruptura de simetrías.
    #[test]
    fn cutting_planes_refutes_php20_without_symmetry_in_milliseconds() {
        const HOLES: usize = 20;
        const PIGEONS: usize = HOLES + 1;
        let var = |p: usize, h: usize| (p * HOLES + h + 1) as i32;
        let mut constraints = Vec::new();
        for p in 0..PIGEONS {
            let terms = (0..HOLES).map(|h| (1_i64, var(p, h))).collect();
            constraints.push(opb::Constraint { terms, degree: 1 });
        }
        for h in 0..HOLES {
            // sum_p x_{p,h} <= 1  <=>  sum_p -x_{p,h} >= -1
            let terms = (0..PIGEONS).map(|p| (-1_i64, var(p, h))).collect();
            constraints.push(opb::Constraint { terms, degree: -1 });
        }
        let problem = Problem { variables: (PIGEONS * HOLES) as u32, objective: None, constraints };
        let mut proof_buf = Vec::new();
        let mut writer = OpbProofWriter::new(&mut proof_buf, problem.constraints.len());
        let (outcome, stats) = solve_opb(&problem, Some(&mut writer), None, None);
        assert!(matches!(outcome, CpOutcome::Unsat));
        assert!(stats.conflicts < 5000, "PHP20 deberia refutarse en pocos conflictos, tuvo {}", stats.conflicts);
        let _ = writer.finish(false, None, true).unwrap();
        assert!(!proof_buf.is_empty());
    }

    /// Mochila con pesos enormes (~10^12): intratable por bit-blasting clásico, instantánea aquí.
    #[test]
    fn cutting_planes_optimizes_large_weight_knapsack_exactly() {
        let src = "\
min: -1000000000000 x1 -1500000000000 x2 -900000000000 x3 -2000000000000 x4 ;
-400000000000 x1 -600000000000 x2 -350000000000 x3 -850000000000 x4 >= -1000000000000 ;
";
        let problem = opb::parse(src).unwrap();
        let (outcome, _) = solve_opb::<Vec<u8>>(&problem, None, None, None);
        match outcome {
            CpOutcome::Optimum { model, cost } => {
                assert!(opb::satisfies(&problem, &model));
                // x1 + x2: peso 1.0e12, valor -2.5e12 (optimo: x2+x3=9.5e11 -> -2.4e12; x4 solo -> -2.0e12).
                assert_eq!(cost, -2_500_000_000_000);
            }
            other => panic!("Esperado Optimum, recibido {other:?}"),
        }
    }
}
