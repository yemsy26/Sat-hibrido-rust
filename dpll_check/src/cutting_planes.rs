//! Solver nativo de Planos de Corte Pseudo-Booleanos (estilo RoundingSat) con
//! certificación directa VeriPB 3.0.2 (`pol` + `d` + `s` + `soli` + `conclusion BOUNDS`).
//!
//! Opera directamente sobre restricciones lineales $\sum a_i \ell_i \ge d$ en `u128` sin
//! bit-blasting a CNF: resuelve instancias exponenciales para resolución pura (ej. Palomar
//! sin simetría, mochilas con pesos grandes, sumas exactas) y certifica directamente contra
//! el `.opb` original con `veripb --opb`.

use crate::opb::{self, Problem};
use std::io::{self, Write};
use std::sync::atomic::{AtomicBool, Ordering};

const NO_REASON: usize = usize::MAX;
/// Límite seguro de coeficiente durante análisis para impedir desbordamiento en `u128`.
const COEFF_SOFT_CAP: u128 = 1_u128 << 58;
const INIT_CLEANUP_CONFLICTS: u64 = 2000;
const PROOF_FLUSH_AT: usize = 192 * 1024;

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
}

#[derive(Clone, Debug)]
pub enum CpOutcome {
    Sat(Vec<bool>),
    Unsat,
    Optimum { model: Vec<bool>, cost: i128 },
    Stopped { best: Option<(Vec<bool>, i128)>, lower_bound: Option<i128> },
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
                    // Al añadir tras `backjump(bt_level)`, dispara propagación o conflicto inmediato.
                    if let Some(next_confl) = self.add_constraint(terms, deg, pid, true, lbd) {
                        // Conflicto inmediato en `bt_level`: continuar análisis en el nivel inferior.
                        if bt_level == 0 {
                            return self.analyze_and_learn(next_confl, proof);
                        }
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
                if let Some(next_confl) = self.add_constraint(terms, deg, pid, true, lbd) {
                    return self.analyze_and_learn(next_confl, proof);
                }
                return Some(bt);
            }
            self.constraints[reason_cid].used = true;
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
    ) -> Option<bool> {
        if self.root_unsat {
            return Some(false);
        }
        loop {
            if stop.is_some_and(|s| s.load(Ordering::Acquire)) {
                return None;
            }
            if let Some(confl) = self.propagate() {
                self.stats.conflicts += 1;
                if self.analyze_and_learn(confl, proof.as_deref_mut()).is_none() {
                    return Some(false);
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
                return Some(true);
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
    stop: Option<&AtomicBool>,
) -> Option<(Vec<bool>, i128)> {
    let vars = solver.vars;
    if vars == 0 || solver.constraints.is_empty() || stop.is_some_and(|s| s.load(Ordering::Acquire)) {
        return None;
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

    let mut best: Option<(Vec<bool>, i128)> = None;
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

    // Candidato 4: todo favorable + reparación voraz (útil cuando el arranque seguro es infactible).
    if !stop.is_some_and(|s| s.load(Ordering::Acquire)) {
        state.reset(&favorable);
        if state.violated == 0 || state.repair(stop) {
            consider(&mut state, true);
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

    // Elegir escala inicial segura que evite desbordamiento de `i128`, reduciendo si hiciera falta.
    let mut denom: u128 = 1 << 20;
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
fn solve_dual_simplex_multipliers(lp: &DualLpData, stop: Option<&AtomicBool>) -> Option<Vec<f64>> {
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
        Some(final_lambdas)
    } else {
        best_rc_slacks
    }
}

/// Ascenso subgradiente lagrangiano disperso (con paso Polyak) para instancias grandes o como
/// complemento al Simplex Dual. Escala en `O(nnz)` por iteración y respeta `stop`.
fn solve_lagrangian_subgradient(
    lp: &DualLpData,
    obj_const_fixed: f64,
    upper_bound: Option<i128>,
    stop: Option<&AtomicBool>,
) -> Option<Vec<f64>> {
    const MAX_ITERS: usize = 300;
    const MAX_WORK: usize = 15_000_000;

    let (n, m) = (lp.n_free, lp.m);
    let nnz: usize = lp.rows.iter().map(Vec::len).sum();
    if nnz == 0 || m < 2 {
        return None;
    }

    let mut lam = vec![0.0_f64; m];
    let mut rc = vec![0.0_f64; n];
    let mut grad = vec![0.0_f64; m];
    let mut x = vec![0.0_f64; n];

    // Arranque voraz por coordenadas para restricciones de cobertura (A >= 0, b > 0, c >= 0).
    let mut greedy_rc = lp.c.clone();
    for i in 0..m {
        if lp.rhs[i] > 0.0 && lp.rows[i].iter().all(|&(_, a)| a > 0.0) {
            let mut min_ratio = f64::INFINITY;
            for &(col, a) in &lp.rows[i] {
                if greedy_rc[col] <= 0.0 {
                    min_ratio = 0.0;
                    break;
                }
                min_ratio = min_ratio.min(greedy_rc[col] / a);
            }
            if min_ratio.is_finite() && min_ratio > 0.0 {
                lam[i] = min_ratio;
                for &(col, a) in &lp.rows[i] {
                    greedy_rc[col] -= min_ratio * a;
                }
            }
        }
    }

    let mut best_val = f64::NEG_INFINITY;
    let mut best_lam = lam.clone();
    let mut theta = 1.5_f64;
    let mut no_improve = 0usize;
    let mut work = 0usize;
    let ub_f = upper_bound.map(|u| u as f64);

    for iter in 0..MAX_ITERS {
        if (iter & 15 == 0 && stop.is_some_and(|s| s.load(Ordering::Acquire))) || work >= MAX_WORK {
            break;
        }
        rc.copy_from_slice(&lp.c);
        let mut dual_val = obj_const_fixed;
        for i in 0..m {
            let li = lam[i];
            if li > 0.0 {
                dual_val += li * lp.rhs[i];
                for &(col, a) in &lp.rows[i] {
                    rc[col] -= li * a;
                }
            }
        }
        for j in 0..n {
            if rc[j] < 0.0 {
                x[j] = 1.0;
                dual_val += rc[j];
            } else {
                x[j] = 0.0;
            }
        }
        if dual_val.is_finite() && dual_val > best_val + 1e-9 {
            best_val = dual_val;
            best_lam.copy_from_slice(&lam);
            no_improve = 0;
        } else {
            no_improve += 1;
            if no_improve >= 15 {
                theta *= 0.5;
                no_improve = 0;
                if theta < 1e-4 {
                    break;
                }
            }
        }

        let mut norm2 = 0.0_f64;
        for i in 0..m {
            let mut lhs = 0.0_f64;
            for &(col, a) in &lp.rows[i] {
                lhs += a * x[col];
            }
            let g = lp.rhs[i] - lhs;
            grad[i] = g;
            // Solo cuentan los componentes que moverán `lam[i]` (proyección a `lam >= 0`).
            if g > 0.0 || lam[i] > 0.0 {
                norm2 += g * g;
            }
        }
        work += 2 * nnz + n + m;
        if norm2 <= 1e-12 {
            break;
        }

        let target = match ub_f {
            Some(ub) if ub > dual_val => ub,
            _ => best_val.max(dual_val) + (best_val.abs().max(dual_val.abs()) * 0.08).max(1.0),
        };
        let step = theta * (target - dual_val).max(1e-6) / norm2;
        if !step.is_finite() || step <= 0.0 {
            break;
        }
        for i in 0..m {
            let next = lam[i] + step * grad[i];
            lam[i] = if next.is_finite() && next > 0.0 { next } else { 0.0 };
        }
    }

    let unscaled: Vec<f64> = best_lam
        .iter()
        .enumerate()
        .map(|(i, &v)| if v.is_finite() && v > 0.0 { v / lp.row_scales[i] } else { 0.0 })
        .collect();
    unscaled.iter().any(|&v| v > 0.0).then_some(unscaled)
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
) -> (Option<i128>, Option<DualCertificate>) {
    let vars = solver.vars;
    let mut obj_coeff = vec![0i128; vars];
    let mut obj_const: i128 = 0;
    for &(c, lit) in obj_terms {
        if c == 0 {
            continue;
        }
        let v = lit.unsigned_abs() as usize - 1;
        if v >= vars {
            return (None, None);
        }
        let ci = i128::from(c);
        let next_v = if lit > 0 {
            obj_coeff[v].checked_add(ci)
        } else {
            let Some(next_c) = obj_const.checked_add(ci) else {
                return (None, None);
            };
            obj_const = next_c;
            obj_coeff[v].checked_sub(ci)
        };
        let Some(val) = next_v else {
            return (None, None);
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
            let Some(b) = base_lb.checked_add(obj_coeff[v]) else { return (None, None); };
            let Some(f) = fixed_obj_const.checked_add(obj_coeff[v]) else { return (None, None); };
            base_lb = b;
            fixed_obj_const = f;
        } else if val == -1 {
            fav[v] = false;
            is_fixed[v] = true;
            fixed_val[v] = false;
        } else if obj_coeff[v] < 0 {
            fav[v] = true;
            let Some(b) = base_lb.checked_add(obj_coeff[v]) else { return (None, None); };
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
    if orig_cids.len() >= 2 && !stop.is_some_and(|s| s.load(Ordering::Acquire)) {
        if let Some(lp) = DualLpData::build(solver, &orig_cids, &obj_coeff, &is_fixed, &fixed_val) {
            let mut simplex_tried = false;
            if let Some(lambdas) = solve_dual_simplex_multipliers(&lp, stop) {
                simplex_tried = true;
                if let Some(cert) = certify_dual_multipliers(
                    solver, &orig_cids, &obj_coeff, obj_const, &is_fixed, &fixed_val, &lambdas,
                ) {
                    if cert.lower_bound > best_lb {
                        best_lb = cert.lower_bound;
                    }
                    if best_cert.as_ref().is_none_or(|prev| cert.lower_bound > prev.lower_bound) {
                        best_cert = Some(cert);
                    }
                }
            }
            // Si el problema excedió el tamaño de tableau o el simplex no cerró el hueco,
            // ejecutar también ascenso subgradiente lagrangiano (disperso y acotado).
            if (!simplex_tried || upper_bound.is_none_or(|ub| best_lb < ub))
                && !stop.is_some_and(|s| s.load(Ordering::Acquire))
            {
                if let Some(lambdas) =
                    solve_lagrangian_subgradient(&lp, fixed_obj_const as f64, upper_bound, stop)
                {
                    if let Some(cert) = certify_dual_multipliers(
                        solver, &orig_cids, &obj_coeff, obj_const, &is_fixed, &fixed_val, &lambdas,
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

    (Some(best_lb), best_cert)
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

/// Resuelve un problema OPB directamente mediante Planos de Corte (sin bit-blasting a CNF),
/// emitiendo opcionalmente una prueba VeriPB 3.0.2 nativa (`veripb --opb`).
pub fn solve_opb<W: Write>(
    problem: &Problem,
    mut proof: Option<&mut OpbProofWriter<W>>,
    stop: Option<&AtomicBool>,
    mut on_improved: Option<&mut dyn FnMut(i128)>,
) -> (CpOutcome, CpStats) {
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

    let Some(obj_terms) = &problem.objective else {
        let outcome = match solver.search(proof.as_deref_mut(), stop) {
            Some(true) => CpOutcome::Sat(solver.extract_model()),
            Some(false) => CpOutcome::Unsat,
            None => CpOutcome::Stopped { best: None, lower_bound: None },
        };
        if let Some(log) = proof.as_deref() {
            solver.stats.proof_lines = log.lines();
        }
        return (outcome, solver.stats);
    };

    // Optimización directa con mejora iterativa + `soli` en VeriPB 3.0.2.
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

    // Heurística inicial (voraz + búsqueda local acotada) antes de añadir cortes de objetivo.
    let initial_incumbent = find_initial_incumbent(problem, &solver, obj_terms, stop);
    let incumbent_ub = initial_incumbent.as_ref().map(|&(_, c)| c);

    // Cota inferior dual válida y certificado entero exacto sobre restricciones originales + nivel 0.
    let (root_lb, dual_cert) = compute_root_lower_bound(&solver, obj_terms, incumbent_ub, stop);
    solver.stats.lower_bound = root_lb;

    if let Some((model, cost)) = initial_incumbent {
        if let Some(target_deg) = cost.checked_sub(1).and_then(i128::checked_neg) {
            if let Some(cb) = on_improved.as_deref_mut() {
                cb(cost);
            }
            for v in 0..vars {
                solver.phases[v] = u8::from(!model[v + 1]);
            }
            best = Some((model.clone(), cost));
            let soli_id = if let Some(log) = proof.as_deref_mut() {
                log.emit_soli(&model, vars)
            } else {
                0
            };
            let (terms, deg, needs_sat) = normalize_raw(&neg_obj, target_deg, vars);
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
                        if let Some(log) = proof.as_deref() {
                            solver.stats.proof_lines = log.lines();
                        }
                        let (m, c) = best.unwrap();
                        return (CpOutcome::Optimum { model: m, cost: c }, solver.stats);
                    }
                }
                if let Some(confl) = solver.propagate() {
                    if solver.analyze_and_learn(confl, proof.as_deref_mut()).is_none() {
                        if let Some(log) = proof.as_deref() {
                            solver.stats.proof_lines = log.lines();
                        }
                        let (m, c) = best.unwrap();
                        return (CpOutcome::Optimum { model: m, cost: c }, solver.stats);
                    }
                }
            }
            // Inyectar corte dual certificado: fija variables por coste reducido y poda por cota dual.
            if let Some(cert) = &dual_cert {
                if inject_dual_cut(&mut solver, cert, cost, soli_id, proof.as_deref_mut()) {
                    if let Some(log) = proof.as_deref() {
                        solver.stats.proof_lines = log.lines();
                    }
                    let (m, c) = best.unwrap();
                    return (CpOutcome::Optimum { model: m, cost: c }, solver.stats);
                }
            }
        }
    }

    loop {
        match solver.search(proof.as_deref_mut(), stop) {
            Some(true) => {
                let model = solver.extract_model();
                debug_assert!(opb::satisfies(problem, &model));
                let cost = opb::evaluate(obj_terms, &model);
                if let Some(cb) = on_improved.as_deref_mut() {
                    cb(cost);
                }
                best = Some((model.clone(), cost));
                // Emitir `soli` (VeriPB agrega automáticamente `obj <= cost - 1`).
                let soli_id = if let Some(log) = proof.as_deref_mut() {
                    log.emit_soli(&model, vars)
                } else {
                    0
                };
                // Añadir `-obj >= -(cost - 1)` al nivel 0 conservando todas las cláusulas aprendidas.
                solver.backjump(0);
                let target_deg = -(cost - 1);
                let (terms, deg, needs_sat) = normalize_raw(&neg_obj, target_deg, vars);
                let pid = if let Some(log) = proof.as_deref_mut() {
                    if needs_sat && deg > 0 {
                        log.emit_pol(&[PolOp::Id(soli_id), PolOp::Sat], &[])
                    } else {
                        soli_id
                    }
                } else {
                    0
                };
                if deg == 0 {
                    // Imposible tras `soli` (el coste siempre mejora), pero guardamos invariante.
                    continue;
                }
                if let Some(confl) = solver.add_constraint(terms, deg, pid, false, 1) {
                    if solver.analyze_and_learn(confl, proof.as_deref_mut()).is_none() {
                        if let Some(log) = proof.as_deref() {
                            solver.stats.proof_lines = log.lines();
                        }
                        let (m, c) = best.unwrap();
                        return (CpOutcome::Optimum { model: m, cost: c }, solver.stats);
                    }
                }
                if let Some(confl) = solver.propagate() {
                    if solver.analyze_and_learn(confl, proof.as_deref_mut()).is_none() {
                        if let Some(log) = proof.as_deref() {
                            solver.stats.proof_lines = log.lines();
                        }
                        let (m, c) = best.unwrap();
                        return (CpOutcome::Optimum { model: m, cost: c }, solver.stats);
                    }
                }
                if let Some(cert) = &dual_cert {
                    if inject_dual_cut(&mut solver, cert, cost, soli_id, proof.as_deref_mut()) {
                        if let Some(log) = proof.as_deref() {
                            solver.stats.proof_lines = log.lines();
                        }
                        let (m, c) = best.unwrap();
                        return (CpOutcome::Optimum { model: m, cost: c }, solver.stats);
                    }
                }
            }
            Some(false) => {
                if let Some(log) = proof.as_deref() {
                    solver.stats.proof_lines = log.lines();
                }
                return match best {
                    Some((model, cost)) => (CpOutcome::Optimum { model, cost }, solver.stats),
                    None => (CpOutcome::Unsat, solver.stats),
                };
            }
            None => {
                if let Some(log) = proof.as_deref() {
                    solver.stats.proof_lines = log.lines();
                }
                let lb = match (&best, root_lb) {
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
