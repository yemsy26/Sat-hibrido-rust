//! API de integracion: una sola llamada que resuelve y comprueba, sin imprimir nada ni terminar
//! el proceso. Es lo que usa el comando `motor` y lo que debe usar otro programa; el resto de
//! modulos de la biblioteca son internos y pueden cambiar.
//!
//! ```
//! use motor_core::solver::{solve, Options, Problem, Status};
//!
//! let problem = Problem::dimacs("p cnf 2 2\n1 2 0\n-1 0\n").unwrap();
//! // `certify` esta activo por defecto y un UNSAT necesita entonces VeriPB en el PATH.
//! let options = Options { certify: false, ..Options::default() };
//! let solution = solve(&problem, &options).unwrap();
//! assert_eq!(solution.status, Status::Sat);
//! assert_eq!(solution.model, Some(vec![-1, 2]));
//! assert!(solution.model_checked);
//! ```
//!
//! Lo que garantiza. `Status::Sat` y `Status::Optimum` traen un modelo evaluado contra el problema.
//! `Status::Unsat` y `Status::Optimum` con `proof_checked` los ha aceptado VeriPB; sin
//! `certify`, `proof_checked` es falso y hay que creer al solver. Una parada o una prueba
//! rechazada nunca salen como `Unsat`. En un `.opb` VeriPB comprueba la CNF traducida: el
//! traductor queda dentro de lo que hay que creer.
//!
//! Se pueden lanzar varias resoluciones a la vez, cada una con sus hilos y sus ficheros.
use crate::dimacs::{
    analyze_cnf_formula_warnings, looks_like_wcnf, parse_dimacs_detailed, parse_wcnf, write_dimacs, Formula,
};
pub use crate::Warning;
use crate::hybrid::cdcl::{CoreProbeResult, CubeFilter, IncrementalCoreSolver, RecubeConfig, SwarmConfig, SwarmProgress};
use crate::hybrid::proof::PbProof;
use crate::hybrid::{self, verify_model, HybridConfig, CongruenceStats, ParityStats, SolveStats, SymmetryStats};
use crate::cutting_planes::{self, CpOutcome, OpbCoreProbe, OpbProofWriter};
use crate::json_model::{self, CompiledJsonModel};
pub use crate::json_model::NamedValue;
use crate::opb;
use crate::verifier::{self, ProofCheck};
use chronos_vfs::{RingWriter, ZstdConfig, ZstdSink};
use std::fmt::Write as _;
use std::fs::File;
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicU8, AtomicUsize, Ordering};
use std::sync::{mpsc, Arc};
use std::time::{Duration, Instant};

/// Version estable del esquema JSON emitido por `Solution::to_json` y `motor check --json`.
pub const JSON_SCHEMA_VERSION: u32 = 1;

// La traza que hay que verificar no puede llenar el disco sin que nadie lo haya pedido.
const DEFAULT_PROOF_CAP: u64 = 64 << 30;
const TRACE_RING_BYTES: usize = 64 << 20;
const WATCH_POLL: Duration = Duration::from_millis(20);
// Presupuesto dedicado para `--core`: nunca excede este tope ni invade el margen de seguridad del timeout.
const CORE_DEFAULT_CAP: Duration = Duration::from_secs(5);
const CORE_SAFETY_MARGIN: Duration = Duration::from_millis(250);
const CORE_MIN_BUDGET: Duration = Duration::from_millis(25);
const CORE_PROBE_CAP: Duration = Duration::from_millis(500);
const CORE_WATCH_POLL: Duration = Duration::from_millis(10);
const MAX_CORE_PROBES: usize = 2048;
const MAX_HYBRID_CORE_PROBES: usize = 512;
const CNF_DIRECT_SELECTOR_LIMIT: usize = 16_384;
const CNF_COARSE_BLOCKS: usize = 2048;
const CNF_CORE_PROBE_CONFLICTS: u64 = 50_000;
const OPB_CORE_PROBE_CONFLICTS: u64 = 25_000;

/// Por que no se pudo ni intentar: el resultado de un intento fallido es una [`Solution`].
#[derive(Clone, Debug, PartialEq)]
pub enum SolveError {
    /// Hace falta VeriPB y no se puede ejecutar.
    Verifier(String),
    /// El problema o las opciones no son validos.
    Input(String),
    /// Fallo al leer o escribir un fichero.
    Io(String),
    /// Fallo interno del motor; el mensaje es el de su panico.
    Internal(String),
}
impl std::fmt::Display for SolveError {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let (Self::Verifier(message) | Self::Input(message) | Self::Io(message) | Self::Internal(message)) = self;
        out.write_str(message)
    }
}
impl std::error::Error for SolveError {}

fn at_path(path: &Path) -> impl Fn(io::Error) -> SolveError + '_ {
    move |error| {
        if error.kind() == io::ErrorKind::NotFound {
            SolveError::Io(format!(
                "{}: no se encontro el archivo ({error}). Sugerencia: comprueba que la ruta exista y sea legible",
                path.display()
            ))
        } else {
            SolveError::Io(format!(
                "{}: {error}. Sugerencia: verifica los permisos y que la ruta sea accesible",
                path.display()
            ))
        }
    }
}

/// Pide la parada desde cualquier hilo. Se puede clonar y compartir.
#[derive(Clone, Debug, Default)]
pub struct StopToken(Arc<AtomicBool>);
impl StopToken {
    pub fn stop(&self) {
        self.0.store(true, Ordering::Release);
    }
    pub fn is_stopped(&self) -> bool {
        self.0.load(Ordering::Acquire)
    }
    /// Deja el testigo listo para reutilizarlo.
    pub fn clear(&self) {
        self.0.store(false, Ordering::Release);
    }
}

/// Parsea un literal de modelo en formato PB (`x1`, `+x1`, `-x1`, `~x1`) o DIMACS (`1`, `+1`, `-1`).
fn parse_model_literal(token: &str) -> Option<(u32, bool)> {
    if let Some((val, rest)) = token
        .strip_prefix("-x")
        .or_else(|| token.strip_prefix("~x"))
        .map(|r| (false, r))
        .or_else(|| token.strip_prefix("+x").or_else(|| token.strip_prefix('x')).map(|r| (true, r)))
    {
        let id: u32 = rest.parse().ok()?;
        return (id > 0 && id <= i32::MAX as u32).then_some((id, val));
    }
    let lit: i32 = token.parse().ok()?;
    if lit == 0 || lit == i32::MIN {
        return None;
    }
    Some((lit.unsigned_abs(), lit > 0))
}

/// Parsea una asignacion parcial o completa en formato flexible DIMACS (`v 1 -2 0`) o PB
/// (`v x1 -x2 +x3 ~x4`), ignorando comentarios/cabeceras (`c`, `*`, `s `, `o `).
/// Devuelve `(literales_deduplicados, vio_linea_v)` o un mensaje de error si hay tokens
/// malformados o asignaciones contradictorias.
pub fn parse_model_literals(text: &str) -> Result<(Vec<i32>, bool), String> {
    let mut seen: std::collections::HashMap<u32, (bool, usize)> = std::collections::HashMap::new();
    let mut literals: Vec<i32> = Vec::new();
    let mut saw_v_line = false;

    for (idx, raw_line) in text.lines().enumerate() {
        let line_no = idx + 1;
        let line = raw_line.trim();
        if line.is_empty() {
            continue;
        }
        if line.starts_with('*')
            || line == "c"
            || line.starts_with("c ")
            || line.starts_with("c\t")
            || line.starts_with("s ")
            || line.starts_with("o ")
        {
            continue;
        }
        let body = if line == "v" {
            saw_v_line = true;
            ""
        } else if let Some(rest) = line.strip_prefix('v').filter(|r| r.starts_with(char::is_whitespace)) {
            saw_v_line = true;
            rest
        } else {
            line
        };
        let mut saw_zero = false;
        for tok in body.split_whitespace() {
            if saw_zero {
                return Err(format!(
                    "linea {line_no} (modelo): token inesperado '{tok}' tras el terminador '0'. Sugerencia: elimina lo que siga a '0' o inicia otra linea 'v ...'"
                ));
            }
            if tok == "0" {
                saw_zero = true;
                continue;
            }
            let Some((var, val)) = parse_model_literal(tok) else {
                return Err(format!(
                    "linea {line_no} (modelo): token de modelo no valido '{tok}'. Sugerencia: usa literales DIMACS ('1 -2 0') o PB ('x1 -x2 ~x3')"
                ));
            };
            if let Some(&(prev, prev_line)) = seen.get(&var) {
                if prev != val {
                    return Err(format!(
                        "linea {line_no} (modelo): asignacion contradictoria para la variable x{var} (ya asignada en linea {prev_line}). Sugerencia: deja una unica asignacion para x{var}"
                    ));
                }
            } else {
                seen.insert(var, (val, line_no));
                let signed = var as i32;
                literals.push(if val { signed } else { -signed });
            }
        }
    }
    Ok((literals, saw_v_line))
}

/// Parsea texto de sugerencia orientativa (`--hint`) en formato DIMACS o PB.
pub fn parse_hint(text: &str) -> Result<Vec<i32>, SolveError> {
    parse_model_literals(text).map(|(lits, _)| lits).map_err(SolveError::Input)
}

/// Lee y parsea un fichero de sugerencia orientativa (`--hint <ruta>`).
pub fn parse_hint_file(path: impl AsRef<Path>) -> Result<Vec<i32>, SolveError> {
    let path = path.as_ref();
    let text = std::fs::read_to_string(path).map_err(at_path(path))?;
    parse_hint(&text).map_err(|error| SolveError::Input(format!("{}: {error}", path.display())))
}

fn validate_and_filter_hint(hint: Option<&[i32]>, user_vars: u32) -> Result<Vec<i32>, SolveError> {
    let Some(raw) = hint else {
        return Ok(Vec::new());
    };
    let mut seen: std::collections::HashMap<u32, bool> = std::collections::HashMap::with_capacity(raw.len());
    let mut out: Vec<i32> = Vec::with_capacity(raw.len());
    for &lit in raw {
        if lit == 0 || lit == i32::MIN {
            return Err(SolveError::Input(format!(
                "Literal de hint no valido: {lit}. Sugerencia: usa literales enteros distintos de 0 entre -2147483647 y 2147483647"
            )));
        }
        let var = lit.unsigned_abs();
        let val = lit > 0;
        if let Some(&prev) = seen.get(&var) {
            if prev != val {
                return Err(SolveError::Input(format!(
                    "Hint contradictorio para la variable x{var} (contiene {var} y -{var}). Sugerencia: elimina uno de los literales opuestos"
                )));
            }
            continue;
        }
        seen.insert(var, val);
        if var <= user_vars {
            out.push(lit);
        }
    }
    Ok(out)
}

/// Regla blanda incumplida por el modelo encontrado (WBO / WCNF).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SoftViolation {
    /// Indice 1-based entre las reglas blandas del problema.
    pub index: usize,
    pub weight: i64,
    pub label: Option<String>,
}

#[derive(Clone, Debug)]
enum SoftCheck {
    Pb {
        terms: Vec<(i64, i32)>,
        relation: opb::Relation,
        bound: i64,
    },
    Clause(Vec<i32>),
}

#[derive(Clone, Debug)]
struct SoftRule {
    index: usize,
    weight: i64,
    label: Option<String>,
    aux_var: Option<u32>,
    check: SoftCheck,
}

impl SoftRule {
    fn is_satisfied(&self, model: &[bool]) -> bool {
        match &self.check {
            SoftCheck::Pb { terms, relation, bound } => {
                relation.satisfied(opb::evaluate(terms, model), i128::from(*bound))
            }
            SoftCheck::Clause(lits) => lits.iter().any(|&lit| {
                model.get(lit.unsigned_abs() as usize).copied().unwrap_or(false) == (lit > 0)
            }),
        }
    }

    fn all_vars_assigned(&self, assigned: &[Option<bool>]) -> bool {
        match &self.check {
            SoftCheck::Pb { terms, .. } => terms.iter().all(|&(_, lit)| {
                assigned.get(lit.unsigned_abs() as usize).and_then(|v| *v).is_some()
            }),
            SoftCheck::Clause(lits) => lits.iter().all(|&lit| {
                assigned.get(lit.unsigned_abs() as usize).and_then(|v| *v).is_some()
            }),
        }
    }
}

#[derive(Clone, Debug)]
struct SoftContext {
    user_variables: u32,
    hard_constraints: usize,
    base_objective: Option<Vec<(i64, i32)>>,
    rules: Vec<SoftRule>,
    dimacs_model: bool,
}

impl SoftContext {
    fn evaluate(&self, model: &[bool]) -> (i128, Vec<SoftViolation>) {
        let mut total_cost = self
            .base_objective
            .as_deref()
            .map_or(0_i128, |obj| opb::evaluate(obj, model));
        let mut violated = Vec::new();
        for rule in &self.rules {
            if !rule.is_satisfied(model) {
                total_cost += i128::from(rule.weight);
                violated.push(SoftViolation {
                    index: rule.index,
                    weight: rule.weight,
                    label: rule.label.clone(),
                });
            }
        }
        (total_cost, violated)
    }

    /// Completa las variables auxiliares de relajacion blanda `r_k` de forma exacta a partir de
    /// los valores ya asignados en `model[1..=user_variables]`.
    fn complete_model_aux(&self, model: &mut [bool]) {
        for rule in &self.rules {
            if let Some(aux) = rule.aux_var {
                let violated = !rule.is_satisfied(model);
                if let Some(slot) = model.get_mut(aux as usize) {
                    *slot = violated;
                }
            }
        }
    }

    /// Extiende un hint de variables de usuario con las fases coherentes de las variables
    /// auxiliares de reglas blandas cuyas variables de usuario esten completamente especificadas.
    fn extend_hint_literals(&self, user_hint: &[i32]) -> Vec<i32> {
        let n = self.user_variables as usize;
        let mut assigned: Vec<Option<bool>> = vec![None; n + 1];
        let mut model: Vec<bool> = vec![false; n + 1];
        let mut out: Vec<i32> = Vec::with_capacity(user_hint.len() + self.rules.len());
        for &lit in user_hint {
            let v = lit.unsigned_abs() as usize;
            if v >= 1 && v <= n {
                assigned[v] = Some(lit > 0);
                model[v] = lit > 0;
                out.push(lit);
            }
        }
        for rule in &self.rules {
            let Some(aux) = rule.aux_var else { continue };
            if rule.all_vars_assigned(&assigned) {
                let aux_i32 = aux as i32;
                out.push(if rule.is_satisfied(&model) { -aux_i32 } else { aux_i32 });
            }
        }
        out
    }
}

fn normalize_clause_lits(lits: &[i32]) -> Option<Vec<i32>> {
    if lits.len() <= 1 {
        return Some(lits.to_vec());
    }
    let mut sorted = lits.to_vec();
    sorted.sort_unstable_by_key(|&l| (l.unsigned_abs(), l < 0));
    let mut out = Vec::with_capacity(sorted.len());
    for lit in sorted {
        if let Some(&prev) = out.last() {
            if prev == lit {
                continue;
            }
            if prev == -lit {
                return None;
            }
        }
        out.push(lit);
    }
    Some(out)
}

#[derive(Clone, Debug)]
enum Instance {
    Cnf(Formula),
    Pb(opb::Problem),
}

/// Lo que hay que resolver. Se construye una vez y se puede resolver varias veces.
#[derive(Clone, Debug)]
pub struct Problem {
    instance: Instance,
    // Etiquetas `@label` por clausula o restriccion dura (1-a-1 cuando se lee desde texto/fichero).
    labels: Vec<Option<String>>,
    // Metadatos de reglas blandas (WBO / WCNF) cuando el problema contiene restricciones con peso.
    soft: Option<SoftContext>,
    // Metadatos de modelado JSON de alto nivel (nombres originales, codificacion entera, sentido min/max).
    json_model: Option<CompiledJsonModel>,
    // Avisos no fatales recopilados al leer o validar el problema.
    warnings: Vec<Warning>,
    // VeriPB lee el fichero original, no una copia escrita por este programa.
    file: Option<PathBuf>,
}
impl Problem {
    /// Clausulas con literales DIMACS: `-3` es la variable 3 negada.
    pub fn cnf(formula: Formula) -> Result<Self, SolveError> {
        if let Some(&bad) = formula.iter().flatten().find(|&&literal| literal == 0 || literal == i32::MIN) {
            return Err(SolveError::Input(format!(
                "Literal no valido: {bad}. Sugerencia: usa enteros distintos de 0 entre -2147483647 y 2147483647"
            )));
        }
        let warnings = analyze_cnf_formula_warnings(&formula);
        Ok(Self { instance: Instance::Cnf(formula), labels: Vec::new(), soft: None, json_model: None, warnings, file: None })
    }
    /// Restricciones lineales y objetivo opcional.
    pub fn pb(problem: opb::Problem) -> Result<Self, SolveError> {
        let objective = problem.objective.iter().flatten();
        let terms = problem.constraints.iter().flat_map(|constraint| &constraint.terms).chain(objective);
        for &(_, literal) in terms {
            if literal == 0 || literal.unsigned_abs() > problem.variables {
                return Err(SolveError::Input(format!(
                    "Literal {literal} fuera de las {} variables declaradas. Sugerencia: ajusta `variables` al menos a {} o corrige el literal",
                    problem.variables,
                    literal.unsigned_abs().max(1),
                )));
            }
        }
        let warnings = opb::analyze_pb_warnings(&problem);
        Ok(Self { instance: Instance::Pb(problem), labels: Vec::new(), soft: None, json_model: None, warnings, file: None })
    }
    /// Texto en formato DIMACS CNF (con soporte de etiquetas `c @label <nombre>`).
    pub fn dimacs(text: &str) -> Result<Self, SolveError> {
        let parsed = parse_dimacs_detailed(text).map_err(SolveError::Input)?;
        let mut formula = Vec::with_capacity(parsed.clauses.len());
        let mut labels = Vec::with_capacity(parsed.clauses.len());
        for clause in parsed.clauses {
            formula.push(clause.literals);
            labels.push(clause.label);
        }
        let mut problem = Self::cnf(formula)?;
        problem.labels = labels;
        problem.warnings = parsed.warnings;
        Ok(problem)
    }
    /// Texto en formato OPB o WBO extendido (con `* @label <nombre>`, `[<peso>] ... ;` y `soft: [<peso>] ;`).
    pub fn opb(text: &str) -> Result<Self, SolveError> {
        let wbo = opb::parse_wbo(text).map_err(SolveError::Input)?;
        let (pb, hard_labels, hard_constraints, soft_aux_vars) =
            opb::compile_wbo_to_pb(&wbo).map_err(SolveError::Input)?;
        let mut problem = Self::pb(pb)?;
        problem.labels = hard_labels;
        problem.warnings = wbo.warnings;
        if wbo.has_soft {
            let rules = wbo
                .soft
                .into_iter()
                .zip(soft_aux_vars)
                .map(|(s, aux_var)| SoftRule {
                    index: s.index,
                    weight: s.weight,
                    label: s.label,
                    aux_var,
                    check: SoftCheck::Pb {
                        terms: s.terms,
                        relation: s.relation,
                        bound: s.bound,
                    },
                })
                .collect();
            problem.soft = Some(SoftContext {
                user_variables: wbo.variables,
                hard_constraints,
                base_objective: wbo.objective,
                rules,
                dimacs_model: false,
            });
        }
        Ok(problem)
    }
    /// Alias explicito de [`Self::opb`] para formato WBO con restricciones blandas con peso.
    pub fn wbo(text: &str) -> Result<Self, SolveError> {
        Self::opb(text)
    }
    /// Texto en formato JSON de alto nivel (variables `bool`/`int`, restricciones `linear`,
    /// `at_most`/`at_least`/`exactly`, `all_different`, `implies`, `no_overlap`, objetivo `min`/`max`).
    pub fn json(text: &str) -> Result<Self, SolveError> {
        let parsed = json_model::parse_json_model(text).map_err(SolveError::Input)?;
        let compiled = json_model::compile_json_model(parsed).map_err(SolveError::Input)?;
        let (pb, hard_labels, hard_constraints, soft_aux_vars) =
            opb::compile_wbo_to_pb(&compiled.wbo).map_err(SolveError::Input)?;
        let mut problem = Self::pb(pb)?;
        problem.labels = hard_labels;
        problem.warnings = compiled.wbo.warnings.clone();
        if compiled.wbo.has_soft {
            let rules = compiled
                .wbo
                .soft
                .iter()
                .cloned()
                .zip(soft_aux_vars)
                .map(|(s, aux_var)| SoftRule {
                    index: s.index,
                    weight: s.weight,
                    label: s.label,
                    aux_var,
                    check: SoftCheck::Pb {
                        terms: s.terms,
                        relation: s.relation,
                        bound: s.bound,
                    },
                })
                .collect();
            problem.soft = Some(SoftContext {
                user_variables: compiled.wbo.variables,
                hard_constraints,
                base_objective: compiled.wbo.objective.clone(),
                rules,
                dimacs_model: false,
            });
        }
        problem.json_model = Some(compiled);
        Ok(problem)
    }
    /// Texto en formato WCNF (MaxSAT 2022 `h ... 0` / `<peso> ... 0` o `p wcnf ... [<top>]`),
    /// con soporte de etiquetas `c @label <nombre>`.
    pub fn wcnf(text: &str) -> Result<Self, SolveError> {
        let wcnf = parse_wcnf(text).map_err(SolveError::Input)?;
        let mut pb = opb::Problem {
            variables: wcnf.variables,
            objective: None,
            constraints: Vec::with_capacity(wcnf.hard.len() + wcnf.soft.len()),
        };
        let mut hard_labels: Vec<Option<String>> = Vec::with_capacity(wcnf.hard.len());
        for clause in &wcnf.hard {
            match normalize_clause_lits(&clause.literals) {
                None => pb.constraints.push(opb::Constraint { terms: Vec::new(), degree: 0 }),
                Some(norm) => pb.constraints.push(opb::Constraint {
                    terms: norm.into_iter().map(|l| (1, l)).collect(),
                    degree: 1,
                }),
            }
            hard_labels.push(clause.label.clone());
        }
        let hard_constraints = pb.constraints.len();

        let mut obj: Vec<(i64, i32)> = Vec::new();
        let mut rules: Vec<SoftRule> = Vec::with_capacity(wcnf.soft.len());
        for soft in wcnf.soft {
            let mut aux_var = None;
            if let Some(norm) = normalize_clause_lits(&soft.literals) {
                pb.variables = pb
                    .variables
                    .checked_add(1)
                    .ok_or_else(|| SolveError::Input("demasiadas variables al codificar clausulas blandas WCNF".into()))?;
                let aux_lit = i32::try_from(pb.variables)
                    .map_err(|_| SolveError::Input("demasiadas variables al codificar clausulas blandas WCNF".into()))?;
                let mut terms: Vec<(i64, i32)> = norm.into_iter().map(|l| (1, l)).collect();
                terms.push((1, aux_lit));
                pb.constraints.push(opb::Constraint { terms, degree: 1 });
                obj.push((soft.weight, aux_lit));
                aux_var = Some(pb.variables);
            }
            rules.push(SoftRule {
                index: soft.index,
                weight: soft.weight,
                label: soft.label,
                aux_var,
                check: SoftCheck::Clause(soft.literals),
            });
        }
        pb.objective = (!obj.is_empty()).then_some(obj);

        let mut problem = Self::pb(pb)?;
        problem.labels = hard_labels;
        problem.warnings = wcnf.warnings;
        problem.soft = Some(SoftContext {
            user_variables: wcnf.variables,
            hard_constraints,
            base_objective: None,
            rules,
            dimacs_model: true,
        });
        Ok(problem)
    }
    /// Lee un fichero: JSON de alto nivel si termina en `.json`, OPB/WBO si termina en `.opb` o `.wbo`,
    /// WCNF si termina en `.wcnf` o tiene formato MaxSAT 2022 (`h ... 0` / `p wcnf`), y DIMACS CNF en otro caso.
    pub fn from_file(path: impl AsRef<Path>) -> Result<Self, SolveError> {
        let path = path.as_ref();
        let text = std::fs::read_to_string(path).map_err(at_path(path))?;
        let ext = path.extension().and_then(|e| e.to_str());
        let parsed = if ext.is_some_and(|e| e.eq_ignore_ascii_case("json")) {
            Self::json(&text)
        } else if ext.is_some_and(|e| e.eq_ignore_ascii_case("opb") || e.eq_ignore_ascii_case("wbo")) {
            Self::opb(&text)
        } else if ext.is_some_and(|e| e.eq_ignore_ascii_case("wcnf")) || looks_like_wcnf(&text) {
            Self::wcnf(&text)
        } else {
            Self::dimacs(&text)
        };
        let mut problem = parsed.map_err(|error| SolveError::Input(format!("{}: {error}", path.display())))?;
        problem.file = Some(path.to_owned());
        Ok(problem)
    }
    /// Las clausulas, si el problema es CNF puro.
    pub fn formula(&self) -> Option<&Formula> {
        match &self.instance {
            Instance::Cnf(formula) => Some(formula),
            Instance::Pb(_) => None,
        }
    }
    pub fn variables(&self) -> u32 {
        if let Some(soft) = &self.soft {
            return soft.user_variables;
        }
        match &self.instance {
            Instance::Cnf(formula) => last_variable(formula),
            Instance::Pb(problem) => problem.variables,
        }
    }
    /// Clausulas o restricciones.
    pub fn constraints(&self) -> usize {
        if let Some(soft) = &self.soft {
            return soft.hard_constraints + soft.rules.len();
        }
        match &self.instance {
            Instance::Cnf(formula) => formula.len(),
            Instance::Pb(problem) => problem.constraints.len(),
        }
    }
    /// `true` para instancias DIMACS (`.cnf` o `.wcnf`) cuyo formato de salida natural es `v 1 -2 0`.
    pub fn prefers_dimacs_model(&self) -> bool {
        matches!(self.instance, Instance::Cnf(_)) || self.soft.as_ref().is_some_and(|s| s.dimacs_model)
    }
    /// Avisos no fatales detectados durante la lectura o analisis del problema.
    pub fn warnings(&self) -> &[Warning] {
        &self.warnings
    }
    /// `true` si el problema proviene de un modelo JSON de alto nivel (con nombres de variables).
    pub fn is_json_model(&self) -> bool {
        self.json_model.is_some()
    }
}

fn last_variable(formula: &Formula) -> u32 {
    formula.iter().flatten().map(|literal| literal.unsigned_abs()).max().unwrap_or(0)
}

/// Avance de la busqueda, una instantanea aproximada.
#[derive(Clone, Copy, Debug)]
pub struct Progress {
    pub elapsed: Duration,
    pub conflicts: u64,
    pub restarts: u64,
    pub lbd_sum: u64,
    pub cubes_closed: u64,
    pub cubes_total: u64,
    pub trace_bytes: u64,
    pub trace_lines: u64,
    pub trace_truncated: bool,
    /// Ya se ha pedido la parada, por tiempo o desde fuera.
    pub stopping: bool,
}

#[derive(Clone, Copy, Debug)]
pub enum Event {
    Progress(Progress),
    /// Una solucion mejor de un `.opb` con objetivo, ya comprobada.
    Improved { cost: i128 },
}
impl Event {
    pub fn to_json(&self) -> String {
        match self {
            Self::Improved { cost } => format!("{{\"event\":\"improved\",\"cost\":{cost}}}"),
            Self::Progress(progress) => format!(
                "{{\"event\":\"progress\",\"elapsed_ms\":{:.3},\"conflicts\":{},\"restarts\":{},\"cubes_closed\":{},\"cubes_total\":{},\"trace_bytes\":{},\"trace_truncated\":{},\"stopping\":{}}}",
                progress.elapsed.as_secs_f64() * 1000.0, progress.conflicts, progress.restarts, progress.cubes_closed,
                progress.cubes_total, progress.trace_bytes, progress.trace_truncated, progress.stopping,
            ),
        }
    }
}

/// Recibe los avisos desde otro hilo. Mientras no vuelve, no se atiende el limite de tiempo.
pub type EventHandler = Arc<dyn Fn(&Event) + Send + Sync>;

#[derive(Clone)]
pub struct Options {
    /// `None`: un hilo. `Some(k)`: enjambre de k hilos con una sola traza.
    pub workers: Option<usize>,
    /// Cubos por hilo del enjambre.
    pub cubes: usize,
    /// Los hilos del enjambre comparten clausulas.
    pub share: bool,
    /// Ruptura de simetrias.
    pub symmetry: bool,
    /// Capa de paridad.
    pub parity: bool,
    pub congruence: bool,
    /// Flips por variable del oraculo de busqueda local.
    pub flips: usize,
    /// Conflictos entre re-igniciones del oraculo; 0 lo apaga.
    pub interval: usize,
    /// Semilla del oraculo.
    pub seed: Option<u64>,
    /// Comprobar cada UNSAT y cada optimo con VeriPB. Sin VeriPB, `solve` falla antes de buscar.
    pub certify: bool,
    /// Conserva la traza; con la extension `.zst` se comprime al vuelo.
    pub proof: Option<PathBuf>,
    /// En un `.opb`, conserva la ultima CNF traducida.
    pub cnf: Option<PathBuf>,
    /// Tope de la traza en bytes. Superado, un UNSAT no queda certificado y se descarta.
    /// Por defecto 64 GiB al certificar y sin tope en otro caso.
    pub proof_cap: Option<u64>,
    /// Tiempo maximo, comprobacion incluida.
    pub timeout: Option<Duration>,
    /// Permite parar desde otro hilo.
    pub stop: Option<StopToken>,
    /// Recibe el avance y las mejoras.
    pub on_event: Option<EventHandler>,
    /// Cada cuanto se avisa del avance; sin valor, solo al pedir la parada.
    pub progress_interval: Option<Duration>,
    /// Solo las capas de simetria y paridad, sin busqueda: el resultado es `Status::Unknown`.
    pub preprocess_only: bool,
    /// Si es `true` y el problema resulta `Unsat`, extrae un subconjunto reducido de clausulas o
    /// restricciones (indices 1-based) que sigue siendo insatisfacible (`Solution::unsat_core`).
    pub core: bool,
    /// Presupuesto maximo opcional para la fase `--core` (si `None`, usa el tope por defecto
    /// acotado al tiempo restante menos un margen de seguridad).
    pub core_timeout: Option<Duration>,
    /// Asignacion orientativa parcial o completa (`--hint`) en literales DIMACS con signo.
    /// Solo orienta fases/incumbente inicial: nunca se impone como restriccion dura.
    pub hint: Option<Vec<i32>>,
}
/// Alias de [`Options`] para invocacion programatica.
pub type SolveOptions = Options;
impl Default for Options {
    fn default() -> Self {
        let hybrid = HybridConfig::default();
        Self {
            workers: None, cubes: SwarmConfig::default().cubes_per_worker, share: true, symmetry: hybrid.symmetry,
            parity: hybrid.parity, congruence: hybrid.congruence, flips: hybrid.oracle.flips_per_variable, interval: hybrid.reignition_interval,
            seed: None, certify: true, proof: None, cnf: None, proof_cap: None, timeout: None, stop: None,
            on_event: None, progress_interval: None, preprocess_only: false, core: false, core_timeout: None,
            hint: None,
        }
    }
}

/// Piezas experimentales del comando `motor`: prefiltro GPU y recubing. No son parte de la API
/// estable y ninguna de ellas admite un `.opb`.
#[derive(Default)]
pub struct Extras<'a> {
    pub filter: Option<CubeFilter<'a>>,
    pub recube: Option<RecubeConfig>,
    pub progress: Option<Arc<SwarmProgress>>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Status {
    Sat,
    Unsat,
    Optimum,
    Unknown,
}
impl Status {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Sat => "SAT",
            Self::Unsat => "UNSAT",
            Self::Optimum => "OPTIMUM",
            Self::Unknown => "UNKNOWN",
        }
    }
}

/// Por que termino antes de tener la respuesta completa.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Halt {
    Timeout,
    Cancelled,
    /// El resultado se descarto: el modelo no era valido o la prueba no se acepto.
    Rejected(String),
}

#[derive(Clone, Debug, Default)]
pub struct Stats {
    pub variables: u32,
    pub clauses: usize,
    /// Veces que se llamo al solver; mas de una al optimizar.
    pub passes: u32,
    pub symmetry: SymmetryStats,
    pub parity: ParityStats,
    pub congruence: CongruenceStats,
    pub search: SolveStats,
    pub search_ms: f64,
    pub cubes_generated: usize,
    pub cubes_started: usize,
    pub cubes_unsat: usize,
    pub cubes_cancelled: usize,
    pub cubes_yielded: usize,
    pub cubes_split: usize,
    pub trace_bytes: u64,
    pub trace_lines: u64,
    pub trace_dominances: u64,
    pub trace_deletions: u64,
    pub trace_truncated: bool,
    pub lns_iters: u64,
    pub lns_improved: u64,
    pub lns_sub_unsat: u64,
    pub lns_sub_budget: u64,
    pub lns_first_ms: Option<f64>,
}

#[derive(Clone, Debug)]
pub struct Solution {
    pub status: Status,
    /// Una entrada por variable, con su signo. Con `Status::Sat` y `Halt::Timeout`, en un `.opb`,
    /// es la mejor solucion encontrada, sin demostrar que sea optima.
    pub model: Option<Vec<i32>>,
    pub cost: Option<i128>,
    /// Cota inferior dual garantizada del objetivo (en `Optimum` coincide con `cost`).
    pub lower_bound: Option<i128>,
    /// Subconjunto reducido (indices 1-based) de clausulas/restricciones en conflicto si `Unsat` y `Options::core`.
    pub unsat_core: Option<Vec<usize>>,
    /// Etiquetas `@label` unicas (en orden de aparicion) asociadas a los elementos de `unsat_core`.
    pub core_labels: Option<Vec<String>>,
    /// `true` unicamente cuando se completo la comprobacion de minimidad por inclusion del `unsat_core`.
    pub core_minimal: bool,
    /// Reglas blandas incumplidas por el modelo (WBO / WCNF), o `None` si no hay reglas blandas o modelo.
    pub soft_violated: Option<Vec<SoftViolation>>,
    /// Valores decodificados por nombre original cuando el problema proviene de un modelo JSON de alto nivel.
    pub values: Option<Vec<(String, NamedValue)>>,
    /// Avisos no fatales detectados durante la lectura o analisis del problema.
    pub warnings: Vec<Warning>,
    /// El modelo se evaluo contra el problema.
    pub model_checked: bool,
    /// VeriPB acepto la prueba de UNSAT o de optimalidad.
    pub proof_checked: bool,
    pub halt: Option<Halt>,
    /// Traza conservada, si se pidio y el resultado es definitivo.
    pub proof: Option<PathBuf>,
    pub elapsed: Duration,
    pub stats: Stats,
}
impl Solution {
    /// Codigo de salida del comando: 10 SAT, 20 UNSAT, 30 optimo, 124 parada, 1 descartado.
    pub fn exit_code(&self) -> i32 {
        match (&self.halt, self.status) {
            (Some(Halt::Rejected(_)), _) => 1,
            (Some(_), _) => 124,
            (None, Status::Sat) => 10,
            (None, Status::Unsat) => 20,
            (None, Status::Optimum) => 30,
            (None, Status::Unknown) => 0,
        }
    }
    /// El resultado como un objeto JSON en una sola linea.
    pub fn to_json(&self) -> String {
        let mut out = String::with_capacity(512);
        let _ = write!(out, "{{\"status\":\"{}\",\"model\":", self.status.as_str());
        match &self.model {
            Some(model) => {
                out.push('[');
                for (index, literal) in model.iter().enumerate() {
                    let _ = write!(out, "{}{literal}", if index == 0 { "" } else { "," });
                }
                out.push(']');
            }
            None => out.push_str("null"),
        }
        match self.cost {
            Some(cost) => { let _ = write!(out, ",\"cost\":{cost}"); }
            None => out.push_str(",\"cost\":null"),
        }
        let (reason, detail) = match &self.halt {
            None => ("null".to_owned(), "null".to_owned()),
            Some(Halt::Timeout) => ("\"timeout\"".to_owned(), "null".to_owned()),
            Some(Halt::Cancelled) => ("\"cancelled\"".to_owned(), "null".to_owned()),
            Some(Halt::Rejected(why)) => ("\"rejected\"".to_owned(), json_string(why)),
        };
        let proof = self.proof.as_ref().map_or("null".to_owned(), |path| json_string(&path.to_string_lossy()));
        let lower_bound = self.lower_bound.map_or_else(|| "null".to_owned(), |lb| lb.to_string());
        let core = match &self.unsat_core {
            Some(indices) => {
                let mut buf = String::from("[");
                for (i, id) in indices.iter().enumerate() {
                    let _ = write!(buf, "{}{id}", if i == 0 { "" } else { "," });
                }
                buf.push(']');
                buf
            }
            None => "null".to_owned(),
        };
        let core_labels = match &self.core_labels {
            Some(labels) if !labels.is_empty() => {
                let mut buf = String::from("[");
                for (i, label) in labels.iter().enumerate() {
                    if i > 0 {
                        buf.push(',');
                    }
                    buf.push_str(&json_string(label));
                }
                buf.push(']');
                buf
            }
            _ => "null".to_owned(),
        };
        let soft_violated = match &self.soft_violated {
            Some(items) => {
                let mut buf = String::from("[");
                for (i, item) in items.iter().enumerate() {
                    if i > 0 {
                        buf.push(',');
                    }
                    let label = match &item.label {
                        Some(text) => json_string(text),
                        None => "null".to_owned(),
                    };
                    let _ = write!(
                        buf,
                        "{{\"index\":{},\"weight\":{},\"label\":{label}}}",
                        item.index, item.weight,
                    );
                }
                buf.push(']');
                buf
            }
            None => "null".to_owned(),
        };
        let warnings = warnings_to_json(&self.warnings);
        let values_fragment = match &self.values {
            Some(vals) => format!(",\"values\":{}", json_model::values_to_json(vals, json_string)),
            None => String::new(),
        };
        let stats = &self.stats;
        let lns_first_ms = stats.lns_first_ms.map_or_else(|| "null".to_owned(), |ms| format!("{ms:.3}"));
        let _ = write!(
            out,
            ",\"model_checked\":{},\"proof_checked\":{},\"reason\":{reason},\"schema\":{},\"detail\":{detail},\"proof\":{proof},\"lower_bound\":{lower_bound},\"core\":{core},\"core_labels\":{core_labels},\"core_minimal\":{},\"soft_violated\":{soft_violated},\"warnings\":{warnings}{values_fragment},\"elapsed_ms\":{:.3},\"stats\":{{\"variables\":{},\"clauses\":{},\"passes\":{},\"conflicts\":{},\"decisions\":{},\"restarts\":{},\"symmetry_generators\":{},\"parity_equations\":{},\"congruence_equivalences\":{},\"congruence_units\":{},\"cubes_generated\":{},\"cubes_unsat\":{},\"trace_bytes\":{},\"trace_truncated\":{},\"lns_iters\":{},\"lns_improved\":{},\"lns_sub_unsat\":{},\"lns_sub_budget\":{},\"lns_first_ms\":{lns_first_ms}}}}}",
            self.model_checked, self.proof_checked, JSON_SCHEMA_VERSION, self.core_minimal, self.elapsed.as_secs_f64() * 1000.0,
            stats.variables, stats.clauses, stats.passes, stats.search.conflicts, stats.search.decisions, stats.search.restarts,
            stats.symmetry.generators, stats.parity.equations, stats.congruence.equivalences, stats.congruence.units, stats.cubes_generated, stats.cubes_unsat, stats.trace_bytes, stats.trace_truncated,
            stats.lns_iters, stats.lns_improved, stats.lns_sub_unsat, stats.lns_sub_budget,
        );
        out
    }
}

/// Serializa una lista de [`Warning`] como array JSON (`[]` si esta vacia).
pub fn warnings_to_json(warnings: &[Warning]) -> String {
    let mut buf = String::from("[");
    for (i, w) in warnings.iter().enumerate() {
        if i > 0 {
            buf.push(',');
        }
        let line = w.line.map_or_else(|| "null".to_owned(), |n| n.to_string());
        let _ = write!(
            buf,
            "{{\"code\":{},\"line\":{line},\"message\":{},\"suggestion\":{}}}",
            json_string(&w.code),
            json_string(&w.message),
            json_string(&w.suggestion),
        );
    }
    buf.push(']');
    buf
}

/// Una cadena como literal JSON, comillas incluidas.
pub fn json_string(text: &str) -> String {
    let mut out = String::with_capacity(text.len() + 2);
    out.push('"');
    for character in text.chars() {
        match character {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            control if u32::from(control) < 0x20 => { let _ = write!(out, "\\u{:04x}", u32::from(control)); }
            other => out.push(other),
        }
    }
    out.push('"');
    out
}

// Lo que el vigilante puede ver de la traza mientras el motor trabaja.
#[derive(Default)]
struct Gauge {
    bytes: AtomicU64,
    lines: AtomicU64,
    truncated: AtomicBool,
}
impl Gauge {
    fn reset(&self) {
        self.bytes.store(0, Ordering::Relaxed);
        self.lines.store(0, Ordering::Relaxed);
        self.truncated.store(false, Ordering::Relaxed);
    }
}

// Destino de la traza: el fichero tal cual o, si termina en .zst, el anillo y su compresor.
enum TraceFile {
    Plain(File),
    Compressed(RingWriter, ZstdSink),
}
impl TraceFile {
    fn create(path: &Path) -> io::Result<Self> {
        if path.extension().is_some_and(|extension| extension == "zst") {
            let (ring, sink) = chronos_vfs::zstd_bridge(path, TRACE_RING_BYTES, ZstdConfig::default())?;
            return Ok(Self::Compressed(ring, sink));
        }
        File::create(path).map(Self::Plain)
    }
    // Sin esperar al compresor, el fichero podria estar a medias al pasarselo a VeriPB.
    fn close(self) -> io::Result<()> {
        match self {
            Self::Plain(mut file) => file.flush(),
            Self::Compressed(ring, sink) => {
                ring.close();
                sink.join().map(|_| ())
            }
        }
    }
}
impl Write for TraceFile {
    fn write(&mut self, buffer: &[u8]) -> io::Result<usize> {
        match self {
            Self::Plain(file) => file.write(buffer),
            Self::Compressed(ring, _) => ring.write(buffer),
        }
    }
    fn flush(&mut self) -> io::Result<()> {
        match self {
            Self::Plain(file) => file.flush(),
            Self::Compressed(ring, _) => ring.flush(),
        }
    }
}

// Cuenta lo que pasa hacia el fichero y deja de escribir al superar el tope: una traza
// truncada no certifica nada, pero la busqueda no se pierde por llenar el disco.
struct Meter<W: Write> {
    sink: W,
    gauge: Arc<Gauge>,
    cap: u64,
}
impl<W: Write> Write for Meter<W> {
    fn write(&mut self, buffer: &[u8]) -> io::Result<usize> {
        if self.gauge.truncated.load(Ordering::Relaxed) {
            return Ok(buffer.len());
        }
        if self.gauge.bytes.load(Ordering::Relaxed) + buffer.len() as u64 > self.cap {
            self.gauge.truncated.store(true, Ordering::Relaxed);
            return Ok(buffer.len());
        }
        self.sink.write_all(buffer)?;
        self.gauge.bytes.fetch_add(buffer.len() as u64, Ordering::Relaxed);
        let lines = buffer.iter().filter(|&&byte| byte == b'\n').count();
        self.gauge.lines.fetch_add(lines as u64, Ordering::Relaxed);
        Ok(buffer.len())
    }
    fn flush(&mut self) -> io::Result<()> {
        self.sink.flush()
    }
}

// Carpeta propia de cada resolucion, para que varias a la vez no se pisen. Se borra al salir.
struct Workspace(PathBuf);
impl Workspace {
    fn create() -> Result<Self, SolveError> {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let folder = std::env::temp_dir().join(format!("motor-{}-{id}", std::process::id()));
        std::fs::create_dir_all(&folder).map_err(at_path(&folder))?;
        Ok(Self(folder))
    }
}
impl Drop for Workspace {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

const CAUSE_NONE: u8 = 0;
const CAUSE_TIMEOUT: u8 = 1;
const CAUSE_CANCELLED: u8 = 2;

struct Context<'r> {
    options: &'r Options,
    certify: bool,
    cap: u64,
    progress: &'r SwarmProgress,
    gauge: &'r Arc<Gauge>,
    cause: &'r AtomicU8,
    warnings: &'r [Warning],
    started: Instant,
}
impl Context<'_> {
    fn stopping(&self) -> bool {
        self.progress.stop.load(Ordering::Acquire)
    }
    fn halt(&self) -> Halt {
        if self.cause.load(Ordering::Acquire) == CAUSE_TIMEOUT { Halt::Timeout } else { Halt::Cancelled }
    }
    fn config(&self) -> HybridConfig {
        let mut config = HybridConfig { symmetry: self.options.symmetry, parity: self.options.parity, congruence: self.options.congruence, ..HybridConfig::default() };
        config.oracle.flips_per_variable = self.options.flips;
        config.reignition_interval = self.options.interval;
        if let Some(seed) = self.options.seed {
            config.oracle.seed = seed;
        }
        config
    }
    fn open_trace(&self, path: &Path, clauses: usize) -> Result<PbProof<Meter<TraceFile>>, SolveError> {
        let sink = TraceFile::create(path).map_err(at_path(path))?;
        Ok(PbProof::new(Meter { sink, gauge: Arc::clone(self.gauge), cap: self.cap }, clauses))
    }
    fn finish(&self, mut stats: Stats, status: Status, halt: Option<Halt>) -> Solution {
        stats.trace_bytes = self.gauge.bytes.load(Ordering::Relaxed);
        stats.trace_lines = self.gauge.lines.load(Ordering::Relaxed);
        stats.trace_truncated = self.gauge.truncated.load(Ordering::Relaxed);
        Solution {
            status, model: None, cost: None, lower_bound: None, unsat_core: None, core_labels: None, core_minimal: false,
            soft_violated: None, values: None, warnings: self.warnings.to_vec(), model_checked: false, proof_checked: false, halt,
            proof: None, elapsed: self.started.elapsed(), stats,
        }
    }
}

/// Resuelve `problem` y comprueba el resultado. Un `Err` significa que no se pudo intentar;
/// un intento que no llega a una respuesta devuelve `Status::Unknown` y su [`Halt`].
pub fn solve(problem: &Problem, options: &Options) -> Result<Solution, SolveError> {
    solve_with(problem, options, Extras::default())
}

/// [`solve`] con las piezas experimentales de [`Extras`].
pub fn solve_with(problem: &Problem, options: &Options, extras: Extras<'_>) -> Result<Solution, SolveError> {
    // Una afirmacion interna rota no debe tirar el programa que nos ha integrado.
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| run(problem, options, extras))).unwrap_or_else(|panic| {
        let message = panic.downcast_ref::<String>().map(String::as_str)
            .or_else(|| panic.downcast_ref::<&str>().copied()).unwrap_or("panico sin mensaje");
        Err(SolveError::Internal(format!("Fallo interno del motor: {message}")))
    })
}

fn run(problem: &Problem, options: &Options, mut extras: Extras<'_>) -> Result<Solution, SolveError> {
    let started = Instant::now();
    let certify = options.certify && !options.preprocess_only;
    let invalid = |message: &str| Err(SolveError::Input(message.to_owned()));
    if extras.recube.is_some() && certify {
        return invalid("recubing no emite traza y su UNSAT no se puede verificar");
    }
    if extras.recube.is_some() && options.proof.is_some() {
        return invalid("recubing no emite traza: no admite proof");
    }
    if (extras.recube.is_some() || extras.filter.is_some()) && options.workers.is_none() {
        return invalid("recubing y el prefiltro exigen workers");
    }
    if options.preprocess_only && matches!(problem.instance, Instance::Pb(_)) {
        return invalid("preprocess_only solo admite CNF");
    }
    let hint = validate_and_filter_hint(options.hint.as_deref(), problem.variables())?;
    if certify {
        verifier::ensure_available().map_err(SolveError::Verifier)?;
    }
    let progress = extras.progress.take().unwrap_or_default();
    let gauge = Arc::new(Gauge::default());
    let cause = AtomicU8::new(CAUSE_NONE);
    let cap = options.proof_cap.unwrap_or(if certify { DEFAULT_PROOF_CAP } else { u64::MAX });
    let context = Context {
        options, certify, cap, progress: &progress, gauge: &gauge, cause: &cause, warnings: &problem.warnings, started,
    };
    std::thread::scope(|scope| {
        let (done, finished) = mpsc::channel::<()>();
        let watched = options.timeout.is_some() || options.stop.is_some() || options.on_event.is_some();
        if watched {
            let context = &context;
            scope.spawn(move || watch(context, &finished));
        }
        let result = match &problem.instance {
            Instance::Cnf(formula) => run_cnf(formula, &problem.labels, &hint, problem.file.as_deref(), &context, extras),
            Instance::Pb(instance) if extras.filter.is_none() && extras.recube.is_none() => {
                run_pb(
                    instance,
                    &problem.labels,
                    problem.soft.as_ref(),
                    problem.json_model.as_ref(),
                    &hint,
                    problem.file.as_deref(),
                    &context,
                )
            }
            Instance::Pb(_) => invalid("recubing y el prefiltro no admiten un .opb"),
        };
        drop(done);
        result
    })
}

// Vigilante: limite de tiempo, parada pedida desde fuera y avisos de avance. No toca el motor:
// solo levanta `progress.stop`, una y otra vez, porque el enjambre lo baja si acaba con modelo.
fn watch(context: &Context<'_>, finished: &mpsc::Receiver<()>) {
    let options = context.options;
    let mut next = options.progress_interval;
    let mut announced = false;
    loop {
        let elapsed = context.started.elapsed();
        let expired = options.timeout.is_some_and(|limit| elapsed >= limit);
        let cancelled = options.stop.as_ref().is_some_and(StopToken::is_stopped);
        if expired || cancelled {
            let cause = if expired { CAUSE_TIMEOUT } else { CAUSE_CANCELLED };
            let _ = context.cause.compare_exchange(CAUSE_NONE, cause, Ordering::AcqRel, Ordering::Acquire);
            context.progress.stop.store(true, Ordering::Release);
        }
        let stopping = expired || cancelled;
        let beat = next.is_some_and(|due| elapsed >= due);
        if beat {
            next = next.zip(options.progress_interval).map(|(due, step)| due + step);
        }
        if let Some(handler) = options.on_event.as_ref().filter(|_| beat || (stopping && !announced)) {
            let (observer, gauge) = (context.progress, context.gauge);
            handler(&Event::Progress(Progress {
                elapsed,
                conflicts: observer.conflicts.load(Ordering::Relaxed),
                restarts: observer.restarts.load(Ordering::Relaxed),
                lbd_sum: observer.lbd_sum.load(Ordering::Relaxed),
                cubes_closed: observer.cubes_closed.load(Ordering::Relaxed),
                cubes_total: observer.cubes_total.load(Ordering::Relaxed),
                trace_bytes: gauge.bytes.load(Ordering::Relaxed),
                trace_lines: gauge.lines.load(Ordering::Relaxed),
                trace_truncated: gauge.truncated.load(Ordering::Relaxed),
                stopping,
            }));
        }
        announced |= stopping;
        if !matches!(finished.recv_timeout(WATCH_POLL), Err(mpsc::RecvTimeoutError::Timeout)) {
            return;
        }
    }
}

struct Searched {
    model: Option<Vec<i32>>,
    stopped: bool,
}

// Una llamada al solver, en serie o con el enjambre, con traza si hay donde dejarla.
fn search(
    formula: &Formula, trace: Option<&Path>, hint: &[i32], context: &Context<'_>, filter: Option<CubeFilter<'_>>,
    recube: Option<RecubeConfig>, stats: &mut Stats,
) -> Result<Searched, SolveError> {
    let (options, config, observer) = (context.options, context.config(), context.progress);
    stats.passes += 1;
    if let Some(workers) = options.workers {
        let swarm = SwarmConfig {
            workers, cubes_per_worker: options.cubes, share_enabled: options.share, ..SwarmConfig::default()
        };
        // La traza se abre antes del enjambre y se cierra despues: el compresor tiene que acabar.
        let report = if let Some(path) = trace {
            let mut proof = context.open_trace(path, formula.len())?;
            let report = hybrid::solve_hybrid_parallel_with_proof_hint(formula, config, swarm, hint, Some(observer), filter, &mut proof);
            stats.trace_dominances += proof.dominances();
            stats.trace_deletions += proof.deletions();
            proof.finish().map_err(at_path(path))?.sink.close().map_err(at_path(path))?;
            report
        } else if let Some(recube) = recube {
            hybrid::solve_hybrid_parallel_with_recubing_hint(formula, config, swarm, recube, hint, Some(observer), filter)
        } else {
            hybrid::solve_hybrid_parallel_with_filter_hint(formula, config, swarm, hint, Some(observer), filter)
        };
        let swarm = &report.swarm;
        (stats.symmetry, stats.parity, stats.congruence) = (report.symmetry, report.parity, report.congruence);
        stats.search.add_search(swarm.total);
        stats.search_ms += report.conquer_ms;
        stats.cubes_generated += swarm.cubes_generated;
        stats.cubes_started += swarm.cubes_started;
        stats.cubes_unsat += swarm.cubes_unsat;
        stats.cubes_cancelled += swarm.cubes_cancelled;
        stats.cubes_yielded += swarm.cubes_yielded;
        stats.cubes_split += swarm.cubes_split;
        return Ok(Searched { stopped: swarm.stopped, model: report.model });
    }
    let report = if let Some(path) = trace {
        let mut proof = context.open_trace(path, formula.len())?;
        let report = hybrid::solve_hybrid_observed_with_hint(formula, config, hint, Some(&mut proof), Some(observer));
        stats.trace_dominances += proof.dominances();
        stats.trace_deletions += proof.deletions();
        proof.finish().map_err(at_path(path))?.sink.close().map_err(at_path(path))?;
        report
    } else {
        hybrid::solve_hybrid_observed_with_hint(formula, config, hint, None, Some(observer))
    };
    (stats.symmetry, stats.parity, stats.congruence) = (report.symmetry, report.parity, report.congruence);
    stats.search.add_search(report.cdcl);
    stats.search_ms += report.cdcl_ms;
    Ok(Searched { model: report.model, stopped: report.stopped })
}

// Las dos capas previas a la busqueda, cada una sobre la formula original.
fn preprocess_only(formula: &Formula, context: &Context<'_>, mut stats: Stats) -> Result<Solution, SolveError> {
    let options = context.options;
    if options.symmetry {
        let start = Instant::now();
        let breaking = match &options.proof {
            Some(path) => {
                let mut proof = context.open_trace(path, formula.len())?;
                let breaking = hybrid::symmetry::break_symmetries_with_proof(formula, Some(&mut proof));
                stats.trace_dominances = proof.dominances();
                stats.trace_deletions = proof.deletions();
                proof.finish().map_err(at_path(path))?.sink.close().map_err(at_path(path))?;
                breaking
            }
            None => hybrid::symmetry::break_symmetries(formula),
        };
        stats.symmetry = SymmetryStats {
            generators: breaking.generators.len(), clauses: breaking.clauses.len(),
            ms: start.elapsed().as_secs_f64() * 1000.0,
        };
    }
    if options.parity {
        let start = Instant::now();
        stats.parity.equations = hybrid::parity::reduce_parity(formula).equations;
        stats.parity.ms = start.elapsed().as_secs_f64() * 1000.0;
    }
    Ok(context.finish(stats, Status::Unknown, None))
}

fn run_cnf(
    formula: &Formula, labels: &[Option<String>], hint: &[i32], file: Option<&Path>, context: &Context<'_>, extras: Extras<'_>,
) -> Result<Solution, SolveError> {
    let options = context.options;
    let variables = last_variable(formula);
    let mut stats = Stats { variables, clauses: formula.len(), ..Stats::default() };
    if options.preprocess_only {
        return preprocess_only(formula, context, stats);
    }
    // Con hint y sin archivo de prueba solicitado, intenta una sonda acotada directa sin ruptura
    // de simetrias: si el hint guia a un modelo valido (incluso en formulas simetricas), responde
    // al instante; si falla o es UNSAT, cae a la busqueda completa/certificada sin comprometer nada.
    if !hint.is_empty() && options.proof.is_none() && extras.filter.is_none() && extras.recube.is_none() {
        let probe_start = Instant::now();
        let (probe_model, probe_stats) = hybrid::cdcl::solve_cdcl_hint_probe(formula, hint, 64, Some(context.progress));
        if let Some(model) = probe_model.filter(|m| verify_model(formula, m)) {
            stats.passes = 1;
            stats.search.add_search(probe_stats);
            stats.search_ms = probe_start.elapsed().as_secs_f64() * 1000.0;
            let mut solution = context.finish(stats, Status::Sat, None);
            solution.model = Some(model);
            solution.model_checked = true;
            return Ok(solution);
        }
    }
    let workspace = if context.certify { Some(Workspace::create()?) } else { None };
    let temporary = workspace.as_ref().filter(|_| options.proof.is_none()).map(|workspace| workspace.0.join("f.pbp"));
    let trace = options.proof.as_deref().or(temporary.as_deref());
    let searched = search(formula, trace, hint, context, extras.filter, extras.recube, &mut stats)?;
    if let Some(model) = searched.model {
        if !verify_model(formula, &model) {
            let halt = Halt::Rejected("el modelo no satisface la formula del fichero".into());
            return Ok(context.finish(stats, Status::Unknown, Some(halt)));
        }
        let mut solution = context.finish(stats, Status::Sat, None);
        solution.model = Some(model);
        solution.model_checked = true;
        solution.proof = options.proof.clone();
        return Ok(solution);
    }
    if searched.stopped {
        return Ok(context.finish(stats, Status::Unknown, Some(context.halt())));
    }
    let (Some(workspace), Some(trace)) = (&workspace, trace) else {
        let mut solution = context.finish(stats, Status::Unsat, None);
        solution.proof = options.proof.clone();
        if options.core {
            let has_parity = solution.stats.parity.equations > 0;
            apply_core_result(&mut solution, extract_cnf_core(formula, has_parity, context), labels);
            solution.elapsed = context.started.elapsed();
        }
        return Ok(solution);
    };
    let written = workspace.0.join("f.cnf");
    let cnf = match file {
        Some(file) => file,
        None => {
            write_dimacs(&written, variables, formula).map_err(at_path(&written))?;
            &written
        }
    };
    let verdict = verify(cnf, trace, context)?;
    let mut solution = match verdict {
        None => context.finish(stats, Status::Unsat, None),
        Some(halt) => context.finish(stats, Status::Unknown, Some(halt)),
    };
    solution.proof_checked = solution.status == Status::Unsat;
    if solution.proof_checked {
        solution.proof = options.proof.clone();
    }
    if solution.status == Status::Unsat && options.core {
        let has_parity = solution.stats.parity.equations > 0;
        apply_core_result(&mut solution, extract_cnf_core(formula, has_parity, context), labels);
        solution.elapsed = context.started.elapsed();
    }
    Ok(solution)
}

/// Calcula el presupuesto dedicado a la fase `--core` respetando el margen de seguridad respecto
/// al `timeout` global para que un `UNSAT` ya demostrado jamás expire ni quede colgado.
fn compute_core_budget(context: &Context<'_>) -> Duration {
    if context.options.stop.as_ref().is_some_and(StopToken::is_stopped) || context.stopping() {
        return Duration::ZERO;
    }
    let mut budget = context.options.core_timeout.unwrap_or(CORE_DEFAULT_CAP);
    if let Some(limit) = context.options.timeout {
        let remaining = limit.saturating_sub(context.started.elapsed());
        let safe = remaining.saturating_sub(CORE_SAFETY_MARGIN);
        budget = budget.min(safe);
    }
    budget
}

enum CoreCheck {
    /// Subconjunto demostrado UNSAT; opcionalmente devuelve los elementos usados en la refutación.
    Unsat(Option<Vec<usize>>),
    Sat,
    Unknown,
}

/// Controlador de presupuesto dedicado para sondas `--core`: vigila el tiempo global,
/// el tope por sonda (`CORE_PROBE_CAP`) y cancelación externa sin alterar `Status::Unsat`.
struct CoreGuard<'a> {
    context: &'a Context<'a>,
    budget: Duration,
    started: Instant,
    probe_progress: &'a SwarmProgress,
    probe_deadline_ns: &'a AtomicU64,
    probes: usize,
    max_probes: usize,
    aborted: bool,
    inconclusive: bool,
}

impl<'a> CoreGuard<'a> {
    fn budget_exhausted(&self) -> bool {
        self.started.elapsed() >= self.budget
            || self.context.stopping()
            || self.context.options.stop.as_ref().is_some_and(StopToken::is_stopped)
    }

    fn run_probe<F>(&mut self, mut f: F) -> CoreCheck
    where
        F: FnMut(&SwarmProgress) -> CoreCheck,
    {
        if self.aborted || self.probes >= self.max_probes || self.budget_exhausted() {
            self.aborted = true;
            return CoreCheck::Unknown;
        }
        let elapsed = self.started.elapsed();
        let remaining = self.budget.saturating_sub(elapsed);
        if remaining < Duration::from_millis(5) {
            self.aborted = true;
            return CoreCheck::Unknown;
        }
        let per_probe = CORE_PROBE_CAP.min(remaining);
        self.probe_progress.stop.store(false, Ordering::Release);
        let p_deadline = (elapsed + per_probe).as_nanos().min(u64::MAX as u128) as u64;
        self.probe_deadline_ns.store(p_deadline, Ordering::Release);
        self.probes += 1;
        let verdict = f(self.probe_progress);
        self.probe_deadline_ns.store(u64::MAX, Ordering::Release);
        if matches!(verdict, CoreCheck::Unknown) {
            self.inconclusive = true;
            if self.budget_exhausted() {
                self.aborted = true;
            }
        }
        verdict
    }
}

/// Ejecuta `body` con un hilo vigilante local acotado estrictamente a `compute_core_budget(context)`.
fn with_core_budget<T, F>(context: &Context<'_>, max_probes: usize, body: F) -> Option<T>
where
    F: FnOnce(&mut CoreGuard<'_>) -> Option<T>,
{
    let budget = compute_core_budget(context);
    if budget < CORE_MIN_BUDGET {
        return None;
    }
    let started = Instant::now();
    let budget_ns = budget.as_nanos().min(u64::MAX as u128) as u64;
    let probe_progress = SwarmProgress::default();
    let probe_deadline_ns = AtomicU64::new(u64::MAX);

    std::thread::scope(|scope| {
        let (done_tx, done_rx) = mpsc::channel::<()>();
        let progress_ref = &probe_progress;
        let deadline_ref = &probe_deadline_ns;
        scope.spawn(move || loop {
            let now_ns = started.elapsed().as_nanos().min(u64::MAX as u128) as u64;
            let core_expired = now_ns >= budget_ns;
            let probe_expired = now_ns >= deadline_ref.load(Ordering::Acquire);
            let cancelled = context.options.stop.as_ref().is_some_and(StopToken::is_stopped);
            if core_expired || probe_expired || cancelled || context.stopping() {
                progress_ref.stop.store(true, Ordering::Release);
            }
            if !matches!(done_rx.recv_timeout(CORE_WATCH_POLL), Err(mpsc::RecvTimeoutError::Timeout)) {
                return;
            }
        });

        let mut guard = CoreGuard {
            context,
            budget,
            started,
            probe_progress: &probe_progress,
            probe_deadline_ns: &probe_deadline_ns,
            probes: 0,
            max_probes,
            aborted: false,
            inconclusive: false,
        };
        let result = body(&mut guard);
        drop(done_tx);
        result
    })
}

struct CoreExtraction {
    core: Option<Vec<usize>>,
    minimal: bool,
}

impl CoreExtraction {
    fn none() -> Self {
        Self { core: None, minimal: false }
    }
}

fn build_core_labels(core: Option<&[usize]>, labels: &[Option<String>]) -> Option<Vec<String>> {
    let core = core?;
    if core.is_empty() || labels.is_empty() {
        return None;
    }
    let mut out: Vec<String> = Vec::new();
    for &idx in core {
        if let Some(Some(label)) = idx.checked_sub(1).and_then(|i| labels.get(i)) {
            if !out.iter().any(|existing| existing == label) {
                out.push(label.clone());
            }
        }
    }
    (!out.is_empty()).then_some(out)
}

fn apply_core_result(solution: &mut Solution, extracted: CoreExtraction, labels: &[Option<String>]) {
    let core_labels = build_core_labels(extracted.core.as_deref(), labels);
    let minimal = extracted.core.as_ref().is_some_and(|c| !c.is_empty()) && extracted.minimal;
    solution.unsat_core = extracted.core;
    solution.core_labels = core_labels;
    solution.core_minimal = minimal;
}

/// Reducción recursiva por bloques estilo QuickXplain (Junker, AAAI 2004) con poda guiada por
/// conflicto: si `probe(B)` demuestra `UNSAT` devolviendo el subconjunto `used`, poda de inmediato
/// las ramas candidatas fuera de `used`.
///
/// Invariante anytime: si se agota el presupuesto en mitad de la recursión, devuelve
/// conservadoramente los candidatos pendientes sin descartar ninguno, garantizando que el
/// resultado devuelto es SIEMPRE `UNSAT` (y jamás altera `Status::Unsat` ni el código `20`).
/// Solo marca `minimal = true` si TODA la recursión completó sin abortos ni sondas `Unknown`.
struct QuickXplain<'a, 'b, F> {
    guard: &'a mut CoreGuard<'b>,
    probe: F,
    best_core: Vec<usize>,
    qx_aborted: bool,
    qx_inconclusive: bool,
}

impl<'a, 'b, F> QuickXplain<'a, 'b, F>
where
    F: FnMut(&[usize], &SwarmProgress) -> CoreCheck,
{
    fn check(&mut self, subset: &[usize]) -> CoreCheck {
        let probe = &mut self.probe;
        let verdict = self.guard.run_probe(|progress| probe(subset, progress));
        if matches!(verdict, CoreCheck::Unknown) {
            self.qx_inconclusive = true;
        }
        if self.guard.aborted {
            self.qx_aborted = true;
        }
        if let CoreCheck::Unsat(ref opt_used) = verdict {
            if let Some(used) = opt_used {
                if !used.is_empty() && used.len() < self.best_core.len() {
                    self.best_core = used.clone();
                }
            } else if !subset.is_empty() && subset.len() < self.best_core.len() {
                self.best_core = subset.to_vec();
            }
        }
        verdict
    }

    /// Precondición: `bg U cands` es `UNSAT`.
    /// Devuelve `(selected <= cands, used_if_bg_unsat)` tal que `bg U selected` es `UNSAT`.
    fn qx(&mut self, bg: &[usize], delta_nonempty: bool, cands: &[usize]) -> (Vec<usize>, Option<Vec<usize>>) {
        if cands.is_empty() {
            return (Vec::new(), None);
        }
        if self.guard.aborted || self.guard.budget_exhausted() {
            self.guard.aborted = true;
            self.qx_aborted = true;
            return (cands.to_vec(), None);
        }
        if delta_nonempty {
            match self.check(bg) {
                CoreCheck::Unsat(opt_used) => return (Vec::new(), opt_used),
                CoreCheck::Sat | CoreCheck::Unknown => {}
            }
        }
        if cands.len() == 1 {
            return (vec![cands[0]], None);
        }
        if self.guard.aborted || self.guard.budget_exhausted() {
            self.guard.aborted = true;
            self.qx_aborted = true;
            return (cands.to_vec(), None);
        }

        let mid = cands.len() / 2;
        let (c1, c2) = cands.split_at(mid);

        let mut bg_c1 = Vec::with_capacity(bg.len() + c1.len());
        bg_c1.extend_from_slice(bg);
        bg_c1.extend_from_slice(c1);
        let (d2, bg_c1_used) = self.qx(&bg_c1, true, c2);

        // Poda conflict-driven: si `bg U c1` ya fue UNSAT con núcleo `used`, descartar de `c1`
        // cualquier elemento que no intervino en esa refutación antes de la segunda recursión.
        let c1_next: Vec<usize> = if d2.is_empty() {
            if let Some(mut used) = bg_c1_used {
                used.sort_unstable();
                used.dedup();
                c1.iter().copied().filter(|id| used.binary_search(id).is_ok()).collect()
            } else {
                c1.to_vec()
            }
        } else {
            c1.to_vec()
        };

        let mut bg_d2 = Vec::with_capacity(bg.len() + d2.len());
        bg_d2.extend_from_slice(bg);
        bg_d2.extend_from_slice(&d2);
        let (mut d1, _) = self.qx(&bg_d2, !d2.is_empty(), &c1_next);
        d1.extend(d2);
        (d1, None)
    }

    fn minimize(mut self, initial: Vec<usize>) -> (Vec<usize>, bool) {
        if initial.len() <= 1 {
            return (initial, true);
        }
        let (mut qx_core, _) = self.qx(&[], false, &initial);
        qx_core.sort_unstable();
        qx_core.dedup();
        let exact_mus = !self.qx_aborted && !self.qx_inconclusive && !qx_core.is_empty();
        if exact_mus {
            return (qx_core, true);
        }
        self.best_core.sort_unstable();
        self.best_core.dedup();
        let best = if !self.best_core.is_empty() && (qx_core.is_empty() || self.best_core.len() < qx_core.len()) {
            self.best_core
        } else {
            qx_core
        };
        (best, false)
    }
}

fn extract_cnf_core(formula: &Formula, has_parity: bool, context: &Context<'_>) -> CoreExtraction {
    let total = formula.len();
    if total == 0 {
        return CoreExtraction::none();
    }
    if let Some(pos) = formula.iter().position(Vec::is_empty) {
        return CoreExtraction { core: Some(vec![pos + 1]), minimal: true };
    }
    if total == 1 {
        return CoreExtraction { core: Some(vec![1]), minimal: true };
    }

    // Fórmulas con ecuaciones de paridad (XOR): QuickXplain con capa de paridad habilitada.
    if has_parity && context.options.parity {
        let cfg = HybridConfig {
            symmetry: false,
            parity: true,
            congruence: false,
            reignition_interval: 0,
            ..context.config()
        };
        return with_core_budget(context, MAX_HYBRID_CORE_PROBES, |guard| {
            let initial: Vec<usize> = (1..=total).collect();
            let qx = QuickXplain {
                guard,
                best_core: initial.clone(),
                qx_aborted: false,
                qx_inconclusive: false,
                probe: |subset: &[usize], probe_progress: &SwarmProgress| {
                    if probe_progress.stop.load(Ordering::Acquire) {
                        return CoreCheck::Unknown;
                    }
                    let sub: Formula = subset.iter().map(|&idx| formula[idx - 1].clone()).collect();
                    let report = hybrid::solve_hybrid_observed(&sub, cfg, None, Some(probe_progress));
                    if report.stopped {
                        CoreCheck::Unknown
                    } else if report.model.is_none() {
                        CoreCheck::Unsat(None)
                    } else {
                        CoreCheck::Sat
                    }
                },
            };
            let (core, minimal) = qx.minimize(initial);
            if (guard.aborted || guard.inconclusive) && core.len() == total {
                None
            } else {
                Some(CoreExtraction { core: Some(core), minimal })
            }
        })
        .unwrap_or_else(CoreExtraction::none);
    }

    // Ruta principal CNF: solver CDCL incremental con literales selectores (`~s_i \/ C_i`) que
    // reutiliza TODAS las cláusulas aprendidas entre sondas + recorte iterativo + QuickXplain.
    with_core_budget(context, MAX_CORE_PROBES, |guard| {
        // Paso previo jerárquico por bloques si la fórmula supera el umbral directo de selectores.
        let active_orig_ids: Vec<usize> = if total > CNF_DIRECT_SELECTOR_LIMIT {
            let num_blocks = CNF_COARSE_BLOCKS.min(total);
            let group_of: Vec<usize> = (0..total).map(|i| i * num_blocks / total).collect();
            let mut coarse = IncrementalCoreSolver::new(formula, &group_of, num_blocks);
            let all_blocks: Vec<usize> = (0..num_blocks).collect();
            match guard.run_probe(|p| {
                match coarse.solve_under_assumptions(&all_blocks, &p.stop, Some(CNF_CORE_PROBE_CONFLICTS)) {
                    CoreProbeResult::Unsat(used) => CoreCheck::Unsat(Some(used)),
                    CoreProbeResult::Sat => CoreCheck::Sat,
                    CoreProbeResult::Unknown => CoreCheck::Unknown,
                }
            }) {
                CoreCheck::Unsat(Some(used_blocks)) if !used_blocks.is_empty() => {
                    let mut keep_block = vec![false; num_blocks];
                    for b in used_blocks {
                        if b < num_blocks {
                            keep_block[b] = true;
                        }
                    }
                    (0..total).filter(|&i| keep_block[group_of[i]]).map(|i| i + 1).collect()
                }
                _ => {
                    // Si el paso grueso excedió presupuesto, devolvemos None (sin degradar rc=20).
                    return None;
                }
            }
        } else {
            (1..=total).collect()
        };

        if active_orig_ids.is_empty() {
            return None;
        }
        let active_clauses: Formula = active_orig_ids.iter().map(|&id| formula[id - 1].clone()).collect();
        let fine_groups: Vec<usize> = (0..active_clauses.len()).collect();
        let mut inc = IncrementalCoreSolver::new(&active_clauses, &fine_groups, active_clauses.len());

        // Paso 0: recorte iterativo por supuestos (invirtiendo orden entre pasadas) reutilizando lo aprendido.
        let mut current_local: Vec<usize> = (0..active_clauses.len()).collect();
        let mut best_local = current_local.clone();
        for round in 0..4 {
            if current_local.len() <= 1 || guard.budget_exhausted() {
                break;
            }
            let probe_slice = current_local.clone();
            let round_limit = (round > 0).then_some(CNF_CORE_PROBE_CONFLICTS);
            let verdict = guard.run_probe(|p| {
                match inc.solve_under_assumptions(&probe_slice, &p.stop, round_limit) {
                    CoreProbeResult::Unsat(used) => CoreCheck::Unsat(Some(used)),
                    CoreProbeResult::Sat => CoreCheck::Sat,
                    CoreProbeResult::Unknown => CoreCheck::Unknown,
                }
            });
            match verdict {
                CoreCheck::Unsat(Some(mut used)) if !used.is_empty() => {
                    if used.len() < best_local.len() {
                        best_local = used.clone();
                    }
                    let prev_len = current_local.len();
                    if used.len() < prev_len {
                        let gain = prev_len - used.len();
                        // Alternar orden para exponer nuevas cláusulas redundantes al final de los supuestos.
                        if round % 2 == 0 {
                            used.reverse();
                        }
                        current_local = used;
                        if gain * 20 < prev_len {
                            break;
                        }
                    } else {
                        break;
                    }
                }
                _ => break,
            }
        }

        current_local.sort_unstable();
        current_local.dedup();
        let mut minimal = current_local.len() == 1;
        if current_local.len() > 1 && !guard.aborted && !guard.budget_exhausted() {
            let qx = QuickXplain {
                guard,
                best_core: best_local,
                qx_aborted: false,
                qx_inconclusive: false,
                probe: |subset: &[usize], probe_progress: &SwarmProgress| {
                    match inc.solve_under_assumptions(subset, &probe_progress.stop, Some(CNF_CORE_PROBE_CONFLICTS)) {
                        CoreProbeResult::Unsat(used) => {
                            let opt = (!used.is_empty()).then_some(used);
                            CoreCheck::Unsat(opt)
                        }
                        CoreProbeResult::Sat => CoreCheck::Sat,
                        CoreProbeResult::Unknown => CoreCheck::Unknown,
                    }
                },
            };
            let (found, qx_minimal) = qx.minimize(current_local);
            best_local = found;
            minimal = qx_minimal;
        }

        let mut core: Vec<usize> = best_local.into_iter().map(|idx| active_orig_ids[idx]).collect();
        core.sort_unstable();
        core.dedup();
        if (guard.aborted || guard.inconclusive) && core.len() == total {
            None
        } else {
            Some(CoreExtraction { core: Some(core), minimal })
        }
    })
    .unwrap_or_else(CoreExtraction::none)
}

fn extract_opb_core(problem: &opb::Problem, context: &Context<'_>) -> CoreExtraction {
    let total = problem.constraints.len();
    if total == 0 {
        return CoreExtraction::none();
    }
    if total == 1 {
        return CoreExtraction { core: Some(vec![1]), minimal: true };
    }
    with_core_budget(context, MAX_CORE_PROBES, |guard| {
        // Paso 0: traza del DAG de derivación en `CpSolver` para descartar de golpe restricciones no usadas.
        let mut initial: Vec<usize> = (1..=total).collect();
        let initial_verdict = guard.run_probe(|p| {
            let plain = opb::Problem {
                variables: problem.variables,
                objective: None,
                constraints: problem.constraints.clone(),
            };
            match cutting_planes::solve_opb_unsat_core_probe(&plain, Some(&p.stop), None) {
                OpbCoreProbe::Unsat(used) => CoreCheck::Unsat((!used.is_empty()).then_some(used)),
                OpbCoreProbe::Sat => CoreCheck::Sat,
                OpbCoreProbe::Unknown => CoreCheck::Unknown,
            }
        });
        if let CoreCheck::Unsat(Some(used)) = initial_verdict {
            if !used.is_empty() && used.len() < initial.len() {
                initial = used;
            }
        }

        let (core, minimal) = if initial.len() <= 1 {
            (initial, true)
        } else if guard.aborted || guard.budget_exhausted() {
            (initial, false)
        } else {
            let qx = QuickXplain {
                guard,
                best_core: initial.clone(),
                qx_aborted: false,
                qx_inconclusive: false,
                probe: |subset: &[usize], probe_progress: &SwarmProgress| {
                    if probe_progress.stop.load(Ordering::Acquire) {
                        return CoreCheck::Unknown;
                    }
                    let sub = opb::Problem {
                        variables: problem.variables,
                        objective: None,
                        constraints: subset.iter().map(|&idx| problem.constraints[idx - 1].clone()).collect(),
                    };
                    match cutting_planes::solve_opb_unsat_core_probe(&sub, Some(&probe_progress.stop), Some(OPB_CORE_PROBE_CONFLICTS)) {
                        OpbCoreProbe::Unsat(local_used) => {
                            let mapped: Vec<usize> = local_used
                                .into_iter()
                                .filter_map(|local_id| subset.get(local_id.saturating_sub(1)).copied())
                                .collect();
                            CoreCheck::Unsat((!mapped.is_empty()).then_some(mapped))
                        }
                        OpbCoreProbe::Sat => CoreCheck::Sat,
                        OpbCoreProbe::Unknown => CoreCheck::Unknown,
                    }
                },
            };
            qx.minimize(initial)
        };
        if (guard.aborted || guard.inconclusive) && core.len() == total {
            None
        } else {
            Some(CoreExtraction { core: Some(core), minimal })
        }
    })
    .unwrap_or_else(CoreExtraction::none)
}

// Juzga la traza desde fuera de la busqueda. `None`: VeriPB la acepta.
fn verify(cnf: &Path, trace: &Path, context: &Context<'_>) -> Result<Option<Halt>, SolveError> {
    if context.gauge.truncated.load(Ordering::Relaxed) {
        return Ok(Some(Halt::Rejected("la traza llego a su tope y no certifica nada; sube proof_cap (--proof-cap-gib)".into())));
    }
    Ok(match verifier::check_unsat_proof(cnf, trace, Some(&context.progress.stop)).map_err(SolveError::Verifier)? {
        ProofCheck::Verified => None,
        ProofCheck::Rejected(reason) => Some(Halt::Rejected(format!("VeriPB rechazo la prueba ({reason})"))),
        ProofCheck::Stopped => Some(context.halt()),
    })
}

fn signed_vars(variables: u32, model: &[bool]) -> Vec<i32> {
    (1..=variables as i32).map(|id| if model.get(id as usize).copied().unwrap_or(false) { id } else { -id }).collect()
}

struct BestPb {
    model: Vec<i32>,
    cost: i128,
    pb_cost: i128,
    soft_violated: Option<Vec<SoftViolation>>,
    values: Option<Vec<(String, NamedValue)>>,
}

fn build_best_pb(
    problem: &opb::Problem,
    model: &[bool],
    pb_cost: i128,
    soft: Option<&SoftContext>,
    json_ctx: Option<&CompiledJsonModel>,
) -> BestPb {
    let user_vars = soft.map_or(problem.variables, |sc| sc.user_variables);
    let projected = signed_vars(user_vars, model);
    if let Some(jm) = json_ctx {
        let named = jm.decode_values(model);
        let raw_vals: Vec<NamedValue> = named.iter().map(|(_, v)| *v).collect();
        let eval = json_model::evaluate_json_model(&jm.model, &raw_vals, 1);
        let exact_cost = eval.cost.unwrap_or(0);
        let soft_violated = eval.soft_violated.map(|items| {
            items
                .into_iter()
                .map(|s| SoftViolation { index: s.index, weight: s.weight, label: s.label })
                .collect()
        });
        return BestPb {
            model: projected,
            cost: exact_cost,
            pb_cost,
            soft_violated,
            values: Some(named),
        };
    }
    if let Some(sc) = soft {
        let (exact_cost, violated) = sc.evaluate(model);
        BestPb {
            model: projected,
            cost: exact_cost,
            pb_cost,
            soft_violated: Some(violated),
            values: None,
        }
    } else {
        BestPb {
            model: projected,
            cost: pb_cost,
            pb_cost,
            soft_violated: None,
            values: None,
        }
    }
}

fn model_satisfies_pb_and_json(
    problem: &opb::Problem,
    model: &[bool],
    json_ctx: Option<&CompiledJsonModel>,
) -> bool {
    if !opb::satisfies(problem, model) {
        return false;
    }
    if let Some(jm) = json_ctx {
        let named = jm.decode_values(model);
        if !json_model::satisfies_json_model(&jm.model, &named) {
            return false;
        }
    }
    true
}

fn extract_pb_core_for_hard(
    problem: &opb::Problem,
    soft: Option<&SoftContext>,
    context: &Context<'_>,
) -> CoreExtraction {
    if let Some(sc) = soft {
        let hard_only = opb::Problem {
            variables: sc.user_variables,
            objective: None,
            constraints: problem.constraints[..sc.hard_constraints].to_vec(),
        };
        extract_opb_core(&hard_only, context)
    } else {
        extract_opb_core(problem, context)
    }
}

fn build_pb_hint_candidates(
    problem: &opb::Problem,
    user_hint: &[i32],
    soft: Option<&SoftContext>,
) -> (Vec<i32>, Vec<Vec<bool>>) {
    if user_hint.is_empty() {
        return (Vec::new(), Vec::new());
    }
    let pb_vars = problem.variables as usize;
    let user_vars = soft.map_or(problem.variables, |sc| sc.user_variables) as usize;
    let pb_hint = match soft {
        Some(sc) => sc.extend_hint_literals(user_hint),
        None => user_hint
            .iter()
            .copied()
            .filter(|&lit| {
                let v = lit.unsigned_abs() as usize;
                v >= 1 && v <= pb_vars
            })
            .collect(),
    };

    let apply_and_complete = |mut cand: Vec<bool>| -> Vec<bool> {
        for &lit in user_hint {
            let v = lit.unsigned_abs() as usize;
            if v >= 1 && v <= user_vars {
                cand[v] = lit > 0;
            }
        }
        if let Some(sc) = soft {
            sc.complete_model_aux(&mut cand);
        }
        cand
    };

    let mut candidates: Vec<Vec<bool>> = Vec::with_capacity(3);
    // 1. Relleno por defecto en falso (coincide exactamente con un hint completo y con `motor check`).
    candidates.push(apply_and_complete(vec![false; pb_vars + 1]));

    // 2. Para hints parciales con objetivo, completar variables no especificadas en polaridad favorable.
    if let Some(obj) = &problem.objective {
        let mut net = vec![0i128; user_vars + 1];
        for &(c, lit) in obj {
            let v = lit.unsigned_abs() as usize;
            if v >= 1 && v <= user_vars && c != 0 {
                let ci = i128::from(c);
                net[v] = if lit > 0 { net[v].saturating_add(ci) } else { net[v].saturating_sub(ci) };
            }
        }
        let mut fav = vec![false; pb_vars + 1];
        for v in 1..=user_vars {
            fav[v] = net[v] < 0;
        }
        let fav_cand = apply_and_complete(fav);
        if !candidates.contains(&fav_cand) {
            candidates.push(fav_cand);
        }
    }

    // 3. Para hints parciales en problemas de cobertura (>=), probar relleno en verdadero.
    let mut all_true = vec![false; pb_vars + 1];
    for slot in all_true.iter_mut().skip(1).take(user_vars) {
        *slot = true;
    }
    let true_cand = apply_and_complete(all_true);
    if !candidates.contains(&true_cand) {
        candidates.push(true_cand);
    }

    (pb_hint, candidates)
}

fn run_pb_cutting_planes(
    problem: &opb::Problem,
    labels: &[Option<String>],
    soft: Option<&SoftContext>,
    json_ctx: Option<&CompiledJsonModel>,
    hint: &[i32],
    file: Option<&Path>,
    context: &Context<'_>,
) -> Result<Solution, SolveError> {
    let options = context.options;
    let user_vars = soft.map_or(problem.variables, |sc| sc.user_variables);
    let visible_constraints = soft.map_or(problem.constraints.len(), |sc| sc.hard_constraints + sc.rules.len());
    let mut stats = Stats { variables: user_vars, clauses: visible_constraints, ..Stats::default() };
    let wants_trace = context.certify || options.proof.is_some();
    let workspace = if wants_trace { Some(Workspace::create()?) } else { None };
    let compressed = options.proof.as_ref().is_some_and(|p| p.extension().is_some_and(|e| e == "zst"));
    let trace = workspace.as_ref().map(|ws| ws.0.join(if compressed { "f.pbp.zst" } else { "f.pbp" }));
    let objective = problem.objective.is_some();
    let has_cost = objective || soft.is_some() || json_ctx.is_some_and(|jm| jm.has_objective);
    // Cuando hay reglas blandas o modelo JSON, VeriPB verifica la traduccion OPB escrita en el workspace.
    let pb_file = if soft.is_some() || json_ctx.is_some() { None } else { file };
    let (pb_hint, hint_candidates) = build_pb_hint_candidates(problem, hint, soft);
    let mut improved_cb = |pb_cost: i128| {
        if let Some(handler) = &options.on_event {
            let user_cost = json_ctx.map_or(pb_cost, |jm| jm.user_cost_from_internal(pb_cost));
            handler(&Event::Improved { cost: user_cost });
        }
    };
    let lns_seed = options.seed.unwrap_or(0x9e37_79b9_7f4a_7c15);
    let (outcome, cp_stats) = if let Some(trace_path) = trace.as_deref() {
        let sink = Meter {
            sink: TraceFile::create(trace_path).map_err(at_path(trace_path))?,
            gauge: Arc::clone(&context.gauge),
            cap: context.cap,
        };
        let mut writer = OpbProofWriter::new(sink, problem.constraints.len());
        let (outcome, cp_stats) = cutting_planes::solve_opb_with_hint(
            problem,
            Some(&mut writer),
            Some(&context.progress.stop),
            Some(&mut improved_cb),
            lns_seed,
            &pb_hint,
            &hint_candidates,
        );
        let (refuted, opt_cost) = match &outcome {
            CpOutcome::Unsat => (true, None),
            CpOutcome::Optimum { cost, .. } => (true, Some(*cost)),
            _ => (false, None),
        };
        let meter = writer.finish(objective, opt_cost, refuted).map_err(at_path(trace_path))?;
        meter.sink.close().map_err(at_path(trace_path))?;
        (outcome, cp_stats)
    } else {
        cutting_planes::solve_opb_with_hint::<Vec<u8>>(
            problem,
            None,
            Some(&context.progress.stop),
            Some(&mut improved_cb),
            lns_seed,
            &pb_hint,
            &hint_candidates,
        )
    };
    stats.passes = 1;
    stats.search.conflicts = cp_stats.conflicts as usize;
    stats.search.decisions = cp_stats.decisions as usize;
    stats.search.restarts = cp_stats.restarts as usize;
    stats.search.deleted_clauses = cp_stats.deleted as usize;
    stats.trace_lines = cp_stats.proof_lines;
    stats.trace_bytes = context.gauge.bytes.load(Ordering::Relaxed);
    stats.trace_truncated = context.gauge.truncated.load(Ordering::Relaxed);
    stats.lns_iters = cp_stats.lns_iters;
    stats.lns_improved = cp_stats.lns_improved;
    stats.lns_sub_unsat = cp_stats.lns_sub_unsat;
    stats.lns_sub_budget = cp_stats.lns_sub_budget;
    stats.lns_first_ms = cp_stats.lns_first_ms;

    let root_lb = cp_stats.lower_bound;
    let (best, refuted, stopped, stopped_lb) = match outcome {
        CpOutcome::Sat(model) => {
            if !model_satisfies_pb_and_json(problem, &model, json_ctx) {
                let halt = Halt::Rejected("el modelo no cumple las restricciones del fichero".into());
                return Ok(context.finish(stats, Status::Unknown, Some(halt)));
            }
            (Some(build_best_pb(problem, &model, 0, soft, json_ctx)), false, false, None)
        }
        CpOutcome::Unsat => (None, true, false, None),
        CpOutcome::Optimum { model, cost } => {
            if !model_satisfies_pb_and_json(problem, &model, json_ctx) {
                let halt = Halt::Rejected("el modelo optimo no cumple las restricciones del fichero".into());
                return Ok(context.finish(stats, Status::Unknown, Some(halt)));
            }
            let built = build_best_pb(problem, &model, cost, soft, json_ctx);
            let lb = built.cost;
            (Some(built), true, false, Some(lb))
        }
        CpOutcome::Stopped { best, lower_bound } => {
            let best_built = best.and_then(|(m, c)| {
                model_satisfies_pb_and_json(problem, &m, json_ctx)
                    .then(|| build_best_pb(problem, &m, c, soft, json_ctx))
            });
            (best_built, false, true, lower_bound)
        }
    };
    let attach_best = |solution: &mut Solution, best: Option<BestPb>, lb: Option<i128>| {
        solution.lower_bound = if let Some(jm) = json_ctx {
            jm.user_lower_bound(lb, best.as_ref().map(|b| b.cost), false)
        } else if has_cost {
            match (lb, &best) {
                (Some(l), Some(b)) => Some(l.min(b.cost)),
                (l, _) => l,
            }
        } else {
            None
        };
        if let Some(b) = best {
            solution.model = Some(b.model);
            solution.cost = has_cost.then_some(b.cost);
            solution.soft_violated = b.soft_violated;
            solution.values = b.values;
            solution.model_checked = true;
        }
    };
    if stopped {
        let mut solution = context.finish(stats, if best.is_some() { Status::Sat } else { Status::Unknown }, Some(context.halt()));
        attach_best(&mut solution, best, stopped_lb.or(root_lb));
        return Ok(solution);
    }
    if refuted && context.certify {
        if context.gauge.truncated.load(Ordering::Relaxed) {
            let halt = Halt::Rejected("la traza llego a su tope y no certifica nada; sube proof_cap (--proof-cap-gib)".into());
            let mut solution = context.finish(stats, if best.is_some() { Status::Sat } else { Status::Unknown }, Some(halt));
            attach_best(&mut solution, best, root_lb);
            return Ok(solution);
        }
        let workspace = workspace.as_ref().expect("workspace de certificacion");
        let trace = trace.as_deref().expect("traza de certificacion");
        let opb_copy = workspace.0.join("f.opb");
        let opb_path = match pb_file {
            Some(path) => path,
            None => {
                opb::write_opb(&opb_copy, problem).map_err(at_path(&opb_copy))?;
                &opb_copy
            }
        };
        let expected_opt = best.as_ref().map(|b| b.pb_cost);
        match verifier::check_opb_proof(opb_path, trace, expected_opt, objective, Some(&context.progress.stop))
            .map_err(SolveError::Verifier)?
        {
            ProofCheck::Verified => {}
            ProofCheck::Rejected(reason) => {
                let halt = Halt::Rejected(format!("VeriPB rechazo la prueba OPB ({reason})"));
                let mut solution = context.finish(stats, if best.is_some() { Status::Sat } else { Status::Unknown }, Some(halt));
                attach_best(&mut solution, best, root_lb);
                return Ok(solution);
            }
            ProofCheck::Stopped => {
                let mut solution = context.finish(stats, if best.is_some() { Status::Sat } else { Status::Unknown }, Some(context.halt()));
                attach_best(&mut solution, best, root_lb);
                return Ok(solution);
            }
        }
    }
    let trivial_optimum = best.is_some()
        && !refuted
        && !objective
        && (soft.is_some() || json_ctx.is_some_and(|jm| jm.has_objective));
    let status = match (&best, refuted || trivial_optimum) {
        (None, _) => Status::Unsat,
        (Some(_), false) => Status::Sat,
        (Some(_), true) => Status::Optimum,
    };
    let mut solution = context.finish(stats, status, None);
    solution.proof_checked = refuted && context.certify;
    if let (Some(kept), Some(trace)) = (options.proof.as_ref(), trace.as_deref()) {
        std::fs::copy(trace, kept).map_err(at_path(kept))?;
        solution.proof = Some(kept.clone());
    }
    if let Some(b) = best {
        solution.model = Some(b.model);
        solution.cost = has_cost.then_some(b.cost);
        solution.lower_bound = if status == Status::Optimum { Some(b.cost) } else { None };
        solution.soft_violated = b.soft_violated;
        solution.values = b.values;
        solution.model_checked = true;
    } else if status == Status::Unsat && options.core {
        apply_core_result(&mut solution, extract_pb_core_for_hard(problem, soft, context), labels);
        solution.elapsed = context.started.elapsed();
    }
    Ok(solution)
}

fn run_pb(
    problem: &opb::Problem,
    labels: &[Option<String>],
    soft: Option<&SoftContext>,
    json_ctx: Option<&CompiledJsonModel>,
    hint: &[i32],
    file: Option<&Path>,
    context: &Context<'_>,
) -> Result<Solution, SolveError> {
    let options = context.options;
    // Sin `--cnf`, resolvemos y certificamos OPB directamente con Planos de Corte + `veripb --opb`
    // (sin bit-blasting y sin el traductor CNF en la base de confianza).
    if options.cnf.is_none() {
        return run_pb_cutting_planes(problem, labels, soft, json_ctx, hint, file, context);
    }
    let user_vars = soft.map_or(problem.variables, |sc| sc.user_variables);
    let visible_constraints = soft.map_or(problem.constraints.len(), |sc| sc.hard_constraints + sc.rules.len());
    let mut stats = Stats { variables: user_vars, clauses: visible_constraints, ..Stats::default() };
    let workspace = Workspace::create()?;
    let cnf = workspace.0.join("f.cnf");
    let compressed = options.proof.as_ref().is_some_and(|path| path.extension().is_some_and(|extension| extension == "zst"));
    let trace = workspace.0.join(if compressed { "f.pbp.zst" } else { "f.pbp" });
    let wants_trace = context.certify || options.proof.is_some();
    let (pb_hint, hint_candidates) = build_pb_hint_candidates(problem, hint, soft);
    let mut bound: Option<i128> = None;
    let mut best: Option<BestPb> = None;
    let root_lb = cutting_planes::objective_lower_bound(problem);
    let objective = problem.objective.is_some();
    let has_cost = objective || soft.is_some() || json_ctx.is_some_and(|jm| jm.has_objective);
    if let Some(cost_terms) = &problem.objective {
        let mut best_hint: Option<(Vec<bool>, i128)> = None;
        for cand in &hint_candidates {
            if cand.len() > problem.variables as usize && model_satisfies_pb_and_json(problem, cand, json_ctx) {
                let pb_cost = opb::evaluate(cost_terms, cand);
                if best_hint.as_ref().is_none_or(|&(_, prev)| pb_cost < prev) {
                    best_hint = Some((cand.clone(), pb_cost));
                }
            }
        }
        if let Some((model, pb_cost)) = best_hint {
            let built = build_best_pb(problem, &model, pb_cost, soft, json_ctx);
            if let Some(handler) = &options.on_event {
                handler(&Event::Improved { cost: built.cost });
            }
            bound = Some(pb_cost - 1);
            best = Some(built);
        }
    }
    // Una solucion comprobada sigue siendo valida; lo que puede faltar es probar que es optima.
    let finish = |stats: Stats, best: Option<BestPb>, halt: Halt| {
        let mut solution = context.finish(stats, if best.is_some() { Status::Sat } else { Status::Unknown }, Some(halt));
        solution.lower_bound = if let Some(jm) = json_ctx {
            jm.user_lower_bound(root_lb, best.as_ref().map(|b| b.cost), false)
        } else if has_cost {
            match (root_lb, &best) {
                (Some(lb), Some(b)) => Some(lb.min(b.cost)),
                (lb, _) => lb,
            }
        } else {
            None
        };
        if let Some(b) = best {
            solution.model = Some(b.model);
            solution.cost = has_cost.then_some(b.cost);
            solution.soft_violated = b.soft_violated;
            solution.values = b.values;
            solution.model_checked = true;
        }
        solution
    };
    let keep = |solution: &mut Solution| -> Result<(), SolveError> {
        if let Some(kept) = &options.cnf {
            std::fs::copy(&cnf, kept).map_err(at_path(kept))?;
        }
        if let Some(kept) = options.proof.as_ref().filter(|_| wants_trace) {
            std::fs::copy(&trace, kept).map_err(at_path(kept))?;
            solution.proof = Some(kept.clone());
        }
        Ok(())
    };
    let refuted = loop {
        if context.stopping() {
            return Ok(finish(stats, best, context.halt()));
        }
        let (formula, variables) = opb::encode(problem, bound).map_err(SolveError::Input)?;
        write_dimacs(&cnf, variables, &formula).map_err(at_path(&cnf))?;
        context.gauge.reset();
        context.progress.cubes_closed.store(0, Ordering::Relaxed);
        let searched = search(&formula, wants_trace.then_some(trace.as_path()), &pb_hint, context, None, None, &mut stats)?;
        let Some(literals) = searched.model else {
            if searched.stopped {
                return Ok(finish(stats, best, context.halt()));
            }
            break true;
        };
        let size = literals.iter().map(|literal| literal.unsigned_abs() as usize).max().unwrap_or(0);
        let mut model = vec![false; size.max(problem.variables as usize) + 1];
        for literal in literals {
            model[literal.unsigned_abs() as usize] = literal > 0;
        }
        if !model_satisfies_pb_and_json(problem, &model, json_ctx) {
            let halt = Halt::Rejected("el modelo no cumple las restricciones del fichero".into());
            return Ok(context.finish(stats, Status::Unknown, Some(halt)));
        }
        let Some(cost_terms) = &problem.objective else {
            best = Some(build_best_pb(problem, &model, 0, soft, json_ctx));
            break false;
        };
        let pb_cost = opb::evaluate(cost_terms, &model);
        if bound.is_some_and(|bound| pb_cost > bound) {
            let halt = Halt::Rejected("el modelo no mejora el coste exigido".into());
            return Ok(context.finish(stats, Status::Unknown, Some(halt)));
        }
        let built = build_best_pb(problem, &model, pb_cost, soft, json_ctx);
        if let Some(handler) = &options.on_event {
            handler(&Event::Improved { cost: built.cost });
        }
        bound = Some(pb_cost - 1);
        best = Some(built);
    };
    if refuted && context.certify {
        if let Some(halt) = verify(&cnf, &trace, context)? {
            return Ok(finish(stats, best, halt));
        }
    }
    let trivial_optimum = best.is_some()
        && !refuted
        && !objective
        && (soft.is_some() || json_ctx.is_some_and(|jm| jm.has_objective));
    let status = match (&best, refuted || trivial_optimum) {
        (None, _) => Status::Unsat,
        (Some(_), false) => Status::Sat,
        (Some(_), true) => Status::Optimum,
    };
    let mut solution = context.finish(stats, status, None);
    solution.proof_checked = refuted && context.certify;
    keep(&mut solution)?;
    if let Some(b) = best {
        solution.model = Some(b.model);
        solution.cost = has_cost.then_some(b.cost);
        solution.lower_bound = if status == Status::Optimum { Some(b.cost) } else { None };
        solution.soft_violated = b.soft_violated;
        solution.values = b.values;
        solution.model_checked = true;
    } else if status == Status::Unsat && options.core {
        apply_core_result(&mut solution, extract_pb_core_for_hard(problem, soft, context), labels);
        solution.elapsed = context.started.elapsed();
    }
    Ok(solution)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_trace_past_its_cap_stops_being_written() {
        let gauge = Arc::new(Gauge::default());
        let mut meter = Meter { sink: Vec::new(), gauge: Arc::clone(&gauge), cap: 10 };
        meter.write_all(b"12345\n").unwrap();
        meter.write_all(b"678901\n").unwrap();
        meter.write_all(b"1\n").unwrap();
        assert_eq!(meter.sink, b"12345\n");
        assert!(gauge.truncated.load(Ordering::Relaxed));
        assert_eq!((gauge.bytes.load(Ordering::Relaxed), gauge.lines.load(Ordering::Relaxed)), (6, 1));
    }

    #[test]
    fn json_strings_are_escaped() {
        assert_eq!(json_string("a\"b\\c\n\u{1}ñ"), "\"a\\\"b\\\\c\\n\\u0001ñ\"");
    }

    #[test]
    fn quickxplain_marks_core_minimal_only_when_no_probe_is_inconclusive_or_aborted() {
        let options = Options { certify: false, core: true, ..Options::default() };
        let progress = SwarmProgress::default();
        let gauge = Arc::new(Gauge::default());
        let cause = AtomicU8::new(CAUSE_NONE);
        let context = Context {
            options: &options,
            certify: false,
            cap: u64::MAX,
            progress: &progress,
            gauge: &gauge,
            cause: &cause,
            warnings: &[],
            started: Instant::now(),
        };

        // 1. Todas las sondas concluyentes (MUS real = {2, 4}): minimal == true.
        let (core_ok, min_ok) = with_core_budget(&context, 64, |guard| {
            let qx = QuickXplain {
                guard,
                best_core: vec![1, 2, 3, 4],
                qx_aborted: false,
                qx_inconclusive: false,
                probe: |subset: &[usize], _: &SwarmProgress| {
                    if subset.contains(&2) && subset.contains(&4) {
                        CoreCheck::Unsat(None)
                    } else {
                        CoreCheck::Sat
                    }
                },
            };
            Some(qx.minimize(vec![1, 2, 3, 4]))
        })
        .unwrap();
        assert_eq!(core_ok, vec![2, 4]);
        assert!(min_ok);

        // 2. Si alguna sonda devuelve Unknown, minimal debe ser estrictamente false.
        let (core_unk, min_unk) = with_core_budget(&context, 64, |guard| {
            let mut calls = 0usize;
            let qx = QuickXplain {
                guard,
                best_core: vec![1, 2, 3, 4],
                qx_aborted: false,
                qx_inconclusive: false,
                probe: |subset: &[usize], _: &SwarmProgress| {
                    calls += 1;
                    if calls == 2 {
                        return CoreCheck::Unknown;
                    }
                    if subset.contains(&2) && subset.contains(&4) {
                        CoreCheck::Unsat(None)
                    } else {
                        CoreCheck::Sat
                    }
                },
            };
            Some(qx.minimize(vec![1, 2, 3, 4]))
        })
        .unwrap();
        assert!(core_unk.contains(&2) && core_unk.contains(&4));
        assert!(!min_unk);

        // 3. Si se agota el limite de sondas (max_probes = 1), minimal debe ser false.
        let (core_cap, min_cap) = with_core_budget(&context, 1, |guard| {
            let qx = QuickXplain {
                guard,
                best_core: vec![1, 2, 3, 4],
                qx_aborted: false,
                qx_inconclusive: false,
                probe: |subset: &[usize], _: &SwarmProgress| {
                    if subset.contains(&2) && subset.contains(&4) {
                        CoreCheck::Unsat(None)
                    } else {
                        CoreCheck::Sat
                    }
                },
            };
            Some(qx.minimize(vec![1, 2, 3, 4]))
        })
        .unwrap();
        assert!(core_cap.contains(&2) && core_cap.contains(&4));
        assert!(!min_cap);
    }
}
