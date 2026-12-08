// Entrada pseudo-booleana (formato de la competicion PB), con objetivo `min:` opcional. Las
// restricciones lineales se traducen a CNF con un sumador binario; quien la resuelve y comprueba
// es solver.rs.
//
// Que se comprueba y que no. Un modelo se evalua contra las restricciones del fichero, sin
// pasar por la CNF. Un UNSAT se comprueba con VeriPB, pero contra la CNF traducida: el
// traductor queda dentro de lo que hay que creer, y por eso tests/motor_opb.rs lo compara con
// la fuerza bruta. Con objetivo, el optimo es la ultima solucion mas la refutacion de
// «coste < optimo», que tambien pasa por VeriPB.
use crate::dimacs::Formula;
use crate::{Warning, MAX_INPUT_WARNINGS};

// a1 l1 + a2 l2 + ... >= degree, con literales DIMACS y coeficientes de cualquier signo.
#[derive(Clone, Debug, PartialEq)]
pub struct Constraint {
    pub terms: Vec<(i64, i32)>,
    pub degree: i64,
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct Problem {
    pub variables: u32,
    pub objective: Option<Vec<(i64, i32)>>,
    pub constraints: Vec<Constraint>,
}

/// Operador relacional original de una restriccion `.opb` (sin reescritura ni division de `=`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Relation {
    Ge,
    Le,
    Eq,
}

impl Relation {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Ge => ">=",
            Self::Le => "<=",
            Self::Eq => "=",
        }
    }

    pub fn satisfied(self, value: i128, bound: i128) -> bool {
        match self {
            Self::Ge => value >= bound,
            Self::Le => value <= bound,
            Self::Eq => value == bound,
        }
    }
}

/// Restriccion `.opb` original con indice 1-based, etiqueta `* @label` opcional y operador sin normalizar.
#[derive(Clone, Debug, PartialEq)]
pub struct RawConstraint {
    pub index: usize,
    pub label: Option<String>,
    pub terms: Vec<(i64, i32)>,
    pub relation: Relation,
    pub bound: i64,
}

/// Problema `.opb` preservando restricciones originales y etiquetas `* @label` para `motor check`.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct CheckedProblem {
    pub variables: u32,
    pub objective: Option<Vec<(i64, i32)>>,
    pub constraints: Vec<RawConstraint>,
}

/// Restriccion blanda con peso en formato WBO (`[<peso>] <restriccion> ;`).
#[derive(Clone, Debug, PartialEq)]
pub struct SoftConstraint {
    /// Indice 1-based entre las restricciones blandas.
    pub index: usize,
    pub weight: i64,
    pub label: Option<String>,
    pub terms: Vec<(i64, i32)>,
    pub relation: Relation,
    pub bound: i64,
}

/// Problema OPB/WBO completo con restricciones duras originales y reglas blandas con peso.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct WboProblem {
    pub variables: u32,
    pub objective: Option<Vec<(i64, i32)>>,
    pub hard: Vec<RawConstraint>,
    pub soft: Vec<SoftConstraint>,
    /// `true` si aparecio la cabecera `soft:` o al menos una restriccion blanda `[peso]`.
    pub has_soft: bool,
    /// Tope estricto de coste declarado en `soft: N ;` (solo son admisibles soluciones con `cost < N`).
    pub soft_top: Option<i64>,
    /// Avisos no fatales detectados durante la lectura/analisis (variables sin usar, restricciones triviales, etc.).
    pub warnings: Vec<Warning>,
}

fn push_opb_warning(warnings: &mut Vec<Warning>, warning: Warning) {
    if warnings.len() < MAX_INPUT_WARNINGS {
        warnings.push(warning);
    }
}

/// Calcula el rango exacto `[min_lhs, max_lhs]` en `i128` de `sum c_i * l_i` combinando terminos
/// sobre la misma variable.
fn lhs_exact_bounds(terms: &[(i64, i32)]) -> (i128, i128) {
    if terms.is_empty() {
        return (0, 0);
    }
    let mut grouped: Vec<(u32, i64, bool)> = terms
        .iter()
        .map(|&(c, l)| (l.unsigned_abs(), c, l > 0))
        .collect();
    grouped.sort_unstable_by_key(|&(v, _, _)| v);
    let mut min_lhs: i128 = 0;
    let mut max_lhs: i128 = 0;
    let mut idx = 0usize;
    while idx < grouped.len() {
        let var = grouped[idx].0;
        let mut c_true: i128 = 0;
        let mut c_false: i128 = 0;
        while idx < grouped.len() && grouped[idx].0 == var {
            let (_, c, pos) = grouped[idx];
            if pos {
                c_true = c_true.saturating_add(i128::from(c));
            } else {
                c_false = c_false.saturating_add(i128::from(c));
            }
            idx += 1;
        }
        min_lhs = min_lhs.saturating_add(c_true.min(c_false));
        max_lhs = max_lhs.saturating_add(c_true.max(c_false));
    }
    (min_lhs, max_lhs)
}

fn check_constraint_triviality(
    warnings: &mut Vec<Warning>,
    index: usize,
    is_soft: bool,
    line: Option<usize>,
    terms: &[(i64, i32)],
    relation: Relation,
    bound: i64,
) {
    let b = i128::from(bound);
    let (min_lhs, max_lhs) = lhs_exact_bounds(terms);
    let kind = if is_soft { "restriccion blanda" } else { "restriccion" };
    let always_sat = match relation {
        Relation::Ge => min_lhs >= b,
        Relation::Le => max_lhs <= b,
        Relation::Eq => min_lhs == b && max_lhs == b,
    };
    if always_sat {
        push_opb_warning(
            warnings,
            Warning::new(
                "trivial_constraint",
                line,
                format!("la {kind} #{index} siempre se satisface (rango [{min_lhs}, {max_lhs}] {} {b})", relation.as_str()),
                "puedes eliminar esta restriccion redundante o revisar el termino independiente",
            ),
        );
        return;
    }
    let never_sat = match relation {
        Relation::Ge => max_lhs < b,
        Relation::Le => min_lhs > b,
        Relation::Eq => b < min_lhs || b > max_lhs,
    };
    if never_sat {
        let (code, msg, sug) = if is_soft {
            (
                "always_violated_soft",
                format!("la restriccion blanda #{index} nunca puede satisfacerse (rango [{min_lhs}, {max_lhs}] {} {b})", relation.as_str()),
                "aporta una penalizacion constante al objetivo; revisa los coeficientes o eliminala si fue accidental",
            )
        } else {
            (
                "unsatisfiable_constraint",
                format!("la restriccion #{index} es insatisfacible por si sola (rango [{min_lhs}, {max_lhs}] {} {b})", relation.as_str()),
                "revisa los signos de los coeficientes y el lado derecho; hace el problema inmediatamente UNSAT",
            )
        };
        push_opb_warning(warnings, Warning::new(code, line, msg, sug));
    }
}

/// Detecta avisos no fatales en un [`Problem`] OPB ya construido por API.
pub fn analyze_pb_warnings(problem: &Problem) -> Vec<Warning> {
    let mut warnings = Vec::new();
    if let Some(obj) = &problem.objective {
        if obj.iter().any(|&(c, _)| c == 0) {
            push_opb_warning(
                &mut warnings,
                Warning::new(
                    "zero_coefficient",
                    None,
                    "el objetivo 'min:' contiene terminos con coeficiente 0",
                    "elimina los terminos con coeficiente 0 para simplificar el problema",
                ),
            );
        }
    }
    for (idx, c) in problem.constraints.iter().enumerate() {
        let cno = idx + 1;
        if c.terms.iter().any(|&(coeff, _)| coeff == 0) {
            push_opb_warning(
                &mut warnings,
                Warning::new(
                    "zero_coefficient",
                    None,
                    format!("la restriccion #{cno} contiene terminos con coeficiente 0"),
                    "elimina los terminos con coeficiente 0",
                ),
            );
        }
        check_constraint_triviality(&mut warnings, cno, false, None, &c.terms, Relation::Ge, c.degree);
    }
    warnings
}

fn parse_opb_declared_vars(raw_line: &str) -> Option<u32> {
    let body = raw_line.trim_start().strip_prefix('*')?;
    let mut parts = body.split_whitespace();
    while let Some(tok) = parts.next() {
        if let Some(rest) = tok.strip_prefix("#variable=") {
            if !rest.is_empty() {
                return rest.parse::<u32>().ok();
            }
            return parts.next()?.parse::<u32>().ok();
        }
        if tok == "#variable" {
            let next = parts.next()?;
            if next == "=" {
                return parts.next()?.parse::<u32>().ok();
            }
            if let Some(rest) = next.strip_prefix('=') {
                return rest.parse::<u32>().ok();
            }
        }
    }
    None
}

fn parse_opb_label_directive(raw_line: &str) -> Option<Option<String>> {
    let body = raw_line.trim_start().strip_prefix('*')?.trim();
    let rest = body.strip_prefix("@label")?;
    if !rest.is_empty() && !rest.starts_with(char::is_whitespace) {
        return None;
    }
    let label = rest.trim();
    Some((!label.is_empty()).then(|| label.to_owned()))
}

/// Divide el texto `.opb` en sentencias terminadas en `;`, asociando a cada una la etiqueta
/// persistente activa `* @label <nombre>` (vigente hasta encontrar otra etiqueta `@label`;
/// `None` antes de la primera etiqueta), y extrayendo opcionalmente `* #variable= <N>`.
fn tokenize_opb_statements(
    text: &str,
) -> Result<(Vec<(Vec<(&str, usize)>, Option<String>)>, Option<(u32, usize)>), String> {
    let mut statements: Vec<(Vec<(&str, usize)>, Option<String>)> = Vec::new();
    let mut current: Vec<(&str, usize)> = Vec::new();
    let mut active_label: Option<String> = None;
    let mut current_label: Option<String> = None;
    let mut declared_vars: Option<(u32, usize)> = None;

    for (idx, raw_line) in text.lines().enumerate() {
        let line_no = idx + 1;
        if raw_line.trim_start().starts_with('*') {
            if let Some(label_update) = parse_opb_label_directive(raw_line) {
                active_label = label_update;
            } else if declared_vars.is_none() {
                if let Some(n) = parse_opb_declared_vars(raw_line) {
                    declared_vars = Some((n, line_no));
                }
            }
            continue;
        }
        let mut rest = raw_line;
        while let Some((before, after)) = rest.split_once(';') {
            for tok in before.split_whitespace() {
                if current.is_empty() {
                    current_label = active_label.clone();
                }
                current.push((tok, line_no));
            }
            if !current.is_empty() {
                statements.push((std::mem::take(&mut current), current_label.take()));
            }
            rest = after;
        }
        for tok in rest.split_whitespace() {
            if current.is_empty() {
                current_label = active_label.clone();
            }
            current.push((tok, line_no));
        }
    }
    if !current.is_empty() {
        let last_line = current.last().unwrap().1;
        let section = if current[0].0.starts_with("min:") || current[0].0.starts_with("max:") {
            "objetivo".to_string()
        } else {
            "ultima restriccion".to_string()
        };
        return Err(format_ctx(
            last_line,
            &section,
            "la declaracion no termina en ';'",
            "termina cada objetivo y cada restriccion con ';'",
        ));
    }
    Ok((statements, declared_vars))
}

fn format_ctx(line: usize, section: &str, message: &str, hint: &str) -> String {
    format!("linea {line} ({section}): {message}. Sugerencia: {hint}")
}

fn parse_terms(tokens: &[(&str, usize)], section: &str, variables: &mut u32) -> Result<Vec<(i64, i32)>, String> {
    let mut terms = Vec::new();
    let mut coefficient: Option<(i64, usize)> = None;
    for &(token, line) in tokens {
        // Detectar productos escritos con '*' (ej. `x1*x2`, `2*x1`, `*`).
        if token == "*" || token.contains('*') {
            if let Some((left, right)) = token.split_once('*') {
                let right_var = right.strip_prefix('~').unwrap_or(right).starts_with('x');
                if left.parse::<i64>().is_ok() && right_var {
                    return Err(format_ctx(
                        line,
                        section,
                        &format!("sintaxis con '*' no admitida en '{token}'"),
                        &format!("separa coeficiente y variable con un espacio (ej. '{left} {right}' en lugar de '{token}')"),
                    ));
                }
            }
            return Err(format_ctx(
                line,
                section,
                &format!("producto no lineal '{token}'"),
                "no hay productos en OPB: crea una variable auxiliar z para linealizarlo (ej. z <= x1, z <= x2, x1 + x2 - z <= 1)",
            ));
        }
        let (negated, name) = token.strip_prefix('~').map_or((false, token), |rest| (true, rest));
        if let Some(id_str) = name.strip_prefix('x') {
            let id: i32 = match id_str.parse::<i32>() {
                Ok(id) if id > 0 => id,
                Ok(_) => {
                    return Err(format_ctx(
                        line,
                        section,
                        &format!("variable no valida '{token}'"),
                        "las variables empiezan en x1 (no existe x0 ni indices <= 0)",
                    ));
                }
                Err(_) => {
                    return Err(format_ctx(
                        line,
                        section,
                        &format!("variable no valida '{token}'"),
                        "usa variables de la forma x1, x2, ... (o ~x1 para negada)",
                    ));
                }
            };
            *variables = (*variables).max(id as u32);
            let literal = if negated { -id } else { id };
            // En este formato, dos variables seguidas son un producto, no una suma.
            let Some((coeff, _)) = coefficient.take() else {
                if terms.is_empty() {
                    return Err(format_ctx(
                        line,
                        section,
                        &format!("falta coeficiente antes de '{token}'"),
                        &format!("escribe el coeficiente explicito separado por espacio (ej. '+1 {token}')"),
                    ));
                }
                return Err(format_ctx(
                    line,
                    section,
                    &format!("termino no lineal o sin coeficiente en '{token}'"),
                    &format!("no hay productos: crea una variable auxiliar o escribe el coeficiente explicito antes de '{token}' (ej. '+1 {token}')"),
                ));
            };
            terms.push((coeff, literal));
        } else {
            if coefficient.is_some() {
                return Err(format_ctx(
                    line,
                    section,
                    &format!("coeficiente sin variable antes de '{token}'"),
                    "cada coeficiente debe ir seguido de una variable (ej. '+1 x1')",
                ));
            }
            let parsed = token.parse::<i64>().map_err(|_| {
                if token.parse::<f64>().is_ok() {
                    format_ctx(
                        line,
                        section,
                        &format!("coeficiente decimal no admitido '{token}'"),
                        "OPB solo admite coeficientes enteros; multiplica toda la declaracion por un factor comun",
                    )
                } else {
                    format_ctx(
                        line,
                        section,
                        &format!("coeficiente no valido '{token}'"),
                        "usa enteros con signo opcional separados por espacio (ej. '+3 x1 -2 ~x2')",
                    )
                }
            })?;
            coefficient = Some((parsed, line));
        }
    }
    if let Some((_, line)) = coefficient {
        return Err(format_ctx(
            line,
            section,
            "coeficiente sin variable al final de los terminos",
            "añade la variable correspondiente (ej. 'x1') o mueve el numero al lado derecho de '>=', '<=' o '='",
        ));
    }
    Ok(terms)
}

pub fn parse(text: &str) -> Result<Problem, String> {
    parse_with_labels(text).map(|(problem, _)| problem)
}

/// Parsea un fichero `.opb` devolviendo el [`Problem`] normalizado junto con la etiqueta
/// persistente `* @label` correspondiente a cada restriccion de `problem.constraints` (1-a-1).
pub fn parse_with_labels(text: &str) -> Result<(Problem, Vec<Option<String>>), String> {
    let mut problem = Problem::default();
    let mut labels: Vec<Option<String>> = Vec::new();
    let (statements, _) = tokenize_opb_statements(text)?;

    let mut constraint_no = 0usize;
    for (stmt, label) in statements {
        let (first_tok, first_line) = stmt[0];
        if first_tok == "max:" || first_tok.starts_with("max:") {
            return Err(format_ctx(
                first_line,
                "objetivo",
                "objetivo 'max:' no admitido",
                "usa 'min:' negando los signos de todos los coeficientes del objetivo",
            ));
        }
        if let Some(after_min) = first_tok.strip_prefix("min:") {
            if problem.objective.is_some() {
                return Err(format_ctx(
                    first_line,
                    "objetivo min:",
                    "mas de un objetivo 'min:'",
                    "deja una sola declaracion 'min:' en el archivo",
                ));
            }
            let mut obj_tokens: Vec<(&str, usize)> = Vec::with_capacity(stmt.len());
            if !after_min.is_empty() {
                obj_tokens.push((after_min, first_line));
            }
            obj_tokens.extend_from_slice(&stmt[1..]);
            problem.objective = Some(parse_terms(&obj_tokens, "objetivo min:", &mut problem.variables)?);
            continue;
        }

        constraint_no += 1;
        let section = format!("restriccion #{constraint_no}");
        let [left @ .., (relation, rel_line), (degree_str, deg_line)] = stmt.as_slice() else {
            return Err(format_ctx(
                first_line,
                &section,
                "restriccion incompleta",
                "usa el formato '<coef> x<i> ... >=|<=|= <entero> ;'",
            ));
        };
        let degree: i64 = degree_str.parse().map_err(|_| {
            format_ctx(
                *deg_line,
                &section,
                &format!("termino independiente no valido '{degree_str}'"),
                "el lado derecho debe ser un numero entero (ej. '>= 2 ;')",
            )
        })?;
        let terms = parse_terms(left, &section, &mut problem.variables)?;
        let flip = |terms: &[(i64, i32)]| -> Result<Vec<(i64, i32)>, String> {
            terms
                .iter()
                .map(|&(a, l)| {
                    a.checked_neg().map(|a| (a, l)).ok_or_else(|| {
                        format_ctx(
                            first_line,
                            &section,
                            "coeficiente fuera de rango al negar (i64::MIN)",
                            "reduce la escala de los coeficientes para que quepan en i64 con signo",
                        )
                    })
                })
                .collect()
        };
        let negative = degree.checked_neg().ok_or_else(|| {
            format_ctx(
                *deg_line,
                &section,
                "termino independiente fuera de rango al negar (i64::MIN)",
                "reduce la escala del termino independiente",
            )
        })?;
        match *relation {
            ">=" => {
                problem.constraints.push(Constraint { terms, degree });
                labels.push(label);
            }
            "<=" => {
                problem.constraints.push(Constraint { terms: flip(&terms)?, degree: negative });
                labels.push(label);
            }
            "=" => {
                // Mismo orden que VeriPB 3.0 (`>=` primero, `<=` después) para que los IDs coincidan 1-a-1.
                problem.constraints.push(Constraint { terms: terms.clone(), degree });
                labels.push(label.clone());
                problem.constraints.push(Constraint { terms: flip(&terms)?, degree: negative });
                labels.push(label);
            }
            ">" => {
                return Err(format_ctx(
                    *rel_line,
                    &section,
                    "relacion estricta '>' no admitida",
                    &format!("en enteros usa '>=' sumando 1 al lado derecho (ej. '>= {} ;')", degree.saturating_add(1)),
                ));
            }
            "<" => {
                return Err(format_ctx(
                    *rel_line,
                    &section,
                    "relacion estricta '<' no admitida",
                    &format!("en enteros usa '<=' restando 1 al lado derecho (ej. '<= {} ;')", degree.saturating_sub(1)),
                ));
            }
            "==" => {
                return Err(format_ctx(
                    *rel_line,
                    &section,
                    "relacion '==' no admitida",
                    "en OPB la igualdad se escribe con un solo '='",
                ));
            }
            other => {
                return Err(format_ctx(
                    *rel_line,
                    &section,
                    &format!("relacion no valida '{other}'"),
                    "usa unicamente '>=', '<=' o '=' sobre terminos lineales",
                ));
            }
        }
    }
    Ok((problem, labels))
}

/// Parsea un fichero `.opb` o `.wbo` conservando restricciones duras originales (`>=`, `<=`, `=`),
/// restricciones blandas con peso (`[<peso>] <restriccion> ;` y cabecera opcional `soft: [<tope>] ;`)
/// y las etiquetas persistentes `* @label <nombre>`.
pub fn parse_wbo(text: &str) -> Result<WboProblem, String> {
    let mut problem = WboProblem::default();
    let (statements, declared_vars) = tokenize_opb_statements(text)?;
    let mut saw_soft_header = false;
    let mut constraint_no = 0usize;
    let mut used_vec: Vec<bool> = match declared_vars {
        Some((n, _)) if (n as usize) <= 2_000_000 => vec![false; n as usize + 1],
        _ => Vec::new(),
    };
    let mut used_overflow: std::collections::HashSet<u32> = std::collections::HashSet::new();
    let mut mark_used = |terms: &[(i64, i32)]| {
        if declared_vars.is_none() {
            return;
        }
        for &(_, lit) in terms {
            let v = lit.unsigned_abs();
            if (v as usize) < used_vec.len() {
                used_vec[v as usize] = true;
            } else {
                used_overflow.insert(v);
            }
        }
    };

    for (stmt, label) in statements {
        let (first_tok, first_line) = stmt[0];
        if first_tok == "max:" || first_tok.starts_with("max:") {
            return Err(format_ctx(
                first_line,
                "objetivo",
                "objetivo 'max:' no admitido",
                "usa 'min:' negando los signos de todos los coeficientes del objetivo",
            ));
        }
        if let Some(after_min) = first_tok.strip_prefix("min:") {
            if problem.objective.is_some() {
                return Err(format_ctx(
                    first_line,
                    "objetivo min:",
                    "mas de un objetivo 'min:'",
                    "deja una sola declaracion 'min:' en el archivo",
                ));
            }
            let mut obj_tokens: Vec<(&str, usize)> = Vec::with_capacity(stmt.len());
            if !after_min.is_empty() {
                obj_tokens.push((after_min, first_line));
            }
            obj_tokens.extend_from_slice(&stmt[1..]);
            let obj_terms = parse_terms(&obj_tokens, "objetivo min:", &mut problem.variables)?;
            if obj_terms.iter().any(|&(c, _)| c == 0) {
                push_opb_warning(
                    &mut problem.warnings,
                    Warning::new(
                        "zero_coefficient",
                        Some(first_line),
                        "el objetivo 'min:' contiene terminos con coeficiente 0",
                        "elimina los terminos con coeficiente 0 para simplificar el objetivo",
                    ),
                );
            }
            mark_used(&obj_terms);
            problem.objective = Some(obj_terms);
            continue;
        }
        if let Some(after_soft) = first_tok.strip_prefix("soft:") {
            if saw_soft_header {
                return Err(format_ctx(
                    first_line,
                    "cabecera soft:",
                    "mas de una declaracion 'soft:'",
                    "deja una sola cabecera 'soft: [<tope>] ;' en el archivo",
                ));
            }
            saw_soft_header = true;
            problem.has_soft = true;
            let mut rest_tokens: Vec<(&str, usize)> = Vec::new();
            if !after_soft.is_empty() {
                rest_tokens.push((after_soft, first_line));
            }
            rest_tokens.extend_from_slice(&stmt[1..]);
            if rest_tokens.len() > 1 {
                return Err(format_ctx(
                    rest_tokens[1].1,
                    "cabecera soft:",
                    "demasiados tokens en la declaracion 'soft:'",
                    "usa 'soft: ;' o 'soft: <tope_entero> ;'",
                ));
            }
            if let Some(&(top_tok, top_line)) = rest_tokens.first() {
                let top: i64 = top_tok.parse().map_err(|_| {
                    format_ctx(
                        top_line,
                        "cabecera soft:",
                        &format!("tope de coste no valido '{top_tok}'"),
                        "usa 'soft: ;' o 'soft: <tope_entero> ;' (ej. 'soft: 100 ;')",
                    )
                })?;
                if top.checked_sub(1).and_then(i64::checked_neg).is_none() {
                    return Err(format_ctx(
                        top_line,
                        "cabecera soft:",
                        &format!("tope de coste fuera de rango ({top})"),
                        "usa un entero >= -9223372036854775806 en 'soft: <tope> ;'",
                    ));
                }
                problem.soft_top = Some(top);
            }
            continue;
        }

        // Detectar prefijo de restriccion blanda `[<peso>]` (o `[ <peso> ]`, `[<peso>]+1 ...`).
        let mut owned_body: Vec<(&str, usize)> = Vec::new();
        let (soft_weight, body_slice): (Option<i64>, &[(&str, usize)]) = if first_tok.starts_with('[') {
            problem.has_soft = true;
            let (raw_inner, rest_start, after_bracket): (String, usize, Option<&str>) =
                if let Some(close_idx) = first_tok.find(']') {
                    let inside = &first_tok[1..close_idx];
                    let after = &first_tok[close_idx + 1..];
                    (inside.to_owned(), 1, (!after.is_empty()).then_some(after))
                } else {
                    // Forma con espacios dentro de los corchetes: `[ 10 ] ...` o `[ 10]+1 ...`
                    let close_pos = stmt
                        .iter()
                        .position(|&(t, _)| t.contains(']'))
                        .ok_or_else(|| {
                            format_ctx(
                                first_line,
                                "restriccion blanda",
                                "corchete '[' sin cierre ']'",
                                "cierra el peso blando con ']' (ej. '[10] +1 x1 >= 1 ;')",
                            )
                        })?;
                    let mut inner = String::new();
                    let mut trailing: Option<&str> = None;
                    for (idx, &(tok, _)) in stmt[..=close_pos].iter().enumerate() {
                        let part = if idx == 0 {
                            tok.strip_prefix('[').unwrap_or(tok)
                        } else {
                            tok
                        };
                        let part = if idx == close_pos {
                            let (before, after) = part.split_once(']').unwrap_or((part, ""));
                            if !after.is_empty() {
                                trailing = Some(after);
                            }
                            before
                        } else {
                            part
                        };
                        if !part.is_empty() {
                            if !inner.is_empty() {
                                inner.push(' ');
                            }
                            inner.push_str(part);
                        }
                    }
                    (inner, close_pos + 1, trailing)
                };
            let trimmed = raw_inner.trim();
            let w = if trimmed.is_empty() {
                return Err(format_ctx(
                    first_line,
                    "restriccion blanda",
                    "falta el peso entero dentro de '[]'",
                    "escribe '[<peso>] <restriccion> ;' con un entero positivo (ej. '[10] +1 x1 >= 1 ;'); 'soft: N ;' fija el tope maximo de coste, no un peso por defecto",
                ));
            } else {
                let parsed: i64 = trimmed.parse().map_err(|_| {
                    format_ctx(
                        first_line,
                        "restriccion blanda",
                        &format!("peso blando no valido '{trimmed}'"),
                        "usa un peso entero positivo entre corchetes (ej. '[10] +1 x1 >= 1 ;')",
                    )
                })?;
                if parsed <= 0 {
                    return Err(format_ctx(
                        first_line,
                        "restriccion blanda",
                        &format!("el peso blando debe ser > 0 (recibido {parsed})"),
                        "usa un peso entero estrictamente positivo (ej. '[10]')",
                    ));
                }
                parsed
            };
            if let Some(after) = after_bracket {
                owned_body.push((after, stmt[rest_start - 1].1));
                owned_body.extend_from_slice(&stmt[rest_start..]);
                (Some(w), owned_body.as_slice())
            } else {
                (Some(w), &stmt[rest_start..])
            }
        } else {
            (None, stmt.as_slice())
        };

        constraint_no += 1;
        let section = if soft_weight.is_some() {
            format!("restriccion blanda #{}", problem.soft.len() + 1)
        } else {
            format!("restriccion #{constraint_no}")
        };
        let [left @ .., (relation_tok, rel_line), (degree_str, deg_line)] = body_slice else {
            return Err(format_ctx(
                first_line,
                &section,
                "restriccion incompleta",
                "usa el formato '<coef> x<i> ... >=|<=|= <entero> ;'",
            ));
        };
        let bound: i64 = degree_str.parse().map_err(|_| {
            format_ctx(
                *deg_line,
                &section,
                &format!("termino independiente no valido '{degree_str}'"),
                "el lado derecho debe ser un numero entero (ej. '>= 2 ;')",
            )
        })?;
        let terms = parse_terms(left, &section, &mut problem.variables)?;
        let relation = match *relation_tok {
            ">=" => Relation::Ge,
            "<=" => Relation::Le,
            "=" => Relation::Eq,
            ">" => {
                return Err(format_ctx(
                    *rel_line,
                    &section,
                    "relacion estricta '>' no admitida",
                    &format!("en enteros usa '>=' sumando 1 al lado derecho (ej. '>= {} ;')", bound.saturating_add(1)),
                ));
            }
            "<" => {
                return Err(format_ctx(
                    *rel_line,
                    &section,
                    "relacion estricta '<' no admitida",
                    &format!("en enteros usa '<=' restando 1 al lado derecho (ej. '<= {} ;')", bound.saturating_sub(1)),
                ));
            }
            "==" => {
                return Err(format_ctx(
                    *rel_line,
                    &section,
                    "relacion '==' no admitida",
                    "en OPB la igualdad se escribe con un solo '='",
                ));
            }
            other => {
                return Err(format_ctx(
                    *rel_line,
                    &section,
                    &format!("relacion no valida '{other}'"),
                    "usa unicamente '>=', '<=' o '=' sobre terminos lineales",
                ));
            }
        };

        if terms.iter().any(|&(c, _)| c == 0) {
            push_opb_warning(
                &mut problem.warnings,
                Warning::new(
                    "zero_coefficient",
                    Some(first_line),
                    format!("la {section} contiene terminos con coeficiente 0"),
                    "elimina los terminos con coeficiente 0",
                ),
            );
        }
        mark_used(&terms);

        if let Some(weight) = soft_weight {
            let index = problem.soft.len() + 1;
            check_constraint_triviality(
                &mut problem.warnings,
                index,
                true,
                Some(first_line),
                &terms,
                relation,
                bound,
            );
            problem.soft.push(SoftConstraint {
                index,
                weight,
                label,
                terms,
                relation,
                bound,
            });
        } else {
            let index = problem.hard.len() + 1;
            check_constraint_triviality(
                &mut problem.warnings,
                index,
                false,
                Some(first_line),
                &terms,
                relation,
                bound,
            );
            problem.hard.push(RawConstraint {
                index,
                label,
                terms,
                relation,
                bound,
            });
        }
    }

    if let Some((decl_v, hline)) = declared_vars {
        if decl_v > 0 {
            let mut unused_count = 0usize;
            let mut sample: Vec<u32> = Vec::with_capacity(8);
            for v in 1..=decl_v {
                let is_used = if (v as usize) < used_vec.len() {
                    used_vec[v as usize]
                } else {
                    used_overflow.contains(&v)
                };
                if !is_used {
                    unused_count += 1;
                    if sample.len() < 8 {
                        sample.push(v);
                    }
                }
            }
            if unused_count > 0 {
                let list_str = sample.iter().map(|v| format!("x{v}")).collect::<Vec<_>>().join(", ");
                let suffix = if unused_count > sample.len() {
                    format!(" (+{} mas)", unused_count - sample.len())
                } else {
                    String::new()
                };
                let message = if unused_count == 1 {
                    format!("1 variable declarada en '* #variable= {decl_v}' no aparece en ninguna restriccion ni objetivo: {list_str}")
                } else {
                    format!("{unused_count} variables declaradas en '* #variable= {decl_v}' no aparecen en ninguna restriccion ni objetivo: {list_str}{suffix}")
                };
                push_opb_warning(
                    &mut problem.warnings,
                    Warning::new(
                        "unused_variable",
                        Some(hline),
                        message,
                        "elimina las variables no usadas o actualiza el comentario '* #variable= ...'",
                    ),
                );
            }
        }
    }
    if problem.hard.is_empty() && problem.soft.is_empty() && problem.objective.is_none() {
        push_opb_warning(
            &mut problem.warnings,
            Warning::new(
                "empty_problem",
                None,
                "el problema OPB/WBO no contiene restricciones ni objetivo (trivialmente satisfacible)",
                "añade al menos una restriccion terminada en ';' (ej. '+1 x1 >= 1 ;')",
            ),
        );
    }

    Ok(problem)
}

/// Deficit maximo `max(0, degree - min_lhs(terms))` de una restriccion `sum c_i l_i >= degree`
/// para relajarla exactamente con `+M * r >= degree` (si `M == 0`, es tautologica).
fn max_deficit_ge(terms: &[(i64, i32)], degree: i64) -> Result<i64, String> {
    let mut min_lhs: i128 = 0;
    for &(c, _) in terms {
        if c < 0 {
            min_lhs = min_lhs.saturating_add(i128::from(c));
        }
    }
    let deficit = i128::from(degree).saturating_sub(min_lhs);
    if deficit <= 0 {
        return Ok(0);
    }
    i64::try_from(deficit).map_err(|_| {
        "restriccion blanda con deficit maximo fuera de rango i64 al construir penalizacion. Sugerencia: reduce la escala de los coeficientes de la restriccion blanda".into()
    })
}

fn flip_terms_checked(terms: &[(i64, i32)], bound: i64) -> Result<(Vec<(i64, i32)>, i64), String> {
    let flipped: Result<Vec<(i64, i32)>, String> = terms
        .iter()
        .map(|&(a, l)| {
            a.checked_neg().map(|na| (na, l)).ok_or_else(|| {
                "coeficiente fuera de rango al negar (i64::MIN). Sugerencia: reduce la escala de los coeficientes para que quepan en i64 con signo".to_string()
            })
        })
        .collect();
    let neg_bound = bound.checked_neg().ok_or_else(|| {
        "termino independiente fuera de rango al negar (i64::MIN). Sugerencia: reduce la escala del termino independiente".to_string()
    })?;
    Ok((flipped?, neg_bound))
}

/// Compila un [`WboProblem`] a un [`Problem`] OPB estandar (`>=`), colocando primero todas las
/// restricciones duras (devolviendo sus etiquetas 1-a-1 y su recuento `hard_count`) y luego
/// relajando cada restriccion blanda no tautologica con una variable auxiliar `r_k` de peso `w_k`
/// sumada al objetivo `min:` (devolviendo tambien el identificador `Some(r_k)` o `None` por cada
/// restriccion blanda de `wbo.soft`).
pub fn compile_wbo_to_pb(
    wbo: &WboProblem,
) -> Result<(Problem, Vec<Option<String>>, usize, Vec<Option<u32>>), String> {
    let mut pb = Problem {
        variables: wbo.variables,
        objective: wbo.objective.clone(),
        constraints: Vec::with_capacity(wbo.hard.len() + wbo.soft.len()),
    };
    let mut hard_labels: Vec<Option<String>> = Vec::with_capacity(wbo.hard.len());

    for c in &wbo.hard {
        match c.relation {
            Relation::Ge => {
                pb.constraints.push(Constraint { terms: c.terms.clone(), degree: c.bound });
                hard_labels.push(c.label.clone());
            }
            Relation::Le => {
                let (terms, degree) = flip_terms_checked(&c.terms, c.bound)?;
                pb.constraints.push(Constraint { terms, degree });
                hard_labels.push(c.label.clone());
            }
            Relation::Eq => {
                pb.constraints.push(Constraint { terms: c.terms.clone(), degree: c.bound });
                hard_labels.push(c.label.clone());
                let (terms, degree) = flip_terms_checked(&c.terms, c.bound)?;
                pb.constraints.push(Constraint { terms, degree });
                hard_labels.push(c.label.clone());
            }
        }
    }
    let hard_count = pb.constraints.len();
    let mut soft_aux_vars: Vec<Option<u32>> = vec![None; wbo.soft.len()];

    if wbo.has_soft && !wbo.soft.is_empty() {
        let mut obj = pb.objective.take().unwrap_or_default();
        for (idx, s) in wbo.soft.iter().enumerate() {
            let mut relaxed_rows: Vec<(Vec<(i64, i32)>, i64, i64)> = Vec::new();
            match s.relation {
                Relation::Ge => {
                    let m = max_deficit_ge(&s.terms, s.bound)?;
                    if m > 0 {
                        relaxed_rows.push((s.terms.clone(), s.bound, m));
                    }
                }
                Relation::Le => {
                    let (terms, degree) = flip_terms_checked(&s.terms, s.bound)?;
                    let m = max_deficit_ge(&terms, degree)?;
                    if m > 0 {
                        relaxed_rows.push((terms, degree, m));
                    }
                }
                Relation::Eq => {
                    let m_ge = max_deficit_ge(&s.terms, s.bound)?;
                    if m_ge > 0 {
                        relaxed_rows.push((s.terms.clone(), s.bound, m_ge));
                    }
                    let (neg_terms, neg_deg) = flip_terms_checked(&s.terms, s.bound)?;
                    let m_le = max_deficit_ge(&neg_terms, neg_deg)?;
                    if m_le > 0 {
                        relaxed_rows.push((neg_terms, neg_deg, m_le));
                    }
                }
            }
            if relaxed_rows.is_empty() {
                continue;
            }
            pb.variables = pb
                .variables
                .checked_add(1)
                .ok_or_else(|| "demasiadas variables al codificar restricciones blandas".to_string())?;
            let aux_lit = i32::try_from(pb.variables)
                .map_err(|_| "demasiadas variables al codificar restricciones blandas".to_string())?;
            soft_aux_vars[idx] = Some(pb.variables);
            for (mut terms, degree, big_m) in relaxed_rows {
                terms.push((big_m, aux_lit));
                pb.constraints.push(Constraint { terms, degree });
            }
            obj.push((s.weight, aux_lit));
        }
        pb.objective = (!obj.is_empty()).then_some(obj);
    }

    // Tope estricto de coste `soft: N ;` -> exige `cost <= N - 1`, es decir `-cost >= -(N - 1)`.
    if let Some(top) = wbo.soft_top {
        let max_cost = top.checked_sub(1).ok_or_else(|| {
            "tope de coste 'soft:' fuera de rango al calcular N - 1. Sugerencia: usa un entero >= -9223372036854775806".to_string()
        })?;
        match &pb.objective {
            Some(obj_terms) if !obj_terms.is_empty() => {
                let (neg_terms, neg_degree) = flip_terms_checked(obj_terms, max_cost)?;
                pb.constraints.push(Constraint { terms: neg_terms, degree: neg_degree });
            }
            _ => {
                // Sin terminos de coste (coste total siempre 0): admisible solo si 0 <= N - 1 (N > 0).
                if max_cost < 0 {
                    pb.constraints.push(Constraint { terms: Vec::new(), degree: 1 });
                }
            }
        }
    }

    Ok((pb, hard_labels, hard_count, soft_aux_vars))
}

/// Parsea un fichero `.opb` conservando cada restriccion original (`>=`, `<=`, `=`), su indice
/// 1-based y la etiqueta persistente `* @label <nombre>` activa, aplicando las mismas reglas de
/// validacion que [`parse`].
pub fn parse_checked(text: &str) -> Result<CheckedProblem, String> {
    let wbo = parse_wbo(text)?;
    Ok(CheckedProblem {
        variables: wbo.variables,
        objective: wbo.objective,
        constraints: wbo.hard,
    })
}

fn value(model: &[bool], literal: i32) -> bool {
    model.get(literal.unsigned_abs() as usize).copied().unwrap_or(false) == (literal > 0)
}

// Coste o suma de los terminos bajo el modelo, sin pasar por la CNF.
pub fn evaluate(terms: &[(i64, i32)], model: &[bool]) -> i128 {
    terms.iter().filter(|&&(_, literal)| value(model, literal)).map(|&(a, _)| i128::from(a)).sum()
}

pub fn satisfies(problem: &Problem, model: &[bool]) -> bool {
    problem.constraints.iter().all(|constraint| evaluate(&constraint.terms, model) >= i128::from(constraint.degree))
}

/// Escribe un `opb::Problem` en formato OPB estándar (`>=`) para verificación directa con `veripb --opb`.
pub fn write_opb(path: &std::path::Path, problem: &Problem) -> std::io::Result<()> {
    use std::io::Write;
    let mut out = std::io::BufWriter::new(std::fs::File::create(path)?);
    writeln!(out, "* #variable= {} #constraint= {}", problem.variables, problem.constraints.len())?;
    if let Some(obj) = &problem.objective {
        write!(out, "min:")?;
        for &(coeff, lit) in obj {
            write!(out, " {coeff:+} {}x{}", if lit < 0 { "~" } else { "" }, lit.unsigned_abs())?;
        }
        writeln!(out, " ;")?;
    }
    for c in &problem.constraints {
        for &(coeff, lit) in &c.terms {
            write!(out, "{coeff:+} {}x{} ", if lit < 0 { "~" } else { "" }, lit.unsigned_abs())?;
        }
        writeln!(out, ">= {} ;", c.degree)?;
    }
    out.flush()
}

// Traductor a CNF. Las salidas de cada sumador quedan definidas en las dos direcciones.
struct Encoder {
    next: i32,
    formula: Formula,
}
impl Encoder {
    fn fresh(&mut self) -> i32 {
        self.next += 1;
        self.next - 1
    }
    fn half_adder(&mut self, a: i32, b: i32) -> (i32, i32) {
        let (sum, carry) = (self.fresh(), self.fresh());
        self.formula.extend([
            vec![-a, -b, -sum], vec![a, b, -sum], vec![-a, b, sum], vec![a, -b, sum],
            vec![-a, -b, carry], vec![a, -carry], vec![b, -carry],
        ]);
        (sum, carry)
    }
    fn full_adder(&mut self, a: i32, b: i32, c: i32) -> (i32, i32) {
        let (sum, carry) = (self.fresh(), self.fresh());
        self.formula.extend([
            vec![a, b, c, -sum], vec![a, -b, -c, -sum], vec![-a, b, -c, -sum], vec![-a, -b, c, -sum],
            vec![-a, -b, -c, sum], vec![-a, b, c, sum], vec![a, -b, c, sum], vec![a, b, -c, sum],
            vec![-a, -b, carry], vec![-a, -c, carry], vec![-b, -c, carry],
            vec![a, b, -carry], vec![a, c, -carry], vec![b, c, -carry],
        ]);
        (sum, carry)
    }
    // Cada bit de un coeficiente va a la columna de su peso; cada columna se comprime hasta
    // un solo bit y sus acarreos pasan a la siguiente.
    fn sum_bits(&mut self, terms: &[(u128, i32)]) -> Vec<i32> {
        let mut columns: Vec<Vec<i32>> = Vec::new();
        for &(coefficient, literal) in terms {
            for bit in 0..128 - coefficient.leading_zeros() as usize {
                if coefficient >> bit & 1 == 1 {
                    if columns.len() <= bit {
                        columns.resize(bit + 1, Vec::new());
                    }
                    columns[bit].push(literal);
                }
            }
        }
        let mut bits = Vec::new();
        let mut index = 0;
        while index < columns.len() {
            let mut column = std::mem::take(&mut columns[index]);
            while column.len() > 1 {
                let carry;
                let sum;
                if column.len() == 2 {
                    (sum, carry) = self.half_adder(column[0], column[1]);
                    column.drain(..2);
                } else {
                    (sum, carry) = self.full_adder(column[0], column[1], column[2]);
                    column.drain(..3);
                }
                column.push(sum);
                if columns.len() <= index + 1 {
                    columns.push(Vec::new());
                }
                columns[index + 1].push(carry);
            }
            // Columna vacia: 0 como literal 0, que `at_least` trata como falso.
            bits.push(column.first().copied().unwrap_or(0));
            index += 1;
        }
        bits
    }
    fn constraint_i128(&mut self, terms_in: &[(i64, i32)], degree_in: i128, exact: bool) -> Result<(), String> {
        let overflow = || "Los coeficientes de una restriccion no caben en 127 bits".to_string();
        let mut degree = degree_in;
        let mut terms: Vec<(u128, i32)> = Vec::with_capacity(terms_in.len());
        let mut total: u128 = 0;
        for &(coefficient, literal) in terms_in {
            if coefficient == 0 {
                continue;
            }
            // -a l = a (no l) - a
            let (magnitude, literal) = if coefficient < 0 {
                degree = degree.checked_sub(i128::from(coefficient)).ok_or_else(overflow)?;
                (u128::from(coefficient.unsigned_abs()), -literal)
            } else {
                (coefficient as u128, literal)
            };
            total = total.checked_add(magnitude).filter(|&sum| sum < 1 << 126).ok_or_else(overflow)?;
            terms.push((magnitude, literal));
        }
        if exact {
            if degree < 0 || (degree as u128) > total {
                self.formula.push(Vec::new());
                return Ok(());
            }
            let target = degree as u128;
            if target == 0 {
                for &(_, lit) in &terms {
                    self.formula.push(vec![-lit]);
                }
                return Ok(());
            }
            if target == total {
                for &(_, lit) in &terms {
                    self.formula.push(vec![lit]);
                }
                return Ok(());
            }
            // Igualdad con pesos unitarios: contador secuencial GAC compartido (AtLeast + AtMost).
            if terms.iter().all(|&(m, _)| m == 1) && terms.len() <= 64 {
                let k = target as usize;
                let n = terms.len();
                let lits: Vec<i32> = terms.iter().map(|&(_, l)| l).collect();
                let neg: Vec<i32> = lits.iter().map(|&l| -l).collect();
                if n * k <= 2048 && n * (n - k) <= 2048 {
                    self.at_most_card(&lits, k);
                    self.at_most_card(&neg, n - k);
                    return Ok(());
                }
            }
            // Un solo circuito sumador compartido para `>=` y `<=`.
            let bits = self.sum_bits(&terms);
            self.at_least(&bits, target);
            self.at_most(&bits, target);
            return Ok(());
        }
        if degree <= 0 {
            return Ok(());
        }
        let degree = degree as u128;
        if total < degree {
            self.formula.push(Vec::new());
            return Ok(());
        }
        if terms.iter().all(|&(magnitude, _)| magnitude >= degree) {
            self.formula.push(terms.iter().map(|&(_, literal)| literal).collect());
            return Ok(());
        }
        // Restricción de cardinalidad (todos los coeficientes 1): contador secuencial Sinz (GAC).
        if terms.iter().all(|&(m, _)| m == 1) {
            let n = terms.len();
            let k = degree as usize;
            if k == n {
                for &(_, lit) in &terms {
                    self.formula.push(vec![lit]);
                }
                return Ok(());
            }
            let max_false = n - k;
            if n <= 64 && n * max_false <= 2048 {
                let neg: Vec<i32> = terms.iter().map(|&(_, l)| -l).collect();
                self.at_most_card(&neg, max_false);
                return Ok(());
            }
        }
        let bits = self.sum_bits(&terms);
        self.at_least(&bits, degree);
        Ok(())
    }
    // Contador secuencial de Sinz: sum(lits) <= bound con arco-consistencia generalizada (GAC).
    fn at_most_card(&mut self, lits: &[i32], bound: usize) {
        let n = lits.len();
        if bound >= n {
            return;
        }
        if bound == 0 {
            for &lit in lits {
                self.formula.push(vec![-lit]);
            }
            return;
        }
        if bound == 1 && n <= 12 {
            for i in 0..n {
                for j in i + 1..n {
                    self.formula.push(vec![-lits[i], -lits[j]]);
                }
            }
            return;
        }
        // s[i][j]: al menos j+1 literales ciertos entre lits[0..=i].
        let mut s = vec![vec![0_i32; bound]; n - 1];
        for row in &mut s {
            for slot in row {
                *slot = self.fresh();
            }
        }
        self.formula.push(vec![-lits[0], s[0][0]]);
        for j in 1..bound {
            self.formula.push(vec![-s[0][j]]);
        }
        for i in 1..n - 1 {
            self.formula.push(vec![-lits[i], s[i][0]]);
            self.formula.push(vec![-s[i - 1][0], s[i][0]]);
            for j in 1..bound {
                self.formula.push(vec![-lits[i], -s[i - 1][j - 1], s[i][j]]);
                self.formula.push(vec![-s[i - 1][j], s[i][j]]);
            }
            self.formula.push(vec![-lits[i], -s[i - 1][bound - 1]]);
        }
        self.formula.push(vec![-lits[n - 1], -s[n - 2][bound - 1]]);
    }
    // suma >= k si y solo si, en cada bit a 1 de k, ese bit de la suma vale 1 o la suma tiene
    // un 1 mas arriba en un bit a 0 de k.
    fn at_least(&mut self, bits: &[i32], degree: u128) {
        for index in 0..bits.len().max(128 - degree.leading_zeros() as usize) {
            if degree >> index & 1 == 0 {
                continue;
            }
            let mut clause: Vec<i32> = bits.get(index).copied().into_iter().collect();
            for higher in index + 1..bits.len() {
                if degree >> higher & 1 == 0 {
                    clause.push(bits[higher]);
                }
            }
            clause.retain(|&literal| literal != 0);
            self.formula.push(clause);
        }
    }
    // suma <= bound si y solo si, en cada bit a 0 de bound, ese bit de la suma vale 0 o algun
    // bit mas alto que vale 1 en bound vale 0 en la suma.
    fn at_most(&mut self, bits: &[i32], bound: u128) {
        at_most_clauses(bits, bound, &mut self.formula);
    }
    fn encode_constraints(&mut self, constraints: &[Constraint]) -> Result<(), String> {
        let mut idx = 0;
        while idx < constraints.len() {
            let current = &constraints[idx];
            // Detectar pares opuestos emitidos por `=` y compartir un único sumador.
            let paired = constraints.get(idx + 1).is_some_and(|next| {
                current.degree.checked_neg() == Some(next.degree)
                    && current.terms.len() == next.terms.len()
                    && current.terms.iter().zip(&next.terms).all(|(&(a, la), &(b, lb))| {
                        la == lb && a.checked_neg() == Some(b)
                    })
            });
            if paired {
                self.constraint_i128(&current.terms, i128::from(current.degree), true)?;
                idx += 2;
            } else {
                self.constraint_i128(&current.terms, i128::from(current.degree), false)?;
                idx += 1;
            }
        }
        Ok(())
    }
}

pub fn at_most_clauses(bits: &[i32], bound: u128, out: &mut Formula) {
    if bits.len() < 128 && bound >= (1_u128 << bits.len()) - 1 {
        return;
    }
    for index in 0..bits.len() {
        if bound >> index & 1 == 1 {
            continue;
        }
        if bits[index] == 0 {
            continue;
        }
        let mut clause = vec![-bits[index]];
        for higher in index + 1..bits.len() {
            if bound >> higher & 1 == 1 && bits[higher] != 0 {
                clause.push(-bits[higher]);
            }
        }
        out.push(clause);
    }
}

/// Codificación incremental reutilizable de un problema OPB con objetivo `min:`.
/// Permite apretar la cota superior añadiendo únicamente `at_most_clauses` sin re-codificar el sumador.
pub struct EncodedObjective {
    pub formula: Formula,
    pub variables: u32,
    pub objective_bits: Vec<i32>,
    /// `coste(x) = sum(objective_bits) + offset`
    pub offset: i128,
}

pub fn encode_incremental_objective(problem: &Problem) -> Result<EncodedObjective, String> {
    let overflow = || "Los coeficientes del objetivo no caben en 127 bits".to_string();
    let mut encoder = Encoder { next: problem.variables as i32 + 1, formula: Formula::new() };
    encoder.encode_constraints(&problem.constraints)?;
    let Some(objective) = &problem.objective else {
        return Ok(EncodedObjective {
            formula: encoder.formula,
            variables: (encoder.next - 1) as u32,
            objective_bits: Vec::new(),
            offset: 0,
        });
    };
    let mut offset: i128 = 0;
    let mut terms: Vec<(u128, i32)> = Vec::with_capacity(objective.len());
    let mut total: u128 = 0;
    for &(coeff, lit) in objective {
        if coeff == 0 {
            continue;
        }
        let (mag, lit) = if coeff < 0 {
            offset = offset.checked_add(i128::from(coeff)).ok_or_else(overflow)?;
            (u128::from(coeff.unsigned_abs()), -lit)
        } else {
            (coeff as u128, lit)
        };
        total = total.checked_add(mag).filter(|&sum| sum < 1 << 126).ok_or_else(overflow)?;
        terms.push((mag, lit));
    }
    let objective_bits = encoder.sum_bits(&terms);
    Ok(EncodedObjective {
        formula: encoder.formula,
        variables: (encoder.next - 1) as u32,
        objective_bits,
        offset,
    })
}

pub fn encode(problem: &Problem, bound: Option<i128>) -> Result<(Formula, u32), String> {
    let mut encoder = Encoder { next: problem.variables as i32 + 1, formula: Formula::new() };
    encoder.encode_constraints(&problem.constraints)?;
    if let (Some(objective), Some(bound)) = (&problem.objective, bound) {
        // coste <= bound, como -coste >= -bound (en i128 sin desbordar i64).
        let degree = bound.checked_neg().ok_or("Coste fuera de rango")?;
        let terms: Option<Vec<(i64, i32)>> = objective.iter().map(|&(a, l)| a.checked_neg().map(|a| (a, l))).collect();
        encoder.constraint_i128(&terms.ok_or("Coeficiente fuera de rango")?, degree, false)?;
    }
    Ok((encoder.formula, (encoder.next - 1) as u32))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hybrid::{solve_hybrid, HybridConfig};

    #[test]
    fn the_format_is_read_with_its_three_relations_and_negated_literals() {
        let problem = parse("* comentario\nmin: +1 x1 +2 ~x2 ;\n+1 x1 -3 x2 >= -2 ;\n2 x1 <= 1 ;\n+1 x3 = 1 ;\n").unwrap();
        assert_eq!(problem.variables, 3);
        assert_eq!(problem.objective, Some(vec![(1, 1), (2, -2)]));
        assert_eq!(problem.constraints.len(), 4);
        assert_eq!(problem.constraints[1], Constraint { terms: vec![(-2, 1)], degree: -1 });
    }

    #[test]
    fn malformed_input_is_rejected() {
        for text in ["+1 x1 >= 1", "+1 x1 x2 >= 1 ;", "x1 >= 1 ;", "+1 >= 1 ;", "+1 x0 >= 1 ;", "+1 x1 > 1 ;", "min: +1 x1 ; min: +1 x2 ;", "+1 x1 >= a ;", "+1 x1*x2 >= 1 ;", "max: +1 x1 ;"] {
            assert!(parse(text).is_err(), "{text}");
        }
    }

    #[test]
    fn parse_errors_include_line_constraint_and_actionable_hints() {
        // x0 en la linea 3, restriccion #2 (linea 1 comentario, linea 2 restriccion #1).
        let err_x0 = parse("* cabecera\n+1 x1 >= 1 ;\n+1 x0 >= 1 ;\n").unwrap_err();
        assert!(err_x0.contains("linea 3"), "{err_x0}");
        assert!(err_x0.contains("restriccion #2"), "{err_x0}");
        assert!(err_x0.contains("empiezan en x1"), "{err_x0}");

        // Producto no lineal x1*x2 en la linea 2, restriccion #1.
        let err_prod = parse("min: +1 x1 ;\n+1 x1*x2 >= 1 ;\n").unwrap_err();
        assert!(err_prod.contains("linea 2"), "{err_prod}");
        assert!(err_prod.contains("restriccion #1"), "{err_prod}");
        assert!(err_prod.contains("variable auxiliar"), "{err_prod}");

        // Coeficiente con '*' (2*x1).
        let err_mul = parse("+1 x1 >= 1 ;\n2*x1 >= 1 ;\n").unwrap_err();
        assert!(err_mul.contains("linea 2"), "{err_mul}");
        assert!(err_mul.contains("restriccion #2"), "{err_mul}");
        assert!(err_mul.contains("espacio"), "{err_mul}");

        // Falta ';' en la linea 3.
        let err_semi = parse("* c\n+1 x1 >= 1 ;\n+1 x2 >= 1\n").unwrap_err();
        assert!(err_semi.contains("linea 3"), "{err_semi}");
        assert!(err_semi.contains("';'"), "{err_semi}");

        // Desigualdad estricta '>' en la linea 2.
        let err_gt = parse("* c\n+1 x1 > 2 ;\n").unwrap_err();
        assert!(err_gt.contains("linea 2"), "{err_gt}");
        assert!(err_gt.contains("restriccion #1"), "{err_gt}");
        assert!(err_gt.contains(">= 3"), "{err_gt}");

        // Objetivo max: en la linea 2.
        let err_max = parse("* c\nmax: +1 x1 ;\n").unwrap_err();
        assert!(err_max.contains("linea 2"), "{err_max}");
        assert!(err_max.contains("min:"), "{err_max}");
    }

    // La CNF con las variables de entrada fijadas tiene solucion exactamente cuando se cumple
    // la restriccion, para coeficientes de todos los signos y tamanos.
    #[test]
    fn the_encoding_is_exact_on_every_assignment() {
        let cases = [
            (vec![(1, 1), (1, 2), (1, 3), (1, 4)], 2),
            (vec![(3, 1), (5, 2), (7, 3), (2, 4)], 8),
            (vec![(-3, 1), (5, -2), (-7, 3), (2, 4)], -2),
            (vec![(1 << 40, 1), (1 << 40, 2), (1, 3), (1, 4)], (1 << 40) + 2),
            (vec![(2, 1), (2, 1), (-2, -1), (3, 2)], 3),
            (vec![(1, 1), (1, 2)], 3),
            (vec![(1, 1), (1, 2)], 0),
        ];
        for (terms, degree) in cases {
            let constraint = Constraint { terms, degree };
            let problem = Problem { variables: 4, objective: None, constraints: vec![constraint.clone()] };
            let (formula, _) = encode(&problem, None).unwrap();
            for bits in 0..16_u32 {
                let model: Vec<bool> = (0..=4).map(|id| id > 0 && bits >> (id - 1) & 1 == 1).collect();
                let mut fixed = formula.clone();
                fixed.extend((1..=4).map(|id| vec![if model[id as usize] { id } else { -id }]));
                let expected = evaluate(&constraint.terms, &model) >= i128::from(constraint.degree);
                assert_eq!(solve_hybrid(&fixed, HybridConfig::default()).model.is_some(), expected, "{constraint:?} {bits:04b}");
            }
        }
    }
}
