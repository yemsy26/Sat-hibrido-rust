// Lectura de formulas DIMACS CNF y WCNF con diagnosticos accionables y avisos no fatales.
use crate::{Warning, MAX_INPUT_WARNINGS};

pub type Formula = Vec<Vec<i32>>;

/// Clausula DIMACS junto con la etiqueta opcional proveniente de un comentario `c @label <nombre>`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LabeledClause {
    pub literals: Vec<i32>,
    pub label: Option<String>,
}

/// Resultado detallado de lectura DIMACS CNF: variables, clausulas etiquetadas y avisos no fatales.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ParsedDimacs {
    pub variables: u32,
    pub declared_variables: Option<u32>,
    pub declared_clauses: Option<usize>,
    pub header_line: Option<usize>,
    pub clauses: Vec<LabeledClause>,
    pub warnings: Vec<Warning>,
}

fn format_dimacs_error(line: usize, section: &str, message: &str, suggestion: &str) -> String {
    format!("linea {line} ({section}): {message}. Sugerencia: {suggestion}")
}

fn looks_like_pb_var(token: &str) -> bool {
    let rest = token
        .strip_prefix('+')
        .or_else(|| token.strip_prefix('-'))
        .or_else(|| token.strip_prefix('~'))
        .unwrap_or(token);
    rest.strip_prefix('x')
        .is_some_and(|digits| !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit()))
}

fn is_tautology(literals: &[i32]) -> bool {
    if literals.len() < 2 {
        return false;
    }
    let mut sorted = literals.to_vec();
    sorted.sort_unstable_by_key(|&l| (l.unsigned_abs(), l < 0));
    sorted.windows(2).any(|w| w[0] == -w[1])
}

fn push_warning(warnings: &mut Vec<Warning>, warning: Warning) {
    if warnings.len() < MAX_INPUT_WARNINGS {
        warnings.push(warning);
    }
}

fn format_unused_vars_warning(
    declared_vars: u32,
    declared_clauses: Option<usize>,
    header_line: Option<usize>,
    header_kind: &str,
    used_set: &[bool],
    used_overflow: &std::collections::HashSet<u32>,
) -> Option<Warning> {
    if declared_vars == 0 {
        return None;
    }
    let mut unused_count = 0usize;
    let mut sample: Vec<u32> = Vec::with_capacity(8);
    let mut used_count = 0u32;
    let mut max_used = 0u32;
    for v in 1..=declared_vars {
        let is_used = if (v as usize) < used_set.len() {
            used_set[v as usize]
        } else {
            used_overflow.contains(&v)
        };
        if is_used {
            used_count += 1;
            max_used = v;
        } else {
            unused_count += 1;
            if sample.len() < 8 {
                sample.push(v);
            }
        }
    }
    if unused_count == 0 {
        return None;
    }
    let list_str = sample.iter().map(u32::to_string).collect::<Vec<_>>().join(", ");
    let suffix = if unused_count > sample.len() {
        format!(" (+{} mas)", unused_count - sample.len())
    } else {
        String::new()
    };
    let noun = if unused_count == 1 {
        "1 variable declarada"
    } else {
        "variables declaradas"
    };
    let message = if unused_count == 1 {
        format!("{noun} en '{header_kind}' no aparece en ninguna clausula: {list_str}")
    } else {
        format!("{unused_count} {noun} en '{header_kind}' no aparecen en ninguna clausula: {list_str}{suffix}")
    };
    let clause_hint = declared_clauses.map_or_else(String::new, |c| format!(" {c}"));
    let suggestion = if used_count == 0 {
        format!("añade clausulas o ajusta la cabecera '{header_kind} 0{clause_hint}'")
    } else if max_used < declared_vars {
        format!("elimina las variables no usadas o ajusta la cabecera a '{header_kind} {max_used}{clause_hint}'")
    } else {
        "elimina o compacta los indices de variables no usadas si fueron dejados por error".to_owned()
    };
    Some(Warning::new("unused_variable", header_line, message, suggestion))
}

/// Detecta avisos no fatales (clausulas vacias y tautologias) en una formula CNF ya construida.
pub fn analyze_cnf_formula_warnings(formula: &Formula) -> Vec<Warning> {
    let mut warnings = Vec::new();
    for (idx, clause) in formula.iter().enumerate() {
        let clause_no = idx + 1;
        if clause.is_empty() {
            push_warning(
                &mut warnings,
                Warning::new(
                    "empty_clause",
                    None,
                    format!("la clausula #{clause_no} esta vacia (hace la formula inmediatamente UNSAT)"),
                    "elimina la clausula vacia si no era intencional",
                ),
            );
        } else if is_tautology(clause) {
            push_warning(
                &mut warnings,
                Warning::new(
                    "tautological_clause",
                    None,
                    format!("la clausula #{clause_no} es tautologica (contiene un literal y su negacion)"),
                    "puedes eliminar esta clausula redundante",
                ),
            );
        }
    }
    warnings
}

fn parse_label_directive(comment_body: &str) -> Option<Option<String>> {
    let trimmed = comment_body.trim();
    let rest = trimmed.strip_prefix("@label")?;
    if !rest.is_empty() && !rest.starts_with(char::is_whitespace) {
        return None;
    }
    let label = rest.trim();
    Some((!label.is_empty()).then(|| label.to_owned()))
}

fn clause_preview(literals: &[i32]) -> String {
    let mut out = literals
        .iter()
        .take(4)
        .map(i32::to_string)
        .collect::<Vec<_>>()
        .join(" ");
    if literals.len() > 4 {
        out.push_str(" ...");
    }
    out
}

/// Lee una formula DIMACS conservando etiquetas persistentes `c @label <nombre>`, validando
/// cabecera y sintaxis con mensajes accionables (linea, problema, sugerencia) y recopilando
/// avisos no fatales (variables sin usar, desajuste de recuento, clausulas vacias o tautologicas).
pub fn parse_dimacs_detailed(text: &str) -> Result<ParsedDimacs, String> {
    let mut clauses = Vec::new();
    let mut warnings = Vec::new();
    let mut current: Vec<i32> = Vec::new();
    let mut active_label: Option<String> = None;
    let mut current_label: Option<String> = None;
    let mut clause_started = false;
    let mut clause_start_line = 0usize;
    let mut last_token_line = 0usize;
    let mut variables: u32 = 0;
    let mut declared_variables: Option<u32> = None;
    let mut declared_clauses: Option<usize> = None;
    let mut header_line: Option<usize> = None;
    let mut used_vec: Vec<bool> = Vec::new();
    let mut used_overflow: std::collections::HashSet<u32> = std::collections::HashSet::new();

    for (idx, line) in text.lines().enumerate() {
        let line_no = idx + 1;
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        if trimmed.starts_with('%') {
            break;
        }
        if let Some(rest) = trimmed.strip_prefix('c') {
            if rest.is_empty() || rest.starts_with(char::is_whitespace) {
                if let Some(label_update) = parse_label_directive(rest) {
                    active_label = label_update;
                }
                continue;
            }
        }
        if trimmed == "p" || trimmed.starts_with("p ") || trimmed.starts_with("p\t") {
            if clause_started {
                let clause_no = clauses.len() + 1;
                return Err(format_dimacs_error(
                    line_no,
                    "cabecera",
                    &format!(
                        "se encontro cabecera 'p' antes de cerrar con '0' la clausula #{clause_no} iniciada en la linea {clause_start_line}"
                    ),
                    "añade ' 0' al final de la clausula anterior y coloca 'p cnf <vars> <clausulas>' al principio del archivo",
                ));
            }
            if let Some(prev_line) = header_line {
                return Err(format_dimacs_error(
                    line_no,
                    "cabecera",
                    &format!("cabecera 'p cnf' duplicada (ya declarada en la linea {prev_line})"),
                    "deja una unica linea 'p cnf <num_vars> <num_clausulas>' al inicio del archivo",
                ));
            }
            let mut parts = trimmed.split_whitespace();
            let _ = parts.next(); // "p"
            match parts.next() {
                None => {
                    return Err(format_dimacs_error(
                        line_no,
                        "cabecera",
                        "cabecera 'p' incompleta",
                        "usa 'p cnf <num_vars> <num_clausulas>' (ej. 'p cnf 3 2')",
                    ));
                }
                Some("cnf") => {}
                Some(other) => {
                    return Err(format_dimacs_error(
                        line_no,
                        "cabecera",
                        &format!("formato 'p {other}' no valido para DIMACS CNF"),
                        "usa 'p cnf <num_vars> <num_clausulas>' (ej. 'p cnf 3 2')",
                    ));
                }
            }
            let Some(v_tok) = parts.next() else {
                return Err(format_dimacs_error(
                    line_no,
                    "cabecera",
                    "cabecera 'p cnf' incompleta (faltan numero de variables y de clausulas)",
                    "usa 'p cnf <num_vars> <num_clausulas>' (ej. 'p cnf 3 2')",
                ));
            };
            let v: u32 = v_tok.parse().map_err(|_| {
                format_dimacs_error(
                    line_no,
                    "cabecera",
                    &format!("numero de variables no valido '{v_tok}' en cabecera 'p cnf'"),
                    "indica un entero no negativo (ej. 'p cnf 3 2')",
                )
            })?;
            let Some(c_tok) = parts.next() else {
                return Err(format_dimacs_error(
                    line_no,
                    "cabecera",
                    "cabecera 'p cnf' incompleta (falta el numero de clausulas)",
                    &format!("usa 'p cnf {v} <num_clausulas>' (ej. 'p cnf {v} 2')"),
                ));
            };
            let c: usize = c_tok.parse().map_err(|_| {
                format_dimacs_error(
                    line_no,
                    "cabecera",
                    &format!("numero de clausulas no valido '{c_tok}' en cabecera 'p cnf'"),
                    &format!("indica un entero no negativo (ej. 'p cnf {v} 2')"),
                )
            })?;
            if let Some(extra) = parts.next() {
                return Err(format_dimacs_error(
                    line_no,
                    "cabecera",
                    &format!("token inesperado '{extra}' en cabecera 'p cnf'"),
                    &format!("deja exactamente 'p cnf {v} {c}'"),
                ));
            }
            header_line = Some(line_no);
            declared_variables = Some(v);
            declared_clauses = Some(c);
            variables = variables.max(v);
            if (v as usize) <= 2_000_000 {
                used_vec.resize(v as usize + 1, false);
            }
            continue;
        }
        for token in trimmed.split_whitespace() {
            let clause_no = clauses.len() + 1;
            let section = format!("clausula #{clause_no}");
            if !clause_started {
                current_label = active_label.clone();
                clause_started = true;
                clause_start_line = line_no;
            }
            last_token_line = line_no;
            let literal: i32 = token.parse().map_err(|_| {
                if looks_like_pb_var(token) {
                    format_dimacs_error(
                        line_no,
                        &section,
                        &format!("literal '{token}' con sintaxis pseudo-booleana no valido en DIMACS CNF"),
                        "usa enteros con signo sin 'x' ni '~' y cierra con '0' (ej. '1 -2 0'), o usa extension '.opb'",
                    )
                } else if matches!(token, ";" | ">=" | "<=" | "=" | "min:" | "max:")
                    || token.ends_with(';')
                {
                    format_dimacs_error(
                        line_no,
                        &section,
                        &format!("token '{token}' no valido en DIMACS CNF"),
                        "en CNF cada clausula son enteros distintos de 0 terminados en '0' (ej. '1 -2 0'); para restricciones lineales usa '.opb'",
                    )
                } else if token.parse::<i128>().is_ok() {
                    format_dimacs_error(
                        line_no,
                        &section,
                        &format!("literal fuera de rango '{token}'"),
                        "usa enteros entre -2147483647 y 2147483647 (y '0' para cerrar la clausula)",
                    )
                } else {
                    format_dimacs_error(
                        line_no,
                        &section,
                        &format!("literal no valido '{token}'"),
                        "usa enteros distintos de 0 (con '-' para negados) y cierra cada clausula con '0' (ej. '1 -2 0')",
                    )
                }
            })?;
            if literal == i32::MIN {
                return Err(format_dimacs_error(
                    line_no,
                    &section,
                    &format!("literal fuera de rango '{token}'"),
                    "usa enteros entre -2147483647 y 2147483647",
                ));
            }
            if literal == 0 {
                let lits = std::mem::take(&mut current);
                if lits.is_empty() {
                    push_warning(
                        &mut warnings,
                        Warning::new(
                            "empty_clause",
                            Some(line_no),
                            format!("la clausula #{clause_no} esta vacia ('0' sin literales; la formula es inmediatamente UNSAT)"),
                            "elimina el '0' sobrante si fue accidental",
                        ),
                    );
                } else if is_tautology(&lits) {
                    push_warning(
                        &mut warnings,
                        Warning::new(
                            "tautological_clause",
                            Some(clause_start_line),
                            format!("la clausula #{clause_no} es tautologica (contiene un literal y su negacion)"),
                            "puedes eliminar esta clausula redundante",
                        ),
                    );
                }
                clauses.push(LabeledClause {
                    literals: lits,
                    label: current_label.take(),
                });
                clause_started = false;
            } else {
                let var = literal.unsigned_abs();
                if let Some(decl_v) = declared_variables {
                    if var > decl_v {
                        let decl_c = declared_clauses.unwrap_or(clauses.len() + 1);
                        let hline = header_line.unwrap_or(1);
                        return Err(format_dimacs_error(
                            line_no,
                            &section,
                            &format!(
                                "el literal '{literal}' referencia la variable {var}, que supera las {decl_v} variables declaradas en 'p cnf {decl_v} {decl_c}' (linea {hline})"
                            ),
                            &format!("actualiza la cabecera a 'p cnf {var} {decl_c}' o corrige el literal '{literal}'"),
                        ));
                    }
                }
                variables = variables.max(var);
                if (var as usize) < used_vec.len() {
                    used_vec[var as usize] = true;
                } else if declared_variables.is_some() {
                    used_overflow.insert(var);
                }
                current.push(literal);
            }
        }
    }
    if !current.is_empty() {
        let clause_no = clauses.len() + 1;
        let preview = clause_preview(&current);
        return Err(format_dimacs_error(
            last_token_line,
            &format!("clausula #{clause_no}"),
            &format!("la clausula iniciada en la linea {clause_start_line} no termina en '0'"),
            &format!("añade ' 0' al final de la clausula (ej. '{preview} 0')"),
        ));
    }

    if let Some(decl_v) = declared_variables {
        if let Some(warn) = format_unused_vars_warning(
            decl_v,
            declared_clauses,
            header_line,
            "p cnf",
            &used_vec,
            &used_overflow,
        ) {
            push_warning(&mut warnings, warn);
        }
    }
    if let Some(decl_c) = declared_clauses {
        if decl_c != clauses.len() {
            push_warning(
                &mut warnings,
                Warning::new(
                    "clause_count_mismatch",
                    header_line,
                    format!(
                        "la cabecera 'p cnf' declara {decl_c} clausulas pero se leyeron {}",
                        clauses.len()
                    ),
                    format!(
                        "actualiza la cabecera a 'p cnf {} {}'",
                        declared_variables.unwrap_or(variables),
                        clauses.len()
                    ),
                ),
            );
        }
    }
    if clauses.is_empty() {
        push_warning(
            &mut warnings,
            Warning::new(
                "empty_formula",
                header_line,
                "la formula no contiene ninguna clausula (trivialmente satisfacible)",
                "añade al menos una clausula terminada en '0' si esperabas restringir el modelo",
            ),
        );
    }

    Ok(ParsedDimacs {
        variables,
        declared_variables,
        declared_clauses,
        header_line,
        clauses,
        warnings,
    })
}

/// Lee una formula DIMACS conservando las etiquetas persistentes `c @label <nombre>`:
/// cada etiqueta aplica a todas las clausulas siguientes hasta encontrar otra etiqueta `@label`
/// (las clausulas anteriores a la primera etiqueta tienen `None`).
pub fn parse_dimacs_labeled(text: &str) -> Result<(u32, Vec<LabeledClause>), String> {
    let parsed = parse_dimacs_detailed(text)?;
    Ok((parsed.variables, parsed.clauses))
}

/// Clausula blanda con peso en formato WCNF (MaxSAT 2022 / `p wcnf`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WcnfSoftClause {
    /// Indice 1-based entre las clausulas blandas.
    pub index: usize,
    pub weight: i64,
    pub literals: Vec<i32>,
    pub label: Option<String>,
}

/// Problema MaxSAT ponderado (WCNF estilo MaxSAT 2022 o `p wcnf ... top`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct WcnfProblem {
    pub variables: u32,
    pub hard: Vec<LabeledClause>,
    pub soft: Vec<WcnfSoftClause>,
    pub warnings: Vec<Warning>,
}

/// Detecta por contenido si un texto DIMACS corresponde a WCNF (`p wcnf` o clausulas duras `h ... 0`).
pub fn looks_like_wcnf(text: &str) -> bool {
    for raw in text.lines() {
        let trimmed = raw.trim();
        if trimmed.is_empty() {
            continue;
        }
        if trimmed.starts_with('%') {
            break;
        }
        if trimmed == "c" || trimmed.starts_with("c ") || trimmed.starts_with("c\t") {
            continue;
        }
        if trimmed.starts_with("p ") || trimmed.starts_with("p\t") {
            let mut parts = trimmed.split_whitespace();
            let _ = parts.next();
            return parts.next() == Some("wcnf");
        }
        if trimmed == "h" || trimmed.starts_with("h ") || trimmed.starts_with("h\t") {
            return true;
        }
    }
    false
}

/// Parsea una formula WCNF en formato MaxSAT 2022 (`h <lits> 0` / `<peso> <lits> 0`) y
/// formato clasico `p wcnf <vars> <clausulas> [<top>]`, conservando etiquetas `c @label <nombre>`.
pub fn parse_wcnf(text: &str) -> Result<WcnfProblem, String> {
    let mut problem = WcnfProblem::default();
    let mut top: Option<u128> = None;
    let mut declared_variables: Option<u32> = None;
    let mut declared_clauses: Option<usize> = None;
    let mut header_line: Option<usize> = None;
    let mut used_vec: Vec<bool> = Vec::new();
    let mut used_overflow: std::collections::HashSet<u32> = std::collections::HashSet::new();
    let mut active_label: Option<String> = None;
    let mut pending_kind: Option<Option<i64>> = None; // None = esperando cabecera de clausula; Some(None) = dura; Some(Some(w)) = blanda
    let mut current: Vec<i32> = Vec::new();
    let mut current_label: Option<String> = None;
    let mut clause_start_line = 0usize;
    let mut last_token_line = 0usize;

    for (idx, raw) in text.lines().enumerate() {
        let line_no = idx + 1;
        let trimmed = raw.trim();
        if trimmed.is_empty() {
            continue;
        }
        if trimmed.starts_with('%') {
            break;
        }
        if let Some(rest) = trimmed.strip_prefix('c') {
            if rest.is_empty() || rest.starts_with(char::is_whitespace) {
                if let Some(label_update) = parse_label_directive(rest) {
                    active_label = label_update;
                }
                continue;
            }
        }
        if trimmed == "p" || trimmed.starts_with("p ") || trimmed.starts_with("p\t") {
            if pending_kind.is_some() {
                return Err(format_dimacs_error(
                    line_no,
                    "cabecera wcnf",
                    &format!("se encontro cabecera 'p' antes de cerrar con '0' la clausula iniciada en la linea {clause_start_line}"),
                    "añade ' 0' al final de la clausula anterior y deja 'p wcnf' al principio del archivo",
                ));
            }
            if let Some(prev) = header_line {
                return Err(format_dimacs_error(
                    line_no,
                    "cabecera wcnf",
                    &format!("cabecera 'p wcnf' duplicada (ya declarada en la linea {prev})"),
                    "deja una unica cabecera 'p wcnf <vars> <clausulas> [<top>]' al inicio",
                ));
            }
            let mut parts = trimmed.split_whitespace();
            let _ = parts.next(); // "p"
            match parts.next() {
                Some("wcnf") => {
                    let Some(v_tok) = parts.next() else {
                        return Err(format_dimacs_error(
                            line_no,
                            "cabecera wcnf",
                            "cabecera 'p wcnf' incompleta (faltan variables y clausulas)",
                            "usa 'p wcnf <vars> <clausulas> [<top>]' o formato MaxSAT 2022 sin cabecera",
                        ));
                    };
                    let v: u32 = v_tok.parse().map_err(|_| {
                        format_dimacs_error(
                            line_no,
                            "cabecera wcnf",
                            &format!("numero de variables no valido '{v_tok}'"),
                            "indica un entero no negativo (ej. 'p wcnf 4 5 100')",
                        )
                    })?;
                    let Some(c_tok) = parts.next() else {
                        return Err(format_dimacs_error(
                            line_no,
                            "cabecera wcnf",
                            "cabecera 'p wcnf' incompleta (falta el numero de clausulas)",
                            &format!("usa 'p wcnf {v} <clausulas> [<top>]'"),
                        ));
                    };
                    let c: usize = c_tok.parse().map_err(|_| {
                        format_dimacs_error(
                            line_no,
                            "cabecera wcnf",
                            &format!("numero de clausulas no valido '{c_tok}'"),
                            &format!("indica un entero no negativo (ej. 'p wcnf {v} 5 100')"),
                        )
                    })?;
                    if let Some(top_tok) = parts.next() {
                        let t: u128 = top_tok.parse().map_err(|_| {
                            format_dimacs_error(
                                line_no,
                                "cabecera wcnf",
                                &format!("peso top no valido '{top_tok}'"),
                                &format!("indica un entero positivo para top (ej. 'p wcnf {v} {c} 100')"),
                            )
                        })?;
                        if t == 0 {
                            return Err(format_dimacs_error(
                                line_no,
                                "cabecera wcnf",
                                "el peso top de wcnf debe ser > 0",
                                &format!("usa un entero positivo mayor que la suma de pesos blandos (ej. 'p wcnf {v} {c} 100')"),
                            ));
                        }
                        top = Some(t);
                    }
                    if let Some(extra) = parts.next() {
                        return Err(format_dimacs_error(
                            line_no,
                            "cabecera wcnf",
                            &format!("token inesperado '{extra}' en cabecera 'p wcnf'"),
                            "usa 'p wcnf <vars> <clausulas> [<top>]'",
                        ));
                    }
                    header_line = Some(line_no);
                    declared_variables = Some(v);
                    declared_clauses = Some(c);
                    problem.variables = problem.variables.max(v);
                    if (v as usize) <= 2_000_000 {
                        used_vec.resize(v as usize + 1, false);
                    }
                    continue;
                }
                Some(other) => {
                    return Err(format_dimacs_error(
                        line_no,
                        "cabecera wcnf",
                        &format!("cabecera 'p {other}' no valida para WCNF"),
                        "usa 'p wcnf <vars> <clausulas> [<top>]' o formato MaxSAT 2022 ('h <lits> 0' / '<peso> <lits> 0')",
                    ));
                }
                None => {
                    return Err(format_dimacs_error(
                        line_no,
                        "cabecera wcnf",
                        "cabecera 'p' incompleta en WCNF",
                        "usa 'p wcnf <vars> <clausulas> [<top>]' o elimina la cabecera en MaxSAT 2022",
                    ));
                }
            }
        }

        for token in trimmed.split_whitespace() {
            let clause_no = problem.hard.len() + problem.soft.len() + 1;
            let section = format!("clausula WCNF #{clause_no}");
            last_token_line = line_no;
            if pending_kind.is_none() {
                current_label = active_label.clone();
                clause_start_line = line_no;
                if token == "h" {
                    pending_kind = Some(None);
                } else {
                    let w_u128: u128 = token.parse().map_err(|_| {
                        format_dimacs_error(
                            line_no,
                            &section,
                            &format!("peso o prefijo 'h' no valido: '{token}'"),
                            "comienza cada clausula con 'h' (dura) o un peso entero positivo (blanda), ej. 'h 1 -2 0' o '5 1 0'",
                        )
                    })?;
                    if w_u128 == 0 {
                        return Err(format_dimacs_error(
                            line_no,
                            &section,
                            "el peso de una clausula blanda WCNF debe ser > 0",
                            "usa un entero positivo como peso (ej. '1 1 2 0') o 'h' para una clausula dura",
                        ));
                    }
                    if top.is_some_and(|t| w_u128 >= t) {
                        pending_kind = Some(None);
                    } else {
                        let w = i64::try_from(w_u128).map_err(|_| {
                            format_dimacs_error(
                                line_no,
                                &section,
                                &format!("peso WCNF fuera de rango i64: '{token}'"),
                                "reduce la escala de los pesos blandos para que quepan en un entero con signo de 64 bits",
                            )
                        })?;
                        pending_kind = Some(Some(w));
                    }
                }
                continue;
            }
            let literal: i32 = token.parse().map_err(|_| {
                format_dimacs_error(
                    line_no,
                    &section,
                    &format!("literal WCNF no valido: '{token}'"),
                    "usa literales enteros distintos de 0 y termina la clausula con '0' (ej. 'h 1 -2 0')",
                )
            })?;
            if literal == i32::MIN {
                return Err(format_dimacs_error(
                    line_no,
                    &section,
                    &format!("literal fuera de rango: '{token}'"),
                    "usa enteros entre -2147483647 y 2147483647",
                ));
            }
            if literal == 0 {
                let lits = std::mem::take(&mut current);
                let label = current_label.take();
                let kind = pending_kind.take().unwrap();
                if lits.is_empty() {
                    let (msg, sug) = match kind {
                        None => (
                            format!("la clausula dura WCNF #{clause_no} esta vacia (problema inmediatamente UNSAT)"),
                            "elimina la clausula dura vacia si fue accidental",
                        ),
                        Some(w) => (
                            format!("la clausula blanda WCNF #{clause_no} (peso {w}) esta vacia (siempre incumplida, penalizacion constante {w})"),
                            "eliminala si no buscabas una penalizacion fija",
                        ),
                    };
                    push_warning(&mut problem.warnings, Warning::new("empty_clause", Some(clause_start_line), msg, sug));
                } else if is_tautology(&lits) {
                    push_warning(
                        &mut problem.warnings,
                        Warning::new(
                            "tautological_clause",
                            Some(clause_start_line),
                            format!("la clausula WCNF #{clause_no} es tautologica (contiene un literal y su negacion)"),
                            "puedes eliminar esta clausula redundante",
                        ),
                    );
                }
                match kind {
                    None => problem.hard.push(LabeledClause { literals: lits, label }),
                    Some(weight) => {
                        let index = problem.soft.len() + 1;
                        problem.soft.push(WcnfSoftClause {
                            index,
                            weight,
                            literals: lits,
                            label,
                        });
                    }
                }
            } else {
                let var = literal.unsigned_abs();
                if let Some(decl_v) = declared_variables {
                    if var > decl_v {
                        let decl_c = declared_clauses.unwrap_or(problem.hard.len() + problem.soft.len() + 1);
                        let hline = header_line.unwrap_or(1);
                        return Err(format_dimacs_error(
                            line_no,
                            &section,
                            &format!(
                                "el literal '{literal}' referencia la variable {var}, que supera las {decl_v} variables declaradas en 'p wcnf' (linea {hline})"
                            ),
                            &format!("actualiza la cabecera a 'p wcnf {var} {decl_c}' o corrige el literal '{literal}'"),
                        ));
                    }
                }
                problem.variables = problem.variables.max(var);
                if (var as usize) < used_vec.len() {
                    used_vec[var as usize] = true;
                } else if declared_variables.is_some() {
                    used_overflow.insert(var);
                }
                current.push(literal);
            }
        }
    }

    if pending_kind.is_some() {
        let clause_no = problem.hard.len() + problem.soft.len() + 1;
        return Err(format_dimacs_error(
            last_token_line,
            &format!("clausula WCNF #{clause_no}"),
            &format!("la clausula WCNF iniciada en la linea {clause_start_line} no termina en '0'"),
            "añade ' 0' al final de la clausula (ej. 'h 1 -2 0' o '5 1 0')",
        ));
    }

    if let Some(decl_v) = declared_variables {
        if let Some(warn) = format_unused_vars_warning(
            decl_v,
            declared_clauses,
            header_line,
            "p wcnf",
            &used_vec,
            &used_overflow,
        ) {
            push_warning(&mut problem.warnings, warn);
        }
    }
    let total_clauses = problem.hard.len() + problem.soft.len();
    if let Some(decl_c) = declared_clauses {
        if decl_c != total_clauses {
            push_warning(
                &mut problem.warnings,
                Warning::new(
                    "clause_count_mismatch",
                    header_line,
                    format!("la cabecera 'p wcnf' declara {decl_c} clausulas pero se leyeron {total_clauses}"),
                    format!(
                        "actualiza la cabecera a 'p wcnf {} {total_clauses}'",
                        declared_variables.unwrap_or(problem.variables)
                    ),
                ),
            );
        }
    }
    Ok(problem)
}

// El numero de clausulas de la traza es el de clausulas leidas, no el de la cabecera.
pub fn parse_dimacs(text: &str) -> Result<Formula, String> {
    let parsed = parse_dimacs_detailed(text)?;
    Ok(parsed.clauses.into_iter().map(|c| c.literals).collect())
}

// La cabecera lleva el numero real de clausulas: es el que espera la traza.
pub fn write_dimacs(path: &std::path::Path, variables: u32, formula: &Formula) -> std::io::Result<()> {
    use std::io::Write;
    let mut out = std::io::BufWriter::new(std::fs::File::create(path)?);
    writeln!(out, "p cnf {variables} {}", formula.len())?;
    for clause in formula {
        for literal in clause {
            write!(out, "{literal} ")?;
        }
        writeln!(out, "0")?;
    }
    out.flush()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dimacs_is_read_clause_by_clause() {
        let formula = parse_dimacs("c x\np cnf 3 3\n1 -2 0 3\n0\n\n-1 0\n%\n9 0\n").unwrap();
        assert_eq!(formula, vec![vec![1, -2], vec![3], vec![-1]]);
        assert!(parse_dimacs("1 2").is_err());
        assert!(parse_dimacs("1 x 0").is_err());
    }
}
