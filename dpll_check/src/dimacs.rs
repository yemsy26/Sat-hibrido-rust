// Lectura de formulas DIMACS CNF.
pub type Formula = Vec<Vec<i32>>;

/// Clausula DIMACS junto con la etiqueta opcional proveniente de un comentario `c @label <nombre>`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LabeledClause {
    pub literals: Vec<i32>,
    pub label: Option<String>,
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

/// Lee una formula DIMACS conservando las etiquetas persistentes `c @label <nombre>`:
/// cada etiqueta aplica a todas las clausulas siguientes hasta encontrar otra etiqueta `@label`
/// (las clausulas anteriores a la primera etiqueta tienen `None`).
pub fn parse_dimacs_labeled(text: &str) -> Result<(u32, Vec<LabeledClause>), String> {
    let mut clauses = Vec::new();
    let mut current = Vec::new();
    let mut active_label: Option<String> = None;
    let mut current_label: Option<String> = None;
    let mut clause_started = false;
    let mut variables: u32 = 0;

    for line in text.lines() {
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
        if trimmed.starts_with('p') {
            let mut parts = trimmed.split_whitespace();
            if parts.next() == Some("p") && parts.next() == Some("cnf") {
                if let Some(Ok(v)) = parts.next().map(str::parse::<u32>) {
                    variables = variables.max(v);
                }
            }
            continue;
        }
        for token in trimmed.split_whitespace() {
            if !clause_started {
                current_label = active_label.clone();
                clause_started = true;
            }
            let literal: i32 = token.parse().map_err(|_| format!("Literal no valido: {token}"))?;
            if literal == i32::MIN {
                return Err(format!("Literal fuera de rango: {token}"));
            }
            if literal == 0 {
                clauses.push(LabeledClause {
                    literals: std::mem::take(&mut current),
                    label: current_label.take(),
                });
                clause_started = false;
            } else {
                variables = variables.max(literal.unsigned_abs());
                current.push(literal);
            }
        }
    }
    if current.is_empty() {
        Ok((variables, clauses))
    } else {
        Err("La ultima clausula no termina en 0".into())
    }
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
    let mut active_label: Option<String> = None;
    let mut pending_kind: Option<Option<i64>> = None; // None = esperando cabecera de clausula; Some(None) = dura; Some(Some(w)) = blanda
    let mut current: Vec<i32> = Vec::new();
    let mut current_label: Option<String> = None;
    let mut last_clause_line = 0usize;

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
        if trimmed.starts_with('p') {
            let mut parts = trimmed.split_whitespace();
            if parts.next() == Some("p") {
                match parts.next() {
                    Some("wcnf") => {
                        if let Some(v_tok) = parts.next() {
                            let v: u32 = v_tok
                                .parse()
                                .map_err(|_| format!("linea {line_no}: numero de variables no valido en cabecera wcnf: '{v_tok}'"))?;
                            problem.variables = problem.variables.max(v);
                        }
                        let _clauses_tok = parts.next();
                        if let Some(top_tok) = parts.next() {
                            let t: u128 = top_tok
                                .parse()
                                .map_err(|_| format!("linea {line_no}: peso top no valido en cabecera wcnf: '{top_tok}'"))?;
                            if t == 0 {
                                return Err(format!("linea {line_no}: el peso top de wcnf debe ser > 0"));
                            }
                            top = Some(t);
                        }
                        continue;
                    }
                    Some(other) => {
                        return Err(format!("linea {line_no}: cabecera 'p {other}' no valida para WCNF (esperado 'p wcnf' o formato sin cabecera MaxSAT 2022)"));
                    }
                    None => {
                        return Err(format!("linea {line_no}: cabecera 'p' incompleta en WCNF"));
                    }
                }
            }
        }

        for token in trimmed.split_whitespace() {
            if pending_kind.is_none() {
                current_label = active_label.clone();
                last_clause_line = line_no;
                if token == "h" {
                    pending_kind = Some(None);
                } else {
                    let w_u128: u128 = token.parse().map_err(|_| {
                        format!("linea {line_no}: peso o prefijo 'h' no valido en WCNF: '{token}'")
                    })?;
                    if w_u128 == 0 {
                        return Err(format!("linea {line_no}: el peso de una clausula blanda WCNF debe ser > 0"));
                    }
                    if top.is_some_and(|t| w_u128 >= t) {
                        pending_kind = Some(None);
                    } else {
                        let w = i64::try_from(w_u128)
                            .map_err(|_| format!("linea {line_no}: peso WCNF fuera de rango i64: '{token}'"))?;
                        pending_kind = Some(Some(w));
                    }
                }
                continue;
            }
            let literal: i32 = token
                .parse()
                .map_err(|_| format!("linea {line_no}: literal WCNF no valido: '{token}'"))?;
            if literal == i32::MIN {
                return Err(format!("linea {line_no}: literal fuera de rango: '{token}'"));
            }
            if literal == 0 {
                let lits = std::mem::take(&mut current);
                let label = current_label.take();
                match pending_kind.take().unwrap() {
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
                problem.variables = problem.variables.max(literal.unsigned_abs());
                current.push(literal);
            }
        }
    }

    if pending_kind.is_some() {
        return Err(format!("linea {last_clause_line}: la ultima clausula WCNF no termina en 0"));
    }
    Ok(problem)
}

// El numero de clausulas de la traza es el de clausulas leidas, no el de la cabecera.
pub fn parse_dimacs(text: &str) -> Result<Formula, String> {
    let mut formula = Formula::new();
    let mut clause = Vec::new();
    for line in text.lines() {
        let line = line.trim();
        if line.starts_with('%') {
            break;
        }
        if line.starts_with('c') || line.starts_with('p') {
            continue;
        }
        for token in line.split_whitespace() {
            let literal: i32 = token.parse().map_err(|_| format!("Literal no valido: {token}"))?;
            if literal == i32::MIN {
                return Err(format!("Literal fuera de rango: {token}"));
            }
            if literal == 0 {
                formula.push(std::mem::take(&mut clause));
            } else {
                clause.push(literal);
            }
        }
    }
    if clause.is_empty() { Ok(formula) } else { Err("La ultima clausula no termina en 0".into()) }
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
