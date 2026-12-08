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
