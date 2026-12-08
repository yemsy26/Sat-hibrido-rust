//! Modelado JSON de alto nivel (B6) sin dependencias externas: parser RFC 8259 con numero de linea,
//! compilacion exacta a PB/WBO certificable por VeriPB, decodificacion a nombres originales y
//! evaluacion directa de restricciones de alto nivel para `motor check`.
use crate::opb::{RawConstraint, Relation, SoftConstraint, WboProblem};
use crate::{Warning, MAX_INPUT_WARNINGS};
use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;

const MAX_VAR_COUNT: usize = 100_000;
const MAX_ONE_HOT_SPAN: i128 = 255;
const MAX_INT_SPAN: i128 = 1_i128 << 50;

/// Valor decodificado de una variable declarada en un modelo JSON de alto nivel.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NamedValue {
    Bool(bool),
    Int(i64),
}

impl NamedValue {
    pub fn as_i128(self) -> i128 {
        match self {
            Self::Bool(b) => i128::from(b),
            Self::Int(n) => i128::from(n),
        }
    }
}

/// Tipo de variable declarada en el modelo JSON.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VarKind {
    Bool,
    Int { min: i64, max: i64 },
}

/// Variable declarada (ya expandida si uso `count`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VarDecl {
    pub name: String,
    pub kind: VarKind,
    pub line: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ObjSense {
    Min,
    Max,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LinearTerm {
    pub var_idx: usize,
    pub coeff: i64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BoolLit {
    pub var_idx: usize,
    pub negated: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CardKind {
    AtMost,
    AtLeast,
    Exactly,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TaskSpec {
    pub start_var: usize,
    pub duration: i64,
}

/// Condicion logica usable dentro de `implies` (`if` / `then`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Condition {
    BoolLit(BoolLit),
    IntEq { var_idx: usize, value: i64 },
    Linear { terms: Vec<LinearTerm>, relation: Relation, rhs: i64 },
    Card { kind: CardKind, lits: Vec<BoolLit>, k: i64 },
    Not(Box<Condition>),
    And(Vec<Condition>),
    Or(Vec<Condition>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ConstraintBody {
    Linear {
        terms: Vec<LinearTerm>,
        relation: Relation,
        rhs: i64,
    },
    Card {
        kind: CardKind,
        lits: Vec<BoolLit>,
        k: i64,
    },
    AllDifferent {
        vars: Vec<usize>,
    },
    Implies {
        antecedent: Condition,
        consequent: Condition,
    },
    NoOverlap {
        tasks: Vec<TaskSpec>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HighLevelConstraint {
    pub line: usize,
    pub label: Option<String>,
    pub weight: Option<i64>,
    pub body: ConstraintBody,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HighLevelObjective {
    pub sense: ObjSense,
    pub terms: Vec<LinearTerm>,
    pub line: usize,
}

/// Modelo JSON de alto nivel validado, listo para compilar a PB/WBO o evaluar en `motor check`.
#[derive(Clone, Debug)]
pub struct JsonModel {
    pub vars: Vec<VarDecl>,
    pub var_index: HashMap<String, usize>,
    pub constraints: Vec<HighLevelConstraint>,
    pub objective: Option<HighLevelObjective>,
    pub warnings: Vec<Warning>,
}

/// Esquema de codificacion PB elegido para cada variable declarada.
#[derive(Clone, Debug)]
pub enum VarEncoding {
    /// Variable booleana directa (1-based en el problema PB).
    Bool(u32),
    /// Entero de dominio singleton (`min == max`), sin variables PB.
    ConstInt(i64),
    /// Entero codificado en binario: `val = min + sum_j (1<<j) * bit_j`.
    BinaryInt { min: i64, bits: Vec<u32> },
    /// Entero codificado en one-hot: `val = min + sum_d d * oh_d`, con `sum oh_d = 1`.
    OneHotInt { min: i64, lits: Vec<u32> },
}

/// Contexto compilado que enlaza el problema PB/WBO con el modelo JSON original.
#[derive(Clone, Debug)]
pub struct CompiledJsonModel {
    pub model: JsonModel,
    pub wbo: WboProblem,
    pub encodings: Vec<VarEncoding>,
    /// Constante aditiva del objetivo interno minimizado:
    /// - si `maximize == false`: `user_cost = internal_const + pb_cost`
    /// - si `maximize == true`:  `user_cost = -(internal_const + pb_cost)`
    pub internal_obj_const: i128,
    pub maximize: bool,
    pub has_objective: bool,
    /// Indices 0-based dentro de `model.constraints` de cada restriccion blanda en orden.
    pub soft_constraint_indices: Vec<usize>,
}

/// Resultado de evaluar una asignacion con nombres sobre un [`JsonModel`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HighLevelViolation {
    pub index: usize,
    pub label: Option<String>,
    pub value: i128,
    pub op: &'static str,
    pub bound: i128,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HighLevelSoftViolation {
    pub index: usize,
    pub weight: i64,
    pub label: Option<String>,
}

#[derive(Clone, Debug)]
pub struct HighLevelEval {
    pub ok: bool,
    pub cost: Option<i128>,
    pub violated: Vec<HighLevelViolation>,
    pub violated_total: usize,
    pub soft_violated: Option<Vec<HighLevelSoftViolation>>,
}

// ---------------------------------------------------------------------------
// Parser JSON minimo RFC 8259 con numero de linea y diagnosticos accionables
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
enum JsonVal {
    Null,
    Bool(bool),
    Int(i64),
    Float,
    Str(String),
    Array(Vec<Spanned>),
    Object(Vec<(String, Spanned)>),
}

#[derive(Clone, Debug)]
struct Spanned {
    val: JsonVal,
    line: usize,
}

impl Spanned {
    fn as_object(&self) -> Option<&[(String, Spanned)]> {
        match &self.val {
            JsonVal::Object(entries) => Some(entries),
            _ => None,
        }
    }

    fn as_array(&self) -> Option<&[Spanned]> {
        match &self.val {
            JsonVal::Array(items) => Some(items),
            _ => None,
        }
    }

    fn as_str(&self) -> Option<&str> {
        match &self.val {
            JsonVal::Str(s) => Some(s),
            _ => None,
        }
    }

    fn as_i64(&self) -> Option<i64> {
        match self.val {
            JsonVal::Int(n) => Some(n),
            _ => None,
        }
    }

    fn as_bool(&self) -> Option<bool> {
        match self.val {
            JsonVal::Bool(b) => Some(b),
            _ => None,
        }
    }

    fn type_name(&self) -> &'static str {
        match self.val {
            JsonVal::Null => "null",
            JsonVal::Bool(_) => "bool",
            JsonVal::Int(_) => "entero",
            JsonVal::Float => "decimal",
            JsonVal::Str(_) => "cadena",
            JsonVal::Array(_) => "lista",
            JsonVal::Object(_) => "objeto",
        }
    }
}

fn obj_get<'a>(entries: &'a [(String, Spanned)], key: &str) -> Option<&'a Spanned> {
    entries.iter().find(|(k, _)| k == key).map(|(_, v)| v)
}

fn format_json_err(line: usize, section: &str, msg: &str, suggestion: &str) -> String {
    format!("linea {line} ({section}): {msg}. Sugerencia: {suggestion}")
}

struct JsonParser<'a> {
    src: &'a [u8],
    pos: usize,
    line: usize,
}

impl<'a> JsonParser<'a> {
    fn new(text: &'a str) -> Self {
        Self { src: text.as_bytes(), pos: 0, line: 1 }
    }

    fn peek(&self) -> Option<u8> {
        self.src.get(self.pos).copied()
    }

    fn bump(&mut self) -> Option<u8> {
        let b = self.peek()?;
        self.pos += 1;
        if b == b'\n' {
            self.line += 1;
        }
        Some(b)
    }

    fn skip_ws(&mut self) {
        while let Some(b) = self.peek() {
            if matches!(b, b' ' | b'\t' | b'\r' | b'\n') {
                self.bump();
            } else {
                break;
            }
        }
    }

    fn parse_root(text: &'a str) -> Result<Spanned, String> {
        let trimmed = text.strip_prefix('\u{feff}').unwrap_or(text);
        let mut p = Self::new(trimmed);
        p.skip_ws();
        if p.peek().is_none() {
            return Err(format_json_err(
                1,
                "json",
                "el documento JSON esta vacio",
                "proporciona un objeto JSON con 'variables' y 'constraints'",
            ));
        }
        let val = p.parse_value(0)?;
        p.skip_ws();
        if let Some(b) = p.peek() {
            return Err(format_json_err(
                p.line,
                "json",
                &format!("caracter inesperado '{}' tras el final del documento JSON", b as char),
                "elimina el contenido sobrante tras la llave de cierre '}'",
            ));
        }
        Ok(val)
    }

    fn parse_value(&mut self, depth: usize) -> Result<Spanned, String> {
        if depth > 64 {
            return Err(format_json_err(
                self.line,
                "json",
                "anidamiento JSON excesivo (> 64 niveles)",
                "simplifica la estructura anidada del documento",
            ));
        }
        self.skip_ws();
        let line = self.line;
        let Some(b) = self.peek() else {
            return Err(format_json_err(
                line,
                "json",
                "fin inesperado del documento JSON al esperar un valor",
                "comprueba que todas las llaves '{}', corchetes '[]' y comillas esten cerrados",
            ));
        };
        let val = match b {
            b'{' => self.parse_object(depth + 1)?,
            b'[' => self.parse_array(depth + 1)?,
            b'"' => JsonVal::Str(self.parse_string()?),
            b't' => {
                self.expect_kw(b"true")?;
                JsonVal::Bool(true)
            }
            b'f' => {
                self.expect_kw(b"false")?;
                JsonVal::Bool(false)
            }
            b'n' => {
                self.expect_kw(b"null")?;
                JsonVal::Null
            }
            b'-' | b'0'..=b'9' => self.parse_number()?,
            _ => {
                return Err(format_json_err(
                    line,
                    "json",
                    &format!("token inesperado '{}' al esperar un valor JSON", b as char),
                    "usa sintaxis JSON valida (claves entre comillas dobles, sin comas finales)",
                ));
            }
        };
        Ok(Spanned { val, line })
    }

    fn expect_kw(&mut self, kw: &[u8]) -> Result<(), String> {
        let line = self.line;
        if self.src.get(self.pos..self.pos + kw.len()) == Some(kw) {
            self.pos += kw.len();
            Ok(())
        } else {
            let expected = std::str::from_utf8(kw).unwrap_or("");
            Err(format_json_err(
                line,
                "json",
                &format!("literal invalido (se esperaba '{expected}')"),
                "usa 'true', 'false' o 'null' en minusculas",
            ))
        }
    }

    fn parse_string(&mut self) -> Result<String, String> {
        let start_line = self.line;
        self.bump(); // '"'
        let mut out = String::new();
        while let Some(b) = self.bump() {
            match b {
                b'"' => return Ok(out),
                b'\\' => {
                    let Some(esc) = self.bump() else {
                        return Err(format_json_err(
                            self.line,
                            "json",
                            "secuencia de escape incompleta en cadena",
                            "cierra la cadena con comillas dobles '\"'",
                        ));
                    };
                    match esc {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'/' => out.push('/'),
                        b'b' => out.push('\u{0008}'),
                        b'f' => out.push('\u{000c}'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        b'u' => {
                            let code = self.parse_hex4()?;
                            let ch = if (0xD800..=0xDBFF).contains(&code) {
                                if self.bump() != Some(b'\\') || self.bump() != Some(b'u') {
                                    return Err(format_json_err(
                                        self.line,
                                        "json",
                                        "par sustituto UTF-16 incompleto en escape \\u",
                                        "usa un codigo Unicode valido",
                                    ));
                                }
                                let low = self.parse_hex4()?;
                                if !(0xDC00..=0xDFFF).contains(&low) {
                                    return Err(format_json_err(
                                        self.line,
                                        "json",
                                        "par sustituto UTF-16 invalido en escape \\u",
                                        "usa un codigo Unicode valido",
                                    ));
                                }
                                let cp = 0x10000 + (((code as u32 - 0xD800) << 10) | (low as u32 - 0xDC00));
                                char::from_u32(cp).ok_or_else(|| {
                                    format_json_err(self.line, "json", "codigo Unicode invalido", "usa un caracter UTF-8 valido")
                                })?
                            } else {
                                char::from_u32(code as u32).ok_or_else(|| {
                                    format_json_err(self.line, "json", "codigo Unicode invalido", "usa un caracter UTF-8 valido")
                                })?
                            };
                            out.push(ch);
                        }
                        other => {
                            return Err(format_json_err(
                                self.line,
                                "json",
                                &format!("secuencia de escape invalida '\\{}'", other as char),
                                "escapa barras invertidas como '\\\\' y comillas como '\\\"'",
                            ));
                        }
                    }
                }
                c if c < 0x20 => {
                    return Err(format_json_err(
                        self.line,
                        "json",
                        "caracter de control sin escapar dentro de cadena JSON",
                        "escapa saltos de linea como '\\n' y tabuladores como '\\t'",
                    ));
                }
                first => {
                    // Decodificar UTF-8 completo desde `self.pos - 1`.
                    let s_rest = std::str::from_utf8(&self.src[self.pos - 1..]).map_err(|_| {
                        format_json_err(self.line, "json", "secuencia UTF-8 invalida", "guarda el archivo en UTF-8")
                    })?;
                    let ch = s_rest.chars().next().unwrap_or(first as char);
                    self.pos += ch.len_utf8() - 1;
                    out.push(ch);
                }
            }
        }
        Err(format_json_err(
            start_line,
            "json",
            "cadena sin cerrar",
            "cierra la cadena con '\"'",
        ))
    }

    fn parse_hex4(&mut self) -> Result<u16, String> {
        let mut val: u16 = 0;
        for _ in 0..4 {
            let Some(b) = self.bump() else {
                return Err(format_json_err(
                    self.line,
                    "json",
                    "escape \\uXXXX incompleto",
                    "indica 4 digitos hexadecimales tras \\u",
                ));
            };
            let d = match b {
                b'0'..=b'9' => (b - b'0') as u16,
                b'a'..=b'f' => (b - b'a' + 10) as u16,
                b'A'..=b'F' => (b - b'A' + 10) as u16,
                _ => {
                    return Err(format_json_err(
                        self.line,
                        "json",
                        &format!("digito hexadecimal invalido '{}' en \\uXXXX", b as char),
                        "usa digitos 0-9 o a-f",
                    ));
                }
            };
            val = (val << 4) | d;
        }
        Ok(val)
    }

    fn parse_number(&mut self) -> Result<JsonVal, String> {
        let start = self.pos;
        let line = self.line;
        if self.peek() == Some(b'-') {
            self.bump();
        }
        match self.peek() {
            Some(b'0') => {
                self.bump();
            }
            Some(b'1'..=b'9') => {
                while matches!(self.peek(), Some(b'0'..=b'9')) {
                    self.bump();
                }
            }
            _ => {
                return Err(format_json_err(
                    line,
                    "json",
                    "numero JSON malformado",
                    "escribe un numero entero valido (ej. 0, -5, 42)",
                ));
            }
        }
        let mut is_float = false;
        if self.peek() == Some(b'.') {
            is_float = true;
            self.bump();
            if !matches!(self.peek(), Some(b'0'..=b'9')) {
                return Err(format_json_err(
                    line,
                    "json",
                    "parte decimal vacia en numero JSON",
                    "usa enteros para coeficientes y cotas",
                ));
            }
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.bump();
            }
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            is_float = true;
            self.bump();
            if matches!(self.peek(), Some(b'+' | b'-')) {
                self.bump();
            }
            if !matches!(self.peek(), Some(b'0'..=b'9')) {
                return Err(format_json_err(
                    line,
                    "json",
                    "exponente malformado en numero JSON",
                    "usa notacion entera explicita (ej. 1000)",
                ));
            }
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.bump();
            }
        }
        let slice = std::str::from_utf8(&self.src[start..self.pos]).unwrap_or("");
        if is_float {
            let _: f64 = slice.parse().map_err(|_| {
                format_json_err(line, "json", &format!("numero no valido '{slice}'"), "usa numeros enteros finitos")
            })?;
            Ok(JsonVal::Float)
        } else {
            let n: i64 = slice.parse().map_err(|_| {
                format_json_err(
                    line,
                    "json",
                    &format!("entero fuera de rango i64: '{slice}'"),
                    "usa enteros dentro de [-9223372036854775808, 9223372036854775807]",
                )
            })?;
            Ok(JsonVal::Int(n))
        }
    }

    fn parse_array(&mut self, depth: usize) -> Result<JsonVal, String> {
        let open_line = self.line;
        self.bump(); // '['
        self.skip_ws();
        let mut items = Vec::new();
        if self.peek() == Some(b']') {
            self.bump();
            return Ok(JsonVal::Array(items));
        }
        loop {
            items.push(self.parse_value(depth)?);
            self.skip_ws();
            match self.peek() {
                Some(b',') => {
                    self.bump();
                    self.skip_ws();
                    if self.peek() == Some(b']') {
                        return Err(format_json_err(
                            self.line,
                            "json",
                            "coma sobrante antes de ']'",
                            "elimina la coma final de la lista JSON",
                        ));
                    }
                }
                Some(b']') => {
                    self.bump();
                    return Ok(JsonVal::Array(items));
                }
                Some(other) => {
                    return Err(format_json_err(
                        self.line,
                        "json",
                        &format!("se esperaba ',' o ']' en lista abierta en linea {open_line}, recibido '{}'", other as char),
                        "separa los elementos con ',' y cierra la lista con ']'",
                    ));
                }
                None => {
                    return Err(format_json_err(
                        open_line,
                        "json",
                        "lista '[' sin cerrar",
                        "añade el corchete de cierre ']'",
                    ));
                }
            }
        }
    }

    fn parse_object(&mut self, depth: usize) -> Result<JsonVal, String> {
        let open_line = self.line;
        self.bump(); // '{'
        self.skip_ws();
        let mut entries = Vec::new();
        if self.peek() == Some(b'}') {
            self.bump();
            return Ok(JsonVal::Object(entries));
        }
        loop {
            self.skip_ws();
            if self.peek() != Some(b'"') {
                return Err(format_json_err(
                    self.line,
                    "json",
                    "se esperaba una clave entre comillas dobles '\"'",
                    "escribe todas las claves de objeto JSON entre comillas dobles (ej. {\"name\": \"x\"})",
                ));
            }
            let key = self.parse_string()?;
            self.skip_ws();
            if self.peek() != Some(b':') {
                return Err(format_json_err(
                    self.line,
                    "json",
                    &format!("se esperaba ':' despues de la clave '{key}'"),
                    "usa el formato '\"clave\": valor'",
                ));
            }
            self.bump();
            let val = self.parse_value(depth)?;
            entries.push((key, val));
            self.skip_ws();
            match self.peek() {
                Some(b',') => {
                    self.bump();
                    self.skip_ws();
                    if self.peek() == Some(b'}') {
                        return Err(format_json_err(
                            self.line,
                            "json",
                            "coma sobrante antes de '}'",
                            "elimina la coma final del objeto JSON",
                        ));
                    }
                }
                Some(b'}') => {
                    self.bump();
                    return Ok(JsonVal::Object(entries));
                }
                Some(other) => {
                    return Err(format_json_err(
                        self.line,
                        "json",
                        &format!("se esperaba ',' o '}}' en objeto abierto en linea {open_line}, recibido '{}'", other as char),
                        "separa los campos con ',' y cierra el objeto con '}'",
                    ));
                }
                None => {
                    return Err(format_json_err(
                        open_line,
                        "json",
                        "objeto '{' sin cerrar",
                        "añade la llave de cierre '}'",
                    ));
                }
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Validacion y parseo del esquema de alto nivel
// ---------------------------------------------------------------------------

fn push_warn(warnings: &mut Vec<Warning>, w: Warning) {
    if warnings.len() < MAX_INPUT_WARNINGS {
        warnings.push(w);
    }
}

fn parse_relation_op(op_str: &str, line: usize, section: &str) -> Result<Relation, String> {
    match op_str {
        "<=" => Ok(Relation::Le),
        ">=" => Ok(Relation::Ge),
        "==" | "=" => Ok(Relation::Eq),
        other => Err(format_json_err(
            line,
            section,
            &format!("operador relacional no valido '{other}'"),
            "usa '<=', '>=', '==' o '='",
        )),
    }
}

fn parse_bool_lit(node: &Spanned, vars: &[VarDecl], var_index: &HashMap<String, usize>, section: &str) -> Result<BoolLit, String> {
    match &node.val {
        JsonVal::Str(raw) => {
            let (name, negated) = if let Some(&idx) = var_index.get(raw.as_str()) {
                return match vars[idx].kind {
                    VarKind::Bool => Ok(BoolLit { var_idx: idx, negated: false }),
                    VarKind::Int { .. } => Err(format_json_err(
                        node.line,
                        section,
                        &format!("la variable '{raw}' es entera ('int') y se esperaba una booleana ('bool')"),
                        "usa variables 'bool' en restricciones de cardinalidad/booleanas o usa 'linear' para variables enteras",
                    )),
                };
            } else if let Some(rest) = raw.strip_prefix('!').or_else(|| raw.strip_prefix('~')).or_else(|| raw.strip_prefix('-')) {
                (rest, true)
            } else {
                (raw.as_str(), false)
            };
            let Some(&idx) = var_index.get(name) else {
                return Err(format_json_err(
                    node.line,
                    section,
                    &format!("variable booleana no declarada '{name}'"),
                    "declarala en 'variables' antes de usarla en restricciones",
                ));
            };
            match vars[idx].kind {
                VarKind::Bool => Ok(BoolLit { var_idx: idx, negated }),
                VarKind::Int { .. } => Err(format_json_err(
                    node.line,
                    section,
                    &format!("la variable '{name}' es entera ('int') y se esperaba una booleana ('bool')"),
                    "usa variables 'bool' aqui o formula la condicion con 'linear'",
                )),
            }
        }
        JsonVal::Object(entries) => {
            if let Some(not_node) = obj_get(entries, "not") {
                let mut inner = parse_bool_lit(not_node, vars, var_index, section)?;
                inner.negated = !inner.negated;
                return Ok(inner);
            }
            let Some(var_node) = obj_get(entries, "var") else {
                return Err(format_json_err(
                    node.line,
                    section,
                    "objeto literal booleano sin campo 'var'",
                    "usa \"nombre\", \"!nombre\" o {\"var\": \"nombre\", \"negated\": true}",
                ));
            };
            let Some(name) = var_node.as_str() else {
                return Err(format_json_err(
                    var_node.line,
                    section,
                    "el campo 'var' debe ser una cadena",
                    "escribe el nombre de la variable entre comillas (ej. {\"var\": \"x\"})",
                ));
            };
            let negated = match obj_get(entries, "negated") {
                Some(n) => n.as_bool().ok_or_else(|| {
                    format_json_err(n.line, section, "'negated' debe ser booleano", "usa true o false")
                })?,
                None => match obj_get(entries, "value") {
                    Some(v) => {
                        let b = v.as_bool().ok_or_else(|| {
                            format_json_err(v.line, section, "'value' debe ser booleano para variable 'bool'", "usa true o false")
                        })?;
                        !b
                    }
                    None => false,
                },
            };
            let Some(&idx) = var_index.get(name) else {
                return Err(format_json_err(
                    var_node.line,
                    section,
                    &format!("variable booleana no declarada '{name}'"),
                    "declarala en 'variables' antes de usarla",
                ));
            };
            match vars[idx].kind {
                VarKind::Bool => Ok(BoolLit { var_idx: idx, negated }),
                VarKind::Int { .. } => Err(format_json_err(
                    var_node.line,
                    section,
                    &format!("la variable '{name}' es entera ('int') y se esperaba booleana ('bool')"),
                    "usa variables 'bool' en restricciones de cardinalidad",
                )),
            }
        }
        _ => Err(format_json_err(
            node.line,
            section,
            &format!("se esperaba un literal booleano y se recibio {}", node.type_name()),
            "usa \"nombre\", \"!nombre\" o {\"var\": \"nombre\", \"negated\": true}",
        )),
    }
}

fn parse_linear_terms(
    node: &Spanned,
    vars: &[VarDecl],
    var_index: &HashMap<String, usize>,
    section: &str,
    warnings: &mut Vec<Warning>,
) -> Result<Vec<LinearTerm>, String> {
    let Some(items) = node.as_array() else {
        return Err(format_json_err(
            node.line,
            section,
            &format!("'terms' debe ser una lista y se recibio {}", node.type_name()),
            "usa [{\"var\": \"x\", \"coeff\": 2}, ...]",
        ));
    };
    let mut terms = Vec::with_capacity(items.len());
    let mut saw_zero = false;
    for item in items {
        let Some(entries) = item.as_object() else {
            return Err(format_json_err(
                item.line,
                section,
                "cada elemento de 'terms' debe ser un objeto {\"var\": ..., \"coeff\": ...}",
                "usa {\"var\": \"nombre\", \"coeff\": 1}",
            ));
        };
        let Some(var_node) = obj_get(entries, "var") else {
            return Err(format_json_err(
                item.line,
                section,
                "falta el campo 'var' en un termino",
                "añade \"var\": \"<nombre_variable>\"",
            ));
        };
        let Some(var_name) = var_node.as_str() else {
            return Err(format_json_err(
                var_node.line,
                section,
                "'var' debe ser una cadena con el nombre de la variable",
                "usa \"var\": \"x\"",
            ));
        };
        let Some(&var_idx) = var_index.get(var_name) else {
            return Err(format_json_err(
                var_node.line,
                section,
                &format!("variable no declarada '{var_name}'"),
                "declara todas las variables en el bloque 'variables' antes de referenciarlas",
            ));
        };
        let _ = &vars[var_idx];
        let coeff = match obj_get(entries, "coeff") {
            Some(c) => c.as_i64().ok_or_else(|| {
                format_json_err(
                    c.line,
                    section,
                    &format!("'coeff' debe ser un numero entero y se recibio {}", c.type_name()),
                    "usa coeficientes enteros (ej. \"coeff\": 3 o \"coeff\": -2)",
                )
            })?,
            None => 1,
        };
        if coeff == 0 {
            saw_zero = true;
        }
        terms.push(LinearTerm { var_idx, coeff });
    }
    if saw_zero {
        push_warn(
            warnings,
            Warning::new(
                "zero_coefficient",
                Some(node.line),
                format!("{section} contiene terminos con coeficiente 0"),
                "elimina los terminos con 'coeff': 0 para simplificar el modelo",
            ),
        );
    }
    Ok(terms)
}

fn parse_condition(
    node: &Spanned,
    vars: &[VarDecl],
    var_index: &HashMap<String, usize>,
    section: &str,
    warnings: &mut Vec<Warning>,
) -> Result<Condition, String> {
    match &node.val {
        JsonVal::Str(_) => Ok(Condition::BoolLit(parse_bool_lit(node, vars, var_index, section)?)),
        JsonVal::Array(items) => {
            if items.is_empty() {
                return Err(format_json_err(
                    node.line,
                    section,
                    "lista de condiciones vacia en 'implies'",
                    "indica al menos una condicion (ej. [\"a\", \"b\"])",
                ));
            }
            let mut conds = Vec::with_capacity(items.len());
            for item in items {
                conds.push(parse_condition(item, vars, var_index, section, warnings)?);
            }
            if conds.len() == 1 {
                Ok(conds.pop().unwrap())
            } else {
                Ok(Condition::And(conds))
            }
        }
        JsonVal::Object(entries) => {
            if let Some(inner) = obj_get(entries, "not") {
                return Ok(Condition::Not(Box::new(parse_condition(
                    inner, vars, var_index, section, warnings,
                )?)));
            }
            if let Some(arr) = obj_get(entries, "and") {
                let Some(items) = arr.as_array() else {
                    return Err(format_json_err(arr.line, section, "'and' debe ser una lista", "usa {\"and\": [...]}"));
                };
                if items.is_empty() {
                    return Err(format_json_err(arr.line, section, "'and' no puede estar vacio", "añade al menos una condicion"));
                }
                let mut out = Vec::with_capacity(items.len());
                for it in items {
                    out.push(parse_condition(it, vars, var_index, section, warnings)?);
                }
                return Ok(Condition::And(out));
            }
            if let Some(arr) = obj_get(entries, "or") {
                let Some(items) = arr.as_array() else {
                    return Err(format_json_err(arr.line, section, "'or' debe ser una lista", "usa {\"or\": [...]}"));
                };
                if items.is_empty() {
                    return Err(format_json_err(arr.line, section, "'or' no puede estar vacio", "añade al menos una condicion"));
                }
                let mut out = Vec::with_capacity(items.len());
                for it in items {
                    out.push(parse_condition(it, vars, var_index, section, warnings)?);
                }
                return Ok(Condition::Or(out));
            }
            if let Some(ty_node) = obj_get(entries, "type") {
                let Some(ty) = ty_node.as_str() else {
                    return Err(format_json_err(ty_node.line, section, "'type' debe ser una cadena", "usa 'linear', 'at_most', 'at_least' o 'exactly'"));
                };
                return match ty {
                    "linear" => {
                        let terms_node = obj_get(entries, "terms").ok_or_else(|| {
                            format_json_err(node.line, section, "falta 'terms' en condicion linear", "añade \"terms\": [...]")
                        })?;
                        let terms = parse_linear_terms(terms_node, vars, var_index, section, warnings)?;
                        let op_node = obj_get(entries, "op").ok_or_else(|| {
                            format_json_err(node.line, section, "falta 'op' en condicion linear", "añade \"op\": \"<=\" | \">=\" | \"==\"")
                        })?;
                        let op_str = op_node.as_str().ok_or_else(|| {
                            format_json_err(op_node.line, section, "'op' debe ser una cadena", "usa '<=', '>=', '==' o '='")
                        })?;
                        let relation = parse_relation_op(op_str, op_node.line, section)?;
                        let rhs_node = obj_get(entries, "rhs").ok_or_else(|| {
                            format_json_err(node.line, section, "falta 'rhs' en condicion linear", "añade \"rhs\": <entero>")
                        })?;
                        let rhs = rhs_node.as_i64().ok_or_else(|| {
                            format_json_err(rhs_node.line, section, "'rhs' debe ser entero", "indica un entero en 'rhs'")
                        })?;
                        Ok(Condition::Linear { terms, relation, rhs })
                    }
                    "at_most" | "at_least" | "exactly" => {
                        let kind = match ty {
                            "at_most" => CardKind::AtMost,
                            "at_least" => CardKind::AtLeast,
                            _ => CardKind::Exactly,
                        };
                        let vars_node = obj_get(entries, "vars")
                            .or_else(|| obj_get(entries, "literals"))
                            .ok_or_else(|| {
                                format_json_err(node.line, section, "falta 'vars' en condicion de cardinalidad", "añade \"vars\": [\"a\", \"b\"]")
                            })?;
                        let Some(items) = vars_node.as_array() else {
                            return Err(format_json_err(vars_node.line, section, "'vars' debe ser una lista", "usa \"vars\": [\"a\", \"b\"]"));
                        };
                        let mut lits = Vec::with_capacity(items.len());
                        for it in items {
                            lits.push(parse_bool_lit(it, vars, var_index, section)?);
                        }
                        let k_node = obj_get(entries, "k").ok_or_else(|| {
                            format_json_err(node.line, section, "falta 'k' en condicion de cardinalidad", "añade \"k\": <entero>")
                        })?;
                        let k = k_node.as_i64().ok_or_else(|| {
                            format_json_err(k_node.line, section, "'k' debe ser entero", "indica un entero en 'k'")
                        })?;
                        Ok(Condition::Card { kind, lits, k })
                    }
                    other => Err(format_json_err(
                        ty_node.line,
                        section,
                        &format!("tipo de condicion no admitido en 'implies': '{other}'"),
                        "usa un literal booleano, una lista de condiciones, una comparacion {\"var\": ..., \"op\": ..., \"rhs\": ...} o 'linear'/'at_most'/'at_least'/'exactly'",
                    )),
                };
            }
            if let Some(var_node) = obj_get(entries, "var") {
                let Some(var_name) = var_node.as_str() else {
                    return Err(format_json_err(var_node.line, section, "'var' debe ser una cadena", "usa \"var\": \"x\""));
                };
                let Some(&var_idx) = var_index.get(var_name) else {
                    return Err(format_json_err(
                        var_node.line,
                        section,
                        &format!("variable no declarada '{var_name}'"),
                        "declarala en 'variables' antes de usarla",
                    ));
                };
                if let Some(op_node) = obj_get(entries, "op") {
                    let op_str = op_node.as_str().ok_or_else(|| {
                        format_json_err(op_node.line, section, "'op' debe ser una cadena", "usa '<=', '>=', '==', '=', '!=', '<' o '>'")
                    })?;
                    let rhs_node = obj_get(entries, "rhs")
                        .or_else(|| obj_get(entries, "value"))
                        .ok_or_else(|| {
                            format_json_err(node.line, section, "falta 'rhs' en la comparacion", "añade \"rhs\": <entero>")
                        })?;
                    let rhs = rhs_node.as_i64().ok_or_else(|| {
                        format_json_err(rhs_node.line, section, "'rhs' debe ser entero", "usa un numero entero")
                    })?;
                    return match op_str {
                        "==" | "=" => match vars[var_idx].kind {
                            VarKind::Int { .. } => Ok(Condition::IntEq { var_idx, value: rhs }),
                            VarKind::Bool => Ok(Condition::Linear {
                                terms: vec![LinearTerm { var_idx, coeff: 1 }],
                                relation: Relation::Eq,
                                rhs,
                            }),
                        },
                        "!=" => Ok(Condition::Not(Box::new(match vars[var_idx].kind {
                            VarKind::Int { .. } => Condition::IntEq { var_idx, value: rhs },
                            VarKind::Bool => Condition::Linear {
                                terms: vec![LinearTerm { var_idx, coeff: 1 }],
                                relation: Relation::Eq,
                                rhs,
                            },
                        }))),
                        "<=" => Ok(Condition::Linear {
                            terms: vec![LinearTerm { var_idx, coeff: 1 }],
                            relation: Relation::Le,
                            rhs,
                        }),
                        ">=" => Ok(Condition::Linear {
                            terms: vec![LinearTerm { var_idx, coeff: 1 }],
                            relation: Relation::Ge,
                            rhs,
                        }),
                        "<" => {
                            let adj = rhs.checked_sub(1).ok_or_else(|| {
                                format_json_err(rhs_node.line, section, "desbordamiento en '<'", "usa un entero mayor que i64::MIN")
                            })?;
                            Ok(Condition::Linear {
                                terms: vec![LinearTerm { var_idx, coeff: 1 }],
                                relation: Relation::Le,
                                rhs: adj,
                            })
                        }
                        ">" => {
                            let adj = rhs.checked_add(1).ok_or_else(|| {
                                format_json_err(rhs_node.line, section, "desbordamiento en '>'", "usa un entero menor que i64::MAX")
                            })?;
                            Ok(Condition::Linear {
                                terms: vec![LinearTerm { var_idx, coeff: 1 }],
                                relation: Relation::Ge,
                                rhs: adj,
                            })
                        }
                        other => Err(format_json_err(
                            op_node.line,
                            section,
                            &format!("operador no valido '{other}'"),
                            "usa '<=', '>=', '==', '=', '!=', '<' o '>'",
                        )),
                    };
                }
                if let Some(val_node) = obj_get(entries, "value") {
                    return match vars[var_idx].kind {
                        VarKind::Bool => {
                            let b = val_node.as_bool().ok_or_else(|| {
                                format_json_err(
                                    val_node.line,
                                    section,
                                    &format!("'value' para variable bool '{var_name}' debe ser true o false"),
                                    "usa true o false",
                                )
                            })?;
                            Ok(Condition::BoolLit(BoolLit { var_idx, negated: !b }))
                        }
                        VarKind::Int { .. } => {
                            let n = val_node.as_i64().ok_or_else(|| {
                                format_json_err(
                                    val_node.line,
                                    section,
                                    &format!("'value' para variable int '{var_name}' debe ser entero"),
                                    "indica un numero entero dentro del dominio",
                                )
                            })?;
                            Ok(Condition::IntEq { var_idx, value: n })
                        }
                    };
                }
                return Ok(Condition::BoolLit(parse_bool_lit(node, vars, var_index, section)?));
            }
            Err(format_json_err(
                node.line,
                section,
                "condicion de 'implies' no reconocida",
                "usa \"x\", \"!x\", {\"var\": \"x\", \"op\": \">=\", \"rhs\": 2} o {\"type\": \"linear\", ...}",
            ))
        }
        _ => Err(format_json_err(
            node.line,
            section,
            &format!("condicion no valida de tipo {} en 'implies'", node.type_name()),
            "usa un nombre de variable booleana, un objeto condicion o una lista de condiciones",
        )),
    }
}

fn mark_condition_used(cond: &Condition, used: &mut [bool]) {
    match cond {
        Condition::BoolLit(lit) => used[lit.var_idx] = true,
        Condition::IntEq { var_idx, .. } => used[*var_idx] = true,
        Condition::Linear { terms, .. } => {
            for t in terms {
                used[t.var_idx] = true;
            }
        }
        Condition::Card { lits, .. } => {
            for l in lits {
                used[l.var_idx] = true;
            }
        }
        Condition::Not(inner) => mark_condition_used(inner, used),
        Condition::And(list) | Condition::Or(list) => {
            for c in list {
                mark_condition_used(c, used);
            }
        }
    }
}

/// Parsea y valida un problema en formato JSON de alto nivel.
pub fn parse_json_model(text: &str) -> Result<JsonModel, String> {
    let root = JsonParser::parse_root(text)?;
    let Some(root_entries) = root.as_object() else {
        return Err(format_json_err(
            root.line,
            "json",
            &format!("la raiz del problema debe ser un objeto JSON y se recibio {}", root.type_name()),
            "envuelve el modelo en { \"variables\": [...], \"constraints\": [...] }",
        ));
    };

    // 1. Parsear variables (lista de declaraciones o mapa `{ "nombre": { "type": ... } }`).
    let vars_node = obj_get(root_entries, "variables").ok_or_else(|| {
        format_json_err(
            root.line,
            "json",
            "falta el campo obligatorio 'variables'",
            "añade \"variables\": [{\"name\": \"x\", \"type\": \"bool\"}]",
        )
    })?;
    let mut vars: Vec<VarDecl> = Vec::new();
    let mut var_index: HashMap<String, usize> = HashMap::new();
    let mut warnings: Vec<Warning> = Vec::new();

    let mut register_var = |base_name: &str, entries: &[(String, Spanned)], line: usize| -> Result<(), String> {
        if base_name.is_empty() {
            return Err(format_json_err(
                line,
                "variables",
                "el nombre de variable no puede estar vacio",
                "usa un identificador no vacio (ej. \"x1\")",
            ));
        }
        let section = format!("variable '{base_name}'");
        let ty_node = obj_get(entries, "type").ok_or_else(|| {
            format_json_err(line, &section, "falta el campo 'type'", "indica \"type\": \"bool\" o \"type\": \"int\"")
        })?;
        let Some(ty_str) = ty_node.as_str() else {
            return Err(format_json_err(
                ty_node.line,
                &section,
                &format!("'type' debe ser una cadena y se recibio {}", ty_node.type_name()),
                "usa \"type\": \"bool\" o \"type\": \"int\"",
            ));
        };
        let kind = match ty_str {
            "bool" => VarKind::Bool,
            "int" => {
                let min_node = obj_get(entries, "min").ok_or_else(|| {
                    format_json_err(line, &section, "falta 'min' en variable entera", "añade \"min\": 0, \"max\": 10")
                })?;
                let max_node = obj_get(entries, "max").ok_or_else(|| {
                    format_json_err(line, &section, "falta 'max' en variable entera", "añade \"min\": 0, \"max\": 10")
                })?;
                let min = min_node.as_i64().ok_or_else(|| {
                    format_json_err(
                        min_node.line,
                        &section,
                        &format!("'min' debe ser entero y se recibio {}", min_node.type_name()),
                        "usa un numero entero en 'min'",
                    )
                })?;
                let max = max_node.as_i64().ok_or_else(|| {
                    format_json_err(
                        max_node.line,
                        &section,
                        &format!("'max' debe ser entero y se recibio {}", max_node.type_name()),
                        "usa un numero entero en 'max'",
                    )
                })?;
                if min > max {
                    return Err(format_json_err(
                        min_node.line,
                        &section,
                        &format!("rango invalido: min ({min}) > max ({max})"),
                        &format!("asegurate de que min <= max (ej. \"min\": {max}, \"max\": {min})"),
                    ));
                }
                let span = i128::from(max) - i128::from(min);
                if span > MAX_INT_SPAN {
                    return Err(format_json_err(
                        max_node.line,
                        &section,
                        &format!("rango entero demasiado amplio ({span})"),
                        "acota el dominio [min, max] a un rango <= 2^50",
                    ));
                }
                VarKind::Int { min, max }
            }
            other => {
                return Err(format_json_err(
                    ty_node.line,
                    &section,
                    &format!("tipo de variable no valido '{other}'"),
                    "usa \"bool\" o \"int\"",
                ));
            }
        };
        let count_opt = match obj_get(entries, "count") {
            Some(c_node) => {
                let c = c_node.as_i64().ok_or_else(|| {
                    format_json_err(
                        c_node.line,
                        &section,
                        &format!("'count' debe ser un entero positivo y se recibio {}", c_node.type_name()),
                        "usa un entero >= 1 (ej. \"count\": 4)",
                    )
                })?;
                if c <= 0 {
                    return Err(format_json_err(
                        c_node.line,
                        &section,
                        &format!("'count' debe ser >= 1 (recibido {c})"),
                        "usa un entero positivo o omite 'count'",
                    ));
                }
                if (c as usize) > MAX_VAR_COUNT {
                    return Err(format_json_err(
                        c_node.line,
                        &section,
                        &format!("'count' ({c}) supera el limite permitido ({MAX_VAR_COUNT})"),
                        "reduce 'count' a un tamaño tratable",
                    ));
                }
                Some(c as usize)
            }
            None => None,
        };
        let insert_one = |name: String, vars: &mut Vec<VarDecl>, var_index: &mut HashMap<String, usize>| -> Result<(), String> {
            if var_index.contains_key(&name) {
                return Err(format_json_err(
                    line,
                    "variables",
                    &format!("variable duplicada '{name}'"),
                    "usa nombres unicos para cada variable declarada",
                ));
            }
            let idx = vars.len();
            var_index.insert(name.clone(), idx);
            vars.push(VarDecl { name, kind, line });
            Ok(())
        };
        match count_opt {
            Some(count) => {
                for i in 0..count {
                    insert_one(format!("{base_name}_{i}"), &mut vars, &mut var_index)?;
                }
            }
            None => insert_one(base_name.to_owned(), &mut vars, &mut var_index)?,
        }
        Ok(())
    };

    match &vars_node.val {
        JsonVal::Array(items) => {
            for item in items {
                let Some(entries) = item.as_object() else {
                    return Err(format_json_err(
                        item.line,
                        "variables",
                        "cada declaracion en 'variables' debe ser un objeto",
                        "usa {\"name\": \"x\", \"type\": \"bool\"}",
                    ));
                };
                let name_node = obj_get(entries, "name").ok_or_else(|| {
                    format_json_err(item.line, "variables", "falta el campo 'name'", "añade \"name\": \"x\"")
                })?;
                let Some(name) = name_node.as_str() else {
                    return Err(format_json_err(
                        name_node.line,
                        "variables",
                        "'name' debe ser una cadena",
                        "escribe el nombre entre comillas (ej. \"name\": \"x\")",
                    ));
                };
                register_var(name, entries, item.line)?;
            }
        }
        JsonVal::Object(entries) => {
            for (name, spec) in entries {
                let Some(spec_entries) = spec.as_object() else {
                    return Err(format_json_err(
                        spec.line,
                        "variables",
                        &format!("la definicion de '{name}' debe ser un objeto"),
                        "usa {\"type\": \"bool\"} o {\"type\": \"int\", \"min\": 0, \"max\": 10}",
                    ));
                };
                register_var(name, spec_entries, spec.line)?;
            }
        }
        _ => {
            return Err(format_json_err(
                vars_node.line,
                "variables",
                &format!("'variables' debe ser una lista o un objeto y se recibio {}", vars_node.type_name()),
                "usa \"variables\": [{\"name\": \"x\", \"type\": \"bool\"}]",
            ));
        }
    }

    // 2. Parsear restricciones.
    let mut constraints: Vec<HighLevelConstraint> = Vec::new();
    let mut used = vec![false; vars.len()];
    if let Some(cons_node) = obj_get(root_entries, "constraints") {
        let Some(items) = cons_node.as_array() else {
            return Err(format_json_err(
                cons_node.line,
                "constraints",
                &format!("'constraints' debe ser una lista y se recibio {}", cons_node.type_name()),
                "usa \"constraints\": [{\"type\": \"linear\", ...}]",
            ));
        };
        for (idx, item) in items.iter().enumerate() {
            let section = format!("restriccion #{}", idx + 1);
            let Some(entries) = item.as_object() else {
                return Err(format_json_err(
                    item.line,
                    &section,
                    "cada restriccion debe ser un objeto JSON",
                    "usa {\"type\": \"linear\", \"terms\": [...], \"op\": \"<=\", \"rhs\": 5}",
                ));
            };
            let label = match obj_get(entries, "label") {
                Some(l) if matches!(l.val, JsonVal::Null) => None,
                Some(l) => {
                    let s = l.as_str().ok_or_else(|| {
                        format_json_err(l.line, &section, "'label' debe ser una cadena", "usa \"label\": \"mi_regla\"")
                    })?;
                    let trimmed = s.trim();
                    (!trimmed.is_empty()).then(|| trimmed.to_owned())
                }
                None => None,
            };
            let weight = match obj_get(entries, "weight") {
                Some(w) if matches!(w.val, JsonVal::Null) => None,
                Some(w) => {
                    let n = w.as_i64().ok_or_else(|| {
                        format_json_err(
                            w.line,
                            &section,
                            &format!("'weight' debe ser un entero positivo y se recibio {}", w.type_name()),
                            "indica un entero > 0 (ej. \"weight\": 10)",
                        )
                    })?;
                    if n <= 0 {
                        return Err(format_json_err(
                            w.line,
                            &section,
                            &format!("'weight' debe ser > 0 (recibido {n})"),
                            "usa un peso entero estrictamente positivo o omite 'weight' para restriccion dura",
                        ));
                    }
                    Some(n)
                }
                None => None,
            };
            let ty_node = obj_get(entries, "type").ok_or_else(|| {
                format_json_err(
                    item.line,
                    &section,
                    "falta el campo 'type' en la restriccion",
                    "indica \"type\": \"linear\" | \"at_most\" | \"at_least\" | \"exactly\" | \"all_different\" | \"implies\" | \"no_overlap\"",
                )
            })?;
            let Some(ty) = ty_node.as_str() else {
                return Err(format_json_err(
                    ty_node.line,
                    &section,
                    "'type' debe ser una cadena",
                    "usa 'linear', 'at_most', 'at_least', 'exactly', 'all_different', 'implies' o 'no_overlap'",
                ));
            };

            let body = match ty {
                "linear" => {
                    let terms_node = obj_get(entries, "terms").ok_or_else(|| {
                        format_json_err(item.line, &section, "falta 'terms' en restriccion 'linear'", "añade \"terms\": [{\"var\": \"x\", \"coeff\": 1}]")
                    })?;
                    let terms = parse_linear_terms(terms_node, &vars, &var_index, &section, &mut warnings)?;
                    for t in &terms {
                        used[t.var_idx] = true;
                    }
                    let op_node = obj_get(entries, "op").ok_or_else(|| {
                        format_json_err(item.line, &section, "falta 'op' en restriccion 'linear'", "añade \"op\": \"<=\" | \">=\" | \"==\"")
                    })?;
                    let op_str = op_node.as_str().ok_or_else(|| {
                        format_json_err(op_node.line, &section, "'op' debe ser una cadena", "usa '<=', '>=', '==' o '='")
                    })?;
                    let relation = parse_relation_op(op_str, op_node.line, &section)?;
                    let rhs_node = obj_get(entries, "rhs").ok_or_else(|| {
                        format_json_err(item.line, &section, "falta 'rhs' en restriccion 'linear'", "añade \"rhs\": <entero>")
                    })?;
                    let rhs = rhs_node.as_i64().ok_or_else(|| {
                        format_json_err(
                            rhs_node.line,
                            &section,
                            &format!("'rhs' debe ser entero y se recibio {}", rhs_node.type_name()),
                            "indica un numero entero en 'rhs'",
                        )
                    })?;
                    ConstraintBody::Linear { terms, relation, rhs }
                }
                "at_most" | "at_least" | "exactly" => {
                    let kind = match ty {
                        "at_most" => CardKind::AtMost,
                        "at_least" => CardKind::AtLeast,
                        _ => CardKind::Exactly,
                    };
                    let vars_node = obj_get(entries, "vars")
                        .or_else(|| obj_get(entries, "literals"))
                        .ok_or_else(|| {
                            format_json_err(item.line, &section, &format!("falta 'vars' en '{ty}'"), "añade \"vars\": [\"a\", \"b\"]")
                        })?;
                    let Some(var_items) = vars_node.as_array() else {
                        return Err(format_json_err(
                            vars_node.line,
                            &section,
                            &format!("'vars' debe ser una lista y se recibio {}", vars_node.type_name()),
                            "usa \"vars\": [\"a\", \"b\"]",
                        ));
                    };
                    let mut lits = Vec::with_capacity(var_items.len());
                    for v_item in var_items {
                        let lit = parse_bool_lit(v_item, &vars, &var_index, &section)?;
                        used[lit.var_idx] = true;
                        lits.push(lit);
                    }
                    let k_node = obj_get(entries, "k").ok_or_else(|| {
                        format_json_err(item.line, &section, &format!("falta 'k' en '{ty}'"), "añade \"k\": <entero>")
                    })?;
                    let k = k_node.as_i64().ok_or_else(|| {
                        format_json_err(
                            k_node.line,
                            &section,
                            &format!("'k' debe ser entero y se recibio {}", k_node.type_name()),
                            "indica un numero entero en 'k'",
                        )
                    })?;
                    ConstraintBody::Card { kind, lits, k }
                }
                "all_different" => {
                    let vars_node = obj_get(entries, "vars").ok_or_else(|| {
                        format_json_err(item.line, &section, "falta 'vars' en 'all_different'", "añade \"vars\": [\"v1\", \"v2\", ...]")
                    })?;
                    let Some(var_items) = vars_node.as_array() else {
                        return Err(format_json_err(
                            vars_node.line,
                            &section,
                            "'vars' debe ser una lista de nombres de variables enteras",
                            "usa \"vars\": [\"v1\", \"v2\"]",
                        ));
                    };
                    let mut ad_vars = Vec::with_capacity(var_items.len());
                    for v_item in var_items {
                        let Some(v_name) = v_item.as_str() else {
                            return Err(format_json_err(
                                v_item.line,
                                &section,
                                "cada elemento de 'all_different.vars' debe ser una cadena",
                                "usa nombres de variables enteras (ej. \"c1\")",
                            ));
                        };
                        let Some(&v_idx) = var_index.get(v_name) else {
                            return Err(format_json_err(
                                v_item.line,
                                &section,
                                &format!("variable no declarada '{v_name}'"),
                                "declarala en 'variables' con \"type\": \"int\"",
                            ));
                        };
                        if !matches!(vars[v_idx].kind, VarKind::Int { .. }) {
                            return Err(format_json_err(
                                v_item.line,
                                &section,
                                &format!("la variable '{v_name}' no es de tipo 'int'"),
                                "'all_different' aplica sobre variables enteras acotadas (\"type\": \"int\")",
                            ));
                        }
                        used[v_idx] = true;
                        ad_vars.push(v_idx);
                    }
                    if ad_vars.len() <= 1 {
                        push_warn(
                            &mut warnings,
                            Warning::new(
                                "trivial_constraint",
                                Some(item.line),
                                format!("{section} ('all_different') tiene menos de 2 variables y siempre se cumple"),
                                "añade al menos 2 variables o elimina esta restriccion",
                            ),
                        );
                    }
                    ConstraintBody::AllDifferent { vars: ad_vars }
                }
                "implies" => {
                    let if_node = obj_get(entries, "if").ok_or_else(|| {
                        format_json_err(item.line, &section, "falta 'if' en 'implies'", "añade \"if\": \"a\", \"then\": \"b\"")
                    })?;
                    let then_node = obj_get(entries, "then").ok_or_else(|| {
                        format_json_err(item.line, &section, "falta 'then' en 'implies'", "añade \"if\": \"a\", \"then\": \"b\"")
                    })?;
                    let antecedent = parse_condition(if_node, &vars, &var_index, &section, &mut warnings)?;
                    let consequent = parse_condition(then_node, &vars, &var_index, &section, &mut warnings)?;
                    mark_condition_used(&antecedent, &mut used);
                    mark_condition_used(&consequent, &mut used);
                    ConstraintBody::Implies { antecedent, consequent }
                }
                "no_overlap" => {
                    let tasks_node = obj_get(entries, "tasks").ok_or_else(|| {
                        format_json_err(
                            item.line,
                            &section,
                            "falta 'tasks' en 'no_overlap'",
                            "añade \"tasks\": [{\"start\": \"t1\", \"duration\": 3}, ...]",
                        )
                    })?;
                    let Some(task_items) = tasks_node.as_array() else {
                        return Err(format_json_err(
                            tasks_node.line,
                            &section,
                            "'tasks' debe ser una lista de tareas",
                            "usa \"tasks\": [{\"start\": \"t1\", \"duration\": 3}, ...]",
                        ));
                    };
                    let mut tasks = Vec::with_capacity(task_items.len());
                    for t_item in task_items {
                        let Some(t_entries) = t_item.as_object() else {
                            return Err(format_json_err(
                                t_item.line,
                                &section,
                                "cada tarea de 'no_overlap' debe ser un objeto {\"start\": ..., \"duration\": ...}",
                                "usa {\"start\": \"s1\", \"duration\": 3}",
                            ));
                        };
                        let start_node = obj_get(t_entries, "start").ok_or_else(|| {
                            format_json_err(t_item.line, &section, "falta 'start' en tarea de 'no_overlap'", "añade \"start\": \"<var_int>\"")
                        })?;
                        let Some(start_name) = start_node.as_str() else {
                            return Err(format_json_err(
                                start_node.line,
                                &section,
                                "'start' debe ser el nombre de una variable entera",
                                "usa \"start\": \"t1\"",
                            ));
                        };
                        let Some(&start_var) = var_index.get(start_name) else {
                            return Err(format_json_err(
                                start_node.line,
                                &section,
                                &format!("variable de inicio no declarada '{start_name}'"),
                                "declarala en 'variables' con \"type\": \"int\"",
                            ));
                        };
                        if !matches!(vars[start_var].kind, VarKind::Int { .. }) {
                            return Err(format_json_err(
                                start_node.line,
                                &section,
                                &format!("la variable '{start_name}' en 'no_overlap' debe ser de tipo 'int'"),
                                "declara las variables de inicio con \"type\": \"int\"",
                            ));
                        }
                        let dur_node = obj_get(t_entries, "duration").ok_or_else(|| {
                            format_json_err(t_item.line, &section, "falta 'duration' en tarea de 'no_overlap'", "añade \"duration\": <entero_positivo>")
                        })?;
                        let duration = dur_node.as_i64().ok_or_else(|| {
                            format_json_err(
                                dur_node.line,
                                &section,
                                &format!("'duration' debe ser un entero positivo y se recibio {}", dur_node.type_name()),
                                "indica una duracion entera > 0",
                            )
                        })?;
                        if duration <= 0 {
                            return Err(format_json_err(
                                dur_node.line,
                                &section,
                                &format!("'duration' debe ser > 0 (recibido {duration})"),
                                "usa una duracion entera estrictamente positiva",
                            ));
                        }
                        used[start_var] = true;
                        tasks.push(TaskSpec { start_var, duration });
                    }
                    if tasks.len() <= 1 {
                        push_warn(
                            &mut warnings,
                            Warning::new(
                                "trivial_constraint",
                                Some(item.line),
                                format!("{section} ('no_overlap') tiene menos de 2 tareas y siempre se cumple"),
                                "añade al menos 2 tareas o elimina esta restriccion",
                            ),
                        );
                    }
                    ConstraintBody::NoOverlap { tasks }
                }
                other => {
                    return Err(format_json_err(
                        ty_node.line,
                        &section,
                        &format!("tipo de restriccion desconocido '{other}'"),
                        "usa 'linear', 'at_most', 'at_least', 'exactly', 'all_different', 'implies' o 'no_overlap'",
                    ));
                }
            };
            constraints.push(HighLevelConstraint {
                line: item.line,
                label,
                weight,
                body,
            });
        }
    }

    // 3. Parsear objetivo opcional.
    let objective = match obj_get(root_entries, "objective") {
        None => None,
        Some(o) if matches!(o.val, JsonVal::Null) => None,
        Some(obj_node) => {
            let Some(entries) = obj_node.as_object() else {
                return Err(format_json_err(
                    obj_node.line,
                    "objective",
                    &format!("'objective' debe ser un objeto y se recibio {}", obj_node.type_name()),
                    "usa {\"sense\": \"min\", \"terms\": [{\"var\": \"x\", \"coeff\": 1}]}",
                ));
            };
            let sense_node = obj_get(entries, "sense").ok_or_else(|| {
                format_json_err(obj_node.line, "objective", "falta 'sense' en 'objective'", "usa \"sense\": \"min\" o \"max\"")
            })?;
            let Some(sense_str) = sense_node.as_str() else {
                return Err(format_json_err(sense_node.line, "objective", "'sense' debe ser una cadena", "usa \"min\" o \"max\""));
            };
            let sense = match sense_str {
                "min" => ObjSense::Min,
                "max" => ObjSense::Max,
                other => {
                    return Err(format_json_err(
                        sense_node.line,
                        "objective",
                        &format!("sentido de objetivo no valido '{other}'"),
                        "usa \"min\" o \"max\"",
                    ));
                }
            };
            let terms_node = obj_get(entries, "terms").ok_or_else(|| {
                format_json_err(obj_node.line, "objective", "falta 'terms' en 'objective'", "añade \"terms\": [{\"var\": \"x\", \"coeff\": 1}]")
            })?;
            let terms = parse_linear_terms(terms_node, &vars, &var_index, "objective", &mut warnings)?;
            for t in &terms {
                used[t.var_idx] = true;
            }
            Some(HighLevelObjective { sense, terms, line: obj_node.line })
        }
    };

    // Avisos no fatales: variables declaradas sin usar o problema vacio.
    let mut unused_names: Vec<&str> = Vec::new();
    let mut unused_total = 0usize;
    let mut first_unused_line: Option<usize> = None;
    for (idx, v) in vars.iter().enumerate() {
        if !used[idx] {
            unused_total += 1;
            if first_unused_line.is_none() {
                first_unused_line = Some(v.line);
            }
            if unused_names.len() < 8 {
                unused_names.push(&v.name);
            }
        }
    }
    if unused_total > 0 {
        let sample = unused_names.join(", ");
        let suffix = if unused_total > unused_names.len() {
            format!(" (+{} mas)", unused_total - unused_names.len())
        } else {
            String::new()
        };
        let msg = if unused_total == 1 {
            format!("1 variable declarada no aparece en ninguna restriccion ni objetivo: {sample}")
        } else {
            format!("{unused_total} variables declaradas no aparecen en ninguna restriccion ni objetivo: {sample}{suffix}")
        };
        push_warn(
            &mut warnings,
            Warning::new("unused_variable", first_unused_line, msg, "elimina las variables no usadas o añadelas a las restricciones"),
        );
    }
    if constraints.is_empty() && objective.is_none() {
        push_warn(
            &mut warnings,
            Warning::new(
                "empty_problem",
                Some(root.line),
                "el modelo JSON no contiene restricciones ni objetivo (trivialmente satisfacible)",
                "añade al menos una restriccion en 'constraints'",
            ),
        );
    }

    Ok(JsonModel { vars, var_index, constraints, objective, warnings })
}

// ---------------------------------------------------------------------------
// Compilador exacto a PB/WBO (certificable por VeriPB)
// ---------------------------------------------------------------------------

struct PbBuilder {
    next_var: u32,
    hard: Vec<RawConstraint>,
    soft: Vec<SoftConstraint>,
    soft_constraint_indices: Vec<usize>,
    encodings: Vec<VarEncoding>,
}

impl PbBuilder {
    fn alloc_var(&mut self) -> Result<u32, String> {
        let v = self.next_var;
        if v == 0 || v > i32::MAX as u32 {
            return Err("se supero el limite maximo de variables PB internas".into());
        }
        self.next_var = v.checked_add(1).ok_or_else(|| "desbordamiento de indice de variables PB".to_string())?;
        Ok(v)
    }

    fn push_hard(&mut self, terms: Vec<(i64, i32)>, relation: Relation, bound: i64, label: Option<String>) {
        let index = self.hard.len() + 1;
        self.hard.push(RawConstraint { index, label, terms, relation, bound });
    }

    fn push_soft(
        &mut self,
        weight: i64,
        terms: Vec<(i64, i32)>,
        relation: Relation,
        bound: i64,
        label: Option<String>,
        src_idx: usize,
    ) {
        let index = self.soft.len() + 1;
        self.soft.push(SoftConstraint { index, weight, label, terms, relation, bound });
        self.soft_constraint_indices.push(src_idx);
    }

    /// Combina terminos sobre literales PB en forma canonica `(const_offset, terms_positivos_i64)`.
    /// Cada termino `(c, lit)` representa `c * (1 si lit>0 y var=true, o 1 si lit<0 y var=false)`.
    fn canonicalize(raw_terms: &[(i128, i32)], line: usize, section: &str) -> Result<(i128, Vec<(i64, i32)>), String> {
        let mut by_var: HashMap<u32, i128> = HashMap::with_capacity(raw_terms.len());
        let mut offset: i128 = 0;
        for &(c, lit) in raw_terms {
            if c == 0 {
                continue;
            }
            let v = lit.unsigned_abs();
            if lit > 0 {
                let entry = by_var.entry(v).or_insert(0);
                *entry = entry.checked_add(c).ok_or_else(|| {
                    format_json_err(line, section, "desbordamiento aritmetico al combinar coeficientes", "reduce la escala de los coeficientes")
                })?;
            } else {
                // c * ~v = c - c * v
                offset = offset.checked_add(c).ok_or_else(|| {
                    format_json_err(line, section, "desbordamiento aritmetico al normalizar literal", "reduce la escala de los coeficientes")
                })?;
                let entry = by_var.entry(v).or_insert(0);
                *entry = entry.checked_sub(c).ok_or_else(|| {
                    format_json_err(line, section, "desbordamiento aritmetico al combinar coeficientes", "reduce la escala de los coeficientes")
                })?;
            }
        }
        let mut vars_sorted: Vec<(u32, i128)> = by_var.into_iter().filter(|&(_, c)| c != 0).collect();
        vars_sorted.sort_unstable_by_key(|&(v, _)| v);
        let mut out: Vec<(i64, i32)> = Vec::with_capacity(vars_sorted.len());
        for (v, c) in vars_sorted {
            let ci = i64::try_from(c).map_err(|_| {
                format_json_err(line, section, "coeficiente combinado fuera de rango i64", "reduce la escala de los coeficientes")
            })?;
            out.push((ci, v as i32));
        }
        Ok((offset, out))
    }

    fn expand_var_into(&self, var_idx: usize, coeff: i128, raw: &mut Vec<(i128, i32)>, offset: &mut i128, line: usize, section: &str) -> Result<(), String> {
        if coeff == 0 {
            return Ok(());
        }
        match &self.encodings[var_idx] {
            VarEncoding::Bool(pb_v) => raw.push((coeff, *pb_v as i32)),
            VarEncoding::ConstInt(val) => {
                let prod = coeff.checked_mul(i128::from(*val)).ok_or_else(|| {
                    format_json_err(line, section, "desbordamiento en termino entero constante", "reduce la escala de coeficientes o dominio")
                })?;
                *offset = offset.checked_add(prod).ok_or_else(|| {
                    format_json_err(line, section, "desbordamiento en constante lineal", "reduce la escala de coeficientes")
                })?;
            }
            VarEncoding::BinaryInt { min, bits } => {
                let base = coeff.checked_mul(i128::from(*min)).ok_or_else(|| {
                    format_json_err(line, section, "desbordamiento en termino binario", "reduce la escala de coeficientes o dominio")
                })?;
                *offset = offset.checked_add(base).ok_or_else(|| {
                    format_json_err(line, section, "desbordamiento en constante lineal", "reduce la escala de coeficientes")
                })?;
                for (j, &pb_v) in bits.iter().enumerate() {
                    let weight = coeff.checked_mul(1_i128 << j).ok_or_else(|| {
                        format_json_err(line, section, "desbordamiento en coeficiente binario", "reduce la escala de coeficientes o dominio")
                    })?;
                    raw.push((weight, pb_v as i32));
                }
            }
            VarEncoding::OneHotInt { min, lits } => {
                let base = coeff.checked_mul(i128::from(*min)).ok_or_else(|| {
                    format_json_err(line, section, "desbordamiento en termino one-hot", "reduce la escala de coeficientes")
                })?;
                *offset = offset.checked_add(base).ok_or_else(|| {
                    format_json_err(line, section, "desbordamiento en constante lineal", "reduce la escala de coeficientes")
                })?;
                for (d, &pb_v) in lits.iter().enumerate().skip(1) {
                    let weight = coeff.checked_mul(d as i128).ok_or_else(|| {
                        format_json_err(line, section, "desbordamiento en coeficiente one-hot", "reduce la escala de coeficientes")
                    })?;
                    raw.push((weight, pb_v as i32));
                }
            }
        }
        Ok(())
    }

    fn expand_linear_terms(&self, terms: &[LinearTerm], line: usize, section: &str) -> Result<(i128, Vec<(i64, i32)>), String> {
        let mut raw: Vec<(i128, i32)> = Vec::new();
        let mut offset: i128 = 0;
        for t in terms {
            self.expand_var_into(t.var_idx, i128::from(t.coeff), &mut raw, &mut offset, line, section)?;
        }
        let (norm_off, canon) = Self::canonicalize(&raw, line, section)?;
        let total_off = offset.checked_add(norm_off).ok_or_else(|| {
            format_json_err(line, section, "desbordamiento en constante lineal", "reduce la escala")
        })?;
        Ok((total_off, canon))
    }

    fn bool_pb_lit(&self, lit: BoolLit) -> i32 {
        match self.encodings[lit.var_idx] {
            VarEncoding::Bool(v) => if lit.negated { -(v as i32) } else { v as i32 },
            _ => unreachable!("BoolLit siempre referencia VarKind::Bool"),
        }
    }

    fn linear_bounds(terms: &[(i64, i32)]) -> (i128, i128) {
        let mut mn: i128 = 0;
        let mut mx: i128 = 0;
        for &(c, _) in terms {
            if c < 0 {
                mn += i128::from(c);
            } else {
                mx += i128::from(c);
            }
        }
        (mn, mx)
    }

    /// Emite `z => (terms >= bound)` (cuando `z_lit` es verdadero, `terms >= bound`).
    fn emit_lit_implies_ge(
        &mut self,
        z_lit: i32,
        terms: &[(i64, i32)],
        bound: i128,
        label: Option<String>,
        line: usize,
        section: &str,
    ) -> Result<(), String> {
        let (min_lhs, max_lhs) = Self::linear_bounds(terms);
        if min_lhs >= bound {
            return Ok(()); // siempre satisfecho
        }
        if max_lhs < bound {
            // `terms >= bound` es imposible -> `~z_lit >= 1`
            self.push_hard(vec![(1, -z_lit)], Relation::Ge, 1, label);
            return Ok(());
        }
        let big_m = bound - min_lhs;
        let mut raw: Vec<(i128, i32)> = terms.iter().map(|&(c, l)| (i128::from(c), l)).collect();
        raw.push((big_m, -z_lit));
        let (off, canon) = Self::canonicalize(&raw, line, section)?;
        let adj_rhs = i64::try_from(bound - off).map_err(|_| {
            format_json_err(line, section, "desbordamiento en Big-M de implicacion", "reduce el rango o los coeficientes")
        })?;
        self.push_hard(canon, Relation::Ge, adj_rhs, label);
        Ok(())
    }

    /// Emite `(terms >= bound) => z_lit` (equivale a `~z_lit => (-terms >= -(bound - 1))`).
    fn emit_ge_implies_lit(
        &mut self,
        terms: &[(i64, i32)],
        bound: i128,
        z_lit: i32,
        label: Option<String>,
        line: usize,
        section: &str,
    ) -> Result<(), String> {
        let (min_lhs, max_lhs) = Self::linear_bounds(terms);
        if max_lhs < bound {
            return Ok(()); // antecedente imposible -> vacuamente valido
        }
        if min_lhs >= bound {
            // antecedente siempre cierto -> forzar `z_lit >= 1`
            self.push_hard(vec![(1, z_lit)], Relation::Ge, 1, label);
            return Ok(());
        }
        let neg_terms: Vec<(i64, i32)> = terms
            .iter()
            .map(|&(c, l)| {
                c.checked_neg().map(|nc| (nc, l)).ok_or_else(|| {
                    format_json_err(line, section, "coeficiente i64::MIN al reificar", "reduce la escala de coeficientes")
                })
            })
            .collect::<Result<Vec<_>, _>>()?;
        let neg_bound = -(bound - 1);
        self.emit_lit_implies_ge(-z_lit, &neg_terms, neg_bound, label, line, section)
    }

    /// Reifica exactamente `z_lit <=> (terms >= bound)`.
    fn reify_ge(
        &mut self,
        terms: &[(i64, i32)],
        bound: i128,
        label: Option<String>,
        line: usize,
        section: &str,
    ) -> Result<i32, String> {
        let z = self.alloc_var()? as i32;
        self.emit_lit_implies_ge(z, terms, bound, label.clone(), line, section)?;
        self.emit_ge_implies_lit(terms, bound, z, label, line, section)?;
        Ok(z)
    }

    /// Reifica exactamente una condicion arbitraria en un literal PB `z` (`z <=> cond`).
    fn reify_condition(
        &mut self,
        cond: &Condition,
        model: &JsonModel,
        label: Option<String>,
        line: usize,
        section: &str,
    ) -> Result<i32, String> {
        match cond {
            Condition::BoolLit(lit) => Ok(self.bool_pb_lit(*lit)),
            Condition::IntEq { var_idx, value } => {
                if let VarEncoding::OneHotInt { min, lits } = &self.encodings[*var_idx] {
                    let d = i128::from(*value) - i128::from(*min);
                    if d >= 0 && (d as usize) < lits.len() {
                        return Ok(lits[d as usize] as i32);
                    }
                    // Fuera del dominio: siempre falso.
                    let z = self.alloc_var()? as i32;
                    self.push_hard(vec![(1, -z)], Relation::Ge, 1, label);
                    return Ok(z);
                }
                let lin = Condition::Linear {
                    terms: vec![LinearTerm { var_idx: *var_idx, coeff: 1 }],
                    relation: Relation::Eq,
                    rhs: *value,
                };
                self.reify_condition(&lin, model, label, line, section)
            }
            Condition::Linear { terms, relation, rhs } => {
                let (offset, canon) = self.expand_linear_terms(terms, line, section)?;
                let target = i128::from(*rhs) - offset;
                match relation {
                    Relation::Ge => self.reify_ge(&canon, target, label, line, section),
                    Relation::Le => {
                        let neg: Vec<(i64, i32)> = canon
                            .iter()
                            .map(|&(c, l)| {
                                c.checked_neg().map(|nc| (nc, l)).ok_or_else(|| {
                                    format_json_err(line, section, "coeficiente i64::MIN al reificar '<='", "reduce la escala")
                                })
                            })
                            .collect::<Result<Vec<_>, _>>()?;
                        self.reify_ge(&neg, -target, label, line, section)
                    }
                    Relation::Eq => {
                        let z_ge = self.reify_ge(&canon, target, label.clone(), line, section)?;
                        let neg: Vec<(i64, i32)> = canon
                            .iter()
                            .map(|&(c, l)| {
                                c.checked_neg().map(|nc| (nc, l)).ok_or_else(|| {
                                    format_json_err(line, section, "coeficiente i64::MIN al reificar '=='", "reduce la escala")
                                })
                            })
                            .collect::<Result<Vec<_>, _>>()?;
                        let z_le = self.reify_ge(&neg, -target, label.clone(), line, section)?;
                        let z = self.alloc_var()? as i32;
                        // z <=> (z_ge /\ z_le)
                        self.push_hard(vec![(1, -z), (1, z_ge)], Relation::Ge, 1, label.clone());
                        self.push_hard(vec![(1, -z), (1, z_le)], Relation::Ge, 1, label.clone());
                        self.push_hard(vec![(1, -z_ge), (1, -z_le), (1, z)], Relation::Ge, 1, label);
                        Ok(z)
                    }
                }
            }
            Condition::Card { kind, lits, k } => {
                let raw: Vec<(i128, i32)> = lits.iter().map(|&l| (1_i128, self.bool_pb_lit(l))).collect();
                let (off, canon) = Self::canonicalize(&raw, line, section)?;
                let target = i128::from(*k) - off;
                match kind {
                    CardKind::AtLeast => self.reify_ge(&canon, target, label, line, section),
                    CardKind::AtMost => {
                        let neg: Vec<(i64, i32)> = canon.iter().map(|&(c, l)| (-c, l)).collect();
                        self.reify_ge(&neg, -target, label, line, section)
                    }
                    CardKind::Exactly => {
                        let z_ge = self.reify_ge(&canon, target, label.clone(), line, section)?;
                        let neg: Vec<(i64, i32)> = canon.iter().map(|&(c, l)| (-c, l)).collect();
                        let z_le = self.reify_ge(&neg, -target, label.clone(), line, section)?;
                        let z = self.alloc_var()? as i32;
                        self.push_hard(vec![(1, -z), (1, z_ge)], Relation::Ge, 1, label.clone());
                        self.push_hard(vec![(1, -z), (1, z_le)], Relation::Ge, 1, label.clone());
                        self.push_hard(vec![(1, -z_ge), (1, -z_le), (1, z)], Relation::Ge, 1, label);
                        Ok(z)
                    }
                }
            }
            Condition::Not(inner) => Ok(-self.reify_condition(inner, model, label, line, section)?),
            Condition::And(list) => {
                let mut lits = Vec::with_capacity(list.len());
                for c in list {
                    lits.push(self.reify_condition(c, model, label.clone(), line, section)?);
                }
                if lits.len() == 1 {
                    return Ok(lits[0]);
                }
                let z = self.alloc_var()? as i32;
                let mut back = Vec::with_capacity(lits.len() + 1);
                for &l in &lits {
                    self.push_hard(vec![(1, -z), (1, l)], Relation::Ge, 1, label.clone());
                    back.push((1, -l));
                }
                back.push((1, z));
                self.push_hard(back, Relation::Ge, 1, label);
                Ok(z)
            }
            Condition::Or(list) => {
                let mut lits = Vec::with_capacity(list.len());
                for c in list {
                    lits.push(self.reify_condition(c, model, label.clone(), line, section)?);
                }
                if lits.len() == 1 {
                    return Ok(lits[0]);
                }
                let z = self.alloc_var()? as i32;
                let mut fwd = Vec::with_capacity(lits.len() + 1);
                fwd.push((1, -z));
                for &l in &lits {
                    self.push_hard(vec![(1, -l), (1, z)], Relation::Ge, 1, label.clone());
                    fwd.push((1, l));
                }
                self.push_hard(fwd, Relation::Ge, 1, label);
                Ok(z)
            }
        }
    }

    fn emit_diff_pair(
        &mut self,
        var_i: usize,
        var_j: usize,
        min_i: i64,
        max_i: i64,
        min_j: i64,
        max_j: i64,
        d_i: i64,
        d_j: i64,
        relax_var: Option<i32>,
        label: Option<String>,
        line: usize,
        section: &str,
    ) -> Result<(), String> {
        // Exige: (v_i + d_i <= v_j) OR (v_j + d_j <= v_i), relajable con `relax_var = 1`.
        let i_before_j_always = i128::from(max_i) + i128::from(d_i) <= i128::from(min_j);
        let j_before_i_always = i128::from(max_j) + i128::from(d_j) <= i128::from(min_i);
        if i_before_j_always || j_before_i_always {
            return Ok(());
        }
        let can_i_before_j = var_i != var_j && i128::from(min_i) + i128::from(d_i) <= i128::from(max_j);
        let can_j_before_i = var_i != var_j && i128::from(min_j) + i128::from(d_j) <= i128::from(max_i);
        if !can_i_before_j && !can_j_before_i {
            // Siempre se solapan/colisionan.
            match relax_var {
                Some(r) => self.push_hard(vec![(1, r)], Relation::Ge, 1, label),
                None => self.push_hard(Vec::new(), Relation::Ge, 1, label),
            }
            return Ok(());
        }

        // Construir (v_j - v_i) en terminos PB.
        let mut raw_ji: Vec<(i128, i32)> = Vec::new();
        let mut off_ji: i128 = 0;
        self.expand_var_into(var_j, 1, &mut raw_ji, &mut off_ji, line, section)?;
        self.expand_var_into(var_i, -1, &mut raw_ji, &mut off_ji, line, section)?;

        let emit_order = |builder: &mut Self,
                          raw_base: &[(i128, i32)],
                          off_base: i128,
                          gap: i128,
                          min_diff: i128,
                          switch_lit: Option<i32>,
                          label: Option<String>|
         -> Result<(), String> {
            let big_m = (gap - min_diff).max(0);
            let mut raw = raw_base.to_vec();
            if let Some(s) = switch_lit {
                if big_m > 0 {
                    raw.push((big_m, s));
                }
            }
            if let Some(r) = relax_var {
                if big_m > 0 {
                    raw.push((big_m, r));
                }
            }
            let (norm_off, canon) = Self::canonicalize(&raw, line, section)?;
            let total_off = off_base.checked_add(norm_off).ok_or_else(|| {
                format_json_err(line, section, "desbordamiento en restriccion de orden", "reduce el rango de variables")
            })?;
            let adj_rhs = i64::try_from(gap - total_off).map_err(|_| {
                format_json_err(line, section, "desbordamiento en lado derecho de orden", "reduce el rango de variables")
            })?;
            builder.push_hard(canon, Relation::Ge, adj_rhs, label);
            Ok(())
        };

        let min_diff_ji = i128::from(min_j) - i128::from(max_i);
        let min_diff_ij = i128::from(min_i) - i128::from(max_j);
        let raw_ij: Vec<(i128, i32)> = raw_ji.iter().map(|&(c, l)| (-c, l)).collect();
        let off_ij = -off_ji;

        match (can_i_before_j, can_j_before_i) {
            (true, false) => emit_order(self, &raw_ji, off_ji, i128::from(d_i), min_diff_ji, None, label)?,
            (false, true) => emit_order(self, &raw_ij, off_ij, i128::from(d_j), min_diff_ij, None, label)?,
            (true, true) => {
                let p = self.alloc_var()? as i32;
                // p = 1 => v_j - v_i >= d_i  (usa ~p en Big-M)
                emit_order(self, &raw_ji, off_ji, i128::from(d_i), min_diff_ji, Some(-p), label.clone())?;
                // p = 0 => v_i - v_j >= d_j  (usa p en Big-M)
                emit_order(self, &raw_ij, off_ij, i128::from(d_j), min_diff_ij, Some(p), label)?;
            }
            (false, false) => unreachable!(),
        }
        Ok(())
    }
}

/// Compila un [`JsonModel`] de alto nivel a un [`CompiledJsonModel`] PB/WBO exacto.
pub fn compile_json_model(model: JsonModel) -> Result<CompiledJsonModel, String> {
    // Decidir que variables enteras usan codificacion one-hot (las de `all_different` con rango <= 255).
    let mut use_one_hot = vec![false; model.vars.len()];
    for c in &model.constraints {
        if let ConstraintBody::AllDifferent { vars } = &c.body {
            for &vi in vars {
                if let VarKind::Int { min, max } = model.vars[vi].kind {
                    let span = i128::from(max) - i128::from(min);
                    if span > 0 && span <= MAX_ONE_HOT_SPAN {
                        use_one_hot[vi] = true;
                    }
                }
            }
        }
    }

    let mut builder = PbBuilder {
        next_var: 1,
        hard: Vec::new(),
        soft: Vec::new(),
        soft_constraint_indices: Vec::new(),
        encodings: Vec::with_capacity(model.vars.len()),
    };

    // 1. Asignar variables PB y restricciones de dominio para cada variable declarada.
    for (vi, decl) in model.vars.iter().enumerate() {
        match decl.kind {
            VarKind::Bool => {
                let pb_v = builder.alloc_var()?;
                builder.encodings.push(VarEncoding::Bool(pb_v));
            }
            VarKind::Int { min, max } => {
                let span = (i128::from(max) - i128::from(min)) as u128;
                if span == 0 {
                    builder.encodings.push(VarEncoding::ConstInt(min));
                } else if use_one_hot[vi] {
                    let dom_len = (span as usize) + 1;
                    let mut lits = Vec::with_capacity(dom_len);
                    let mut eq_terms = Vec::with_capacity(dom_len);
                    for _ in 0..dom_len {
                        let pb_v = builder.alloc_var()?;
                        lits.push(pb_v);
                        eq_terms.push((1_i64, pb_v as i32));
                    }
                    builder.push_hard(eq_terms, Relation::Eq, 1, None);
                    builder.encodings.push(VarEncoding::OneHotInt { min, lits });
                } else {
                    let num_bits = (128 - span.leading_zeros()) as usize;
                    let mut bits = Vec::with_capacity(num_bits);
                    for _ in 0..num_bits {
                        bits.push(builder.alloc_var()?);
                    }
                    let max_repr = (1_u128 << num_bits) - 1;
                    if span < max_repr {
                        let terms: Vec<(i64, i32)> = bits
                            .iter()
                            .enumerate()
                            .map(|(j, &pb_v)| (1_i64 << j, pb_v as i32))
                            .collect();
                        builder.push_hard(terms, Relation::Le, span as i64, None);
                    }
                    builder.encodings.push(VarEncoding::BinaryInt { min, bits });
                }
            }
        }
    }

    // 2. Compilar cada restriccion de alto nivel.
    let mut warnings = model.warnings.clone();
    for (src_idx, c) in model.constraints.iter().enumerate() {
        let section = format!("restriccion #{}", src_idx + 1);
        match &c.body {
            ConstraintBody::Linear { terms, relation, rhs } => {
                let (offset, canon) = builder.expand_linear_terms(terms, c.line, &section)?;
                let adj_rhs = i64::try_from(i128::from(*rhs) - offset).map_err(|_| {
                    format_json_err(c.line, &section, "termino independiente ajustado fuera de rango i64", "reduce la escala de coeficientes o dominio")
                })?;
                if let Some(w) = c.weight {
                    builder.push_soft(w, canon, *relation, adj_rhs, c.label.clone(), src_idx);
                } else {
                    builder.push_hard(canon, *relation, adj_rhs, c.label.clone());
                }
            }
            ConstraintBody::Card { kind, lits, k } => {
                let raw: Vec<(i128, i32)> = lits.iter().map(|&l| (1_i128, builder.bool_pb_lit(l))).collect();
                let (offset, canon) = PbBuilder::canonicalize(&raw, c.line, &section)?;
                let adj_k = i64::try_from(i128::from(*k) - offset).map_err(|_| {
                    format_json_err(c.line, &section, "valor 'k' fuera de rango i64", "usa un entero moderado en 'k'")
                })?;
                let relation = match kind {
                    CardKind::AtMost => Relation::Le,
                    CardKind::AtLeast => Relation::Ge,
                    CardKind::Exactly => Relation::Eq,
                };
                if let Some(w) = c.weight {
                    builder.push_soft(w, canon, relation, adj_k, c.label.clone(), src_idx);
                } else {
                    builder.push_hard(canon, relation, adj_k, c.label.clone());
                }
            }
            ConstraintBody::AllDifferent { vars } => {
                if vars.len() <= 1 {
                    if let Some(w) = c.weight {
                        // Blanda siempre satisfecha (`0 >= 0`).
                        builder.push_soft(w, Vec::new(), Relation::Ge, 0, c.label.clone(), src_idx);
                    }
                    continue;
                }
                let relax_var = if let Some(w) = c.weight {
                    let r = builder.alloc_var()? as i32;
                    builder.push_soft(w, vec![(1, -r)], Relation::Ge, 1, c.label.clone(), src_idx);
                    Some(r)
                } else {
                    None
                };
                // Comprobar duplicado exacto de variable en `vars`.
                let mut seen_idx = HashSet::new();
                let has_dup_var = vars.iter().any(|&v| !seen_idx.insert(v));
                if has_dup_var {
                    match relax_var {
                        Some(r) => builder.push_hard(vec![(1, r)], Relation::Ge, 1, c.label.clone()),
                        None => builder.push_hard(Vec::new(), Relation::Ge, 1, c.label.clone()),
                    }
                    continue;
                }
                let all_small = vars.iter().all(|&v| {
                    matches!(builder.encodings[v], VarEncoding::OneHotInt { .. } | VarEncoding::ConstInt(_))
                });
                if all_small {
                    // Codificacion compacta por valor: `sum_{i : val in D_i} e_{i, val} <= 1`.
                    let mut by_val: HashMap<i64, Vec<Option<u32>>> = HashMap::new();
                    for &vi in vars {
                        match &builder.encodings[vi] {
                            VarEncoding::ConstInt(val) => by_val.entry(*val).or_default().push(None),
                            VarEncoding::OneHotInt { min, lits } => {
                                for (d, &pb_v) in lits.iter().enumerate() {
                                    by_val.entry(*min + d as i64).or_default().push(Some(pb_v));
                                }
                            }
                            _ => unreachable!(),
                        }
                    }
                    let mut vals: Vec<i64> = by_val.keys().copied().collect();
                    vals.sort_unstable();
                    for val in vals {
                        let group = &by_val[&val];
                        if group.len() < 2 {
                            continue;
                        }
                        let const_hits = group.iter().filter(|x| x.is_none()).count() as i64;
                        let mut terms: Vec<(i64, i32)> = group
                            .iter()
                            .filter_map(|opt| opt.map(|v| (1_i64, v as i32)))
                            .collect();
                        let rhs = 1 - const_hits;
                        if let Some(r) = relax_var {
                            let max_excess = (group.len() as i64) - 1;
                            if max_excess > 0 {
                                terms.push((-max_excess, r));
                            }
                        }
                        builder.push_hard(terms, Relation::Le, rhs, c.label.clone());
                    }
                } else {
                    for a in 0..vars.len() {
                        for b in (a + 1)..vars.len() {
                            let (vi, vj) = (vars[a], vars[b]);
                            let (VarKind::Int { min: min_i, max: max_i }, VarKind::Int { min: min_j, max: max_j }) =
                                (model.vars[vi].kind, model.vars[vj].kind)
                            else {
                                unreachable!()
                            };
                            builder.emit_diff_pair(
                                vi, vj, min_i, max_i, min_j, max_j, 1, 1, relax_var, c.label.clone(), c.line, &section,
                            )?;
                        }
                    }
                }
            }
            ConstraintBody::Implies { antecedent, consequent } => {
                // Camino rapido directo sin auxiliares cuando `if` son literales booleanos y `then` es literal booleano.
                let simple_if_lits = match antecedent {
                    Condition::BoolLit(l) => Some(vec![*l]),
                    Condition::And(list) if list.iter().all(|x| matches!(x, Condition::BoolLit(_))) => Some(
                        list.iter()
                            .map(|x| match x {
                                Condition::BoolLit(l) => *l,
                                _ => unreachable!(),
                            })
                            .collect(),
                    ),
                    _ => None,
                };
                if let (Some(if_lits), Condition::BoolLit(then_lit)) = (simple_if_lits, consequent) {
                    let mut raw: Vec<(i128, i32)> = if_lits
                        .iter()
                        .map(|&l| (1_i128, -builder.bool_pb_lit(l)))
                        .collect();
                    raw.push((1_i128, builder.bool_pb_lit(*then_lit)));
                    let (offset, canon) = PbBuilder::canonicalize(&raw, c.line, &section)?;
                    let adj_rhs = i64::try_from(1 - offset).map_err(|_| {
                        format_json_err(c.line, &section, "desbordamiento en implicacion", "simplifica la implicacion")
                    })?;
                    if let Some(w) = c.weight {
                        builder.push_soft(w, canon, Relation::Ge, adj_rhs, c.label.clone(), src_idx);
                    } else {
                        builder.push_hard(canon, Relation::Ge, adj_rhs, c.label.clone());
                    }
                } else {
                    let a_lit = builder.reify_condition(antecedent, &model, c.label.clone(), c.line, &section)?;
                    let t_lit = builder.reify_condition(consequent, &model, c.label.clone(), c.line, &section)?;
                    let (offset, canon) = PbBuilder::canonicalize(&[(1, -a_lit), (1, t_lit)], c.line, &section)?;
                    let adj_rhs = (1 - offset) as i64;
                    if let Some(w) = c.weight {
                        builder.push_soft(w, canon, Relation::Ge, adj_rhs, c.label.clone(), src_idx);
                    } else {
                        builder.push_hard(canon, Relation::Ge, adj_rhs, c.label.clone());
                    }
                }
            }
            ConstraintBody::NoOverlap { tasks } => {
                if tasks.len() <= 1 {
                    if let Some(w) = c.weight {
                        builder.push_soft(w, Vec::new(), Relation::Ge, 0, c.label.clone(), src_idx);
                    }
                    continue;
                }
                let relax_var = if let Some(w) = c.weight {
                    let r = builder.alloc_var()? as i32;
                    builder.push_soft(w, vec![(1, -r)], Relation::Ge, 1, c.label.clone(), src_idx);
                    Some(r)
                } else {
                    None
                };
                for a in 0..tasks.len() {
                    for b in (a + 1)..tasks.len() {
                        let (ti, tj) = (&tasks[a], &tasks[b]);
                        let (VarKind::Int { min: min_i, max: max_i }, VarKind::Int { min: min_j, max: max_j }) =
                            (model.vars[ti.start_var].kind, model.vars[tj.start_var].kind)
                        else {
                            unreachable!()
                        };
                        builder.emit_diff_pair(
                            ti.start_var,
                            tj.start_var,
                            min_i,
                            max_i,
                            min_j,
                            max_j,
                            ti.duration,
                            tj.duration,
                            relax_var,
                            c.label.clone(),
                            c.line,
                            &section,
                        )?;
                    }
                }
            }
        }
    }

    // 3. Compilar objetivo (`min` o `max` negado).
    let (pb_objective, internal_obj_const, maximize, has_objective) = match &model.objective {
        None => (None, 0_i128, false, false),
        Some(obj) => {
            let sign: i128 = match obj.sense {
                ObjSense::Min => 1,
                ObjSense::Max => -1,
            };
            let mut raw: Vec<(i128, i32)> = Vec::new();
            let mut offset: i128 = 0;
            for t in &obj.terms {
                let c = i128::from(t.coeff).checked_mul(sign).ok_or_else(|| {
                    format_json_err(obj.line, "objective", "coeficiente i64::MIN al negar objetivo 'max'", "reduce la escala de coeficientes")
                })?;
                builder.expand_var_into(t.var_idx, c, &mut raw, &mut offset, obj.line, "objective")?;
            }
            let (norm_off, canon) = PbBuilder::canonicalize(&raw, obj.line, "objective")?;
            let total_off = offset.checked_add(norm_off).ok_or_else(|| {
                format_json_err(obj.line, "objective", "desbordamiento en constante de objetivo", "reduce la escala de coeficientes")
            })?;
            let opt_terms = (!canon.is_empty()).then_some(canon);
            (opt_terms, total_off, obj.sense == ObjSense::Max, true)
        }
    };

    // Comprobar avisos de trivialidad solo en restricciones lineales/cardinalidad directamente.
    // (Se preservan los warnings del modelo sin duplicar avisos internos de dominio.)
    let has_soft = !builder.soft.is_empty();
    let total_pb_vars = builder.next_var - 1;
    let wbo = WboProblem {
        variables: total_pb_vars,
        objective: pb_objective,
        hard: builder.hard,
        soft: builder.soft,
        has_soft,
        soft_top: None,
        warnings: std::mem::take(&mut warnings),
    };

    Ok(CompiledJsonModel {
        model,
        wbo,
        encodings: builder.encodings,
        internal_obj_const,
        maximize,
        has_objective,
        soft_constraint_indices: builder.soft_constraint_indices,
    })
}

impl CompiledJsonModel {
    /// Decodifica una asignacion PB (`model_bools[1..=vars]`) a los valores con nombres originales.
    pub fn decode_values(&self, pb_assign: &[bool]) -> Vec<(String, NamedValue)> {
        let mut out = Vec::with_capacity(self.model.vars.len());
        for (decl, enc) in self.model.vars.iter().zip(&self.encodings) {
            let val = match enc {
                VarEncoding::Bool(pb_v) => {
                    NamedValue::Bool(pb_assign.get(*pb_v as usize).copied().unwrap_or(false))
                }
                VarEncoding::ConstInt(v) => NamedValue::Int(*v),
                VarEncoding::BinaryInt { min, bits } => {
                    let mut sum: i128 = i128::from(*min);
                    for (j, &pb_v) in bits.iter().enumerate() {
                        if pb_assign.get(pb_v as usize).copied().unwrap_or(false) {
                            sum += 1_i128 << j;
                        }
                    }
                    NamedValue::Int(sum as i64)
                }
                VarEncoding::OneHotInt { min, lits } => {
                    let chosen = lits
                        .iter()
                        .position(|&pb_v| pb_assign.get(pb_v as usize).copied().unwrap_or(false))
                        .unwrap_or(0);
                    NamedValue::Int(*min + chosen as i64)
                }
            };
            out.push((decl.name.clone(), val));
        }
        out
    }

    /// Transforma el coste interno minimizado PB en el coste de usuario (respetando `min`/`max` y offset).
    pub fn user_cost_from_internal(&self, pb_cost: i128) -> i128 {
        let shifted = self.internal_obj_const + pb_cost;
        if self.maximize { -shifted } else { shifted }
    }

    /// Transforma la cota inferior dual interna PB en una cota de usuario segura (`lb <= cost`).
    pub fn user_lower_bound(&self, pb_lb: Option<i128>, user_cost: Option<i128>, is_optimum: bool) -> Option<i128> {
        if !self.has_objective && !self.wbo.has_soft {
            return None;
        }
        if is_optimum {
            return user_cost;
        }
        if self.maximize {
            // En maximizacion, cualquier solucion factible es una cota inferior valida sobre el maximo.
            user_cost
        } else {
            let lb = pb_lb.map(|l| self.internal_obj_const + l);
            match (lb, user_cost) {
                (Some(l), Some(c)) => Some(l.min(c)),
                (l, _) => l,
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Evaluacion directa de alto nivel y parseo de soluciones JSON para `motor check`
// ---------------------------------------------------------------------------

fn eval_bool_lit(lit: BoolLit, values: &[NamedValue]) -> bool {
    let b = match values[lit.var_idx] {
        NamedValue::Bool(v) => v,
        NamedValue::Int(n) => n != 0,
    };
    if lit.negated { !b } else { b }
}

fn eval_linear(terms: &[LinearTerm], values: &[NamedValue]) -> i128 {
    terms
        .iter()
        .map(|t| i128::from(t.coeff) * values[t.var_idx].as_i128())
        .sum()
}

fn eval_condition(cond: &Condition, values: &[NamedValue]) -> bool {
    match cond {
        Condition::BoolLit(lit) => eval_bool_lit(*lit, values),
        Condition::IntEq { var_idx, value } => values[*var_idx].as_i128() == i128::from(*value),
        Condition::Linear { terms, relation, rhs } => {
            relation.satisfied(eval_linear(terms, values), i128::from(*rhs))
        }
        Condition::Card { kind, lits, k } => {
            let cnt = lits.iter().filter(|&&l| eval_bool_lit(l, values)).count() as i128;
            let bound = i128::from(*k);
            match kind {
                CardKind::AtMost => cnt <= bound,
                CardKind::AtLeast => cnt >= bound,
                CardKind::Exactly => cnt == bound,
            }
        }
        Condition::Not(inner) => !eval_condition(inner, values),
        Condition::And(list) => list.iter().all(|c| eval_condition(c, values)),
        Condition::Or(list) => list.iter().any(|c| eval_condition(c, values)),
    }
}

/// Evalua una restriccion de alto nivel y devuelve `(cumple, valor_observado, op, cota)`.
fn eval_constraint_body(body: &ConstraintBody, values: &[NamedValue]) -> (bool, i128, &'static str, i128) {
    match body {
        ConstraintBody::Linear { terms, relation, rhs } => {
            let val = eval_linear(terms, values);
            let b = i128::from(*rhs);
            (relation.satisfied(val, b), val, relation.as_str(), b)
        }
        ConstraintBody::Card { kind, lits, k } => {
            let cnt = lits.iter().filter(|&&l| eval_bool_lit(l, values)).count() as i128;
            let b = i128::from(*k);
            let (ok, op) = match kind {
                CardKind::AtMost => (cnt <= b, "<="),
                CardKind::AtLeast => (cnt >= b, ">="),
                CardKind::Exactly => (cnt == b, "="),
            };
            (ok, cnt, op, b)
        }
        ConstraintBody::AllDifferent { vars } => {
            let mut seen = HashSet::with_capacity(vars.len());
            let mut distinct = 0i128;
            for &vi in vars {
                if seen.insert(values[vi].as_i128()) {
                    distinct += 1;
                }
            }
            let needed = vars.len() as i128;
            (distinct == needed, distinct, "=", needed)
        }
        ConstraintBody::Implies { antecedent, consequent } => {
            let ok = !eval_condition(antecedent, values) || eval_condition(consequent, values);
            (ok, i128::from(ok), ">=", 1)
        }
        ConstraintBody::NoOverlap { tasks } => {
            let mut overlaps = 0i128;
            for a in 0..tasks.len() {
                let s_a = values[tasks[a].start_var].as_i128();
                let e_a = s_a + i128::from(tasks[a].duration);
                for b in (a + 1)..tasks.len() {
                    let s_b = values[tasks[b].start_var].as_i128();
                    let e_b = s_b + i128::from(tasks[b].duration);
                    if s_a < e_b && s_b < e_a {
                        overlaps += 1;
                    }
                }
            }
            (overlaps == 0, overlaps, "=", 0)
        }
    }
}

/// Evalua directamente una asignacion (en orden de `model.vars`) contra todas las restricciones de
/// alto nivel y el objetivo/penalizaciones blandas.
pub fn evaluate_json_model(model: &JsonModel, values: &[NamedValue], max_violated: usize) -> HighLevelEval {
    // Validar dominios (p. ej. enteros dentro de [min, max]).
    let mut violated = Vec::new();
    let mut violated_total = 0usize;
    let mut hard_idx = 0usize;
    let mut soft_idx = 0usize;
    let mut soft_penalty: i128 = 0;
    let mut soft_bad: Vec<HighLevelSoftViolation> = Vec::new();
    let mut has_soft = false;

    for c in &model.constraints {
        let (ok, val, op, bound) = eval_constraint_body(&c.body, values);
        if let Some(w) = c.weight {
            has_soft = true;
            soft_idx += 1;
            if !ok {
                soft_penalty += i128::from(w);
                soft_bad.push(HighLevelSoftViolation {
                    index: soft_idx,
                    weight: w,
                    label: c.label.clone(),
                });
            }
        } else {
            hard_idx += 1;
            if !ok {
                violated_total += 1;
                if violated.len() < max_violated {
                    violated.push(HighLevelViolation {
                        index: hard_idx,
                        label: c.label.clone(),
                        value: val,
                        op,
                        bound,
                    });
                }
            }
        }
    }

    let cost = match (&model.objective, has_soft) {
        (Some(obj), _) => {
            let base = eval_linear(&obj.terms, values);
            let total = match obj.sense {
                ObjSense::Min => base + soft_penalty,
                ObjSense::Max => base - soft_penalty,
            };
            Some(total)
        }
        (None, true) => Some(soft_penalty),
        (None, false) => None,
    };

    HighLevelEval {
        ok: violated_total == 0,
        cost,
        violated,
        violated_total,
        soft_violated: has_soft.then_some(soft_bad),
    }
}

/// Verifica que los valores decodificados respeten tipos, dominios y todas las restricciones duras.
pub fn satisfies_json_model(model: &JsonModel, named: &[(String, NamedValue)]) -> bool {
    if named.len() != model.vars.len() {
        return false;
    }
    let mut vals = Vec::with_capacity(named.len());
    for ((name, val), decl) in named.iter().zip(&model.vars) {
        if name != &decl.name {
            return false;
        }
        match (decl.kind, *val) {
            (VarKind::Bool, NamedValue::Bool(_)) => {}
            (VarKind::Int { min, max }, NamedValue::Int(n)) if n >= min && n <= max => {}
            _ => return false,
        }
        vals.push(*val);
    }
    evaluate_json_model(model, &vals, 1).ok
}

/// Parsea un fichero de solucion JSON para `motor check <problema.json> <solucion.json>`.
/// Acepta tanto `{"x": true, "t1": 3}` como `{"values": {"x": true, "t1": 3}}` (incluida la salida
/// JSON completa de `motor solve <problema.json> --json`).
pub fn parse_solution_json(text: &str, model: &JsonModel) -> Result<Vec<NamedValue>, String> {
    let root = JsonParser::parse_root(text)?;
    let Some(root_entries) = root.as_object() else {
        return Err(format_json_err(
            root.line,
            "solucion",
            &format!("la solucion debe ser un objeto JSON y se recibio {}", root.type_name()),
            "usa {\"x\": true, \"t1\": 3} o {\"values\": {\"x\": true, \"t1\": 3}}",
        ));
    };
    let map_entries = match obj_get(root_entries, "values") {
        Some(v) => v.as_object().ok_or_else(|| {
            format_json_err(
                v.line,
                "solucion",
                &format!("el campo 'values' debe ser un objeto JSON y se recibio {}", v.type_name()),
                "asegurate de que la solucion contenga valores asignados en 'values'",
            )
        })?,
        None => root_entries,
    };

    let mut assigned: Vec<Option<NamedValue>> = vec![None; model.vars.len()];
    for (k, v) in map_entries {
        let Some(&idx) = model.var_index.get(k.as_str()) else {
            return Err(format_json_err(
                v.line,
                "solucion",
                &format!("variable desconocida '{k}' en la solucion"),
                "usa unicamente los nombres de variable declarados en el problema JSON",
            ));
        };
        if assigned[idx].is_some() {
            return Err(format_json_err(
                v.line,
                "solucion",
                &format!("variable duplicada '{k}' en la solucion"),
                "deja una sola entrada por variable",
            ));
        }
        let parsed = match model.vars[idx].kind {
            VarKind::Bool => {
                let b = v.as_bool().ok_or_else(|| {
                    format_json_err(
                        v.line,
                        "solucion",
                        &format!("la variable booleana '{k}' recibio un valor de tipo {}", v.type_name()),
                        "asigna true o false",
                    )
                })?;
                NamedValue::Bool(b)
            }
            VarKind::Int { min, max } => {
                let n = v.as_i64().ok_or_else(|| {
                    format_json_err(
                        v.line,
                        "solucion",
                        &format!("la variable entera '{k}' recibio un valor de tipo {}", v.type_name()),
                        &format!("asigna un numero entero entre {min} y {max}"),
                    )
                })?;
                if n < min || n > max {
                    return Err(format_json_err(
                        v.line,
                        "solucion",
                        &format!("valor {n} de '{k}' fuera de su dominio [{min}, {max}]"),
                        &format!("asigna un entero dentro del rango [{min}, {max}]"),
                    ));
                }
                NamedValue::Int(n)
            }
        };
        assigned[idx] = Some(parsed);
    }

    let mut out = Vec::with_capacity(model.vars.len());
    for (idx, slot) in assigned.into_iter().enumerate() {
        let val = slot.ok_or_else(|| {
            format_json_err(
                root.line,
                "solucion",
                &format!("falta la asignacion de la variable '{}'", model.vars[idx].name),
                "incluye un valor para cada variable declarada en el problema",
            )
        })?;
        out.push(val);
    }
    Ok(out)
}

/// Serializa un mapa de valores originales como objeto JSON (`{"x":true,"t1":4}`).
pub fn values_to_json(values: &[(String, NamedValue)], escape: fn(&str) -> String) -> String {
    let mut out = String::from("{");
    for (i, (name, val)) in values.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push_str(&escape(name));
        out.push(':');
        match val {
            NamedValue::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
            NamedValue::Int(n) => {
                let _ = write!(out, "{n}");
            }
        }
    }
    out.push('}');
    out
}

/// Serializa `values` como fichero JSON de modelo (`{"values":{...}}`) compatible con `motor check`.
pub fn format_solution_file(values: &[(String, NamedValue)], escape: fn(&str) -> String) -> String {
    format!("{{\"values\":{}}}\n", values_to_json(values, escape))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn json_parser_handles_escapes_and_rejects_malformed_with_line() {
        let ok = JsonParser::parse_root("{\"a\": \"hola\\n\\\"mundo\\\"\", \"b\": -42, \"c\": [true, false, null]}").unwrap();
        let entries = ok.as_object().unwrap();
        assert_eq!(obj_get(entries, "a").unwrap().as_str(), Some("hola\n\"mundo\""));
        assert_eq!(obj_get(entries, "b").unwrap().as_i64(), Some(-42));

        let err = JsonParser::parse_root("{\n  \"a\": 1,\n}").unwrap_err();
        assert!(err.contains("linea 3") && err.contains("Sugerencia:"), "{err}");
    }

    #[test]
    fn parse_and_compile_rejects_invalid_ranges_and_unknown_vars() {
        let bad_range = parse_json_model(r#"{"variables":[{"name":"x","type":"int","min":5,"max":2}],"constraints":[]}"#).unwrap_err();
        assert!(bad_range.contains("min (5) > max (2)") && bad_range.contains("Sugerencia:"), "{bad_range}");

        let unknown = parse_json_model(r#"{"variables":[{"name":"x","type":"bool"}],"constraints":[{"type":"at_least","vars":["x","y"],"k":1}]}"#).unwrap_err();
        assert!(unknown.contains("'y'") && unknown.contains("Sugerencia:"), "{unknown}");
    }
}
