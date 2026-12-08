// Entrada .opb por el comando real, comparada con la fuerza bruta.
use std::path::PathBuf;
use std::process::{Command, Output};

const EXE: &str = env!("CARGO_BIN_EXE_motor");

struct Scratch(PathBuf);
impl Scratch {
    fn new(name: &str) -> Self {
        let path = std::env::temp_dir().join(format!("motor_opb_{name}_{}", std::process::id()));
        std::fs::create_dir_all(&path).unwrap();
        Self(path)
    }
    fn file(&self, name: &str, text: &str) -> String {
        let path = self.0.join(name);
        std::fs::write(&path, text).unwrap();
        path.to_string_lossy().into_owned()
    }
}
impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn motor(arguments: &[&str]) -> Output {
    Command::new(EXE).args(arguments).output().unwrap()
}

fn generator(seed: u64) -> impl FnMut(u64) -> u64 {
    let mut state = seed;
    move |bound| {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state % bound
    }
}

type Terms = Vec<(i64, i32)>;

fn random_terms(next: &mut impl FnMut(u64) -> u64, variables: u64) -> Terms {
    (0..1 + next(4)).map(|_| {
        let literal = (1 + next(variables) as i32) * if next(2) == 0 { 1 } else { -1 };
        (next(13) as i64 - 6, literal)
    }).collect()
}

fn text_of(terms: &Terms) -> String {
    terms.iter().map(|&(a, l)| format!("{a:+} {}x{} ", if l < 0 { "~" } else { "" }, l.abs())).collect()
}

fn sum(terms: &Terms, bits: u32) -> i64 {
    terms.iter().filter(|&&(_, l)| (bits >> (l.unsigned_abs() - 1) & 1 == 1) == (l > 0)).map(|&(a, _)| a).sum()
}

fn model_bits(stdout: &str) -> u32 {
    let line = stdout.lines().find(|line| line.starts_with("v ")).expect("sin linea v");
    line[2..].split_whitespace().fold(0, |bits, token| match token.strip_prefix('x') {
        Some(id) => bits | 1 << (id.parse::<u32>().unwrap() - 1),
        None => bits,
    })
}

// Restricciones de los tres tipos y, en la mitad de las rondas, objetivo.
fn fuzz(rounds: u32, seed: u64, extra: &[&str]) {
    let scratch = Scratch::new(&format!("fuzz{seed:x}"));
    let mut next = generator(seed);
    let (mut sat, mut unsat, mut optimal) = (0, 0, 0);
    for round in 0..rounds {
        let variables = 2 + next(6);
        let mut text = String::new();
        let objective = (next(2) == 0).then(|| random_terms(&mut next, variables));
        if let Some(objective) = &objective {
            text += &format!("min: {};\n", text_of(objective));
        }
        let mut constraints: Vec<(Terms, u64, i64)> = Vec::new();
        for _ in 0..1 + next(5) {
            let (terms, relation, degree) = (random_terms(&mut next, variables), next(3), next(13) as i64 - 6);
            text += &format!("{}{} {degree} ;\n", text_of(&terms), [">=", "<=", "="][relation as usize]);
            constraints.push((terms, relation, degree));
        }
        // Para que todas las variables existan en el fichero.
        for id in 1..=variables {
            text += &format!("+1 x{id} +1 ~x{id} >= 1 ;\n");
        }
        let holds = |bits: u32| constraints.iter().all(|(terms, relation, degree)| match relation {
            0 => sum(terms, bits) >= *degree,
            1 => sum(terms, bits) <= *degree,
            _ => sum(terms, bits) == *degree,
        });
        let feasible: Vec<u32> = (0..1_u32 << variables).filter(|&bits| holds(bits)).collect();
        let input = scratch.file("f.opb", &text);
        let mut arguments = vec!["solve", input.as_str()];
        arguments.extend_from_slice(extra);
        let output = motor(&arguments);
        let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
        let context = format!("ronda {round}:\n{text}\n{stdout}\n{}", String::from_utf8_lossy(&output.stderr));
        match (feasible.is_empty(), &objective) {
            (true, _) => {
                assert_eq!(output.status.code(), Some(20), "{context}");
                unsat += 1;
            }
            (false, None) => {
                assert_eq!(output.status.code(), Some(10), "{context}");
                assert!(holds(model_bits(&stdout)), "{context}");
                sat += 1;
            }
            (false, Some(objective)) => {
                assert_eq!(output.status.code(), Some(30), "{context}");
                let bits = model_bits(&stdout);
                assert!(holds(bits), "{context}");
                let best = feasible.iter().map(|&bits| sum(objective, bits)).min().unwrap();
                assert_eq!(sum(objective, bits), best, "{context}");
                assert!(stdout.contains(&format!("o {best}\n")) || stdout.contains(&format!("o {best}\r\n")), "{context}");
                optimal += 1;
            }
        }
    }
    assert!(sat > 5 && unsat > 5 && optimal > 5, "banco sin cobertura: {sat} SAT, {unsat} UNSAT, {optimal} optimos");
}

#[test]
fn feasibility_and_optimum_agree_with_brute_force() {
    fuzz(150, 0x9e37_79b9_7f4a_7c15, &["--no-verify"]);
}

#[test]
#[ignore = "requiere veripb"]
fn every_refutation_through_the_verifier_agrees_with_brute_force() {
    fuzz(150, 0x2545_f491_4f6c_dd1d, &[]);
}

#[test]
fn bad_input_gives_an_error_and_no_verdict() {
    let scratch = Scratch::new("bad");
    let input = scratch.file("f.opb", "+1 x1 x2 >= 1 ;\n");
    let output = motor(&["solve", &input, "--no-verify"]);
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(!stdout.contains("s SATISFIABLE") && !stdout.contains("s UNSATISFIABLE"));
    assert_ne!(output.status.code(), Some(10));
    assert_ne!(output.status.code(), Some(20));
}

// Ocho reinas sin atacarse: un problema de conteo escrito en el formato, con solucion conocida.
#[test]
fn eight_queens_is_solved_and_its_model_checked() {
    const N: i32 = 8;
    let var = |row: i32, column: i32| row * N + column + 1;
    let mut text = String::new();
    for row in 0..N {
        let line: String = (0..N).map(|column| format!("+1 x{} ", var(row, column))).collect();
        text += &format!("{line}= 1 ;\n");
        let line: String = (0..N).map(|other| format!("+1 x{} ", var(other, row))).collect();
        text += &format!("{line}= 1 ;\n");
    }
    for a in 0..N * N {
        for b in a + 1..N * N {
            if (a / N - b / N).abs() == (a % N - b % N).abs() {
                text += &format!("+1 x{} +1 x{} <= 1 ;\n", a + 1, b + 1);
            }
        }
    }
    let scratch = Scratch::new("queens");
    let input = scratch.file("q.opb", &text);
    let output = motor(&["solve", &input, "--no-verify", "--timeout", "120"]);
    assert_eq!(output.status.code(), Some(10), "{}", String::from_utf8_lossy(&output.stderr));
    let stdout = String::from_utf8_lossy(&output.stdout);
    let queens = stdout.lines().find(|line| line.starts_with("v ")).unwrap().split_whitespace().filter(|token| token.starts_with('x')).count();
    assert_eq!(queens, N as usize);
}

fn generate_knapsack(items: usize, seed: u64, correlated: bool) -> (String, Vec<i64>, Vec<i64>, i64, i64) {
    let mut next = generator(seed);
    let mut weights = Vec::with_capacity(items);
    let mut values = Vec::with_capacity(items);
    for _ in 0..items {
        let w = 10 + next(91) as i64;
        let v = if correlated { w + 10 + next(11) as i64 } else { 10 + next(91) as i64 };
        weights.push(w);
        values.push(v);
    }
    let cap: i64 = weights.iter().sum::<i64>() / 2;
    let mut dp = vec![0i64; cap as usize + 1];
    for (&w, &v) in weights.iter().zip(&values) {
        let wu = w as usize;
        for c in (wu..=cap as usize).rev() {
            let cand = dp[c - wu] + v;
            if cand > dp[c] {
                dp[c] = cand;
            }
        }
    }
    let opt = -dp[cap as usize];
    let mut text = String::from("min: ");
    for (i, &v) in values.iter().enumerate() {
        text.push_str(&format!("-{v} x{} ", i + 1));
    }
    text.push_str(";\n");
    for (i, &w) in weights.iter().enumerate() {
        text.push_str(&format!("-{w} x{} ", i + 1));
    }
    text.push_str(&format!(">= -{cap} ;\n"));
    (text, weights, values, cap, opt)
}

fn parse_json_i64_field(line: &str, key: &str) -> Option<i64> {
    let needle = format!("\"{key}\":");
    let rest = line.split_once(&needle)?.1.trim_start();
    let end = rest.find([',', '}'])?;
    rest[..end].trim().parse().ok()
}

fn parse_json_model(line: &str) -> Vec<i32> {
    let rest = line.split_once("\"model\":[").expect("sin model en JSON").1;
    let body = rest.split_once(']').expect("sin cierre de model").0;
    if body.trim().is_empty() {
        return Vec::new();
    }
    body.split(',').map(|tok| tok.trim().parse::<i32>().unwrap()).collect()
}

#[test]
fn large_knapsack_reaches_under_one_percent_gap_in_seconds() {
    let scratch = Scratch::new("kp_large");
    for &(label, items, seed, correlated) in &[
        ("kp120_uncorr.opb", 120usize, 0x1234_5678_9abc_def1u64, false),
        ("kp150_corr.opb", 150usize, 0xfedc_ba98_7654_3211u64, true),
    ] {
        let (text, weights, values, cap, opt) = generate_knapsack(items, seed, correlated);
        let input = scratch.file(label, &text);
        let output = motor(&["solve", &input, "--no-verify", "--json", "--timeout", "3"]);
        let code = output.status.code();
        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(matches!(code, Some(30 | 124)), "{label}: codigo inesperado {code:?}\n{stdout}\n{stderr}");
        let last = stdout.lines().last().expect("sin salida JSON");
        let cost = parse_json_i64_field(last, "cost").expect("sin cost en JSON");
        let model = parse_json_model(last);
        assert_eq!(model.len(), items, "{label}: longitud de modelo incorrecta");
        let mut total_w = 0i64;
        let mut total_cost = 0i64;
        for &lit in &model {
            if lit > 0 {
                let idx = lit as usize - 1;
                total_w += weights[idx];
                total_cost -= values[idx];
            }
        }
        assert!(total_w <= cap, "{label}: modelo excede capacidad ({total_w} > {cap})");
        assert_eq!(total_cost, cost, "{label}: coste JSON no coincide con modelo");
        assert!(cost >= opt, "{label}: coste {cost} mejor que el optimo exacto {opt}");
        let gap_pct = (cost - opt) as f64 / (opt.abs() as f64) * 100.0;
        assert!(gap_pct < 1.0, "{label}: hueco {gap_pct:.3}% >= 1% (cost={cost}, opt={opt})");
    }
}

#[test]
fn small_knapsack_still_proves_exact_optimum() {
    let scratch = Scratch::new("kp_small_opt");
    let (text, _, _, _, opt) = generate_knapsack(16, 0x55aa_1122_3344_5566, false);
    let input = scratch.file("kp16.opb", &text);
    let output = motor(&["solve", &input, "--no-verify", "--json", "--timeout", "15"]);
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(30), "{stdout}\n{stderr}");
    let last = stdout.lines().last().expect("sin salida JSON");
    assert_eq!(parse_json_i64_field(last, "cost"), Some(opt), "{last}");
    assert_eq!(parse_json_i64_field(last, "lower_bound"), Some(opt), "{last}");
}

#[test]
fn timeout_on_large_knapsack_reports_valid_tight_lower_bound() {
    let scratch = Scratch::new("kp_timeout_lb");
    let (text, _, _, _, opt) = generate_knapsack(200, 0x7788_99aa_bbcc_ddee, true);
    let input = scratch.file("kp200_corr.opb", &text);
    let output = motor(&["solve", &input, "--no-verify", "--json", "--timeout", "1"]);
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    let code = output.status.code();
    assert!(matches!(code, Some(30 | 124)), "codigo inesperado {code:?}\n{stdout}\n{stderr}");
    let last = stdout.lines().last().expect("sin salida JSON");
    let cost = parse_json_i64_field(last, "cost").expect("sin cost en JSON");
    let lb = parse_json_i64_field(last, "lower_bound").expect("sin lower_bound en JSON");
    assert!(lb <= opt, "lower_bound ({lb}) sobreestimo el optimo real ({opt}): {last}");
    assert!(lb <= cost, "lower_bound ({lb}) > cost ({cost}): {last}");
    if code == Some(30) {
        assert_eq!(lb, cost, "en OPTIMUM lower_bound debe igualar a cost: {last}");
    } else {
        // La relajacion fraccional de mochila debe dar una cota ajustada (< 2% de distancia al optimo).
        let dual_gap_pct = (cost - lb) as f64 / (opt.abs() as f64) * 100.0;
        assert!(dual_gap_pct < 2.0, "brecha dual demasiado amplia: {dual_gap_pct:.3}% (lb={lb}, cost={cost}, opt={opt})");
    }
}

#[test]
fn lower_bound_is_never_above_brute_force_optimum_on_general_opb() {
    let mut next = generator(0x4242_cafe_babe_1234);
    for round in 0..80 {
        let variables = 3 + next(5);
        let mut text = String::new();
        let objective = random_terms(&mut next, variables);
        text += &format!("min: {};\n", text_of(&objective));
        let mut constraints: Vec<(Terms, u64, i64)> = Vec::new();
        for _ in 0..1 + next(4) {
            let (terms, relation, degree) = (random_terms(&mut next, variables), next(3), next(13) as i64 - 6);
            text += &format!("{}{} {degree} ;\n", text_of(&terms), [">=", "<=", "="][relation as usize]);
            constraints.push((terms, relation, degree));
        }
        for id in 1..=variables {
            text += &format!("+1 x{id} +1 ~x{id} >= 1 ;\n");
        }
        let holds = |bits: u32| constraints.iter().all(|(terms, relation, degree)| match relation {
            0 => sum(terms, bits) >= *degree,
            1 => sum(terms, bits) <= *degree,
            _ => sum(terms, bits) == *degree,
        });
        let Some(opt) = (0..1_u32 << variables).filter(|&b| holds(b)).map(|b| i128::from(sum(&objective, b))).min() else {
            continue;
        };
        let problem = motor_core::opb::parse(&text).unwrap();
        if let Some(lb) = motor_core::cutting_planes::objective_lower_bound(&problem) {
            assert!(lb <= opt, "ronda {round}: lower_bound {lb} > optimo real {opt}\n{text}");
        }
    }
}

#[test]
fn opb_parse_errors_propagate_line_constraint_and_hint_in_json() {
    let scratch = Scratch::new("opb_err_json");
    let cases = [
        (
            "x0.opb",
            "* comentario\n+1 x1 >= 1 ;\n+1 x0 >= 1 ;\n",
            &["linea 3", "restriccion #2", "empiezan en x1"][..],
        ),
        (
            "prod.opb",
            "min: +1 x1 ;\n+1 x1*x2 >= 1 ;\n",
            &["linea 2", "restriccion #1", "variable auxiliar"][..],
        ),
        (
            "missing_semi.opb",
            "+1 x1 >= 1 ;\n+2 x2 <= 1\n",
            &["linea 2", "';'"][..],
        ),
    ];
    for (name, content, expected) in cases {
        let input = scratch.file(name, content);
        let output = motor(&["solve", &input, "--no-verify", "--json"]);
        assert_eq!(output.status.code(), Some(1), "{name}: esperado exit code 1");
        let stdout = String::from_utf8_lossy(&output.stdout);
        let line = stdout.trim();
        assert!(line.starts_with("{\"status\":\"ERROR\",\"error\":\""), "{name}: JSON invalido: {line}");
        assert!(line.ends_with(",\"schema\":1}"), "{name}: JSON mal cerrado o sin schema: {line}");
        for needle in expected {
            assert!(line.contains(needle), "{name}: faltaba '{needle}' en {line}");
        }
    }
}

fn parse_json_core(line: &str) -> Option<Vec<usize>> {
    let rest = line.split_once("\"core\":")?.1.trim_start();
    if rest.starts_with("null") {
        return None;
    }
    let body = rest.strip_prefix('[')?.split_once(']')?.0;
    if body.trim().is_empty() {
        return Some(Vec::new());
    }
    Some(body.split(',').map(|tok| tok.trim().parse::<usize>().unwrap()).collect())
}

#[test]
fn unsat_opb_with_core_returns_minimal_inconsistent_subset() {
    let scratch = Scratch::new("opb_core");
    // 10 restricciones: solo 3 forman un conflicto real (x1+x2 >= 2 y x1+x2 <= 1, mas x3..x10 irrelevantes).
    let constraints = [
        "+1 x3 +1 x4 >= 1 ;",
        "+1 x5 +1 x6 <= 2 ;",
        "+1 x1 +1 x2 >= 2 ;",
        "+1 x7 +1 x8 >= 1 ;",
        "+1 x1 +1 x2 <= 1 ;",
        "+1 x9 +1 x10 >= 1 ;",
        "+1 x3 +1 x7 <= 2 ;",
        "+1 x4 +1 x8 <= 2 ;",
    ];
    let text = constraints.join("\n") + "\n";
    let input = scratch.file("unsat_core.opb", &text);

    // Sin --core: core debe ser null.
    let plain = motor(&["solve", &input, "--no-verify", "--json"]);
    assert_eq!(plain.status.code(), Some(20));
    let plain_json = String::from_utf8_lossy(&plain.stdout);
    assert_eq!(parse_json_core(plain_json.trim()), None, "{plain_json}");

    // Con --core: devuelve el subconjunto minimo {3, 5}.
    let with_core = motor(&["solve", &input, "--no-verify", "--json", "--core"]);
    assert_eq!(with_core.status.code(), Some(20));
    let core_json = String::from_utf8_lossy(&with_core.stdout);
    let core = parse_json_core(core_json.trim()).expect("esperado core no nulo");
    assert!(!core.is_empty() && core.len() < constraints.len(), "core no reducido: {core:?}");
    assert_eq!(core, vec![3, 5], "core inesperado: {core:?}");

    // Verificar que el subconjunto devuelto es efectivamente UNSAT.
    let subset_text: String = core.iter().map(|&idx| format!("{}\n", constraints[idx - 1])).collect();
    let sub_input = scratch.file("sub.opb", &subset_text);
    let sub_out = motor(&["solve", &sub_input, "--no-verify"]);
    assert_eq!(sub_out.status.code(), Some(20), "el core devuelto no es UNSAT");

    // En SAT/OPTIMUM con --core: core sigue siendo null y el comportamiento no cambia.
    let sat_input = scratch.file("sat.opb", "min: +1 x1 +2 x2 ;\n+1 x1 +1 x2 >= 1 ;\n");
    let sat_out = motor(&["solve", &sat_input, "--no-verify", "--json", "--core"]);
    assert_eq!(sat_out.status.code(), Some(30));
    let sat_json = String::from_utf8_lossy(&sat_out.stdout);
    assert_eq!(parse_json_core(sat_json.trim()), None, "{sat_json}");
}

#[test]
fn joint_dual_lower_bound_is_tight_on_set_cover_bin_packing_and_mkp() {
    let scratch = Scratch::new("joint_dual");

    // 1. Cobertura de conjuntos (Set Cover): 40 elementos, 50 conjuntos.
    {
        let mut next = generator(101);
        let (n_elem, n_sets) = (40usize, 50usize);
        let costs: Vec<i64> = (0..n_sets).map(|_| 10 + next(41) as i64).collect();
        let mut text = String::from("min: ");
        for (j, &c) in costs.iter().enumerate() {
            text.push_str(&format!("+{c} x{} ", j + 1));
        }
        text.push_str(";\n");
        for _ in 0..n_elem {
            let k = 4 + next(4) as usize;
            let mut chosen: Vec<usize> = (0..k * 2).map(|_| next(n_sets as u64) as usize).collect();
            chosen.sort_unstable();
            chosen.dedup();
            chosen.truncate(k);
            if chosen.is_empty() {
                chosen.push(0);
            }
            for j in chosen {
                text.push_str(&format!("+1 x{} ", j + 1));
            }
            text.push_str(">= 1 ;\n");
        }
        let problem = motor_core::opb::parse(&text).unwrap();
        let root_lb = motor_core::cutting_planes::objective_lower_bound(&problem)
            .expect("esperada cota dual conjunta en set cover");
        let input = scratch.file("setcover.opb", &text);
        let out = motor(&["solve", &input, "--no-verify", "--json", "--timeout", "10"]);
        assert_eq!(out.status.code(), Some(30), "{}", String::from_utf8_lossy(&out.stderr));
        let last = String::from_utf8_lossy(&out.stdout);
        let opt = parse_json_i64_field(last.trim(), "cost").unwrap() as i128;
        assert!(root_lb <= opt, "set cover: root_lb ({root_lb}) > opt ({opt})");
        let gap_pct = (opt - root_lb) as f64 / (opt.abs().max(1) as f64) * 100.0;
        assert!(gap_pct < 10.0, "set cover: hueco {gap_pct:.2}% >= 10% (root_lb={root_lb}, opt={opt})");
    }

    // 2. Empaquetado de cajas (Bin Packing): 14 objetos, capacidad 100, 10 cajas (suma = 426 => opt >= 5).
    {
        let weights = [45i64, 42, 38, 37, 35, 33, 31, 29, 27, 25, 24, 22, 20, 18];
        let (cap, n_bins) = (100i64, 10usize);
        let n_items = weights.len();
        let x = |i: usize, b: usize| i * n_bins + b + 1;
        let y = |b: usize| n_items * n_bins + b + 1;
        let mut text = String::from("min: ");
        for b in 0..n_bins {
            text.push_str(&format!("+1 x{} ", y(b)));
        }
        text.push_str(";\n");
        for i in 0..n_items {
            for b in 0..n_bins {
                text.push_str(&format!("+1 x{} ", x(i, b)));
            }
            text.push_str("= 1 ;\n");
        }
        for b in 0..n_bins {
            text.push_str(&format!("+{cap} x{} ", y(b)));
            for (i, &w) in weights.iter().enumerate() {
                text.push_str(&format!("-{w} x{} ", x(i, b)));
            }
            text.push_str(">= 0 ;\n");
        }
        let problem = motor_core::opb::parse(&text).unwrap();
        let root_lb = motor_core::cutting_planes::objective_lower_bound(&problem)
            .expect("esperada cota dual conjunta en bin packing");
        let input = scratch.file("binpack.opb", &text);
        let out = motor(&["solve", &input, "--no-verify", "--json", "--timeout", "2"]);
        assert!(matches!(out.status.code(), Some(30 | 124)));
        let stdout = String::from_utf8_lossy(&out.stdout);
        let last = stdout.lines().last().unwrap();
        let cost = parse_json_i64_field(last, "cost").expect("sin cost") as i128;
        let lb = parse_json_i64_field(last, "lower_bound").expect("sin lower_bound") as i128;
        assert!(root_lb >= 5 && root_lb <= cost, "bin packing: root_lb={root_lb}, cost={cost}");
        assert!(lb >= 5 && lb <= cost, "bin packing JSON: lb={lb}, cost={cost}");
        let gap_pct = (cost - lb) as f64 / (cost.abs().max(1) as f64) * 100.0;
        assert!(gap_pct < 10.0, "bin packing: hueco {gap_pct:.2}% >= 10% (lb={lb}, cost={cost})");
    }

    // 3. Mochila multidimensional (MKP): 60 objetos x 6 dimensiones.
    {
        let mut next = generator(303);
        let (n_items, n_dims) = (60usize, 6usize);
        let values: Vec<i64> = (0..n_items).map(|_| 20 + next(81) as i64).collect();
        let mut text = String::from("min: ");
        for (j, &v) in values.iter().enumerate() {
            text.push_str(&format!("-{v} x{} ", j + 1));
        }
        text.push_str(";\n");
        for _ in 0..n_dims {
            let ws: Vec<i64> = (0..n_items).map(|_| 5 + next(46) as i64).collect();
            let cap = (ws.iter().sum::<i64>() as f64 * 0.45) as i64;
            for (j, &w) in ws.iter().enumerate() {
                text.push_str(&format!("-{w} x{} ", j + 1));
            }
            text.push_str(&format!(">= -{cap} ;\n"));
        }
        let input = scratch.file("mkp.opb", &text);
        let out = motor(&["solve", &input, "--no-verify", "--json", "--timeout", "2"]);
        assert!(matches!(out.status.code(), Some(30 | 124)));
        let stdout = String::from_utf8_lossy(&out.stdout);
        let last = stdout.lines().last().unwrap();
        let cost = parse_json_i64_field(last, "cost").expect("sin cost") as i128;
        let lb = parse_json_i64_field(last, "lower_bound").expect("sin lower_bound") as i128;
        assert!(lb <= cost, "mkp: lb ({lb}) > cost ({cost})");
        let gap_pct = (cost - lb) as f64 / (cost.abs().max(1) as f64) * 100.0;
        assert!(gap_pct < 10.0, "mkp: hueco {gap_pct:.2}% >= 10% (lb={lb}, cost={cost})");
    }
}

#[test]
fn joint_dual_lower_bound_with_fixed_vars_never_exceeds_brute_force_optimum() {
    let mut next = generator(0x9182_7364_55aa_cc33);
    let mut checked = 0usize;
    for round in 0..120 {
        let variables = 4 + next(5);
        // Semilla factible garantizada para asegurar alta cobertura de instancias multi-restriccion.
        let witness = next(1 << variables) as u32;
        let mut text = String::new();
        let objective = random_terms(&mut next, variables);
        text += &format!("min: {};\n", text_of(&objective));
        let mut constraints: Vec<(Terms, u64, i64)> = Vec::new();
        // Fijar 1 o 2 variables en nivel 0 consistentes con `witness`.
        let n_fixed = 1 + next(2);
        for _ in 0..n_fixed {
            let v = 1 + next(variables) as i32;
            let bit = ((witness >> (v as u32 - 1)) & 1) == 1;
            let terms = vec![(1, if bit { v } else { -v })];
            text += &format!("{} >= 1 ;\n", text_of(&terms));
            constraints.push((terms, 0, 1));
        }
        for _ in 0..3 + next(5) {
            let terms = random_terms(&mut next, variables);
            let relation = next(3);
            let w_val = sum(&terms, witness);
            let degree = match relation {
                0 => w_val - next(5) as i64, // >= satisfecho por witness
                1 => w_val + next(5) as i64, // <= satisfecho por witness
                _ => w_val,                  // = satisfecho por witness
            };
            text += &format!("{}{} {degree} ;\n", text_of(&terms), [">=", "<=", "="][relation as usize]);
            constraints.push((terms, relation, degree));
        }
        for id in 1..=variables {
            text += &format!("+1 x{id} +1 ~x{id} >= 1 ;\n");
        }
        let holds = |bits: u32| constraints.iter().all(|(terms, relation, degree)| match relation {
            0 => sum(terms, bits) >= *degree,
            1 => sum(terms, bits) <= *degree,
            _ => sum(terms, bits) == *degree,
        });
        let opt = (0..1_u32 << variables)
            .filter(|&b| holds(b))
            .map(|b| i128::from(sum(&objective, b)))
            .min()
            .expect("witness garantiza factibilidad");
        let problem = motor_core::opb::parse(&text).unwrap();
        let lb = motor_core::cutting_planes::objective_lower_bound(&problem)
            .expect("cota esperada en instancia factible");
        assert!(lb <= opt, "ronda {round}: lower_bound {lb} > optimo real {opt}\n{text}");
        checked += 1;
    }
    assert_eq!(checked, 120);
}

fn generate_bin_packing_text(weights: &[i64], cap: i64, n_bins: usize) -> String {
    let n_items = weights.len();
    let x = |i: usize, b: usize| i * n_bins + b + 1;
    let y = |b: usize| n_items * n_bins + b + 1;
    let mut text = String::from("min: ");
    for b in 0..n_bins {
        text.push_str(&format!("+1 x{} ", y(b)));
    }
    text.push_str(";\n");
    for i in 0..n_items {
        for b in 0..n_bins {
            text.push_str(&format!("+1 x{} ", x(i, b)));
        }
        text.push_str("= 1 ;\n");
    }
    for b in 0..n_bins {
        text.push_str(&format!("+{cap} x{} ", y(b)));
        for (i, &w) in weights.iter().enumerate() {
            text.push_str(&format!("-{w} x{} ", x(i, b)));
        }
        text.push_str(">= 0 ;\n");
    }
    text
}

fn generate_mkp_text(n_items: usize, n_dims: usize, seed: u64) -> String {
    let mut next = generator(seed);
    let values: Vec<i64> = (0..n_items).map(|_| 20 + next(81) as i64).collect();
    let mut text = String::from("min: ");
    for (j, &v) in values.iter().enumerate() {
        text.push_str(&format!("-{v} x{} ", j + 1));
    }
    text.push_str(";\n");
    for _ in 0..n_dims {
        let ws: Vec<i64> = (0..n_items).map(|_| 5 + next(46) as i64).collect();
        let cap = (ws.iter().sum::<i64>() as f64 * 0.45) as i64;
        for (j, &w) in ws.iter().enumerate() {
            text.push_str(&format!("-{w} x{} ", j + 1));
        }
        text.push_str(&format!(">= -{cap} ;\n"));
    }
    text
}

#[test]
fn dual_cut_proves_optimum_on_large_knapsacks_bin_packing_and_mkp() {
    let scratch = Scratch::new("dual_opt");

    // 1. Mochilas grandes (100 correlacionada y 120 no correlacionada): ahora demuestran OPTIMUM.
    for &(label, items, seed, corr) in &[
        ("kp100_corr.opb", 100usize, 0x2020_3030_4040_5051u64, true),
        ("kp120_uncorr.opb", 120usize, 0x1234_5678_9abc_def1u64, false),
    ] {
        let (text, _, _, _, opt) = generate_knapsack(items, seed, corr);
        let input = scratch.file(label, &text);
        let out = motor(&["solve", &input, "--no-verify", "--json", "--timeout", "5"]);
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(30), "{label}: esperado OPTIMUM\n{stdout}\n{stderr}");
        let last = stdout.lines().last().unwrap();
        assert_eq!(parse_json_i64_field(last, "cost"), Some(opt), "{label}: {last}");
        assert_eq!(parse_json_i64_field(last, "lower_bound"), Some(opt), "{label}: {last}");
    }

    // 2. Empaquetado de cajas (14 objetos, capacidad 100, 10 cajas): demuestra OPTIMUM = 5.
    let bp_text = generate_bin_packing_text(&[45, 42, 38, 37, 35, 33, 31, 29, 27, 25, 24, 22, 20, 18], 100, 10);
    let bp_input = scratch.file("bp14.opb", &bp_text);
    let bp_out = motor(&["solve", &bp_input, "--no-verify", "--json", "--timeout", "5"]);
    let bp_stdout = String::from_utf8_lossy(&bp_out.stdout);
    assert_eq!(bp_out.status.code(), Some(30), "{bp_stdout}\n{}", String::from_utf8_lossy(&bp_out.stderr));
    let bp_last = bp_stdout.lines().last().unwrap();
    assert_eq!(parse_json_i64_field(bp_last, "cost"), Some(5), "{bp_last}");
    assert_eq!(parse_json_i64_field(bp_last, "lower_bound"), Some(5), "{bp_last}");

    // 3. Mochila multidimensional (50 objetos x 5 dimensiones): demuestra OPTIMUM.
    let mkp_text = generate_mkp_text(50, 5, 303);
    let mkp_input = scratch.file("mkp50x5.opb", &mkp_text);
    let mkp_out = motor(&["solve", &mkp_input, "--no-verify", "--json", "--timeout", "5"]);
    let mkp_stdout = String::from_utf8_lossy(&mkp_out.stdout);
    assert_eq!(mkp_out.status.code(), Some(30), "{mkp_stdout}\n{}", String::from_utf8_lossy(&mkp_out.stderr));
    let mkp_last = mkp_stdout.lines().last().unwrap();
    let cost = parse_json_i64_field(mkp_last, "cost").expect("sin cost");
    assert_eq!(parse_json_i64_field(mkp_last, "lower_bound"), Some(cost), "{mkp_last}");
}

#[test]
#[ignore = "requiere veripb"]
fn dual_cut_optimality_proofs_are_certified_by_veripb() {
    let scratch = Scratch::new("dual_veripb");

    let (kp_text, _, _, _, kp_opt) = generate_knapsack(100, 0x2020_3030_4040_5051, true);
    let kp_in = scratch.file("kp100.opb", &kp_text);
    let kp_out = motor(&["solve", &kp_in, "--json", "--timeout", "10"]);
    let kp_stdout = String::from_utf8_lossy(&kp_out.stdout);
    assert_eq!(kp_out.status.code(), Some(30), "{kp_stdout}\n{}", String::from_utf8_lossy(&kp_out.stderr));
    let kp_last = kp_stdout.lines().last().unwrap();
    assert_eq!(parse_json_i64_field(kp_last, "cost"), Some(kp_opt));
    assert!(kp_last.contains("\"proof_checked\":true"), "{kp_last}");

    let bp_text = generate_bin_packing_text(&[45, 42, 38, 37, 35, 33, 31, 29, 27, 25, 24, 22, 20, 18], 100, 10);
    let bp_in = scratch.file("bp14.opb", &bp_text);
    let bp_out = motor(&["solve", &bp_in, "--json", "--timeout", "10"]);
    let bp_stdout = String::from_utf8_lossy(&bp_out.stdout);
    assert_eq!(bp_out.status.code(), Some(30), "{bp_stdout}\n{}", String::from_utf8_lossy(&bp_out.stderr));
    let bp_last = bp_stdout.lines().last().unwrap();
    assert_eq!(parse_json_i64_field(bp_last, "cost"), Some(5));
    assert!(bp_last.contains("\"proof_checked\":true"), "{bp_last}");

    let mkp_text = generate_mkp_text(50, 5, 303);
    let mkp_in = scratch.file("mkp50x5.opb", &mkp_text);
    let mkp_out = motor(&["solve", &mkp_in, "--json", "--timeout", "15"]);
    let mkp_stdout = String::from_utf8_lossy(&mkp_out.stdout);
    assert_eq!(mkp_out.status.code(), Some(30), "{mkp_stdout}\n{}", String::from_utf8_lossy(&mkp_out.stderr));
    let mkp_last = mkp_stdout.lines().last().unwrap();
    assert!(mkp_last.contains("\"proof_checked\":true"), "{mkp_last}");
}

#[test]
fn large_unsat_opb_with_core_respects_short_timeout_and_returns_rc20() {
    let scratch = Scratch::new("opb_core_large");
    let mut next = generator(0xabcd_ef01_2345_6789);
    let mut constraints: Vec<String> = Vec::with_capacity(300);
    for _ in 0..298 {
        let v1 = 10 + next(180);
        let v2 = 10 + next(180);
        let v3 = 10 + next(180);
        constraints.push(format!("+1 x{v1} +1 x{v2} +1 x{v3} >= 1 ;"));
    }
    constraints.insert(80, "+1 x1 +1 x2 +1 x3 >= 3 ;".to_string());
    constraints.insert(220, "+1 x1 +1 x2 <= 1 ;".to_string());
    let text = constraints.join("\n") + "\n";
    let input = scratch.file("unsat300.opb", &text);

    let out = motor(&["solve", &input, "--no-verify", "--json", "--core", "--timeout", "1"]);
    assert_eq!(out.status.code(), Some(20), "esperado rc=20 (UNSAT), no 124:\n{}", String::from_utf8_lossy(&out.stderr));
    let stdout = String::from_utf8_lossy(&out.stdout);
    let line = stdout.trim();
    assert!(line.contains("\"status\":\"UNSAT\""), "{line}");
    let core = parse_json_core(line).expect("esperado core reducido en OPB de 300 restricciones");
    assert_eq!(core.len(), 2, "esperado nucleo minimo de 2 restricciones, obtenido {core:?}");
    let sub_text: String = core.iter().map(|&idx| format!("{}\n", constraints[idx - 1])).collect();
    let sub_in = scratch.file("sub300.opb", &sub_text);
    assert_eq!(motor(&["solve", &sub_in, "--no-verify"]).status.code(), Some(20));
}

fn generate_set_cover_text(n_elem: usize, n_sets: usize, seed: u64) -> (String, Vec<i64>, Vec<Vec<usize>>) {
    let mut next = generator(seed);
    let costs: Vec<i64> = (0..n_sets).map(|_| 10 + next(41) as i64).collect();
    let mut text = String::from("min: ");
    for (j, &c) in costs.iter().enumerate() {
        text.push_str(&format!("+{c} x{} ", j + 1));
    }
    text.push_str(";\n");
    let mut rows = Vec::with_capacity(n_elem);
    for _ in 0..n_elem {
        let k = 8 + next(7) as usize;
        let mut chosen: Vec<usize> = (0..k * 2).map(|_| next(n_sets as u64) as usize).collect();
        chosen.sort_unstable();
        chosen.dedup();
        chosen.truncate(k);
        if chosen.is_empty() {
            chosen.push(0);
        }
        for &j in &chosen {
            text.push_str(&format!("+1 x{} ", j + 1));
        }
        text.push_str(">= 1 ;\n");
        rows.push(chosen);
    }
    (text, costs, rows)
}

#[test]
#[ignore = "requiere veripb"]
fn multi_constraint_set_cover_and_mkp_verify_with_veripb_fast() {
    use std::time::Instant;
    let scratch = Scratch::new("opb_verify_multi");

    // 1. Cobertura de conjuntos 80x100 (multi-restriccion con miles de pasos `pol`).
    let (sc_text, sc_costs, sc_rows) = generate_set_cover_text(80, 100, 0x5c80_0100_0001);
    let sc_in = scratch.file("cobertura_80_100.opb", &sc_text);
    let sc_nv = motor(&["solve", &sc_in, "--no-verify", "--json", "--timeout", "15"]);
    assert_eq!(sc_nv.status.code(), Some(30), "{}", String::from_utf8_lossy(&sc_nv.stderr));
    let sc_nv_last = String::from_utf8_lossy(&sc_nv.stdout);
    let sc_opt = parse_json_i64_field(sc_nv_last.lines().last().unwrap(), "cost").unwrap();

    let t0 = Instant::now();
    let sc_v = motor(&["solve", &sc_in, "--json", "--timeout", "15"]);
    let sc_elapsed = t0.elapsed();
    let sc_stdout = String::from_utf8_lossy(&sc_v.stdout);
    assert_eq!(sc_v.status.code(), Some(30), "{sc_stdout}\n{}", String::from_utf8_lossy(&sc_v.stderr));
    let sc_last = sc_stdout.lines().last().unwrap();
    assert!(sc_last.contains("\"proof_checked\":true"), "{sc_last}");
    assert!(sc_last.contains("\"model_checked\":true"), "{sc_last}");
    assert_eq!(parse_json_i64_field(sc_last, "cost"), Some(sc_opt), "{sc_last}");
    assert_eq!(parse_json_i64_field(sc_last, "lower_bound"), Some(sc_opt), "{sc_last}");
    let sc_model = parse_json_model(sc_last);
    assert_eq!(sc_model.len(), 100);
    let sc_sel: Vec<bool> = sc_model.iter().map(|&l| l > 0).collect();
    for (ri, row) in sc_rows.iter().enumerate() {
        assert!(row.iter().any(|&j| sc_sel[j]), "elemento {ri} sin cubrir en modelo certificado");
    }
    let sc_eval: i64 = sc_costs.iter().enumerate().filter(|&(j, _)| sc_sel[j]).map(|(_, &c)| c).sum();
    assert_eq!(sc_eval, sc_opt);
    assert!(sc_elapsed.as_secs_f64() < 10.0, "set cover 80x100 con --verify tardo {:.2}s", sc_elapsed.as_secs_f64());

    // 2. Mochila multidimensional 50x5 (multi-restriccion con corte dual certificado).
    let mkp_text = generate_mkp_text(50, 5, 0x5050_0005_0002);
    let mkp_in = scratch.file("mochila_multi_50x5.opb", &mkp_text);
    let mkp_nv = motor(&["solve", &mkp_in, "--no-verify", "--json", "--timeout", "15"]);
    assert_eq!(mkp_nv.status.code(), Some(30), "{}", String::from_utf8_lossy(&mkp_nv.stderr));
    let mkp_nv_last = String::from_utf8_lossy(&mkp_nv.stdout);
    let mkp_opt = parse_json_i64_field(mkp_nv_last.lines().last().unwrap(), "cost").unwrap();

    let t1 = Instant::now();
    let mkp_v = motor(&["solve", &mkp_in, "--json", "--timeout", "15"]);
    let mkp_elapsed = t1.elapsed();
    let mkp_stdout = String::from_utf8_lossy(&mkp_v.stdout);
    assert_eq!(mkp_v.status.code(), Some(30), "{mkp_stdout}\n{}", String::from_utf8_lossy(&mkp_v.stderr));
    let mkp_last = mkp_stdout.lines().last().unwrap();
    assert!(mkp_last.contains("\"proof_checked\":true"), "{mkp_last}");
    assert!(mkp_last.contains("\"model_checked\":true"), "{mkp_last}");
    assert_eq!(parse_json_i64_field(mkp_last, "cost"), Some(mkp_opt), "{mkp_last}");
    assert_eq!(parse_json_i64_field(mkp_last, "lower_bound"), Some(mkp_opt), "{mkp_last}");
    let mkp_prob = motor_core::opb::parse(&mkp_text).unwrap();
    let mkp_model = parse_json_model(mkp_last);
    let mut assign = vec![false; mkp_prob.variables as usize + 1];
    for lit in mkp_model {
        assign[lit.unsigned_abs() as usize] = lit > 0;
    }
    assert!(motor_core::opb::satisfies(&mkp_prob, &assign));
    assert_eq!(motor_core::opb::evaluate(mkp_prob.objective.as_deref().unwrap(), &assign), i128::from(mkp_opt));
    assert!(mkp_elapsed.as_secs_f64() < 10.0, "mkp 50x5 con --verify tardo {:.2}s", mkp_elapsed.as_secs_f64());
}

#[test]
fn lns_improves_large_opb_with_more_time_and_is_deterministic_with_seed() {
    use motor_core::cutting_planes::{self, CpOutcome};
    use std::sync::atomic::{AtomicBool, Ordering};

    let scratch = Scratch::new("lns_large");
    let mkp_text = generate_mkp_text(250, 10, 0x4c4e_5325_0010);
    let prob = motor_core::opb::parse(&mkp_text).unwrap();
    let obj = prob.objective.as_deref().unwrap();
    let input = scratch.file("mkp_250x10.opb", &mkp_text);

    // 1. Determinismo exacto con semilla fija (sin depender del reloj de pared):
    //    detener justo tras la 4.ª mejora y exigir trayectoria, modelo y estadísticas idénticos.
    let run_until_k_improvements = |seed: u64, target_events: usize| {
        let stop = AtomicBool::new(false);
        let mut history: Vec<i128> = Vec::new();
        let mut cb = |cost: i128| {
            history.push(cost);
            if history.len() >= target_events {
                stop.store(true, Ordering::Release);
            }
        };
        let (outcome, stats) = cutting_planes::solve_opb_with_seed::<Vec<u8>>(
            &prob,
            None,
            Some(&stop),
            Some(&mut cb),
            seed,
        );
        (outcome, stats, history)
    };

    let (out_a, stats_a, hist_a) = run_until_k_improvements(0x5eed_0042, 4);
    let (out_b, stats_b, hist_b) = run_until_k_improvements(0x5eed_0042, 4);
    assert!(hist_a.len() >= 4, "LNS deberia producir multiples mejoras sucesivas: {hist_a:?}");
    for w in hist_a.windows(2) {
        assert!(w[1] < w[0], "costes no estrictamente decrecientes: {hist_a:?}");
    }
    assert_eq!(hist_a, hist_b, "trayectoria de mejoras LNS no determinista con semilla fija");
    assert_eq!(stats_a.conflicts, stats_b.conflicts);
    assert_eq!(stats_a.decisions, stats_b.decisions);
    assert_eq!(stats_a.lower_bound, stats_b.lower_bound);
    match (&out_a, &out_b) {
        (CpOutcome::Stopped { best: Some((ma, ca)), lower_bound: lba },
         CpOutcome::Stopped { best: Some((mb, cb)), lower_bound: lbb }) => {
            assert_eq!(ca, cb);
            assert_eq!(ma, mb);
            assert_eq!(lba, lbb);
            assert!(motor_core::opb::satisfies(&prob, ma));
            assert_eq!(motor_core::opb::evaluate(obj, ma), *ca);
        }
        other => panic!("esperado Stopped con incumbente determinista, obtenido {other:?}"),
    }
    let initial_cost = hist_a[0];

    // 2. Progresión CLI con mayor presupuesto de tiempo (1 s vs 4 s) y contrato JSON intacto.
    let short_out = motor(&["solve", &input, "--no-verify", "--json", "--seed", "42", "--timeout", "1"]);
    let long_out = motor(&["solve", &input, "--no-verify", "--json", "--seed", "42", "--timeout", "4"]);
    for (tag, out) in [("1s", &short_out), ("4s", &long_out)] {
        let code = out.status.code();
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(matches!(code, Some(30 | 124)), "{tag}: codigo inesperado {code:?}\n{stdout}\n{stderr}");
        let last = stdout.lines().last().expect("sin linea JSON");
        assert!(last.contains("\"model_checked\":true"), "{tag}: {last}");
        let cost = parse_json_i64_field(last, "cost").expect("sin cost");
        let lb = parse_json_i64_field(last, "lower_bound").expect("sin lower_bound");
        assert!(lb <= cost, "{tag}: lower_bound ({lb}) > cost ({cost})");
        let model = parse_json_model(last);
        assert_eq!(model.len(), prob.variables as usize);
        let mut assign = vec![false; prob.variables as usize + 1];
        for lit in model {
            assign[lit.unsigned_abs() as usize] = lit > 0;
        }
        assert!(motor_core::opb::satisfies(&prob, &assign), "{tag}: modelo no satisface restricciones");
        assert_eq!(motor_core::opb::evaluate(obj, &assign), i128::from(cost), "{tag}: coste inconsistente");
    }
    let short_last = String::from_utf8_lossy(&short_out.stdout);
    let long_last = String::from_utf8_lossy(&long_out.stdout);
    let c_short = parse_json_i64_field(short_last.lines().last().unwrap(), "cost").unwrap();
    let c_long = parse_json_i64_field(long_last.lines().last().unwrap(), "cost").unwrap();
    let lb_short = parse_json_i64_field(short_last.lines().last().unwrap(), "lower_bound").unwrap();
    let lb_long = parse_json_i64_field(long_last.lines().last().unwrap(), "lower_bound").unwrap();
    assert!(c_long <= c_short, "4 s ({c_long}) no deberia empeorar 1 s ({c_short})");
    assert!(i128::from(c_long) < initial_cost, "LNS en 4 s ({c_long}) debe mejorar el incumbente inicial ({initial_cost})");
    if long_out.status.code() == Some(124) && short_out.status.code() == Some(124) {
        assert_eq!(lb_long, lb_short, "LNS nunca debe subir lower_bound en timeout");
    }
}

#[test]
#[ignore = "requiere veripb"]
fn lns_improved_solutions_are_certified_by_veripb() {
    let scratch = Scratch::new("lns_veripb");

    // 1. Cobertura 80x100 con >500 conflictos donde LNS actúa antes de demostrar OPTIMUM certificado.
    let (sc_text, _, _) = generate_set_cover_text(80, 100, 0x5c80_0100_0003);
    let sc_prob = motor_core::opb::parse(&sc_text).unwrap();
    let sc_in = scratch.file("sc_lns_verify.opb", &sc_text);
    let sc_out = motor(&["solve", &sc_in, "--json", "--seed", "7", "--timeout", "20"]);
    let sc_stdout = String::from_utf8_lossy(&sc_out.stdout);
    assert_eq!(sc_out.status.code(), Some(30), "{sc_stdout}\n{}", String::from_utf8_lossy(&sc_out.stderr));
    let sc_last = sc_stdout.lines().last().unwrap();
    assert!(sc_last.contains("\"proof_checked\":true"), "{sc_last}");
    assert!(sc_last.contains("\"model_checked\":true"), "{sc_last}");
    let sc_cost = parse_json_i64_field(sc_last, "cost").unwrap();
    assert_eq!(parse_json_i64_field(sc_last, "lower_bound"), Some(sc_cost));
    let mut assign = vec![false; sc_prob.variables as usize + 1];
    for lit in parse_json_model(sc_last) {
        assign[lit.unsigned_abs() as usize] = lit > 0;
    }
    assert!(motor_core::opb::satisfies(&sc_prob, &assign));

    // 2. MKP 250x10 con --verify y timeout corto: LNS emite mejoras `soli` y retorna 124 (nunca 30/20 falso).
    let mkp_text = generate_mkp_text(250, 10, 0x4c4e_5325_0010);
    let mkp_prob = motor_core::opb::parse(&mkp_text).unwrap();
    let mkp_in = scratch.file("mkp_lns_verify.opb", &mkp_text);
    let mkp_out = motor(&["solve", &mkp_in, "--json", "--seed", "7", "--timeout", "3"]);
    let mkp_stdout = String::from_utf8_lossy(&mkp_out.stdout);
    assert_eq!(mkp_out.status.code(), Some(124), "{mkp_stdout}\n{}", String::from_utf8_lossy(&mkp_out.stderr));
    let mkp_last = mkp_stdout.lines().last().unwrap();
    assert!(mkp_last.contains("\"model_checked\":true"), "{mkp_last}");
    let cost = parse_json_i64_field(mkp_last, "cost").unwrap();
    let lb = parse_json_i64_field(mkp_last, "lower_bound").unwrap();
    assert!(lb <= cost);
    let mut mkp_assign = vec![false; mkp_prob.variables as usize + 1];
    for lit in parse_json_model(mkp_last) {
        mkp_assign[lit.unsigned_abs() as usize] = lit > 0;
    }
    assert!(motor_core::opb::satisfies(&mkp_prob, &mkp_assign));
    assert_eq!(motor_core::opb::evaluate(mkp_prob.objective.as_deref().unwrap(), &mkp_assign), i128::from(cost));
}

#[test]
fn quickxplain_opb_core_extracts_minimal_subset_from_large_unsat_under_tight_timeout() {
    let scratch = Scratch::new("opb_qx_core");
    let mut next = generator(0x0b0b_5151_cafe_1500);
    let mut constraints: Vec<String> = Vec::with_capacity(1500);
    // Nucleo PHP(6, 5) en OPB (11 restricciones sobre x1..x30).
    let (holes, pigeons) = (5usize, 6usize);
    for p in 0..pigeons {
        let mut line = String::new();
        for h in 0..holes {
            line.push_str(&format!("+1 x{} ", p * holes + h + 1));
        }
        line.push_str(">= 1 ;");
        constraints.push(line);
    }
    for h in 0..holes {
        let mut line = String::new();
        for p in 0..pigeons {
            line.push_str(&format!("-1 x{} ", p * holes + h + 1));
        }
        line.push_str(">= -1 ;");
        constraints.push(line);
    }
    // 1489 restricciones satisfacibles de relleno sobre x31..x300.
    while constraints.len() < 1500 {
        let mut line = String::new();
        for _ in 0..5 {
            let v = 31 + next(270);
            line.push_str(&format!("+1 x{v} "));
        }
        line.push_str(">= 1 ;");
        constraints.push(line);
    }
    for i in (1..constraints.len()).rev() {
        let j = next((i + 1) as u64) as usize;
        constraints.swap(i, j);
    }
    let text = constraints.join("\n") + "\n";
    let input = scratch.file("unsat_1500.opb", &text);

    let out = motor(&["solve", &input, "--no-verify", "--json", "--core", "--timeout", "2"]);
    assert_eq!(out.status.code(), Some(20), "esperado rc=20 (UNSAT), no 124:\n{}", String::from_utf8_lossy(&out.stderr));
    let stdout = String::from_utf8_lossy(&out.stdout);
    let line = stdout.trim();
    assert!(line.contains("\"status\":\"UNSAT\""), "{line}");
    let core = parse_json_core(line).expect("esperado core reducido en OPB de 1500 restricciones");
    assert_eq!(core.len(), 11, "esperado nucleo minimo exacto de 11 restricciones PHP(6,5), obtenido {}", core.len());

    // Verificar que el subconjunto devuelto es UNSAT y que eliminar cualquiera de sus 11 restricciones lo hace SAT.
    let sub_text: String = core.iter().map(|&idx| format!("{}\n", constraints[idx - 1])).collect();
    let sub_in = scratch.file("sub_11.opb", &sub_text);
    assert_eq!(motor(&["solve", &sub_in, "--no-verify"]).status.code(), Some(20));
    for drop_pos in 0..core.len() {
        let reduced_text: String = core
            .iter()
            .enumerate()
            .filter(|&(i, _)| i != drop_pos)
            .map(|(_, &idx)| format!("{}\n", constraints[idx - 1]))
            .collect();
        let drop_in = scratch.file("drop_one.opb", &reduced_text);
        assert_eq!(
            motor(&["solve", &drop_in, "--no-verify"]).status.code(),
            Some(10),
            "al quitar el elemento {drop_pos} del MUS debio ser SAT"
        );
    }
}

fn generate_dense_sparse_knapsack(n: usize, rows: usize, width: usize, seed: u64) -> String {
    let mut next = generator(seed);
    let mut text = String::from("min: ");
    for j in 0..n {
        let p = 5 + next(96) as i64;
        text.push_str(&format!("-{p} x{} ", j + 1));
    }
    text.push_str(";\n");
    let mut chosen = Vec::with_capacity(width);
    for _ in 0..rows {
        chosen.clear();
        while chosen.len() < width {
            let v = next(n as u64) as usize;
            if !chosen.contains(&v) {
                chosen.push(v);
            }
        }
        let mut sum_w: i64 = 0;
        let mut row_terms: Vec<(usize, i64)> = Vec::with_capacity(width);
        for &v in &chosen {
            let w = 5 + next(95) as i64;
            sum_w += w;
            row_terms.push((v, w));
        }
        let cap = sum_w / 3;
        for (v, w) in row_terms {
            text.push_str(&format!("-{w} x{} ", v + 1));
        }
        text.push_str(&format!(">= -{cap} ;\n"));
    }
    text
}

fn generate_large_multiset_cover(n_sets: usize, n_rows: usize, width: usize, seed: u64) -> String {
    let mut next = generator(seed);
    let mut text = String::from("min: ");
    for j in 0..n_sets {
        let c = 1 + next(100) as i64;
        text.push_str(&format!("+{c} x{} ", j + 1));
    }
    text.push_str(";\n");
    let mut chosen = Vec::with_capacity(width);
    for _ in 0..n_rows {
        chosen.clear();
        while chosen.len() < width {
            let v = next(n_sets as u64) as usize;
            if !chosen.contains(&v) {
                chosen.push(v);
            }
        }
        let rhs = if next(3) == 0 { 2 } else { 1 };
        for &v in &chosen {
            text.push_str(&format!("+1 x{} ", v + 1));
        }
        text.push_str(&format!(">= {rhs} ;\n"));
    }
    text
}

fn parse_json_f64_field(json: &str, key: &str) -> Option<f64> {
    let needle = format!("\"{key}\":");
    let start = json.find(&needle)? + needle.len();
    let rest = &json[start..];
    if rest.starts_with("null") {
        return None;
    }
    let end = rest.find([',', '}']).unwrap_or(rest.len());
    rest[..end].trim().parse::<f64>().ok()
}

#[test]
fn lns_a1_a2_large_dense_knapsack_and_set_cover_progress_and_telemetry() {
    let scratch = Scratch::new("lns_a1_a2");

    // 1. A1: Mochila densa grande (1200 vars x 120 restricciones de ancho 60).
    let mkp_text = generate_dense_sparse_knapsack(1200, 120, 60, 0x4131_1200_0120);
    let mkp_prob = motor_core::opb::parse(&mkp_text).unwrap();
    let mkp_obj = mkp_prob.objective.as_deref().unwrap();
    let mkp_in = scratch.file("dense_mkp_1200x120.opb", &mkp_text);

    let mkp_1s = motor(&["solve", &mkp_in, "--no-verify", "--json", "--seed", "15", "--timeout", "1"]);
    let mkp_3s = motor(&["solve", &mkp_in, "--no-verify", "--json", "--seed", "15", "--timeout", "3"]);

    let mut mkp_costs = Vec::new();
    let mut mkp_lbs = Vec::new();
    for (tag, out) in [("mkp_1s", &mkp_1s), ("mkp_3s", &mkp_3s)] {
        assert!(matches!(out.status.code(), Some(30 | 124)), "{tag}: {:?}", out.status.code());
        let stdout = String::from_utf8_lossy(&out.stdout);
        let last = stdout.lines().last().expect("sin JSON");
        assert!(last.contains("\"model_checked\":true"), "{tag}: {last}");
        let cost = parse_json_i64_field(last, "cost").expect("sin cost");
        let lb = parse_json_i64_field(last, "lower_bound").expect("sin lower_bound");
        assert!(lb <= cost, "{tag}: lower_bound ({lb}) > cost ({cost})");
        let iters = parse_json_i64_field(last, "lns_iters").expect("sin lns_iters");
        let impr = parse_json_i64_field(last, "lns_improved").expect("sin lns_improved");
        let unsat = parse_json_i64_field(last, "lns_sub_unsat").expect("sin lns_sub_unsat");
        let budg = parse_json_i64_field(last, "lns_sub_budget").expect("sin lns_sub_budget");
        let first_ms = parse_json_f64_field(last, "lns_first_ms").expect("sin lns_first_ms");
        assert!(iters > 20, "{tag}: pocas iteraciones LNS ({iters})");
        assert!(impr >= 1, "{tag}: LNS debe mejorar al menos una vez ({impr})");
        assert!(first_ms >= 0.0 && first_ms < 2500.0, "{tag}: lns_first_ms excesivo ({first_ms})");
        assert!(unsat >= 0 && budg >= 0 && impr + unsat + budg <= iters + 1, "{tag}: telemetria inconsistente {last}");

        let mut assign = vec![false; mkp_prob.variables as usize + 1];
        for lit in parse_json_model(last) {
            assign[lit.unsigned_abs() as usize] = lit > 0;
        }
        assert!(motor_core::opb::satisfies(&mkp_prob, &assign), "{tag}: modelo invalido");
        assert_eq!(motor_core::opb::evaluate(mkp_obj, &assign), i128::from(cost), "{tag}: coste inconsistente");
        mkp_costs.push(cost);
        mkp_lbs.push(lb);
    }
    assert!(mkp_costs[1] <= mkp_costs[0], "A1: 3s ({}) no debe empeorar 1s ({})", mkp_costs[1], mkp_costs[0]);
    if mkp_1s.status.code() == Some(124) && mkp_3s.status.code() == Some(124) {
        assert!(
            mkp_lbs[1] >= mkp_lbs[0] && mkp_lbs[1] <= mkp_costs[1],
            "A1/A3: lower_bound debe ser monotono y <= cost ({} -> {}, cost {})",
            mkp_lbs[0], mkp_lbs[1], mkp_costs[1],
        );
    }

    // 2. A2: Cobertura de conjuntos grande (1200 conjuntos x 900 elementos, rhs en {1,2}).
    let sc_text = generate_large_multiset_cover(1200, 900, 10, 0x4132_1200_0900);
    let sc_prob = motor_core::opb::parse(&sc_text).unwrap();
    let sc_obj = sc_prob.objective.as_deref().unwrap();
    let sc_in = scratch.file("large_set_cover_1200x900.opb", &sc_text);

    let sc_1s = motor(&["solve", &sc_in, "--no-verify", "--json", "--seed", "11", "--timeout", "1"]);
    let sc_3s = motor(&["solve", &sc_in, "--no-verify", "--json", "--seed", "11", "--timeout", "3"]);

    let mut sc_costs = Vec::new();
    let mut sc_lbs = Vec::new();
    for (tag, out) in [("sc_1s", &sc_1s), ("sc_3s", &sc_3s)] {
        assert!(matches!(out.status.code(), Some(30 | 124)), "{tag}: {:?}", out.status.code());
        let stdout = String::from_utf8_lossy(&out.stdout);
        let last = stdout.lines().last().expect("sin JSON");
        assert!(last.contains("\"model_checked\":true"), "{tag}: {last}");
        let cost = parse_json_i64_field(last, "cost").expect("sin cost");
        let lb = parse_json_i64_field(last, "lower_bound").expect("sin lower_bound");
        assert!(lb <= cost, "{tag}: lower_bound ({lb}) > cost ({cost})");
        let iters = parse_json_i64_field(last, "lns_iters").expect("sin lns_iters");
        let impr = parse_json_i64_field(last, "lns_improved").expect("sin lns_improved");
        let unsat = parse_json_i64_field(last, "lns_sub_unsat").expect("sin lns_sub_unsat");
        let budg = parse_json_i64_field(last, "lns_sub_budget").expect("sin lns_sub_budget");
        let first_ms = parse_json_f64_field(last, "lns_first_ms").expect("sin lns_first_ms");
        assert!(iters > 20, "{tag}: pocas iteraciones LNS ({iters})");
        assert!(impr >= 1, "{tag}: LNS debe mejorar cobertura al menos una vez ({impr})");
        assert!(first_ms >= 0.0 && first_ms < 2500.0, "{tag}: lns_first_ms excesivo ({first_ms})");
        assert!(unsat >= 0 && budg >= 0 && impr + unsat + budg <= iters + 1, "{tag}: telemetria inconsistente {last}");

        let mut assign = vec![false; sc_prob.variables as usize + 1];
        for lit in parse_json_model(last) {
            assign[lit.unsigned_abs() as usize] = lit > 0;
        }
        assert!(motor_core::opb::satisfies(&sc_prob, &assign), "{tag}: modelo de cobertura invalido");
        assert_eq!(motor_core::opb::evaluate(sc_obj, &assign), i128::from(cost), "{tag}: coste inconsistente");
        sc_costs.push(cost);
        sc_lbs.push(lb);
    }
    assert!(sc_costs[1] <= sc_costs[0], "A2: 3s ({}) no debe empeorar 1s ({})", sc_costs[1], sc_costs[0]);
    // Brecha primal-dual ajustada en cobertura grande tras A2 (< 6% sobre cota dual LP).
    let dual_gap = (sc_costs[1] - sc_lbs[1]) as f64 / (sc_lbs[1].max(1) as f64);
    assert!(dual_gap < 0.06, "A2: hueco primal-dual demasiado alto en cobertura ({:.2}%)", dual_gap * 100.0);
}

#[test]
fn hint_primal_bound_is_never_worse_in_opb_and_wbo_even_under_short_timeout() {
    use motor_core::solver::{self, Event, Options, Problem, Status};
    use std::sync::{Arc, Mutex};
    use std::time::Duration;

    // 1. MKP grande: construimos un hint factible de buen coste (obtenido tras 1 s de LNS)
    //    y comprobamos con timeout muy corto que el PRIMER evento `Improved` y el coste final
    //    nunca empeoran el coste del hint.
    let mkp_text = generate_mkp_text(300, 12, 0x4849_4e54_0300);
    let mkp_prob = Problem::opb(&mkp_text).unwrap();
    let warm = solver::solve(
        &mkp_prob,
        &Options {
            certify: false,
            seed: Some(13),
            timeout: Some(Duration::from_millis(600)),
            ..Options::default()
        },
    )
    .unwrap();
    let mut hint_model = warm.model.expect("esperado modelo factible para hint");
    let hint_cost = warm.cost.expect("esperado coste de hint");
    // Incluir un literal fuera de rango que debe ignorarse de forma segura.
    hint_model.push(9999);

    let seen_costs: Arc<Mutex<Vec<i128>>> = Arc::new(Mutex::new(Vec::new()));
    let sink = Arc::clone(&seen_costs);
    let with_hint = solver::solve(
        &mkp_prob,
        &Options {
            certify: false,
            seed: Some(99),
            timeout: Some(Duration::from_millis(120)),
            hint: Some(hint_model),
            on_event: Some(Arc::new(move |ev: &Event| {
                if let Event::Improved { cost } = ev {
                    sink.lock().unwrap().push(*cost);
                }
            })),
            ..Options::default()
        },
    )
    .unwrap();
    assert!(matches!(with_hint.status, Status::Sat | Status::Optimum));
    assert!(with_hint.model_checked);
    let first_cost = *seen_costs.lock().unwrap().first().expect("esperado al menos un evento Improved");
    assert!(
        first_cost <= hint_cost,
        "el primer incumbente ({first_cost}) nunca puede empeorar el hint factible ({hint_cost})"
    );
    let final_cost = with_hint.cost.expect("esperado coste final");
    assert!(
        final_cost <= hint_cost,
        "el coste final ({final_cost}) no puede empeorar el hint factible ({hint_cost})"
    );

    // 2. WBO con reglas blandas y hint factible suboptimo (coste 13 < 20 -> mejora hasta optimo 10).
    let wbo_text = concat!(
        "min: +2 x1 +1 x2 ;\n",
        "soft: 20 ;\n",
        "[5] +1 ~x1 >= 1 ;\n",
        "+1 x1 +1 x2 >= 1 ;\n",
        "+1 x3 = 1 ;\n",
        "* @label pref_barata\n",
        "[3] +1 ~x2 >= 1 ;\n",
        "* @label pref_default\n",
        "[6] +1 x1 +1 x2 >= 2 ;\n",
    );
    let wbo_prob = Problem::wbo(wbo_text).unwrap();
    let wbo_events: Arc<Mutex<Vec<i128>>> = Arc::new(Mutex::new(Vec::new()));
    let wbo_sink = Arc::clone(&wbo_events);
    // Hint factible (x1=1, x2=0, x3=1): coste = 2 + 5 + 6 = 13 (optimo real = 10 en (0,1,1)).
    let wbo_sol = solver::solve(
        &wbo_prob,
        &Options {
            certify: false,
            hint: Some(vec![1, -2, 3, -777]),
            on_event: Some(Arc::new(move |ev: &Event| {
                if let Event::Improved { cost } = ev {
                    wbo_sink.lock().unwrap().push(*cost);
                }
            })),
            ..Options::default()
        },
    )
    .unwrap();
    assert_eq!(wbo_sol.status, Status::Optimum);
    assert_eq!(wbo_sol.cost, Some(10));
    assert_eq!(wbo_sol.model, Some(vec![-1, 2, 3]));
    let wbo_first = *wbo_events.lock().unwrap().first().expect("esperado evento Improved en WBO");
    assert!(wbo_first <= 13, "primer incumbente WBO ({wbo_first}) > coste del hint (13)");

    // 3. OPB de factibilidad con multiples soluciones: hint parcial orienta y hint infactible no bloquea.
    let feas_opb = Problem::opb("+1 x1 +1 x2 = 1 ;\n+1 x3 +1 x4 = 1 ;\n").unwrap();
    let sol_a = solver::solve(
        &feas_opb,
        &Options { certify: false, hint: Some(vec![-1, 3]), ..Options::default() },
    )
    .unwrap();
    assert_eq!(sol_a.status, Status::Sat);
    assert_eq!(sol_a.model, Some(vec![-1, 2, 3, -4]));

    let sol_b = solver::solve(
        &feas_opb,
        &Options { certify: false, hint: Some(vec![1, -3]), ..Options::default() },
    )
    .unwrap();
    assert_eq!(sol_b.status, Status::Sat);
    assert_eq!(sol_b.model, Some(vec![1, -2, -3, 4]));

    let sol_infeas = solver::solve(
        &feas_opb,
        &Options { certify: false, hint: Some(vec![-1, -2, -3, -4]), ..Options::default() },
    )
    .unwrap();
    assert_eq!(sol_infeas.status, Status::Sat);
    assert!(sol_infeas.model_checked);
}

#[test]
fn a3_progressive_lower_bound_improves_on_large_set_cover_and_knapsack() {
    let scratch = Scratch::new("a3_progressive_lb");

    // 1. Mochila multidimensional grande (2500 vars x 300 restricciones de ancho 50):
    //    `m*(n+m) = 840_000 > 350_000` activa el refinador dual PDLP + cortes certificados.
    let mkp_text = generate_dense_sparse_knapsack(2500, 300, 50, 0x4133_2500_0300);
    let mkp_prob = motor_core::opb::parse(&mkp_text).unwrap();
    let mkp_obj = mkp_prob.objective.as_deref().unwrap();
    let mkp_root_lb = motor_core::cutting_planes::objective_lower_bound(&mkp_prob)
        .expect("esperada cota inferior inicial en mochila grande");
    let mkp_in = scratch.file("a3_mkp_2500x300.opb", &mkp_text);

    let mkp_out = motor(&["solve", &mkp_in, "--no-verify", "--json", "--seed", "7", "--timeout", "3"]);
    assert!(
        matches!(mkp_out.status.code(), Some(30 | 124)),
        "A3 mochila: codigo inesperado {:?}\n{}",
        mkp_out.status.code(),
        String::from_utf8_lossy(&mkp_out.stderr),
    );
    let mkp_stdout = String::from_utf8_lossy(&mkp_out.stdout);
    let mkp_last = mkp_stdout.lines().last().expect("sin JSON en mochila");
    assert!(mkp_last.contains("\"model_checked\":true"), "{mkp_last}");
    let mkp_cost = i128::from(parse_json_i64_field(mkp_last, "cost").expect("sin cost"));
    let mkp_lb = i128::from(parse_json_i64_field(mkp_last, "lower_bound").expect("sin lower_bound"));
    assert!(
        mkp_lb > mkp_root_lb,
        "A3 mochila: lower_bound progresivo ({mkp_lb}) debe superar la cota inicial de raiz ({mkp_root_lb})"
    );
    assert!(mkp_lb <= mkp_cost, "A3 mochila: lower_bound ({mkp_lb}) > cost ({mkp_cost})");
    if mkp_out.status.code() == Some(30) {
        assert_eq!(mkp_lb, mkp_cost, "A3 mochila: en OPTIMUM debe cumplirse lower_bound == cost");
    }
    let mut mkp_assign = vec![false; mkp_prob.variables as usize + 1];
    for lit in parse_json_model(mkp_last) {
        mkp_assign[lit.unsigned_abs() as usize] = lit > 0;
    }
    assert!(motor_core::opb::satisfies(&mkp_prob, &mkp_assign));
    assert_eq!(motor_core::opb::evaluate(mkp_obj, &mkp_assign), mkp_cost);

    // 2. Cobertura de conjuntos grande (3000 conjuntos x 3000 elementos, ancho 10):
    //    el refinamiento progresivo PDLP + cortes 0-1/2 debe elevar `lower_bound` sobre la cota inicial.
    let sc_text = generate_large_multiset_cover(3000, 3000, 10, 0x4133_3000_3000);
    let sc_prob = motor_core::opb::parse(&sc_text).unwrap();
    let sc_obj = sc_prob.objective.as_deref().unwrap();
    let sc_root_lb = motor_core::cutting_planes::objective_lower_bound(&sc_prob)
        .expect("esperada cota inferior inicial en cobertura grande");
    let sc_in = scratch.file("a3_sc_3000x3000.opb", &sc_text);

    let sc_out = motor(&["solve", &sc_in, "--no-verify", "--json", "--seed", "7", "--timeout", "3"]);
    assert!(
        matches!(sc_out.status.code(), Some(30 | 124)),
        "A3 cobertura: codigo inesperado {:?}\n{}",
        sc_out.status.code(),
        String::from_utf8_lossy(&sc_out.stderr),
    );
    let sc_stdout = String::from_utf8_lossy(&sc_out.stdout);
    let sc_last = sc_stdout.lines().last().expect("sin JSON en cobertura");
    assert!(sc_last.contains("\"model_checked\":true"), "{sc_last}");
    let sc_cost = i128::from(parse_json_i64_field(sc_last, "cost").expect("sin cost"));
    let sc_lb = i128::from(parse_json_i64_field(sc_last, "lower_bound").expect("sin lower_bound"));
    assert!(
        sc_lb > sc_root_lb,
        "A3 cobertura: lower_bound progresivo ({sc_lb}) debe superar la cota inicial de raiz ({sc_root_lb})"
    );
    assert!(sc_lb <= sc_cost, "A3 cobertura: lower_bound ({sc_lb}) > cost ({sc_cost})");
    if sc_out.status.code() == Some(30) {
        assert_eq!(sc_lb, sc_cost, "A3 cobertura: en OPTIMUM debe cumplirse lower_bound == cost");
    }
    let mut sc_assign = vec![false; sc_prob.variables as usize + 1];
    for lit in parse_json_model(sc_last) {
        sc_assign[lit.unsigned_abs() as usize] = lit > 0;
    }
    assert!(motor_core::opb::satisfies(&sc_prob, &sc_assign));
    assert_eq!(motor_core::opb::evaluate(sc_obj, &sc_assign), sc_cost);
}

#[test]
#[ignore = "requiere veripb"]
fn a3_dual_cuts_and_progressive_refinement_are_certified_by_veripb() {
    let scratch = Scratch::new("a3_veripb");
    let mut next = generator(0x4133_5650_0520);

    // Instancia mixta (520 vars x 452 restricciones -> m*(n+m) > 350_000) que activa DualRefiner,
    // dispara `progressive_step` + `separate_and_add_cuts` (cubiertas elevadas, MIR 1-fila y 0-1/2),
    // y cierra OPTIMUM certificado por VeriPB (`proof_checked: true`, `lower_bound == cost`).
    let n_vars = 520usize;
    let mut text = String::from("min: ");
    // Nucleo de mochila (x1..x28) con beneficios positivos.
    for j in 1..=28 {
        let p = 18 + next(35) as i64;
        text.push_str(&format!("-{p} x{j} "));
    }
    // Nucleo de cobertura unitaria (x29..x46) con huecos integrales (cortes 0-1/2).
    for j in 29..=46 {
        let c = 5 + next(6) as i64;
        text.push_str(&format!("+{c} x{j} "));
    }
    // Bloques disjuntos de 3 vars (x47..x520) con brecha LP=0 (optimo trivial x_a=1, x_b=x_c=0)
    // para cruzar `m*(n+m) > 350_000` sin explosión combinatoria.
    for j in 47..=n_vars {
        let c = if (j - 47) % 3 == 0 { 1 } else { 40 };
        text.push_str(&format!("+{c} x{j} "));
    }
    text.push_str(";\n");

    // 10 restricciones de mochila sobre x1..x28 (ancho 12, pesos heterogéneos -> cubiertas + MIR).
    for _ in 0..10 {
        let mut chosen = Vec::with_capacity(12);
        while chosen.len() < 12 {
            let v = 1 + next(28) as usize;
            if !chosen.contains(&v) {
                chosen.push(v);
            }
        }
        let mut sum_w: i64 = 0;
        let mut terms = Vec::with_capacity(12);
        for v in chosen {
            let w = 7 + next(29) as i64;
            sum_w += w;
            terms.push((v, w));
        }
        let cap = (sum_w * 42) / 100;
        for (v, w) in terms {
            text.push_str(&format!("-{w} x{v} "));
        }
        text.push_str(&format!(">= -{cap} ;\n"));
    }
    // 18 restricciones de cobertura unitaria acopladas sobre x29..x46 (ancho 3 -> cortes 0-1/2).
    for i in 0..18 {
        let a = 29 + (i % 18);
        let b = 29 + ((i + 1) % 18);
        let c = 29 + ((i + 4) % 18);
        text.push_str(&format!("+1 x{a} +1 x{b} +1 x{c} >= 1 ;\n"));
    }
    // 424 restricciones disjuntas (3 por bloque de 3 variables sobre x47..x520) con LP exacto.
    let mut extra_rows = 0usize;
    let mut base = 47usize;
    while base + 2 <= n_vars && extra_rows < 424 {
        let (a, b, c) = (base, base + 1, base + 2);
        text.push_str(&format!("+1 x{a} +1 x{b} +1 x{c} >= 1 ;\n"));
        extra_rows += 1;
        if extra_rows < 424 {
            text.push_str(&format!("+1 x{a} +1 x{b} >= 1 ;\n"));
            extra_rows += 1;
        }
        if extra_rows < 424 {
            text.push_str(&format!("+1 x{a} +1 x{c} >= 1 ;\n"));
            extra_rows += 1;
        }
        base += 3;
    }

    let prob = motor_core::opb::parse(&text).unwrap();
    let obj = prob.objective.as_deref().unwrap();
    let input = scratch.file("a3_mixed_verify.opb", &text);

    let out = motor(&["solve", &input, "--json", "--seed", "7", "--timeout", "25"]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(30), "esperado OPTIMUM certificado:\n{stdout}\n{stderr}");
    let last = stdout.lines().last().expect("sin JSON");
    assert!(last.contains("\"proof_checked\":true"), "VeriPB debe validar cortes A3: {last}");
    assert!(last.contains("\"model_checked\":true"), "{last}");
    let lns_iters = parse_json_i64_field(last, "lns_iters").unwrap_or(0);
    assert!(
        lns_iters >= 40,
        "esperado que LNS + refinamiento dual progresivo (cortes A3) se ejecuten antes de cerrar: lns_iters={lns_iters}, {last}"
    );
    let cost = i128::from(parse_json_i64_field(last, "cost").expect("sin cost"));
    let lb = i128::from(parse_json_i64_field(last, "lower_bound").expect("sin lower_bound"));
    assert_eq!(lb, cost, "en OPTIMUM certificado lower_bound debe coincidir con cost");
    let mut assign = vec![false; prob.variables as usize + 1];
    for lit in parse_json_model(last) {
        assign[lit.unsigned_abs() as usize] = lit > 0;
    }
    assert!(motor_core::opb::satisfies(&prob, &assign));
    assert_eq!(motor_core::opb::evaluate(obj, &assign), cost);
}
