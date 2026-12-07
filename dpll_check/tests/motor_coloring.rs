// Pruebas de coloreado de grafos k-coloreables (especialmente 5 colores) en el flujo CNF de Aura:
// tanto en modo rapido (`--no-verify --model`) como certificado con VeriPB.
use std::path::PathBuf;
use std::process::{Command, Output};

const EXE: &str = env!("CARGO_BIN_EXE_motor");

struct Scratch(PathBuf);
impl Scratch {
    fn new(name: &str) -> Self {
        let path = std::env::temp_dir().join(format!("motor_col_{name}_{}", std::process::id()));
        std::fs::create_dir_all(&path).unwrap();
        Self(path)
    }
    fn file(&self, name: &str, text: &str) -> String {
        let path = self.0.join(name);
        std::fs::write(&path, text).unwrap();
        path.to_string_lossy().into_owned()
    }
    fn path(&self, name: &str) -> String {
        self.0.join(name).to_string_lossy().into_owned()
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

struct Lcg(u64);
impl Lcg {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.0
    }
}

fn gen_planted_kcol_with_colors(n: usize, k: usize, target_deg: f64, seed: u64) -> (Vec<(usize, usize)>, Vec<usize>) {
    let mut rng = Lcg(seed);
    let colors: Vec<usize> = (0..n).map(|_| (rng.next() % k as u64) as usize).collect();
    let p_cross = (target_deg / ((n - 1) as f64 * (k - 1) as f64 / k as f64)).min(0.95);
    let thresh = (p_cross * (1u64 << 32) as f64) as u64;
    let mut edges = Vec::new();
    for u in 0..n {
        for v in (u + 1)..n {
            if colors[u] != colors[v] && (rng.next() >> 32) < thresh {
                edges.push((u, v));
            }
        }
    }
    (edges, colors)
}

fn gen_planted_kcol(n: usize, k: usize, target_deg: f64, seed: u64) -> Vec<(usize, usize)> {
    gen_planted_kcol_with_colors(n, k, target_deg, seed).0
}

fn gen_er(n: usize, target_deg: f64, seed: u64) -> Vec<(usize, usize)> {
    let mut rng = Lcg(seed);
    let p = (target_deg / (n - 1) as f64).min(0.95);
    let thresh = (p * (1u64 << 32) as f64) as u64;
    let mut edges = Vec::new();
    for u in 0..n {
        for v in (u + 1)..n {
            if (rng.next() >> 32) < thresh {
                edges.push((u, v));
            }
        }
    }
    edges
}

fn encode_coloring_cnf(n: usize, k: usize, edges: &[(usize, usize)], include_amo: bool) -> (String, Vec<Vec<i32>>) {
    encode_coloring_cnf_with_fixed(n, k, edges, include_amo, &[])
}

fn encode_coloring_cnf_with_fixed(
    n: usize,
    k: usize,
    edges: &[(usize, usize)],
    include_amo: bool,
    fixed: &[(usize, usize)],
) -> (String, Vec<Vec<i32>>) {
    let var = |v: usize, c: usize| (v * k + c + 1) as i32;
    let mut clauses: Vec<Vec<i32>> = Vec::new();
    for v in 0..n {
        clauses.push((0..k).map(|c| var(v, c)).collect());
    }
    if include_amo {
        for v in 0..n {
            for c1 in 0..k {
                for c2 in (c1 + 1)..k {
                    clauses.push(vec![-var(v, c1), -var(v, c2)]);
                }
            }
        }
    }
    for &(u, v) in edges {
        for c in 0..k {
            clauses.push(vec![-var(u, c), -var(v, c)]);
        }
    }
    for &(v, c) in fixed {
        clauses.push(vec![var(v, c)]);
    }
    let mut text = format!("p cnf {} {}\n", n * k, clauses.len());
    for cl in &clauses {
        for &lit in cl {
            text.push_str(&format!("{lit} "));
        }
        text.push_str("0\n");
    }
    (text, clauses)
}

fn parse_model_file(path: &str) -> Vec<i32> {
    let text = std::fs::read_to_string(path).expect("sin archivo de modelo");
    let mut lits = Vec::new();
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("v ") {
            for tok in rest.split_whitespace() {
                let lit: i32 = tok.parse().unwrap();
                if lit != 0 {
                    lits.push(lit);
                }
            }
        }
    }
    lits
}

fn check_clauses(clauses: &[Vec<i32>], model: &[i32]) -> bool {
    let max_v = model.iter().map(|l| l.unsigned_abs() as usize).max().unwrap_or(0);
    let mut val = vec![0i8; max_v + 1];
    for &lit in model {
        val[lit.unsigned_abs() as usize] = if lit > 0 { 1 } else { -1 };
    }
    clauses.iter().all(|cl| {
        cl.iter().any(|&lit| {
            let v = lit.unsigned_abs() as usize;
            v <= max_v && val[v] == if lit > 0 { 1 } else { -1 }
        })
    })
}

#[test]
fn hard_five_coloring_sat_instances_solve_and_verify_models() {
    let scratch = Scratch::new("sat5");
    for &(name, n, deg, seed, amo) in &[
        ("pl120_a.cnf", 120usize, 12.4, 6004u64, true),
        ("pl140_b.cnf", 140usize, 12.8, 6005u64, true),
        ("er95_noamo.cnf", 95usize, 12.2, 7002u64, false),
    ] {
        let edges = if name.starts_with("pl") {
            gen_planted_kcol(n, 5, deg, seed)
        } else {
            gen_er(n, deg, seed)
        };
        let (cnf, clauses) = encode_coloring_cnf(n, 5, &edges, amo);
        let input = scratch.file(name, &cnf);
        let model_path = scratch.path(&format!("{name}.modelo"));
        let output = motor(&["solve", &input, "--no-verify", "--timeout", "5", "--model", &model_path]);
        assert_eq!(
            output.status.code(),
            Some(10),
            "{name} no dio SAT:\n{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let model = parse_model_file(&model_path);
        assert!(check_clauses(&clauses, &model), "{name}: modelo invalido");
    }
}

#[test]
fn hard_200_node_five_coloring_sat_variants_solve_and_verify_models() {
    let scratch = Scratch::new("sat5_200");
    // Mezcla de 200 nodos / 5 colores (1000 variables): plantados con AMO, sin AMO,
    // horarios con preasignaciones (rompen simetria global) y ER cerca de transicion de fase.
    let cases: [(&str, f64, u64, bool, bool, bool); 6] = [
        ("pl200_amo_a.cnf", 12.6, 8001, true, false, true),
        ("pl200_amo_b.cnf", 13.0, 8002, true, false, true),
        ("pl200_amo_c.cnf", 13.4, 8003, true, false, true),
        ("pl200_noamo.cnf", 13.0, 8004, false, false, true),
        ("sched200_pre.cnf", 13.2, 8005, true, true, true),
        ("er200_sat.cnf", 12.4, 8006, true, false, false),
    ];
    for (name, deg, seed, amo, with_fixed, planted) in cases {
        let (edges, fixed) = if planted {
            let (e, cols) = gen_planted_kcol_with_colors(200, 5, deg, seed);
            let fix = if with_fixed {
                (0..6).map(|v| (v, cols[v])).collect()
            } else {
                Vec::new()
            };
            (e, fix)
        } else {
            (gen_er(200, deg, seed), Vec::new())
        };
        let (cnf, clauses) = encode_coloring_cnf_with_fixed(200, 5, &edges, amo, &fixed);
        let input = scratch.file(name, &cnf);
        let model_path = scratch.path(&format!("{name}.modelo"));
        let output = motor(&["solve", &input, "--no-verify", "--timeout", "5", "--model", &model_path]);
        assert_eq!(
            output.status.code(),
            Some(10),
            "{name} no dio SAT:\n{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let model = parse_model_file(&model_path);
        assert!(check_clauses(&clauses, &model), "{name}: modelo invalido");
    }
}

#[test]
fn five_coloring_unsat_k6_and_dense_er_refute_cleanly() {
    let scratch = Scratch::new("unsat5");
    // K6 con 5 colores: UNSAT trivial por principio del palomar / clique.
    let k6: Vec<(usize, usize)> = (0..6).flat_map(|u| ((u + 1)..6).map(move |v| (u, v))).collect();
    let (k6_cnf, _) = encode_coloring_cnf(6, 5, &k6, true);
    let k6_path = scratch.file("k6.cnf", &k6_cnf);
    let out = motor(&["solve", &k6_path, "--no-verify", "--timeout", "5"]);
    assert_eq!(out.status.code(), Some(20), "{}", String::from_utf8_lossy(&out.stderr));

    // Grafo de 200 vertices con un K6 disperso incrustado: el clique exacto acotado lo refuta en nivel 0.
    let mut er200 = gen_er(200, 12.6, 5010);
    let k6_nodes = [17usize, 43, 88, 121, 155, 192];
    for i in 0..k6_nodes.len() {
        for j in (i + 1)..k6_nodes.len() {
            er200.push((k6_nodes[i], k6_nodes[j]));
        }
    }
    er200.sort_unstable();
    er200.dedup();
    let (er200_cnf, _) = encode_coloring_cnf(200, 5, &er200, true);
    let er200_path = scratch.file("er200_k6.cnf", &er200_cnf);
    let out = motor(&["solve", &er200_path, "--no-verify", "--timeout", "5"]);
    assert_eq!(out.status.code(), Some(20), "{}", String::from_utf8_lossy(&out.stderr));

    // Grafo ER denso de 85 vertices sin 5-coloreado.
    let er_edges = gen_er(85, 12.6, 5001);
    let (er_cnf, _) = encode_coloring_cnf(85, 5, &er_edges, true);
    let er_path = scratch.file("er85.cnf", &er_cnf);
    let out = motor(&["solve", &er_path, "--no-verify", "--timeout", "5"]);
    assert_eq!(out.status.code(), Some(20), "{}", String::from_utf8_lossy(&out.stderr));
}

#[test]
#[ignore = "requiere veripb"]
fn five_coloring_unsat_instances_are_certified_by_veripb() {
    let scratch = Scratch::new("cert5");
    let k6: Vec<(usize, usize)> = (0..6).flat_map(|u| ((u + 1)..6).map(move |v| (u, v))).collect();
    let (k6_cnf, _) = encode_coloring_cnf(6, 5, &k6, true);
    let k6_path = scratch.file("k6.cnf", &k6_cnf);
    let out = motor(&["solve", &k6_path, "--json", "--timeout", "10"]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert_eq!(out.status.code(), Some(20), "{stdout}\n{}", String::from_utf8_lossy(&out.stderr));
    assert!(stdout.contains("\"proof_checked\":true"), "{stdout}");

    let er_edges = gen_er(75, 12.6, 5003);
    let (er_cnf, _) = encode_coloring_cnf(75, 5, &er_edges, true);
    let er_path = scratch.file("er75.cnf", &er_cnf);
    let out = motor(&["solve", &er_path, "--json", "--timeout", "10"]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert_eq!(out.status.code(), Some(20), "{stdout}\n{}", String::from_utf8_lossy(&out.stderr));
    assert!(stdout.contains("\"proof_checked\":true"), "{stdout}");

    // 200 nodos con K6 disperso incrustado certificado con VeriPB (prefijo minimo de simetria).
    let mut er200 = gen_er(200, 12.6, 5010);
    let k6_nodes = [17usize, 43, 88, 121, 155, 192];
    for i in 0..k6_nodes.len() {
        for j in (i + 1)..k6_nodes.len() {
            er200.push((k6_nodes[i], k6_nodes[j]));
        }
    }
    er200.sort_unstable();
    er200.dedup();
    let (er200_cnf, _) = encode_coloring_cnf(200, 5, &er200, true);
    let er200_path = scratch.file("er200_k6.cnf", &er200_cnf);
    let out = motor(&["solve", &er200_path, "--json", "--timeout", "10"]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert_eq!(out.status.code(), Some(20), "{stdout}\n{}", String::from_utf8_lossy(&out.stderr));
    assert!(stdout.contains("\"proof_checked\":true"), "{stdout}");
}
