//! Extremo a extremo del comando `motor`: veredicto, verificacion y codigos de salida.
//! Los casos que necesitan VeriPB llevan #[ignore]: `cargo test --release --test motor_cli -- --include-ignored`.
use motor_core::dimacs::parse_dimacs;
use motor_core::hybrid::cdcl::SwarmConfig;
use motor_core::hybrid::{solve_hybrid, solve_hybrid_parallel, verify_model, HybridConfig};
use motor_core::verifier::{check_unsat_proof, ProofCheck};
use std::path::PathBuf;
use std::process::{Command, Output};

const EXE: &str = env!("CARGO_BIN_EXE_motor");

// Formulas que no dependen de la busqueda para saber el veredicto.
const SAT: &str = "p cnf 3 3\n1 2 0\n-1 3 0\n-2 -3 0\n";
const UNSAT: &str = "p cnf 2 4\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n";

struct Scratch(PathBuf);
impl Scratch {
    fn new(name: &str) -> Self {
        let directory = std::env::temp_dir().join(format!("motor_cli_{}_{name}", std::process::id()));
        std::fs::create_dir_all(&directory).unwrap();
        Self(directory)
    }
    fn file(&self, name: &str, text: &str) -> String {
        let path = self.0.join(name);
        std::fs::write(&path, text).unwrap();
        path.to_str().unwrap().to_owned()
    }
    fn path(&self, name: &str) -> String {
        self.0.join(name).to_str().unwrap().to_owned()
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

fn text(output: &Output) -> (String, String) {
    (String::from_utf8_lossy(&output.stdout).into_owned(), String::from_utf8_lossy(&output.stderr).into_owned())
}

fn lines_with(output: &str, prefix: &str) -> Vec<String> {
    output.lines().filter(|line| line.starts_with(prefix)).map(str::to_owned).collect()
}

#[test]
fn a_model_is_printed_and_it_satisfies_the_formula() {
    let scratch = Scratch::new("sat");
    let input = scratch.file("f.cnf", SAT);
    let output = motor(&["solve", &input, "--no-verify"]);
    let (stdout, stderr) = text(&output);
    assert_eq!(output.status.code(), Some(10), "{stderr}");
    assert_eq!(lines_with(&stdout, "s "), ["s SATISFIABLE"]);
    let model: Vec<i32> = lines_with(&stdout, "v ")[0][2..].split_whitespace().map(|t| t.parse().unwrap()).collect();
    assert_eq!(model.last(), Some(&0));
    assert!(verify_model(&parse_dimacs(SAT).unwrap(), &model[..model.len() - 1]));
    assert!(stderr.contains("c verificado: el modelo"));
}

#[test]
fn an_unsat_without_a_certificate_says_so() {
    let scratch = Scratch::new("unchecked");
    let output = motor(&["solve", &scratch.file("f.cnf", UNSAT), "--no-verify"]);
    let (stdout, stderr) = text(&output);
    assert_eq!(output.status.code(), Some(20), "{stderr}");
    assert_eq!(lines_with(&stdout, "s "), ["s UNSATISFIABLE"]);
    assert!(stderr.contains("AVISO: UNSAT sin certificado"));
}

#[test]
fn without_the_verifier_nothing_is_searched_and_the_error_explains_why() {
    let scratch = Scratch::new("missing");
    let output = Command::new(EXE).args(["solve", &scratch.file("f.cnf", UNSAT)]).env("PATH", "").output().unwrap();
    let (stdout, stderr) = text(&output);
    assert_eq!(output.status.code(), Some(1), "{stdout}");
    assert!(stdout.is_empty(), "{stdout}");
    assert!(stderr.contains("--no-verify"), "{stderr}");
}

#[test]
fn recubing_only_runs_when_the_missing_certificate_is_accepted() {
    let scratch = Scratch::new("recube");
    let input = scratch.file("f.cnf", UNSAT);
    let refused = motor(&["solve", &input, "--workers", "2", "--recube-conflicts", "100"]);
    assert_eq!(refused.status.code(), Some(1));
    assert!(text(&refused).0.is_empty());
    let accepted = motor(&["solve", &input, "--workers", "2", "--recube-conflicts", "100", "--no-verify"]);
    assert_eq!(accepted.status.code(), Some(20));
}

#[test]
fn bad_input_and_bad_commands_are_errors() {
    let scratch = Scratch::new("bad");
    assert_eq!(motor(&["solve", &scratch.file("f.cnf", "1 x 0\n"), "--no-verify"]).status.code(), Some(1));
    assert_eq!(motor(&["solve", &scratch.path("missing.cnf"), "--no-verify"]).status.code(), Some(1));
    assert_eq!(motor(&["solve"]).status.code(), Some(1));
    assert_eq!(motor(&["gen", "nada"]).status.code(), Some(1));
    assert_eq!(motor(&[]).status.code(), Some(1));
}

// Sin simetria ni paridad el palomar crece exponencialmente: no termina en un segundo.
#[test]
fn the_time_limit_gives_no_verdict() {
    let scratch = Scratch::new("timeout");
    let input = scratch.path("php.cnf");
    let (pigeons, holes) = (16_i32, 15_i32);
    let variable = |pigeon: i32, hole: i32| pigeon * holes + hole + 1;
    let mut cnf = format!("p cnf {} 0\n", pigeons * holes);
    for pigeon in 0..pigeons {
        cnf += &(0..holes).map(|hole| format!("{} ", variable(pigeon, hole))).collect::<String>();
        cnf += "0\n";
    }
    for hole in 0..holes {
        for first in 0..pigeons {
            for second in first + 1..pigeons {
                cnf += &format!("-{} -{} 0\n", variable(first, hole), variable(second, hole));
            }
        }
    }
    std::fs::write(&input, cnf).unwrap();
    let output = motor(&["solve", &input, "--no-verify", "--no-symmetry", "--no-parity", "--timeout", "1"]);
    assert_eq!(output.status.code(), Some(124));
    assert_eq!(lines_with(&text(&output).0, "s "), ["s UNKNOWN"]);
}

#[test]
fn generators_write_the_formula_the_solver_reads() {
    let scratch = Scratch::new("gen");
    let (ramsey, erdos) = (scratch.path("r.cnf"), scratch.path("e.cnf"));
    assert_eq!(motor(&["gen", "ramsey", "5", &ramsey, "--cliques", "3", "3"]).status.code(), Some(0));
    assert_eq!(motor(&["solve", &ramsey, "--no-verify"]).status.code(), Some(10));
    assert_eq!(motor(&["gen", "erdos", "11", &erdos, "--c", "1"]).status.code(), Some(0));
    assert_eq!(motor(&["solve", &erdos, "--no-verify"]).status.code(), Some(10));
}

#[test]
#[ignore = "requiere veripb"]
fn a_verified_unsat_keeps_only_the_proof_that_was_asked_for() {
    let scratch = Scratch::new("verified");
    let input = scratch.file("f.cnf", UNSAT);
    let output = motor(&["solve", &input]);
    let (stdout, stderr) = text(&output);
    assert_eq!(output.status.code(), Some(20), "{stderr}");
    assert_eq!(lines_with(&stdout, "s "), ["s UNSATISFIABLE"]);
    assert!(stderr.contains("c verificado: VeriPB"), "{stderr}");
    let proof = scratch.path("kept.pbp");
    assert_eq!(motor(&["solve", &input, "--proof", &proof]).status.code(), Some(20));
    assert!(std::fs::metadata(&proof).unwrap().len() > 0);
}

// La prueba de una formula no vale para otra: VeriPB tiene que rechazarla.
#[test]
#[ignore = "requiere veripb"]
fn a_proof_does_not_certify_a_different_formula() {
    let scratch = Scratch::new("rejected");
    let (unsat, sat) = (scratch.file("u.cnf", UNSAT), scratch.file("s.cnf", SAT));
    let proof = scratch.path("u.pbp");
    assert_eq!(motor(&["solve", &unsat, "--proof", &proof]).status.code(), Some(20));
    let accepted = check_unsat_proof(unsat.as_ref(), proof.as_ref(), None).unwrap();
    assert_eq!(accepted, ProofCheck::Verified);
    let verdict = check_unsat_proof(sat.as_ref(), proof.as_ref(), None).unwrap();
    assert!(matches!(verdict, ProofCheck::Rejected(_)), "{verdict:?}");
    let garbage = scratch.file("g.pbp", "pseudo-Boolean proof version 3.0\nconclusion UNSAT : 1\nend pseudo-Boolean proof\n");
    let verdict = check_unsat_proof(sat.as_ref(), garbage.as_ref(), None).unwrap();
    assert!(matches!(verdict, ProofCheck::Rejected(_)), "{verdict:?}");
}

// Simetria, paridad y busqueda juntas: los numeros de Ramsey conocidos, a uno y otro lado.
#[test]
#[ignore = "requiere veripb"]
fn known_ramsey_numbers_come_out_verified() {
    let scratch = Scratch::new("ramsey");
    let cases = [(3, 3, 5, 10), (3, 3, 6, 20), (3, 4, 8, 10), (3, 4, 9, 20), (3, 5, 13, 10), (3, 5, 14, 20), (4, 4, 17, 10), (4, 4, 18, 20)];
    for (s, t, n, code) in cases {
        {
            let input = scratch.path(&format!("r{s}{t}_{n}.cnf"));
            let (ss, ts, ns) = (s.to_string(), t.to_string(), n.to_string());
            assert_eq!(motor(&["gen", "ramsey", &ns, &input, "--cliques", &ss, &ts]).status.code(), Some(0));
            let output = motor(&["solve", &input, "--timeout", "300"]);
            assert_eq!(output.status.code(), Some(code), "R({s},{t}) en K{n}: {}", text(&output).1);
        }
    }
}

// La traza comprimida tiene que quedar completa antes de pasarsela a VeriPB.
#[test]
#[ignore = "requiere veripb"]
fn a_compressed_proof_comes_out_verified() {
    let scratch = Scratch::new("zst");
    let input = scratch.file("f.cnf", "p cnf 2 4\n1 2 0\n-1 2 0\n1 -2 0\n-1 -2 0\n");
    let proof = scratch.path("f.pbp.zst");
    let output = motor(&["solve", &input, "--proof", &proof]);
    assert_eq!(output.status.code(), Some(20), "{}", text(&output).1);
    assert_eq!(std::fs::read(&proof).unwrap()[..4], [0x28, 0xb5, 0x2f, 0xfd], "no es un marco zstd");
}

// El banco no ejecuta VeriPB: su UNSAT no se puede leer como certificado.
#[test]
fn the_trace_bench_warns_that_it_does_not_check() {
    let scratch = Scratch::new("trace");
    let input = scratch.file("f.cnf", "p cnf 1 2\n1 0\n-1 0\n");
    let output = motor(&["trace", &input, "--route", "check"]);
    assert_eq!(output.status.code(), Some(20));
    assert!(text(&output).1.contains("sin comprobar"), "{}", text(&output).1);
}

#[test]
fn the_reference_bench_runs_from_the_single_command() {
    let output = motor(&["bench", "--budget", "1000", "--seeds", "1", "--jobs", "1", "--only", "3,3,5"]);
    assert_eq!(output.status.code(), Some(0), "{}", text(&output).1);
}

#[test]
fn the_reference_bench_runs_from_any_folder() {
    let scratch = Scratch::new("bench_folder");
    let output = Command::new(EXE)
        .args(["bench", "--budget", "1000", "--seeds", "1", "--jobs", "1", "--only", "3,3,5"])
        .current_dir(&scratch.0)
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(0), "{}", text(&output).1);
}

#[cfg(not(feature = "gpu"))]
#[test]
fn the_gpu_search_says_how_to_enable_it() {
    let output = motor(&["k43", "--self-test"]);
    assert_eq!(output.status.code(), Some(1));
    assert!(text(&output).1.contains("--features gpu"), "{}", text(&output).1);
}

// TensorRT real, con el SDK fuera del PATH: el binario tiene que encontrar sus DLL solo.
#[cfg(feature = "neuro-trt")]
#[test]
#[ignore = "requiere GPU y el SDK de TensorRT"]
fn the_policy_loads_without_the_sdk_on_the_path() {
    let search = std::env::var_os("PATH").unwrap_or_default();
    let kept = std::env::split_paths(&search).filter(|entry| !entry.to_string_lossy().to_lowercase().contains("tensorrt"));
    let model = concat!(env!("CARGO_MANIFEST_DIR"), "/neuro_ramsey_policy.onnx");
    let output = Command::new(EXE)
        .args(["k43", "--neuro-model", model, "--lookahead", "--explicit-trail", "--epochs", "1"])
        .env("PATH", std::env::join_paths(kept).unwrap())
        .output()
        .unwrap();
    let (stdout, stderr) = text(&output);
    assert_eq!(output.status.code(), Some(0), "{stderr}");
    assert!(stdout.contains("c neuro-trt-loaded") && stdout.contains("fallbacks=0"), "{stdout}");
}

// Dos cadenas XOR sobre las mismas entradas, en distinto orden, con paridades opuestas: no hay
// solucion y es la familia que obliga a certificar la capa de paridad.
#[test]
#[ignore = "requiere veripb"]
fn an_inconsistent_parity_system_comes_out_verified() {
    let scratch = Scratch::new("parity");
    let inputs = 24_i32;
    let mut fresh = inputs;
    let mut clauses: Vec<[i32; 3]> = Vec::new();
    let mut xor = |a: i32, b: i32, c: i32| {
        // a + b + c = 0: se prohiben las cuatro asignaciones de paridad impar.
        clauses.extend([[a, b, -c], [a, -b, c], [-a, b, c], [-a, -b, -c]]);
    };
    let mut ends = Vec::new();
    for stride in [1, 5] {
        let mut sum = 1;
        for step in 1..inputs {
            fresh += 1;
            xor(sum, (step * stride) % inputs + 1, fresh);
            sum = fresh;
        }
        ends.push(sum);
    }
    // Las dos sumas son la misma variable logica; se les exige ser distintas.
    let cnf: String = clauses.iter().map(|c| format!("{} {} {} 0\n", c[0], c[1], c[2])).collect();
    let cnf = format!("{cnf}{} {} 0\n-{} -{} 0\n", ends[0], ends[1], ends[0], ends[1]);
    let input = scratch.file("f.cnf", &format!("p cnf {fresh} {}\n{cnf}", clauses.len() + 2));
    let output = motor(&["solve", &input, "--timeout", "120"]);
    assert_eq!(output.status.code(), Some(20), "{}", text(&output).1);
}

fn random_formula(next: &mut impl FnMut(u64) -> u64) -> (i32, Vec<Vec<i32>>) {
    let variables = 1 + next(10) as i32;
    let clauses = 1 + next(45);
    let mut formula: Vec<Vec<i32>> = (0..clauses).map(|_| {
        (0..next(4)).map(|_| (1 + next(variables as u64) as i32) * if next(2) == 0 { 1 } else { -1 }).collect()
    }).collect();
    // Casi todas tendrian una clausula vacia: se dejan en una de cada veinte formulas.
    if next(20) != 0 {
        formula.retain(|clause: &Vec<i32>| !clause.is_empty());
    }
    (variables, formula)
}

// Circuito pequeno de puertas AND, XOR e ITE que a menudo repiten entradas, con unidades,
// equivalencias y salidas que se exigen distintas: lo que el cierre por congruencia aprovecha.
fn gate_formula(next: &mut impl FnMut(u64) -> u64) -> (i32, Vec<Vec<i32>>) {
    let mut formula: Vec<Vec<i32>> = Vec::new();
    let mut variables = 2 + next(4) as i32;
    let mut previous: Vec<i32> = Vec::new();
    let mut outputs: Vec<i32> = Vec::new();
    while variables < 13 {
        let out = variables + 1;
        let kind = next(4);
        let arity = if kind == 0 { 3 } else if kind == 3 { 3 } else { 2 };
        let inputs: Vec<i32> = if previous.len() >= arity && next(2) == 0 {
            previous[..arity].to_vec()
        } else {
            (0..arity).map(|_| (1 + next(variables as u64) as i32) * if next(3) == 0 { -1 } else { 1 }).collect()
        };
        match (kind, arity) {
            (0, 3) => {
                let (c, t, e) = (inputs[0], inputs[1], inputs[2]);
                formula.extend([vec![-out, -c, t], vec![out, -c, -t], vec![-out, c, e], vec![out, c, -e]]);
            }
            (1, 2) | (2, 2) => {
                let (a, b) = (inputs[0], inputs[1]);
                formula.extend([vec![-out, a], vec![-out, b], vec![out, -a, -b]]);
            }
            _ => {
                // Todas las asignaciones de paridad distinta a la de la salida quedan prohibidas.
                let mut support = inputs.clone();
                support.push(-out);
                for bits in 0..1_u32 << support.len() {
                    if bits.count_ones() % 2 == 0 {
                        formula.push(support.iter().enumerate().map(|(bit, &literal)| {
                            if bits >> bit & 1 == 1 { literal } else { -literal }
                        }).collect());
                    }
                }
            }
        }
        previous = inputs;
        outputs.push(out);
        variables = out;
    }
    for _ in 0..next(4) {
        let pick = |next: &mut dyn FnMut(u64) -> u64| (1 + next(variables as u64) as i32) * if next(2) == 0 { -1 } else { 1 };
        match next(3) {
            0 => formula.push(vec![pick(next)]),
            1 => {
                let (a, b) = (pick(next), pick(next));
                formula.extend([vec![-a, b], vec![a, -b]]);
            }
            _ => {
                let (a, b) = (outputs[next(outputs.len() as u64) as usize], outputs[next(outputs.len() as u64) as usize]);
                formula.extend([vec![a, b], vec![-a, -b]]);
            }
        }
    }
    (variables, formula)
}

#[test]
fn gate_circuits_agree_with_brute_force_in_every_configuration() {
    let mut next = generator(0x2545_f491_4f6c_dd1d);
    let (mut sat, mut unsat) = (0, 0);
    for round in 0..400 {
        let (variables, formula) = gate_formula(&mut next);
        let expected = brute_force(variables, &formula);
        if expected { sat += 1 } else { unsat += 1 }
        for (symmetry, parity) in [(true, true), (false, false)] {
            let config = HybridConfig { symmetry, parity, ..HybridConfig::default() };
            let serial = solve_hybrid(&formula, config).model;
            assert_eq!(serial.is_some(), expected, "ronda {round}: {formula:?}");
            assert!(serial.is_none_or(|model| verify_model(&formula, &model)), "ronda {round}: modelo falso");
            let swarm = SwarmConfig { workers: 2, ..SwarmConfig::default() };
            let parallel = solve_hybrid_parallel(&formula, config, swarm).model;
            assert_eq!(parallel.is_some(), expected, "ronda {round} enjambre: {formula:?}");
        }
    }
    assert!(sat > 30 && unsat > 30, "el banco no cubre ambos veredictos: {sat} SAT, {unsat} UNSAT");
}

// Sin cierre, una refutacion por congruencia tendria que buscarse; con el, la traza la da hecha.
#[test]
fn two_copies_of_a_circuit_with_different_outputs_need_no_search() {
    assert_miter_needs_no_search("miter", 0);
}

// Cada paso de la cadena gasta una pasada; con menos rondas que pasos nunca se llegaba a las puertas.
#[test]
fn a_chain_of_constants_does_not_hide_the_gates() {
    assert_miter_needs_no_search("miter_chain", 64);
}

fn assert_miter_needs_no_search(name: &str, chain: i32) {
    let scratch = Scratch::new(name);
    let mut clauses: Vec<Vec<i32>> = Vec::new();
    let inputs = 24;
    let mut ends = [0; 2];
    let mut fresh = inputs;
    for _ in 0..chain {
        fresh += 1;
        clauses.push(if fresh == inputs + 1 { vec![fresh] } else { vec![-(fresh - 1), fresh] });
    }
    for end in &mut ends {
        let mut sum = 1;
        for step in 2..=inputs {
            fresh += 1;
            let (out, a, b) = (fresh, sum, step);
            if step % 2 == 0 {
                clauses.extend([vec![-out, a], vec![-out, b], vec![out, -a, -b]]);
            } else {
                clauses.extend([vec![-out, a, b], vec![-out, -a, -b], vec![out, -a, b], vec![out, a, -b]]);
            }
            sum = out;
        }
        *end = sum;
    }
    clauses.extend([vec![ends[0], ends[1]], vec![-ends[0], -ends[1]]]);
    let cnf: String = clauses.iter().map(|clause| {
        clause.iter().map(|literal| format!("{literal} ")).collect::<String>() + "0\n"
    }).collect();
    let input = scratch.file("f.cnf", &format!("p cnf {fresh} {}\n{cnf}", clauses.len()));
    let output = motor(&["solve", &input, "--json", "--no-verify"]);
    assert_eq!(output.status.code(), Some(20), "{}", text(&output).1);
    assert!(text(&output).0.contains("\"conflicts\":1,") || text(&output).0.contains("\"conflicts\":0,"), "{}", text(&output).0);
}

// Cada lema de la capa pasa por el verificador, en serie y en el enjambre.
#[test]
#[ignore = "requiere veripb"]
fn gate_circuits_are_certified_serial_and_in_the_swarm() {
    let scratch = Scratch::new("gatefuzz");
    let mut next = generator(0x9fb2_1c65_1e98_df25);
    let (mut sat, mut unsat) = (0, 0);
    for round in 0..300 {
        let (variables, formula) = gate_formula(&mut next);
        let cnf: String = formula.iter().map(|clause| {
            clause.iter().map(|literal| format!("{literal} ")).collect::<String>() + "0\n"
        }).collect();
        let expected = brute_force(variables, &formula);
        let input = scratch.file("f.cnf", &format!("p cnf {variables} {}\n{cnf}", formula.len()));
        let mut arguments = vec!["solve", input.as_str()];
        if round % 3 == 0 {
            arguments.extend(["--workers", "2"]);
        }
        let output = motor(&arguments);
        assert_eq!(output.status.code(), Some(if expected { 10 } else { 20 }), "ronda {round}:\n{cnf}\n{}", text(&output).1);
        if expected { sat += 1 } else { unsat += 1 }
    }
    assert!(sat > 30 && unsat > 30, "el banco no cubre ambos veredictos: {sat} SAT, {unsat} UNSAT");
}

fn brute_force(variables: i32, formula: &[Vec<i32>]) -> bool {
    (0..1_u32 << variables).any(|bits| formula.iter().all(|clause| {
        clause.iter().any(|&literal| (bits >> (literal.unsigned_abs() - 1) & 1 == 1) == (literal > 0))
    }))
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

// Cada combinacion de capas y el enjambre, sin traza: el veredicto tiene que ser el real.
#[test]
fn every_configuration_agrees_with_brute_force() {
    let mut next = generator(0x9e37_79b9_7f4a_7c15);
    let (mut sat, mut unsat) = (0, 0);
    for round in 0..400 {
        let (variables, formula) = random_formula(&mut next);
        let expected = brute_force(variables, &formula);
        if expected { sat += 1 } else { unsat += 1 }
        for (symmetry, parity) in [(true, true), (true, false), (false, true), (false, false)] {
            let config = HybridConfig { symmetry, parity, ..HybridConfig::default() };
            let serial = solve_hybrid(&formula, config).model;
            assert_eq!(serial.is_some(), expected, "ronda {round} simetria={symmetry} paridad={parity}: {formula:?}");
            assert!(serial.is_none_or(|model| verify_model(&formula, &model)), "ronda {round}: modelo falso");
            let swarm = SwarmConfig { workers: 2, ..SwarmConfig::default() };
            let parallel = solve_hybrid_parallel(&formula, config, swarm).model;
            assert_eq!(parallel.is_some(), expected, "ronda {round} enjambre: {formula:?}");
            assert!(parallel.is_none_or(|model| verify_model(&formula, &model)), "ronda {round}: modelo falso");
        }
    }
    assert!(sat > 30 && unsat > 30, "el banco no cubre ambos veredictos: {sat} SAT, {unsat} UNSAT");
}

// Formulas cerradas bajo una permutacion con ciclos de 2 y de 3: los eslabones de empate de
// la ruptura de simetria, con y sin pareja inversa. Cada UNSAT pasa por VeriPB y todo SAT se
// compara con la fuerza bruta.
#[test]
#[ignore = "requiere veripb"]
fn symmetric_formulas_agree_with_brute_force_and_every_unsat_is_certified() {
    const IMAGE: [i32; 10] = [2, 3, 1, 5, 6, 4, 8, 7, 10, 9];
    let scratch = Scratch::new("orbits");
    let mut next = generator(0x71c7_1c71_c71c_71c7);
    let (mut sat, mut unsat) = (0, 0);
    for round in 0..300 {
        let mut formula: Vec<Vec<i32>> = Vec::new();
        for _ in 0..1 + next(14) {
            let mut clause: Vec<i32> = (0..1 + next(3)).map(|_| {
                (1 + next(10) as i32) * if next(2) == 0 { 1 } else { -1 }
            }).collect();
            // Seis imagenes recorren la orbita: el orden de la permutacion es 6.
            for _ in 0..6 {
                formula.push(clause.clone());
                clause = clause.iter().map(|&literal| IMAGE[literal.unsigned_abs() as usize - 1] * literal.signum()).collect();
            }
        }
        let cnf: String = formula.iter().map(|clause| {
            clause.iter().map(|literal| format!("{literal} ")).collect::<String>() + "0
"
        }).collect();
        let expected = brute_force(10, &formula);
        let input = scratch.file("f.cnf", &format!("p cnf 10 {}
{cnf}", formula.len()));
        let output = motor(&["solve", &input]);
        let code = if expected { 10 } else { 20 };
        assert_eq!(output.status.code(), Some(code), "ronda {round}:
{cnf}
{}", text(&output).1);
        if expected { sat += 1 } else { unsat += 1 }
    }
    assert!(sat > 30 && unsat > 30, "el banco no cubre ambos veredictos: {sat} SAT, {unsat} UNSAT");
}

// El enjambre por el comando real: la traza de todos los hilos tiene que pasar por VeriPB.
#[test]
#[ignore = "requiere veripb"]
fn the_swarm_agrees_with_brute_force_and_every_unsat_is_certified() {
    let scratch = Scratch::new("swarmfuzz");
    let mut next = generator(0x5851_f42d_4c95_7f2d);
    let (mut sat, mut unsat) = (0, 0);
    for round in 0..200 {
        let (variables, formula) = random_formula(&mut next);
        let cnf: String = formula.iter().map(|clause| {
            clause.iter().map(|literal| format!("{literal} ")).collect::<String>() + "0
"
        }).collect();
        let expected = brute_force(variables, &formula);
        let input = scratch.file("f.cnf", &format!("p cnf {variables} {}
{cnf}", formula.len()));
        let workers = (2 + round % 3).to_string();
        let mut arguments = vec!["solve", input.as_str(), "--workers", workers.as_str()];
        if round % 4 == 0 {
            arguments.push("--no-share");
        }
        let output = motor(&arguments);
        let code = if expected { 10 } else { 20 };
        assert_eq!(output.status.code(), Some(code), "ronda {round}:
{cnf}
{}", text(&output).1);
        if expected { sat += 1 } else { unsat += 1 }
    }
    assert!(sat > 30 && unsat > 30, "el banco no cubre ambos veredictos: {sat} SAT, {unsat} UNSAT");
}

// Formulas con busqueda real, con y sin intercambio de clausulas, con traza plana y comprimida.
#[test]
#[ignore = "requiere veripb"]
fn hard_formulas_through_the_swarm_come_out_verified() {
    let scratch = Scratch::new("swarmhard");
    let mut next = generator(0x2127_599b_f432_5c37);
    for round in 0..6 {
        let variables = 120 + 10 * round as u64;
        let clauses = variables * 43 / 10 + 40;
        let cnf: String = (0..clauses).map(|_| {
            let mut used: Vec<u64> = Vec::new();
            while used.len() < 3 {
                let variable = 1 + next(variables);
                if !used.contains(&variable) {
                    used.push(variable);
                }
            }
            used.iter().map(|&variable| format!("{}{variable} ", if next(2) == 0 { "-" } else { "" })).collect::<String>() + "0
"
        }).collect();
        let input = scratch.file("f.cnf", &format!("p cnf {variables} {clauses}
{cnf}"));
        let proof = scratch.path(if round % 2 == 0 { "p.pbp" } else { "p.pbp.zst" });
        let mut arguments = vec!["solve", input.as_str(), "--workers", "4", "--proof", proof.as_str()];
        if round == 5 {
            arguments.push("--no-share");
        }
        let output = motor(&arguments);
        assert!(matches!(output.status.code(), Some(10 | 20)), "ronda {round}: {}", text(&output).1);
        if output.status.code() == Some(20) {
            assert!(text(&output).1.contains("verificado"), "{}", text(&output).1);
        }
    }
    let ramsey = scratch.path("r.cnf");
    assert_eq!(motor(&["gen", "ramsey", "14", &ramsey, "--cliques", "3", "5"]).status.code(), Some(0));
    assert_eq!(motor(&["solve", &ramsey, "--workers", "4"]).status.code(), Some(20));
}

// El mismo banco por el comando real: cada UNSAT tiene que pasar por VeriPB.
#[test]
#[ignore = "requiere veripb"]
fn random_formulas_agree_with_brute_force_and_every_unsat_is_certified() {
    let scratch = Scratch::new("fuzz");
    let mut next = generator(0x2545_f491_4f6c_dd1d);
    let (mut sat, mut unsat) = (0, 0);
    for round in 0..300 {
        let (variables, formula) = random_formula(&mut next);
        let cnf: String = formula.iter().map(|clause| {
            clause.iter().map(|literal| format!("{literal} ")).collect::<String>() + "0\n"
        }).collect();
        let expected = brute_force(variables, &formula);
        let input = scratch.file("f.cnf", &format!("p cnf {variables} {}\n{cnf}", formula.len()));
        let output = motor(&["solve", &input]);
        let code = if expected { 10 } else { 20 };
        assert_eq!(output.status.code(), Some(code), "ronda {round}:\n{cnf}\n{}", text(&output).1);
        if expected { sat += 1 } else { unsat += 1 }
    }
    assert!(sat > 30 && unsat > 30, "el banco no cubre ambos veredictos: {sat} SAT, {unsat} UNSAT");
}

#[test]
fn json_output_is_one_object_with_the_same_exit_code() {
    let scratch = Scratch::new("json");
    let sat = motor(&["solve", &scratch.file("s.cnf", SAT), "--no-verify", "--json"]);
    let (stdout, _) = text(&sat);
    assert_eq!(sat.status.code(), Some(10));
    assert_eq!(stdout.trim().lines().count(), 1, "{stdout}");
    assert!(stdout.starts_with("{\"status\":\"SAT\",\"model\":["), "{stdout}");
    let unsat = motor(&["solve", &scratch.file("u.cnf", UNSAT), "--no-verify", "--json"]);
    assert_eq!(unsat.status.code(), Some(20));
    assert!(text(&unsat).0.contains("\"proof_checked\":false"));
    let opb = motor(&["solve", &scratch.file("o.opb", "min: +1 x1 +1 x2 ;\n+1 x1 +1 x2 >= 1 ;\n"), "--no-verify", "--json"]);
    assert_eq!(opb.status.code(), Some(30));
    assert_eq!(text(&opb).0.trim().lines().count(), 1, "{}", text(&opb).0);
    assert!(text(&opb).0.contains("\"cost\":1"));
    let missing = motor(&["solve", &scratch.path("nada.cnf"), "--json"]);
    assert_eq!(missing.status.code(), Some(1));
    assert!(text(&missing).0.starts_with("{\"status\":\"ERROR\",\"error\":\""), "{}", text(&missing).0);
}

#[test]
fn the_flags_the_opb_route_cannot_honour_are_refused() {
    let scratch = Scratch::new("opb_flags");
    let input = scratch.file("o.opb", "+1 x1 >= 1 ;\n");
    for flag in [&["--csv", "x"][..], &["--preprocess-only"], &["--workers", "2", "--use-gpu"]] {
        let mut arguments = vec!["solve", &input, "--no-verify"];
        arguments.extend_from_slice(flag);
        let output = motor(&arguments);
        assert_eq!(output.status.code(), Some(1), "{flag:?}");
        assert!(text(&output).1.contains("no admitida"), "{}", text(&output).1);
    }
    let output = motor(&["solve", &input, "--no-verify", "--workers", "2"]);
    assert_eq!(output.status.code(), Some(10), "{}", text(&output).1);
}

#[test]
fn cli_help_and_version_exit_zero() {
    for args in [
        &["--help"][..],
        &["-h"],
        &["solve", "--help"],
        &["solve", "-h"],
        &["check", "--help"],
        &["check", "-h"],
        &["gen", "--help"],
        &["trace", "--help"],
        &["bench", "--help"],
    ] {
        let out = motor(args);
        let (stdout, stderr) = text(&out);
        assert_eq!(out.status.code(), Some(0), "{args:?}: stderr={stderr}");
        assert!(!stdout.trim().is_empty(), "{args:?}: stdout vacio");
    }
    let root_help = text(&motor(&["--help"])).0;
    assert!(root_help.contains("motor solve"), "{root_help}");
    assert!(root_help.contains("motor check"), "{root_help}");

    for args in [
        &["--version"][..],
        &["-V"],
        &["solve", "--version"],
        &["check", "-V"],
    ] {
        let out = motor(args);
        let (stdout, stderr) = text(&out);
        assert_eq!(out.status.code(), Some(0), "{args:?}: stderr={stderr}");
        assert!(stdout.contains("motor "), "{args:?}: {stdout}");
        assert!(stdout.contains(env!("CARGO_PKG_VERSION")), "{args:?}: {stdout}");
    }
}

#[test]
fn json_output_includes_schema_v1_for_cnf_and_opb() {
    let scratch = Scratch::new("schema_v1");
    let cnf_sat = motor(&["solve", &scratch.file("s.cnf", SAT), "--no-verify", "--json"]);
    assert_eq!(cnf_sat.status.code(), Some(10));
    let cnf_sat_out = text(&cnf_sat).0;
    assert!(cnf_sat_out.contains("\"schema\":1"), "{cnf_sat_out}");

    let cnf_unsat = motor(&["solve", &scratch.file("u.cnf", UNSAT), "--no-verify", "--json"]);
    assert_eq!(cnf_unsat.status.code(), Some(20));
    let cnf_unsat_out = text(&cnf_unsat).0;
    assert!(cnf_unsat_out.contains("\"schema\":1"), "{cnf_unsat_out}");

    let opb_opt = motor(&[
        "solve",
        &scratch.file("o.opb", "min: +2 x1 +5 x2 ;\n+1 x1 +1 x2 >= 1 ;\n"),
        "--no-verify",
        "--json",
    ]);
    assert_eq!(opb_opt.status.code(), Some(30));
    let opb_opt_out = text(&opb_opt).0;
    assert!(opb_opt_out.contains("\"schema\":1"), "{opb_opt_out}");
    assert!(opb_opt_out.contains("\"cost\":2"), "{opb_opt_out}");
}

#[test]
fn check_subcommand_validates_cnf_and_opb_models_labels_cap_and_exit_codes() {
    let scratch = Scratch::new("check_cmd");

    // 1. CNF valido producido por `motor solve --model` -> codigo 0.
    let cnf_path = scratch.file("sat.cnf", SAT);
    let cnf_model = scratch.path("sat.modelo");
    assert_eq!(motor(&["solve", &cnf_path, "--no-verify", "--model", &cnf_model]).status.code(), Some(10));
    let ok_cnf = motor(&["check", &cnf_path, &cnf_model, "--json"]);
    let (ok_cnf_out, ok_cnf_err) = text(&ok_cnf);
    assert_eq!(ok_cnf.status.code(), Some(0), "{ok_cnf_out}\n{ok_cnf_err}");
    assert_eq!(
        ok_cnf_out.trim(),
        "{\"schema\":1,\"ok\":true,\"cost\":null,\"violated\":[],\"violated_total\":0,\"warnings\":[]}"
    );
    let ok_cnf_plain = motor(&["check", &cnf_path, &cnf_model]);
    assert_eq!(ok_cnf_plain.status.code(), Some(0));
    assert!(text(&ok_cnf_plain).0.contains("OK"));

    // 2. OPB valido con >=, <= y = producido por `motor solve --model` -> codigo 0 con coste exacto.
    let opb_text = concat!(
        "min: +5 x1 +3 x2 +2 x3 ;\n",
        "+1 x1 +1 x2 +1 x3 = 1 ;\n",
        "* @label cap_peso\n",
        "+4 x1 +5 x2 <= 6 ;\n",
        "* @label cobertura_min\n",
        "+1 x3 >= 1 ;\n",
        "+1 x1 +1 x3 >= 1 ;\n",
    );
    let opb_path = scratch.file("ok.opb", opb_text);
    let opb_model = scratch.path("ok.modelo");
    assert_eq!(motor(&["solve", &opb_path, "--no-verify", "--model", &opb_model]).status.code(), Some(30));
    let ok_opb = motor(&["check", &opb_path, &opb_model, "--json"]);
    let (ok_opb_out, ok_opb_err) = text(&ok_opb);
    assert_eq!(ok_opb.status.code(), Some(0), "{ok_opb_out}\n{ok_opb_err}");
    assert_eq!(
        ok_opb_out.trim(),
        "{\"schema\":1,\"ok\":true,\"cost\":2,\"violated\":[],\"violated_total\":0,\"warnings\":[]}"
    );

    // 3. OPB con violaciones en =, <= y >=, `null` antes de la primera etiqueta y etiquetas `* @label` persistentes -> codigo 1.
    let bad_opb_model = scratch.file("bad_opb.modelo", "v x1 x2 -x3\n");
    let fail_opb = motor(&["check", &opb_path, &bad_opb_model, "--json"]);
    let (fail_opb_out, fail_opb_err) = text(&fail_opb);
    assert_eq!(fail_opb.status.code(), Some(1), "{fail_opb_out}\n{fail_opb_err}");
    assert_eq!(
        fail_opb_out.trim(),
        concat!(
            "{\"schema\":1,\"ok\":false,\"cost\":8,\"violated\":[",
            "{\"index\":1,\"label\":null,\"value\":2,\"op\":\"=\",\"bound\":1},",
            "{\"index\":2,\"label\":\"cap_peso\",\"value\":9,\"op\":\"<=\",\"bound\":6},",
            "{\"index\":3,\"label\":\"cobertura_min\",\"value\":0,\"op\":\">=\",\"bound\":1}",
            "],\"violated_total\":3,\"warnings\":[]}"
        )
    );

    // 4. CNF con 135 clausulas incumplidas, `null` antes de la primera etiqueta, `c @label` persistente y tope de 100 -> codigo 1.
    let mut big_cnf = String::from("p cnf 2 135\n");
    for i in 1..=135 {
        if i == 2 {
            big_cnf.push_str("c @label bloque_a\n");
        } else if i == 100 {
            big_cnf.push_str("c @label centesima\n");
        }
        big_cnf.push_str("1 2 0\n");
    }
    let big_cnf_path = scratch.file("big.cnf", &big_cnf);
    let big_cnf_model = scratch.file("big.modelo", "v -1 -2 0\n");
    let fail_cnf = motor(&["check", &big_cnf_path, &big_cnf_model, "--json"]);
    let (fail_cnf_out, fail_cnf_err) = text(&fail_cnf);
    assert_eq!(fail_cnf.status.code(), Some(1), "{fail_cnf_out}\n{fail_cnf_err}");
    let line = fail_cnf_out.trim();
    assert!(line.starts_with("{\"schema\":1,\"ok\":false,\"cost\":null,\"violated\":["), "{line}");
    assert!(line.ends_with("],\"violated_total\":135,\"warnings\":[]}"), "{line}");
    assert_eq!(line.matches("\"index\":").count(), 100, "violated debe truncarse a 100 elementos: {line}");
    assert!(line.contains("{\"index\":1,\"label\":null,\"value\":0,\"op\":\">=\",\"bound\":1}"), "{line}");
    assert!(line.contains("{\"index\":2,\"label\":\"bloque_a\",\"value\":0,\"op\":\">=\",\"bound\":1}"), "{line}");
    assert!(line.contains("{\"index\":3,\"label\":\"bloque_a\",\"value\":0,\"op\":\">=\",\"bound\":1}"), "{line}");
    assert!(line.contains("{\"index\":100,\"label\":\"centesima\",\"value\":0,\"op\":\">=\",\"bound\":1}"), "{line}");
    assert!(!line.contains("\"index\":101"), "{line}");

    // 5. OPB con 125 restricciones incumplidas -> tope estricto de 100 en `violated` y `violated_total: 125`.
    let mut big_opb = String::from("min: +1 x1 ;\n");
    for i in 1..=125 {
        if i == 1 {
            big_opb.push_str("* @label r1\n");
        }
        big_opb.push_str("+1 x1 >= 1 ;\n");
    }
    let big_opb_path = scratch.file("big.opb", &big_opb);
    let big_opb_model = scratch.file("big_opb.modelo", "v -1 0\n");
    let fail_big_opb = motor(&["check", &big_opb_path, &big_opb_model, "--json"]);
    let fail_big_opb_out = text(&fail_big_opb).0;
    assert_eq!(fail_big_opb.status.code(), Some(1));
    assert!(fail_big_opb_out.trim().ends_with("],\"violated_total\":125,\"warnings\":[]}"), "{fail_big_opb_out}");
    assert_eq!(fail_big_opb_out.matches("\"index\":").count(), 100);
    assert!(fail_big_opb_out.contains("{\"index\":1,\"label\":\"r1\",\"value\":0,\"op\":\">=\",\"bound\":1}"));

    // 6. Entradas invalidas, archivos ausentes o argumentos incorrectos -> codigo 2.
    let invalid_opb = scratch.file("invalido.opb", "max: +1 x1 ;\n+1 x1 >= 1 ;\n");
    let invalid_cnf = scratch.file("invalido.cnf", "p cnf 2 1\n1 x 0\n");
    let bad_tok_model = scratch.file("basura.modelo", "v hola mundo 0\n");
    let contra_model = scratch.file("contra.modelo", "v 1 -1 0\n");
    let empty_model = scratch.file("vacio.modelo", "c solo comentario\n");

    let missing_prob = scratch.path("no_existe.opb");
    let missing_mod = scratch.path("no_existe.modelo");
    for args in [
        &["check", &missing_prob, &opb_model, "--json"][..],
        &["check", &missing_prob, &opb_model],
        &["check", &opb_path, &missing_mod, "--json"],
        &["check", &invalid_opb, &opb_model, "--json"],
        &["check", &invalid_cnf, &cnf_model, "--json"],
        &["check", &opb_path, &bad_tok_model, "--json"],
        &["check", &cnf_path, &contra_model, "--json"],
        &["check", &cnf_path, &empty_model, "--json"],
        &["check", &cnf_path],
        &["check", &cnf_path, &cnf_model, "--desconocida"],
    ] {
        let out = motor(args);
        assert_eq!(out.status.code(), Some(2), "{args:?}: out={} err={}", text(&out).0, text(&out).1);
    }
}

#[test]
fn cli_core_emits_deduped_core_labels_and_core_minimal_for_cnf_and_opb() {
    let scratch = Scratch::new("b2_core_labels");

    // 1. CNF con clausula previa sin etiqueta + etiquetas persistentes repetidas en el nucleo + ruido etiquetado fuera.
    let cnf_text = concat!(
        "p cnf 5 7\n",
        "4 5 0\n",
        "c @label   turno_manana  \n",
        "1 2 0\n",
        "-1 2 0\n",
        "c @label ruido_fuera\n",
        "3 4 0\n",
        "c @label   turno_tarde\n",
        "1 -2 0\n",
        "-1 -2 0\n",
        "c @label mas_ruido\n",
        "-3 5 0\n",
    );
    let cnf_path = scratch.file("labeled.cnf", cnf_text);
    let cnf_out = motor(&["solve", &cnf_path, "--no-verify", "--core", "--json"]);
    assert_eq!(cnf_out.status.code(), Some(20), "{}", text(&cnf_out).1);
    let cnf_line = text(&cnf_out).0;
    assert!(cnf_line.contains("\"schema\":1"), "{cnf_line}");
    assert!(cnf_line.contains("\"core\":[2,3,5,6]"), "{cnf_line}");
    assert!(cnf_line.contains("\"core_labels\":[\"turno_manana\",\"turno_tarde\"]"), "{cnf_line}");
    assert!(cnf_line.contains("\"core_minimal\":true"), "{cnf_line}");

    // 2. CNF UNSAT sin etiquetas -> core_labels: null y core_minimal: true.
    let unlabeled_path = scratch.file("unlabeled.cnf", UNSAT);
    let unlabeled_out = motor(&["solve", &unlabeled_path, "--no-verify", "--core", "--json"]);
    assert_eq!(unlabeled_out.status.code(), Some(20));
    let unl_line = text(&unlabeled_out).0;
    assert!(unl_line.contains("\"core_labels\":null"), "{unl_line}");
    assert!(unl_line.contains("\"core_minimal\":true"), "{unl_line}");

    // 3. OPB con restriccion previa sin etiqueta + `* @label` persistente + igualdad `=` en el nucleo.
    let opb_text = concat!(
        "+1 x4 +1 x5 >= 1 ;\n",
        "* @label   cupo_exacto  \n",
        "+1 x1 +1 x2 = 1 ;\n",
        "* @label ruido_opb\n",
        "+1 x3 +1 x4 >= 1 ;\n",
        "* @label demanda_min\n",
        "+1 x1 +1 x2 >= 2 ;\n",
        "+1 x5 >= 1 ;\n",
    );
    let opb_path = scratch.file("labeled.opb", opb_text);
    let opb_out = motor(&["solve", &opb_path, "--no-verify", "--core", "--json"]);
    assert_eq!(opb_out.status.code(), Some(20), "{}", text(&opb_out).1);
    let opb_line = text(&opb_out).0;
    assert!(opb_line.contains("\"schema\":1"), "{opb_line}");
    assert!(opb_line.contains("\"core\":[3,5]"), "{opb_line}");
    assert!(opb_line.contains("\"core_labels\":[\"cupo_exacto\",\"demanda_min\"]"), "{opb_line}");
    assert!(opb_line.contains("\"core_minimal\":true"), "{opb_line}");
}

#[test]
#[ignore = "requiere veripb"]
fn labeled_unsat_core_remains_certified_by_veripb_for_cnf_and_opb() {
    let scratch = Scratch::new("b2_veripb");

    let cnf_path = scratch.file(
        "v.cnf",
        concat!(
            "p cnf 3 5\n",
            "c @label regla_uno\n",
            "1 2 0\n",
            "-1 2 0\n",
            "c @label regla_dos\n",
            "1 -2 0\n",
            "-1 -2 0\n",
            "c @label extra\n",
            "3 0\n",
        ),
    );
    let cnf_out = motor(&["solve", &cnf_path, "--core", "--json"]);
    assert_eq!(cnf_out.status.code(), Some(20), "{}", text(&cnf_out).1);
    let cnf_line = text(&cnf_out).0;
    assert!(cnf_line.contains("\"proof_checked\":true"), "{cnf_line}");
    assert!(cnf_line.contains("\"core_labels\":[\"regla_uno\",\"regla_dos\"]"), "{cnf_line}");
    assert!(cnf_line.contains("\"core_minimal\":true"), "{cnf_line}");

    let opb_path = scratch.file(
        "v.opb",
        concat!(
            "* @label techo\n",
            "+1 x1 +1 x2 <= 1 ;\n",
            "* @label relleno\n",
            "+1 x3 >= 1 ;\n",
            "* @label suelo\n",
            "+1 x1 +1 x2 >= 2 ;\n",
        ),
    );
    let opb_out = motor(&["solve", &opb_path, "--core", "--json"]);
    assert_eq!(opb_out.status.code(), Some(20), "{}", text(&opb_out).1);
    let opb_line = text(&opb_out).0;
    assert!(opb_line.contains("\"proof_checked\":true"), "{opb_line}");
    assert!(opb_line.contains("\"core_labels\":[\"techo\",\"suelo\"]"), "{opb_line}");
    assert!(opb_line.contains("\"core_minimal\":true"), "{opb_line}");
}

#[test]
fn wbo_soft_constraints_optimum_cost_soft_violated_and_check_consistency() {
    let scratch = Scratch::new("b3_wbo");

    // 1. WBO con objetivo `min:`, cabecera `soft: 20 ;` (tope estricto cost < 20), duras (`>=`, `=`), blandas `[peso]` y `* @label`.
    let wbo_text = concat!(
        "* WBO completo con objetivo base, cabecera soft: y etiquetas\n",
        "min: +2 x1 +1 x2 ;\n",
        "soft: 20 ;\n",
        "[5] +1 ~x1 >= 1 ;\n",
        "* @label cobertura_dura\n",
        "+1 x1 +1 x2 >= 1 ;\n",
        "+1 x3 = 1 ;\n",
        "* @label pref_barata\n",
        "[3] +1 ~x2 >= 1 ;\n",
        "* @label pref_default\n",
        "[6] +1 x1 +1 x2 >= 2 ;\n",
        "* @label pref_eq\n",
        "[4] +1 x2 +1 x3 = 1 ;\n",
    );
    let wbo_path = scratch.file("plan.wbo", wbo_text);
    let wbo_model = scratch.path("plan.modelo");
    let solve_out = motor(&["solve", &wbo_path, "--no-verify", "--model", &wbo_model, "--json"]);
    let (stdout, stderr) = text(&solve_out);
    assert_eq!(solve_out.status.code(), Some(30), "{stdout}\n{stderr}");
    assert!(stdout.contains("\"schema\":1"), "{stdout}");
    assert!(stdout.contains("\"status\":\"OPTIMUM\""), "{stdout}");
    assert!(stdout.contains("\"model\":[1,-2,3]"), "aux vars no deben filtrarse al modelo: {stdout}");
    assert!(stdout.contains("\"cost\":13"), "{stdout}");
    assert!(stdout.contains("\"lower_bound\":13"), "{stdout}");
    let expected_soft = "[{\"index\":1,\"weight\":5,\"label\":null},{\"index\":3,\"weight\":6,\"label\":\"pref_default\"}]";
    assert!(stdout.contains(&format!("\"soft_violated\":{expected_soft}")), "{stdout}");

    // Consistencia con `motor check` sobre el modelo optimo generado.
    let chk_ok = motor(&["check", &wbo_path, &wbo_model, "--json"]);
    let (chk_out, chk_err) = text(&chk_ok);
    assert_eq!(chk_ok.status.code(), Some(0), "{chk_out}\n{chk_err}");
    assert_eq!(
        chk_out.trim(),
        format!("{{\"schema\":1,\"ok\":true,\"cost\":13,\"violated\":[],\"violated_total\":0,\"soft_violated\":{expected_soft},\"warnings\":[]}}")
    );

    // Modelo que incumple una restriccion dura -> `check` devuelve rc=1, ok=false, pero coste con penalizaciones blandas.
    let bad_model = scratch.file("bad.modelo", "v -x1 -x2 x3\n");
    let chk_bad = motor(&["check", &wbo_path, &bad_model, "--json"]);
    let (bad_out, bad_err) = text(&chk_bad);
    assert_eq!(chk_bad.status.code(), Some(1), "{bad_out}\n{bad_err}");
    assert_eq!(
        bad_out.trim(),
        concat!(
            "{\"schema\":1,\"ok\":false,\"cost\":6,\"violated\":[",
            "{\"index\":1,\"label\":\"cobertura_dura\",\"value\":0,\"op\":\">=\",\"bound\":1}",
            "],\"violated_total\":1,\"soft_violated\":[",
            "{\"index\":3,\"weight\":6,\"label\":\"pref_default\"}",
            "],\"warnings\":[]}"
        )
    );

    // 2. WBO sin `min:` en el que todas las blandas se satisfacen -> cost:0, soft_violated:[].
    let zero_wbo = scratch.file(
        "cero.opb",
        concat!(
            "soft: ;\n",
            "+1 x1 +1 x2 >= 1 ;\n",
            "* @label sin_violar\n",
            "[7] +1 x1 >= 1 ;\n",
        ),
    );
    let zero_model = scratch.path("cero.modelo");
    let zero_out = motor(&["solve", &zero_wbo, "--no-verify", "--model", &zero_model, "--json"]);
    let zero_line = text(&zero_out).0;
    assert_eq!(zero_out.status.code(), Some(30), "{zero_line}");
    assert!(zero_line.contains("\"cost\":0"), "{zero_line}");
    assert!(zero_line.contains("\"lower_bound\":0"), "{zero_line}");
    assert!(zero_line.contains("\"soft_violated\":[]"), "{zero_line}");
    let chk_zero = motor(&["check", &zero_wbo, &zero_model, "--json"]);
    assert_eq!(chk_zero.status.code(), Some(0));
    assert_eq!(
        text(&chk_zero).0.trim(),
        "{\"schema\":1,\"ok\":true,\"cost\":0,\"violated\":[],\"violated_total\":0,\"soft_violated\":[],\"warnings\":[]}"
    );

    // 3. WBO con restricciones duras contradictorias pese a tener reglas blandas -> rc=20 y `--core` en las duras.
    let unsat_wbo = scratch.file(
        "unsat.wbo",
        concat!(
            "* @label techo_duro\n",
            "+1 x1 +1 x2 <= 1 ;\n",
            "* @label relleno_duro\n",
            "+1 x3 >= 1 ;\n",
            "* @label suelo_duro\n",
            "+1 x1 +1 x2 >= 2 ;\n",
            "* @label blanda_irrel\n",
            "[10] +1 ~x3 >= 1 ;\n",
        ),
    );
    let unsat_out = motor(&["solve", &unsat_wbo, "--no-verify", "--core", "--json"]);
    let (unsat_line, unsat_err) = text(&unsat_out);
    assert_eq!(unsat_out.status.code(), Some(20), "{unsat_line}\n{unsat_err}");
    assert!(unsat_line.contains("\"status\":\"UNSAT\""), "{unsat_line}");
    assert!(unsat_line.contains("\"soft_violated\":null"), "{unsat_line}");
    assert!(unsat_line.contains("\"core\":[1,3]"), "{unsat_line}");
    assert!(unsat_line.contains("\"core_labels\":[\"techo_duro\",\"suelo_duro\"]"), "{unsat_line}");
    assert!(unsat_line.contains("\"core_minimal\":true"), "{unsat_line}");
}

#[test]
fn wcnf_maxsat2022_and_legacy_optimum_unsat_core_and_check() {
    let scratch = Scratch::new("b3_wcnf");

    // 1. WCNF estilo MaxSAT 2022 (sin cabecera `p wcnf`, `h ... 0` y `<peso> ... 0`) con `c @label`.
    let wcnf_text = concat!(
        "c MaxSAT 2022 sin cabecera p wcnf\n",
        "h 1 2 0\n",
        "h -1 -2 0\n",
        "4 -1 0\n",
        "c @label costo_x2\n",
        "9 -2 0\n",
        "c @label extra_x3\n",
        "2 3 0\n",
        "5 -3 0\n",
    );
    let wcnf_path = scratch.file("maxsat2022.wcnf", wcnf_text);
    let wcnf_model = scratch.path("maxsat2022.modelo");
    let out = motor(&["solve", &wcnf_path, "--no-verify", "--model", &wcnf_model, "--json"]);
    let (stdout, stderr) = text(&out);
    assert_eq!(out.status.code(), Some(30), "{stdout}\n{stderr}");
    assert!(stdout.contains("\"schema\":1"), "{stdout}");
    assert!(stdout.contains("\"status\":\"OPTIMUM\""), "{stdout}");
    assert!(stdout.contains("\"model\":[1,-2,-3]"), "{stdout}");
    assert!(stdout.contains("\"cost\":6"), "{stdout}");
    assert!(stdout.contains("\"lower_bound\":6"), "{stdout}");
    let expected_soft = "[{\"index\":1,\"weight\":4,\"label\":null},{\"index\":3,\"weight\":2,\"label\":\"extra_x3\"}]";
    assert!(stdout.contains(&format!("\"soft_violated\":{expected_soft}")), "{stdout}");

    // El modelo escrito para .wcnf usa formato DIMACS `v ... 0`.
    let model_text = std::fs::read_to_string(&wcnf_model).unwrap();
    assert_eq!(model_text.trim(), "v 1 -2 -3 0");

    // `motor check` coincide exactamente en coste y soft_violated.
    let chk_ok = motor(&["check", &wcnf_path, &wcnf_model, "--json"]);
    let (chk_out, chk_err) = text(&chk_ok);
    assert_eq!(chk_ok.status.code(), Some(0), "{chk_out}\n{chk_err}");
    assert_eq!(
        chk_out.trim(),
        format!("{{\"schema\":1,\"ok\":true,\"cost\":6,\"violated\":[],\"violated_total\":0,\"soft_violated\":{expected_soft},\"warnings\":[]}}")
    );

    // Modelo que viola una clausula dura en WCNF -> rc=1, ok=false, coste blando sigue calculado.
    let bad_wcnf_model = scratch.file("bad_wcnf.modelo", "v 1 2 -3 0\n");
    let chk_bad = motor(&["check", &wcnf_path, &bad_wcnf_model, "--json"]);
    let (bad_out, bad_err) = text(&chk_bad);
    assert_eq!(chk_bad.status.code(), Some(1), "{bad_out}\n{bad_err}");
    assert!(bad_out.contains("\"ok\":false"), "{bad_out}");
    assert!(bad_out.contains("\"cost\":15"), "{bad_out}");
    assert!(bad_out.contains("\"violated_total\":1"), "{bad_out}");

    // 2. WCNF clasico `p wcnf <vars> <clauses> <top>` auto-detectado incluso con extension `.cnf`.
    let legacy_path = scratch.file(
        "legacy_wcnf.cnf",
        concat!(
            "p wcnf 2 4 100\n",
            "100 1 2 0\n",
            "c @label pref_neg1\n",
            "3 -1 0\n",
            "c @label pref_neg2\n",
            "7 -2 0\n",
            "100 -1 -2 0\n",
        ),
    );
    let legacy_out = motor(&["solve", &legacy_path, "--no-verify", "--json"]);
    let legacy_line = text(&legacy_out).0;
    assert_eq!(legacy_out.status.code(), Some(30), "{legacy_line}");
    assert!(legacy_line.contains("\"cost\":3"), "{legacy_line}");
    assert!(legacy_line.contains("\"lower_bound\":3"), "{legacy_line}");
    assert!(
        legacy_line.contains("\"soft_violated\":[{\"index\":1,\"weight\":3,\"label\":\"pref_neg1\"}]"),
        "{legacy_line}"
    );

    // 3. WCNF con clausulas duras contradictorias -> rc=20 y `--core` solo sobre duras.
    let unsat_wcnf = scratch.file(
        "unsat.wcnf",
        concat!(
            "c @label dura_a\n",
            "h 1 0\n",
            "c @label ruido_duro\n",
            "h 2 3 0\n",
            "c @label dura_b\n",
            "h -1 0\n",
            "c @label blanda_ignorable\n",
            "50 -2 0\n",
        ),
    );
    let unsat_out = motor(&["solve", &unsat_wcnf, "--no-verify", "--core", "--json"]);
    let (unsat_line, unsat_err) = text(&unsat_out);
    assert_eq!(unsat_out.status.code(), Some(20), "{unsat_line}\n{unsat_err}");
    assert!(unsat_line.contains("\"status\":\"UNSAT\""), "{unsat_line}");
    assert!(unsat_line.contains("\"soft_violated\":null"), "{unsat_line}");
    assert!(unsat_line.contains("\"core\":[1,3]"), "{unsat_line}");
    assert!(unsat_line.contains("\"core_labels\":[\"dura_a\",\"dura_b\"]"), "{unsat_line}");
    assert!(unsat_line.contains("\"core_minimal\":true"), "{unsat_line}");
}

#[test]
#[ignore = "requiere veripb"]
fn wbo_and_wcnf_optimum_and_unsat_are_certified_by_veripb() {
    let scratch = Scratch::new("b3_veripb");

    // 1. WBO optimo certificado por VeriPB con tope admisible `soft: 11 ;` (coste optimo 10 < 11).
    let wbo_opt = scratch.file(
        "opt.wbo",
        concat!(
            "min: +2 x1 +1 x2 ;\n",
            "soft: 11 ;\n",
            "[5] +1 ~x1 >= 1 ;\n",
            "+1 x1 +1 x2 >= 1 ;\n",
            "+1 x3 = 1 ;\n",
            "* @label pref_barata\n",
            "[3] +1 ~x2 >= 1 ;\n",
            "* @label pref_default\n",
            "[6] +1 x1 +1 x2 >= 2 ;\n",
        ),
    );
    let out_wbo = motor(&["solve", &wbo_opt, "--json"]);
    let (wbo_line, wbo_err) = text(&out_wbo);
    assert_eq!(out_wbo.status.code(), Some(30), "{wbo_line}\n{wbo_err}");
    assert!(wbo_line.contains("\"proof_checked\":true"), "{wbo_line}");
    assert!(wbo_line.contains("\"cost\":10"), "{wbo_line}");
    assert!(wbo_line.contains("\"lower_bound\":10"), "{wbo_line}");

    // 1b. Mismo WBO con tope `soft: 10 ;` (ninguna solucion tiene coste < 10) -> UNSAT certificado por VeriPB.
    let wbo_unsat_top = scratch.file(
        "unsat_top.wbo",
        concat!(
            "min: +2 x1 +1 x2 ;\n",
            "soft: 10 ;\n",
            "[5] +1 ~x1 >= 1 ;\n",
            "+1 x1 +1 x2 >= 1 ;\n",
            "+1 x3 = 1 ;\n",
            "[3] +1 ~x2 >= 1 ;\n",
            "[6] +1 x1 +1 x2 >= 2 ;\n",
        ),
    );
    let out_wbo_top = motor(&["solve", &wbo_unsat_top, "--json"]);
    let (top_line, top_err) = text(&out_wbo_top);
    assert_eq!(out_wbo_top.status.code(), Some(20), "{top_line}\n{top_err}");
    assert!(top_line.contains("\"status\":\"UNSAT\""), "{top_line}");
    assert!(top_line.contains("\"proof_checked\":true"), "{top_line}");

    // 2. WCNF MaxSAT 2022 optimo certificado por VeriPB.
    let wcnf_opt = scratch.file(
        "opt.wcnf",
        concat!(
            "h 1 2 0\n",
            "h -1 -2 0\n",
            "4 -1 0\n",
            "c @label costo_x2\n",
            "9 -2 0\n",
            "c @label extra_x3\n",
            "2 3 0\n",
            "5 -3 0\n",
        ),
    );
    let out_wcnf = motor(&["solve", &wcnf_opt, "--json"]);
    let (wcnf_line, wcnf_err) = text(&out_wcnf);
    assert_eq!(out_wcnf.status.code(), Some(30), "{wcnf_line}\n{wcnf_err}");
    assert!(wcnf_line.contains("\"proof_checked\":true"), "{wcnf_line}");
    assert!(wcnf_line.contains("\"cost\":6"), "{wcnf_line}");
    assert!(
        wcnf_line.contains("\"soft_violated\":[{\"index\":1,\"weight\":4,\"label\":null},{\"index\":3,\"weight\":2,\"label\":\"extra_x3\"}]"),
        "{wcnf_line}"
    );

    // 3. WCNF UNSAT en duras certificado por VeriPB con `--core`.
    let wcnf_unsat = scratch.file(
        "unsat.wcnf",
        concat!(
            "c @label dura_1\n",
            "h 1 0\n",
            "c @label dura_2\n",
            "h -1 0\n",
            "c @label blanda\n",
            "10 2 0\n",
        ),
    );
    let out_unsat = motor(&["solve", &wcnf_unsat, "--core", "--json"]);
    let (unsat_line, unsat_err) = text(&out_unsat);
    assert_eq!(out_unsat.status.code(), Some(20), "{unsat_line}\n{unsat_err}");
    assert!(unsat_line.contains("\"proof_checked\":true"), "{unsat_line}");
    assert!(unsat_line.contains("\"core_labels\":[\"dura_1\",\"dura_2\"]"), "{unsat_line}");
    assert!(unsat_line.contains("\"core_minimal\":true"), "{unsat_line}");
}

#[test]
fn cli_hint_guides_cnf_opb_wbo_and_handles_infeasible_and_bad_hints() {
    let scratch = Scratch::new("b4_hint");

    // 1. CNF simetrica con multiples soluciones: hint parcial (DIMACS y PB) orienta sin bloquear.
    let cnf_path = scratch.file(
        "sym.cnf",
        "p cnf 4 4\n1 2 0\n-1 -2 0\n3 4 0\n-3 -4 0\n",
    );
    let hint_dimacs = scratch.file(
        "h1.modelo",
        "c comentario\ns SATISFIABLE\no 42\nv -1 3 999 0\n",
    );
    let out1 = motor(&["solve", &cnf_path, "--no-verify", "--hint", &hint_dimacs, "--json"]);
    let (line1, err1) = text(&out1);
    assert_eq!(out1.status.code(), Some(10), "{line1}\n{err1}");
    assert!(line1.contains("\"model\":[-1,2,3,-4]"), "{line1}");

    let hint_pb = scratch.file("h2.modelo", "* pb style\nv +x1 ~x3 x500\n");
    let out2 = motor(&["solve", &cnf_path, "--no-verify", "--hint", &hint_pb, "--json"]);
    let (line2, err2) = text(&out2);
    assert_eq!(out2.status.code(), Some(10), "{line2}\n{err2}");
    assert!(line2.contains("\"model\":[1,-2,-3,4]"), "{line2}");

    // Hint infactible en CNF satisfacible -> no bloquea soluciones validas.
    let hint_bad_cnf = scratch.file("h_infeas.modelo", "v 1 2 3 4 0\n");
    let out3 = motor(&["solve", &cnf_path, "--no-verify", "--hint", &hint_bad_cnf, "--json"]);
    let (line3, err3) = text(&out3);
    assert_eq!(out3.status.code(), Some(10), "{line3}\n{err3}");
    assert!(line3.contains("\"model_checked\":true"), "{line3}");

    // 2. WBO con `--hint` factible suboptimo -> resuelve al optimo exacto manteniendo soft_violated.
    let wbo_path = scratch.file(
        "opt.wbo",
        concat!(
            "min: +2 x1 +1 x2 ;\n",
            "soft: 20 ;\n",
            "[5] +1 ~x1 >= 1 ;\n",
            "+1 x1 +1 x2 >= 1 ;\n",
            "+1 x3 = 1 ;\n",
            "* @label pref_barata\n",
            "[3] +1 ~x2 >= 1 ;\n",
            "* @label pref_default\n",
            "[6] +1 x1 +1 x2 >= 2 ;\n",
        ),
    );
    let wbo_hint = scratch.file("wbo_hint.modelo", "v x1 -x2 x3 +x999\n");
    let out_wbo = motor(&["solve", &wbo_path, "--no-verify", "--hint", &wbo_hint, "--json"]);
    let (wbo_line, wbo_err) = text(&out_wbo);
    assert_eq!(out_wbo.status.code(), Some(30), "{wbo_line}\n{wbo_err}");
    assert!(wbo_line.contains("\"cost\":10"), "{wbo_line}");
    assert!(wbo_line.contains("\"model\":[-1,2,3]"), "{wbo_line}");
    assert!(
        wbo_line.contains("\"soft_violated\":[{\"index\":2,\"weight\":3,\"label\":\"pref_barata\"},{\"index\":3,\"weight\":6,\"label\":\"pref_default\"}]"),
        "{wbo_line}"
    );

    // 3. Hint inexistente, malformado o contradictorio -> error de entrada limpio (rc = 1, JSON ERROR).
    let missing_hint = scratch.path("no_existe.modelo");
    let malformed_hint = scratch.file("malo.modelo", "v x1 basura 0\n");
    let contra_hint = scratch.file("contra.modelo", "v x2 ~x2\n");
    for bad in [&missing_hint, &malformed_hint, &contra_hint] {
        let out = motor(&["solve", &cnf_path, "--no-verify", "--hint", bad, "--json"]);
        let (stdout, stderr) = text(&out);
        assert_eq!(out.status.code(), Some(1), "{bad}: {stdout}\n{stderr}");
        assert!(stdout.contains("\"status\":\"ERROR\""), "{bad}: {stdout}");
    }
}

#[test]
#[ignore = "requiere veripb"]
fn cli_hint_on_unsat_and_opb_wbo_wcnf_remains_certified_by_veripb() {
    let scratch = Scratch::new("b4_veripb");

    // 1. CNF UNSAT con hint infactible -> sigue devolviendo rc=20 y prueba VeriPB valida.
    let cnf_unsat = scratch.file("unsat.cnf", UNSAT);
    let cnf_hint = scratch.file("unsat_h.modelo", "v 1 -2 0\n");
    let out_cnf = motor(&["solve", &cnf_unsat, "--hint", &cnf_hint, "--json"]);
    let (cnf_line, cnf_err) = text(&out_cnf);
    assert_eq!(out_cnf.status.code(), Some(20), "{cnf_line}\n{cnf_err}");
    assert!(cnf_line.contains("\"proof_checked\":true"), "{cnf_line}");

    // 2. OPB UNSAT con hint infactible -> rc=20 y prueba VeriPB valida.
    let opb_unsat = scratch.file(
        "unsat.opb",
        "+1 x1 +1 x2 <= 1 ;\n+1 x1 +1 x2 >= 2 ;\n",
    );
    let opb_hint_bad = scratch.file("opb_bad_h.modelo", "v x1 x2\n");
    let out_opb_unsat = motor(&["solve", &opb_unsat, "--hint", &opb_hint_bad, "--json"]);
    let (opb_u_line, opb_u_err) = text(&out_opb_unsat);
    assert_eq!(out_opb_unsat.status.code(), Some(20), "{opb_u_line}\n{opb_u_err}");
    assert!(opb_u_line.contains("\"proof_checked\":true"), "{opb_u_line}");

    // 3. OPB optimo con hint factible ya optimo y con hint factible suboptimo -> ambos `soli` pasan VeriPB.
    let opb_opt = scratch.file(
        "opt.opb",
        "min: +5 x1 +2 x2 +3 x3 ;\n+1 x1 +1 x2 >= 1 ;\n+1 x2 +1 x3 >= 1 ;\n",
    );
    for (name, content) in [("subopt.modelo", "v x1 -x2 x3\n"), ("exact.modelo", "v -x1 x2 -x3\n")] {
        let hp = scratch.file(name, content);
        let out = motor(&["solve", &opb_opt, "--hint", &hp, "--json"]);
        let (line, err) = text(&out);
        assert_eq!(out.status.code(), Some(30), "{name}: {line}\n{err}");
        assert!(line.contains("\"proof_checked\":true"), "{name}: {line}");
        assert!(line.contains("\"cost\":2"), "{name}: {line}");
    }

    // 4. WBO y WCNF con hint factible -> `soli` certificado por VeriPB (`proof_checked: true`).
    let wbo_opt = scratch.file(
        "opt.wbo",
        concat!(
            "min: +2 x1 +1 x2 ;\n",
            "soft: 20 ;\n",
            "[5] +1 ~x1 >= 1 ;\n",
            "+1 x1 +1 x2 >= 1 ;\n",
            "+1 x3 = 1 ;\n",
            "[3] +1 ~x2 >= 1 ;\n",
            "[6] +1 x1 +1 x2 >= 2 ;\n",
        ),
    );
    let wbo_h = scratch.file("wbo_h.modelo", "v -x1 x2 x3\n");
    let out_wbo = motor(&["solve", &wbo_opt, "--hint", &wbo_h, "--json"]);
    let (wbo_line, wbo_err) = text(&out_wbo);
    assert_eq!(out_wbo.status.code(), Some(30), "{wbo_line}\n{wbo_err}");
    assert!(wbo_line.contains("\"proof_checked\":true"), "{wbo_line}");
    assert!(wbo_line.contains("\"cost\":10"), "{wbo_line}");

    let wcnf_opt = scratch.file(
        "opt.wcnf",
        "h 1 2 0\nh -1 -2 0\n4 -1 0\n9 -2 0\n2 3 0\n5 -3 0\n",
    );
    let wcnf_h = scratch.file("wcnf_h.modelo", "v -1 2 3 0\n");
    let out_wcnf = motor(&["solve", &wcnf_opt, "--hint", &wcnf_h, "--json"]);
    let (wcnf_line, wcnf_err) = text(&out_wcnf);
    assert_eq!(out_wcnf.status.code(), Some(30), "{wcnf_line}\n{wcnf_err}");
    assert!(wcnf_line.contains("\"proof_checked\":true"), "{wcnf_line}");
    assert!(wcnf_line.contains("\"cost\":6"), "{wcnf_line}");
}

#[test]
fn b7_actionable_cnf_hint_and_check_errors_report_line_cause_suggestion_and_schema() {
    let scratch = Scratch::new("b7_errors");

    // 1. Errores de sintaxis CNF en `solve --json`: rc=1, `"schema":1`, linea, fallo y Sugerencia.
    let cnf_cases = [
        (
            "bad_lit.cnf",
            "c comentario\np cnf 2 1\n1 foo 0\n",
            &["linea 3", "clausula #1", "foo", "Sugerencia:"][..],
        ),
        (
            "pb_in_cnf.cnf",
            "p cnf 2 1\n+1 x1 >= 1 ;\n",
            &["linea 2", "x1", ".opb", "Sugerencia:"][..],
        ),
        (
            "missing_zero.cnf",
            "p cnf 3 2\n1 -2 0\n2 3\n",
            &["linea 3", "clausula #2", "no termina en '0'", "Sugerencia:", "2 3 0"][..],
        ),
        (
            "bad_header_fmt.cnf",
            "p sat 2 1\n1 2 0\n",
            &["linea 1", "cabecera", "p sat", "p cnf", "Sugerencia:"][..],
        ),
        (
            "bad_header_vars.cnf",
            "p cnf abc 1\n1 0\n",
            &["linea 1", "cabecera", "abc", "Sugerencia:"][..],
        ),
        (
            "header_var_exceeded.cnf",
            "p cnf 2 1\n1 5 0\n",
            &["linea 2", "clausula #1", "5", "p cnf 5 1", "Sugerencia:"][..],
        ),
    ];
    for (name, content, needles) in cnf_cases {
        let path = scratch.file(name, content);
        let out = motor(&["solve", &path, "--no-verify", "--json"]);
        let (stdout, stderr) = text(&out);
        assert_eq!(out.status.code(), Some(1), "{name}: stdout={stdout} stderr={stderr}");
        let line = stdout.trim();
        assert!(line.starts_with("{\"status\":\"ERROR\",\"error\":\""), "{name}: {line}");
        assert!(line.contains("\"schema\":1"), "{name}: {line}");
        for needle in needles {
            assert!(line.contains(needle), "{name}: faltaba '{needle}' en {line}");
        }
    }

    // 2. Archivo inexistente y hint invalido/contradictorio en `solve --json` -> rc=1, schema=1, Sugerencia.
    let valid_cnf = scratch.file("ok.cnf", SAT);
    let missing_file = scratch.path("no_existe.cnf");
    let miss_out = motor(&["solve", &missing_file, "--no-verify", "--json"]);
    assert_eq!(miss_out.status.code(), Some(1));
    let miss_line = text(&miss_out).0;
    assert!(miss_line.contains("\"schema\":1"), "{miss_line}");
    assert!(miss_line.contains("no se encontro el archivo") && miss_line.contains("Sugerencia:"), "{miss_line}");

    let bad_hint = scratch.file("bad_hint.modelo", "v 1 0\nv x2 ~x2\n");
    let hint_out = motor(&["solve", &valid_cnf, "--no-verify", "--hint", &bad_hint, "--json"]);
    assert_eq!(hint_out.status.code(), Some(1));
    let hint_line = text(&hint_out).0;
    assert!(hint_line.contains("\"schema\":1"), "{hint_line}");
    assert!(hint_line.contains("linea 2") && hint_line.contains("x2") && hint_line.contains("Sugerencia:"), "{hint_line}");

    // 3. `motor check --json` ante CNF malformado / modelo malformado / falta de archivo -> rc=2, schema=1, Sugerencia.
    let bad_cnf = scratch.file("check_bad.cnf", "p cnf 2 1\n1 -2\n");
    let ok_model = scratch.file("ok.modelo", "v 1 -2 0\n");
    let chk_bad_cnf = motor(&["check", &bad_cnf, &ok_model, "--json"]);
    assert_eq!(chk_bad_cnf.status.code(), Some(2));
    let chk_line = text(&chk_bad_cnf).0;
    assert!(chk_line.contains("\"schema\":1") && chk_line.contains("\"status\":\"ERROR\""), "{chk_line}");
    assert!(chk_line.contains("linea 2") && chk_line.contains("no termina en '0'") && chk_line.contains("Sugerencia:"), "{chk_line}");

    let bad_model = scratch.file("bad.modelo", "c comentario\nv 1 basura 0\n");
    let chk_bad_mod = motor(&["check", &valid_cnf, &bad_model, "--json"]);
    assert_eq!(chk_bad_mod.status.code(), Some(2));
    let mod_line = text(&chk_bad_mod).0;
    assert!(mod_line.contains("\"schema\":1") && mod_line.contains("\"status\":\"ERROR\""), "{mod_line}");
    assert!(mod_line.contains("linea 2") && mod_line.contains("basura") && mod_line.contains("Sugerencia:"), "{mod_line}");
}

#[test]
fn b7_warnings_array_in_solve_and_check_json_preserves_verdicts_and_exit_codes() {
    let scratch = Scratch::new("b7_warnings");

    // 1. CNF SAT con variables declaradas sin usar, desajuste de clausulas y clausula tautologica:
    //    conserva rc=10 (SAT) y emite `"warnings":[...]` tanto en `solve --json` como en `check --json`.
    let cnf_warn = scratch.file(
        "warn_sat.cnf",
        "p cnf 4 5\n1 2 0\n1 -1 2 0\n-1 2 0\n",
    );
    let cnf_model = scratch.path("warn_sat.modelo");
    let solve_cnf = motor(&["solve", &cnf_warn, "--no-verify", "--model", &cnf_model, "--json"]);
    let (stdout, stderr) = text(&solve_cnf);
    assert_eq!(solve_cnf.status.code(), Some(10), "{stdout}\n{stderr}");
    assert!(stdout.contains("\"schema\":1"), "{stdout}");
    assert!(stdout.contains("\"status\":\"SAT\""), "{stdout}");
    assert!(stdout.contains("\"warnings\":["), "{stdout}");
    assert!(stdout.contains("\"code\":\"tautological_clause\",\"line\":3"), "{stdout}");
    assert!(stdout.contains("\"code\":\"unused_variable\",\"line\":1"), "{stdout}");
    assert!(stdout.contains("3, 4"), "{stdout}");
    assert!(stdout.contains("\"code\":\"clause_count_mismatch\",\"line\":1"), "{stdout}");

    let chk_cnf = motor(&["check", &cnf_warn, &cnf_model, "--json"]);
    let (chk_out, chk_err) = text(&chk_cnf);
    assert_eq!(chk_cnf.status.code(), Some(0), "{chk_out}\n{chk_err}");
    assert!(chk_out.contains("\"schema\":1") && chk_out.contains("\"ok\":true"), "{chk_out}");
    assert!(chk_out.contains("\"code\":\"unused_variable\",\"line\":1"), "{chk_out}");
    assert!(chk_out.contains("\"code\":\"tautological_clause\",\"line\":3"), "{chk_out}");
    assert!(chk_out.contains("\"code\":\"clause_count_mismatch\",\"line\":1"), "{chk_out}");

    // 2. CNF UNSAT por clausula vacia -> conserva rc=20 y reporta `empty_clause` en warnings.
    let cnf_empty = scratch.file("empty_clause.cnf", "p cnf 2 2\n1 2 0\n0\n");
    let solve_empty = motor(&["solve", &cnf_empty, "--no-verify", "--json"]);
    let empty_line = text(&solve_empty).0;
    assert_eq!(solve_empty.status.code(), Some(20), "{empty_line}");
    assert!(empty_line.contains("\"status\":\"UNSAT\""), "{empty_line}");
    assert!(empty_line.contains("\"code\":\"empty_clause\",\"line\":3"), "{empty_line}");

    // 3. OPB con `* #variable=` sin usar, coeficiente 0 y restriccion trivialmente satisfecha:
    //    conserva rc=30 (OPTIMUM), cost y lower_bound intactos y emite los warnings en solve y check.
    let opb_warn = scratch.file(
        "warn.opb",
        concat!(
            "* #variable= 4 #constraint= 2\n",
            "min: +3 x1 +0 x2 +5 x3 ;\n",
            "+1 x1 +1 x3 >= 1 ;\n",
            "+1 x1 +1 ~x1 >= 1 ;\n",
        ),
    );
    let opb_model = scratch.path("warn.modelo");
    let solve_opb = motor(&["solve", &opb_warn, "--no-verify", "--model", &opb_model, "--json"]);
    let (opb_out, opb_err) = text(&solve_opb);
    assert_eq!(solve_opb.status.code(), Some(30), "{opb_out}\n{opb_err}");
    assert!(opb_out.contains("\"schema\":1"), "{opb_out}");
    assert!(opb_out.contains("\"cost\":3") && opb_out.contains("\"lower_bound\":3"), "{opb_out}");
    assert!(opb_out.contains("\"code\":\"zero_coefficient\",\"line\":2"), "{opb_out}");
    assert!(opb_out.contains("\"code\":\"trivial_constraint\",\"line\":4"), "{opb_out}");
    assert!(opb_out.contains("\"code\":\"unused_variable\",\"line\":1"), "{opb_out}");
    assert!(opb_out.contains("x4"), "{opb_out}");

    let chk_opb = motor(&["check", &opb_warn, &opb_model, "--json"]);
    let (chk_opb_out, chk_opb_err) = text(&chk_opb);
    assert_eq!(chk_opb.status.code(), Some(0), "{chk_opb_out}\n{chk_opb_err}");
    assert!(chk_opb_out.contains("\"ok\":true") && chk_opb_out.contains("\"cost\":3"), "{chk_opb_out}");
    assert!(chk_opb_out.contains("\"code\":\"trivial_constraint\",\"line\":4"), "{chk_opb_out}");
    assert!(chk_opb_out.contains("\"code\":\"unused_variable\",\"line\":1"), "{chk_opb_out}");

    // 4. Formula limpia -> `"warnings":[]`.
    let clean_out = motor(&["solve", &scratch.file("clean.cnf", SAT), "--no-verify", "--json"]);
    assert_eq!(clean_out.status.code(), Some(10));
    assert!(text(&clean_out).0.contains("\"warnings\":[]"), "{}", text(&clean_out).0);
}

#[test]
fn b6_json_high_level_modeling_solve_check_unsat_and_errors() {
    let scratch = Scratch::new("b6_json");

    // 1. Modelo completo: bool con `count`, enteros acotados, linear, at_most/at_least/exactly,
    //    all_different, implies (bool y lineal), no_overlap, etiqueta `label`, regla blanda `weight` y objetivo `min`.
    let sched_json = r#"{
      "variables": [
        {"name": "sel", "type": "bool", "count": 4},
        {"name": "boost", "type": "bool"},
        {"name": "s1", "type": "int", "min": 0, "max": 10},
        {"name": "s2", "type": "int", "min": 0, "max": 10},
        {"name": "s3", "type": "int", "min": 0, "max": 10},
        {"name": "room", "type": "int", "min": 1, "max": 3, "count": 3}
      ],
      "constraints": [
        {"type": "exactly", "vars": ["sel_0", "sel_1", "sel_2", "sel_3"], "k": 2, "label": "dos_recursos"},
        {"type": "at_most", "vars": ["sel_0", "sel_1"], "k": 1, "label": "mutua_excl"},
        {"type": "at_least", "vars": ["sel_2", "sel_3"], "k": 1, "label": "cobertura_alta"},
        {"type": "implies", "if": "sel_3", "then": "boost", "label": "imp_boost"},
        {"type": "implies", "if": "boost", "then": {"type": "linear", "terms": [{"var": "s1", "coeff": 1}], "op": "<=", "rhs": 1}, "label": "boost_temprano"},
        {"type": "all_different", "vars": ["room_0", "room_1", "room_2"], "label": "salas_distintas"},
        {"type": "no_overlap", "tasks": [{"start": "s1", "duration": 3}, {"start": "s2", "duration": 4}, {"start": "s3", "duration": 2}], "label": "maquina_unica"},
        {"type": "linear", "terms": [{"var": "s3", "coeff": 1}, {"var": "s1", "coeff": -1}], "op": ">=", "rhs": 3, "label": "precedencia"},
        {"type": "linear", "terms": [{"var": "s2", "coeff": 1}], "op": "<=", "rhs": 0, "weight": 8, "label": "pref_s2_cero"}
      ],
      "objective": {
        "sense": "min",
        "terms": [
          {"var": "s1", "coeff": 1},
          {"var": "s2", "coeff": 1},
          {"var": "s3", "coeff": 1}
        ]
      }
    }"#;
    // Solucion optima con s2=0 (cumple blanda, sin penalizacion):
    // s2=0 (ocupa [0,4)), s1=4 (ocupa [4,7)), s3=7 (ocupa [7,9)), suma = 0+4+7 = 11.
    // Si violara s2<=0 (+8): mejor s1=0, s3=3, s2=5 -> suma 8+8 = 16 > 11.
    // Con s1=4 > 1, `boost` debe ser false y por `imp_boost` `sel_3` debe ser false;
    // asi `sel_2=true` y exactamente uno de `sel_0`/`sel_1` es true.
    let sched_path = scratch.file("sched.json", sched_json);
    let sched_sol_path = scratch.path("sched_sol.json");
    let out = motor(&["solve", &sched_path, "--no-verify", "--model", &sched_sol_path, "--json"]);
    let (stdout, stderr) = text(&out);
    assert_eq!(out.status.code(), Some(30), "{stdout}\n{stderr}");
    let line = stdout.trim();
    assert!(line.contains("\"schema\":1"), "{line}");
    assert!(line.contains("\"status\":\"OPTIMUM\""), "{line}");
    assert!(line.contains("\"cost\":11"), "{line}");
    assert!(line.contains("\"lower_bound\":11"), "{line}");
    assert!(line.contains("\"soft_violated\":[]"), "{line}");
    assert!(line.contains("\"warnings\":[]"), "{line}");
    assert!(line.contains("\"values\":{"), "{line}");
    for var_name in ["\"sel_0\":", "\"sel_1\":", "\"sel_2\":true", "\"sel_3\":false", "\"boost\":false", "\"s1\":4", "\"s2\":0", "\"s3\":7", "\"room_0\":", "\"room_1\":", "\"room_2\":"] {
        assert!(line.contains(var_name), "faltaba {var_name} en {line}");
    }

    // Comprobacion cruzada con `motor check` usando el fichero `--model` y usando la salida JSON directa de `solve`.
    let chk_model = motor(&["check", &sched_path, &sched_sol_path, "--json"]);
    let (chk_out, chk_err) = text(&chk_model);
    assert_eq!(chk_model.status.code(), Some(0), "{chk_out}\n{chk_err}");
    assert_eq!(
        chk_out.trim(),
        "{\"schema\":1,\"ok\":true,\"cost\":11,\"violated\":[],\"violated_total\":0,\"soft_violated\":[],\"warnings\":[]}"
    );

    let full_solve_json = scratch.file("solve_out.json", line);
    let chk_pipe = motor(&["check", &sched_path, &full_solve_json, "--json"]);
    assert_eq!(chk_pipe.status.code(), Some(0), "{}", text(&chk_pipe).0);
    assert!(text(&chk_pipe).0.contains("\"ok\":true") && text(&chk_pipe).0.contains("\"cost\":11"));

    // Solucion que incumple `dos_recursos` (1/2), `salas_distintas` (room_0=room_1=1), `maquina_unica` (s1=0, s2=2 solapan)
    // y ademas incumple la blanda `pref_s2_cero` (s2=2 -> +8).
    let bad_sol = scratch.file(
        "bad_sol.json",
        r#"{"sel_0":false,"sel_1":false,"sel_2":true,"sel_3":false,"boost":false,"s1":0,"s2":2,"s3":3,"room_0":1,"room_1":1,"room_2":3}"#,
    );
    let chk_bad = motor(&["check", &sched_path, &bad_sol, "--json"]);
    let (bad_out, bad_err) = text(&chk_bad);
    assert_eq!(chk_bad.status.code(), Some(1), "{bad_out}\n{bad_err}");
    assert!(bad_out.contains("\"ok\":false"), "{bad_out}");
    assert!(bad_out.contains("\"cost\":13"), "coste 0+2+3 + 8 = 13: {bad_out}");
    assert!(bad_out.contains("\"violated_total\":3"), "{bad_out}");
    assert!(bad_out.contains("\"label\":\"dos_recursos\""), "{bad_out}");
    assert!(bad_out.contains("\"label\":\"salas_distintas\""), "{bad_out}");
    assert!(bad_out.contains("\"label\":\"maquina_unica\""), "{bad_out}");
    assert!(bad_out.contains("\"soft_violated\":[{\"index\":1,\"weight\":8,\"label\":\"pref_s2_cero\"}]"), "{bad_out}");

    // 2. Objetivo `max` con variables enteras (con min != 0) y penalizacion blanda.
    let max_json = r#"{
      "variables": [
        {"name": "x", "type": "int", "min": 2, "max": 6},
        {"name": "y", "type": "int", "min": 1, "max": 5},
        {"name": "flag", "type": "bool"}
      ],
      "constraints": [
        {"type": "linear", "terms": [{"var": "x", "coeff": 1}, {"var": "y", "coeff": 1}], "op": "<=", "rhs": 9, "label": "presupuesto"},
        {"type": "implies", "if": {"var": "x", "op": ">=", "rhs": 6}, "then": "flag", "label": "activar_flag"},
        {"type": "linear", "terms": [{"var": "flag", "coeff": 1}], "op": "==", "rhs": 0, "weight": 3, "label": "penal_flag"}
      ],
      "objective": {
        "sense": "max",
        "terms": [
          {"var": "x", "coeff": 5},
          {"var": "y", "coeff": 2}
        ]
      }
    }"#;
    // Con x=6, y=3 -> flag=true (penal 3): 30 + 6 - 3 = 33.
    // Con x=5, y=4 -> flag=false (penal 0): 25 + 8 = 33. Optimo exacto = 33.
    let max_path = scratch.file("max.json", max_json);
    let max_sol = scratch.path("max_sol.json");
    let max_out = motor(&["solve", &max_path, "--no-verify", "--model", &max_sol, "--json"]);
    let (max_line, max_err) = text(&max_out);
    assert_eq!(max_out.status.code(), Some(30), "{max_line}\n{max_err}");
    assert!(max_line.contains("\"cost\":33") && max_line.contains("\"lower_bound\":33"), "{max_line}");
    let chk_max = motor(&["check", &max_path, &max_sol, "--json"]);
    assert_eq!(chk_max.status.code(), Some(0), "{}", text(&chk_max).0);
    assert!(text(&chk_max).0.contains("\"ok\":true") && text(&chk_max).0.contains("\"cost\":33"));

    // 3. UNSAT (principio del palomar en `all_different`: 4 variables en [1, 3]) + `--core` con `label`.
    let unsat_json = r#"{
      "variables": [
        {"name": "c", "type": "int", "min": 1, "max": 3, "count": 4},
        {"name": "extra", "type": "bool"}
      ],
      "constraints": [
        {"type": "at_least", "vars": ["extra"], "k": 1, "label": "ruido"},
        {"type": "all_different", "vars": ["c_0", "c_1", "c_2", "c_3"], "label": "palomar_salas"}
      ]
    }"#;
    let unsat_path = scratch.file("unsat.json", unsat_json);
    let unsat_out = motor(&["solve", &unsat_path, "--no-verify", "--core", "--json"]);
    let (unsat_line, unsat_err) = text(&unsat_out);
    assert_eq!(unsat_out.status.code(), Some(20), "{unsat_line}\n{unsat_err}");
    assert!(unsat_line.contains("\"status\":\"UNSAT\""), "{unsat_line}");
    assert!(unsat_line.contains("\"core_labels\":[\"palomar_salas\"]"), "{unsat_line}");
    assert!(unsat_line.contains("\"core_minimal\":true"), "{unsat_line}");
    assert!(!unsat_line.contains("\"values\":"), "{unsat_line}");

    // 4. JSON malformado, rangos invalidos, variables inexistentes y tipos incorrectos -> rc=1 en solve, rc=2 en check.
    let bad_cases = [
        ("malformed.json", "{ \"variables\": [ }", &["linea 1", "Sugerencia:"][..]),
        ("bad_range.json", r#"{"variables":[{"name":"x","type":"int","min":8,"max":3}],"constraints":[]}"#, &["min (8) > max (3)", "Sugerencia:"][..]),
        ("missing_var.json", r#"{"variables":[{"name":"x","type":"bool"}],"constraints":[{"type":"implies","if":"x","then":"z"}]}"#, &["'z'", "Sugerencia:"][..]),
        ("wrong_type.json", r#"{"variables":[{"name":"x","type":"int","min":0,"max":3}],"constraints":[{"type":"at_most","vars":["x"],"k":1}]}"#, &["'x'", "bool", "Sugerencia:"][..]),
    ];
    for (name, content, needles) in bad_cases {
        let p = scratch.file(name, content);
        let s_out = motor(&["solve", &p, "--no-verify", "--json"]);
        let s_line = text(&s_out).0;
        assert_eq!(s_out.status.code(), Some(1), "{name}: {s_line}");
        assert!(s_line.contains("\"schema\":1") && s_line.contains("\"status\":\"ERROR\""), "{name}: {s_line}");
        for needle in needles {
            assert!(s_line.contains(needle), "{name}: faltaba '{needle}' en {s_line}");
        }
        let c_out = motor(&["check", &p, &sched_sol_path, "--json"]);
        let c_line = text(&c_out).0;
        assert_eq!(c_out.status.code(), Some(2), "{name}: {c_line}");
        assert!(c_line.contains("\"schema\":1") && c_line.contains("\"status\":\"ERROR\""), "{name}: {c_line}");
    }
    // Solucion con valor entero fuera de dominio en `check` -> rc=2 con mensaje accionable.
    let oob_sol = scratch.file(
        "oob_sol.json",
        r#"{"x":99,"y":2,"flag":true}"#,
    );
    let chk_oob = motor(&["check", &max_path, &oob_sol, "--json"]);
    assert_eq!(chk_oob.status.code(), Some(2));
    let oob_line = text(&chk_oob).0;
    assert!(oob_line.contains("fuera de su dominio [2, 6]") && oob_line.contains("Sugerencia:"), "{oob_line}");
}

#[test]
#[ignore = "requiere veripb"]
fn b6_json_models_optimum_and_unsat_are_certified_by_veripb() {
    let scratch = Scratch::new("b6_veripb");

    // 1. Modelo JSON con objetivo `max`, `all_different`, `no_overlap` e `implies` -> OPTIMUM certificado por VeriPB.
    let opt_json = r#"{
      "variables": [
        {"name": "s1", "type": "int", "min": 0, "max": 8},
        {"name": "s2", "type": "int", "min": 0, "max": 8},
        {"name": "c", "type": "int", "min": 1, "max": 3, "count": 3},
        {"name": "b", "type": "bool"}
      ],
      "constraints": [
        {"type": "no_overlap", "tasks": [{"start": "s1", "duration": 3}, {"start": "s2", "duration": 4}], "label": "no_solape"},
        {"type": "all_different", "vars": ["c_0", "c_1", "c_2"], "label": "colores"},
        {"type": "implies", "if": "b", "then": {"type": "linear", "terms": [{"var": "s1", "coeff": 1}], "op": "<=", "rhs": 2}}
      ],
      "objective": {
        "sense": "max",
        "terms": [{"var": "s1", "coeff": 2}, {"var": "s2", "coeff": 1}, {"var": "b", "coeff": 5}]
      }
    }"#;
    let opt_path = scratch.file("opt.json", opt_json);
    let out_opt = motor(&["solve", &opt_path, "--json"]);
    let (opt_line, opt_err) = text(&out_opt);
    assert_eq!(out_opt.status.code(), Some(30), "{opt_line}\n{opt_err}");
    assert!(opt_line.contains("\"proof_checked\":true"), "{opt_line}");
    assert!(opt_line.contains("\"model_checked\":true"), "{opt_line}");
    assert!(opt_line.contains("\"values\":{"), "{opt_line}");
    // Max: con b=false, s1=8, s2=0..4 -> s1=8, s2=4 => 16 + 4 = 20;
    // con b=true, s1<=2 -> s1=2, s2=8 => 4 + 8 + 5 = 17 < 20. Optimo = 20.
    assert!(opt_line.contains("\"cost\":20") && opt_line.contains("\"lower_bound\":20"), "{opt_line}");

    // 2. Modelo JSON UNSAT (`all_different` palomar) certificado por VeriPB con `--core`.
    let unsat_json = r#"{
      "variables": [{"name": "v", "type": "int", "min": 1, "max": 3, "count": 4}],
      "constraints": [
        {"type": "all_different", "vars": ["v_0", "v_1", "v_2", "v_3"], "label": "palomar"}
      ]
    }"#;
    let unsat_path = scratch.file("unsat.json", unsat_json);
    let out_unsat = motor(&["solve", &unsat_path, "--core", "--json"]);
    let (unsat_line, unsat_err) = text(&out_unsat);
    assert_eq!(out_unsat.status.code(), Some(20), "{unsat_line}\n{unsat_err}");
    assert!(unsat_line.contains("\"proof_checked\":true"), "{unsat_line}");
    assert!(unsat_line.contains("\"core_labels\":[\"palomar\"]"), "{unsat_line}");
}

#[test]
fn wbo_soft_topcost_enforces_strict_upper_bound_in_solve_and_check() {
    let scratch = Scratch::new("wbo_soft_top");

    // Problema base con coste optimo exacto = 10 (en x1=0, x2=1, x3=1; violadas #2 peso 3 y #3 peso 6; base min: 1).
    let make_wbo = |header: &str| {
        format!(
            "min: +2 x1 +1 x2 ;\n\
             {header}\n\
             [5] +1 ~x1 >= 1 ;\n\
             +1 x1 +1 x2 >= 1 ;\n\
             +1 x3 = 1 ;\n\
             * @label pref_barata\n\
             [3] +1 ~x2 >= 1 ;\n\
             * @label pref_media\n\
             [6] +1 x1 +1 x2 >= 2 ;\n"
        )
    };

    // 1. Sin tope (`soft: ;`) y con tope estricto > 10 (`soft: 11 ;`) -> OPTIMUM con cost = 10 y check ok = true (rc 0).
    for (name, hdr) in [("no_cap.wbo", "soft: ;"), ("cap_11.wbo", "soft: 11 ;")] {
        let path = scratch.file(name, &make_wbo(hdr));
        let model_path = scratch.path(&format!("{name}.modelo"));
        let out = motor(&["solve", &path, "--no-verify", "--model", &model_path, "--json"]);
        let (line, err) = text(&out);
        assert_eq!(out.status.code(), Some(30), "{name}: {line}\n{err}");
        assert!(line.contains("\"status\":\"OPTIMUM\""), "{name}: {line}");
        assert!(line.contains("\"cost\":10") && line.contains("\"lower_bound\":10"), "{name}: {line}");
        assert!(
            line.contains("\"soft_violated\":[{\"index\":2,\"weight\":3,\"label\":\"pref_barata\"},{\"index\":3,\"weight\":6,\"label\":\"pref_media\"}]"),
            "{name}: {line}"
        );
        let chk = motor(&["check", &path, &model_path, "--json"]);
        let (chk_out, chk_err) = text(&chk);
        assert_eq!(chk.status.code(), Some(0), "{name}: {chk_out}\n{chk_err}");
        assert!(chk_out.contains("\"ok\":true") && chk_out.contains("\"cost\":10"), "{name}: {chk_out}");
    }

    // 2. Tope igual al optimo (`soft: 10 ;`) y menor al optimo (`soft: 6 ;`):
    //    `cost >= N` es inadmisible -> `solve` devuelve UNSAT (rc = 20) y `check` rechaza el modelo de coste 10 (rc = 1).
    let opt_model = scratch.file("opt_cost10.modelo", "v -x1 x2 x3\n");
    for (name, hdr, cap) in [("cap_10.wbo", "soft: 10 ;", 10), ("cap_6.wbo", "soft: 6 ;", 6)] {
        let path = scratch.file(name, &make_wbo(hdr));
        let out = motor(&["solve", &path, "--no-verify", "--core", "--json"]);
        let (line, err) = text(&out);
        assert_eq!(out.status.code(), Some(20), "{name}: esperado UNSAT (20): {line}\n{err}");
        assert!(line.contains("\"status\":\"UNSAT\""), "{name}: {line}");
        assert!(line.contains("\"core\":null"), "{name}: las duras son SAT, no debe emitir core falso: {line}");

        let chk = motor(&["check", &path, &opt_model, "--json"]);
        let (chk_out, chk_err) = text(&chk);
        assert_eq!(chk.status.code(), Some(1), "{name}: check debio rechazar cost=10 >= {cap}: {chk_out}\n{chk_err}");
        assert!(chk_out.contains("\"ok\":false") && chk_out.contains("\"cost\":10"), "{name}: {chk_out}");
        assert!(chk_out.contains("\"label\":\"soft_top\""), "{name}: {chk_out}");
        assert!(chk_out.contains(&format!("\"value\":10,\"op\":\"<\",\"bound\":{cap}")), "{name}: {chk_out}");
    }

    // 3. `soft: 0 ;` sin coste negativo posible -> UNSAT (rc = 20) y `check` rechaza modelo de coste 0 (rc = 1).
    let zero_cap = scratch.file("cap_0.wbo", "soft: 0 ;\n+1 x1 >= 1 ;\n[4] +1 x1 >= 1 ;\n");
    let out_zero = motor(&["solve", &zero_cap, "--no-verify", "--json"]);
    assert_eq!(out_zero.status.code(), Some(20), "{}", text(&out_zero).0);
    let m1 = scratch.file("m1.modelo", "v x1\n");
    let chk_zero = motor(&["check", &zero_cap, &m1, "--json"]);
    assert_eq!(chk_zero.status.code(), Some(1), "{}", text(&chk_zero).0);
    assert!(text(&chk_zero).0.contains("\"ok\":false") && text(&chk_zero).0.contains("\"bound\":0"));

    // 4. Corchetes vacios `[]` ya no toman peso de `soft: N ;` -> error de entrada accionable (rc = 1 en solve, rc = 2 en check).
    let bad_empty = scratch.file("empty_brackets.wbo", "soft: 10 ;\n[] +1 x1 >= 1 ;\n");
    let bad_s = motor(&["solve", &bad_empty, "--no-verify", "--json"]);
    assert_eq!(bad_s.status.code(), Some(1), "{}", text(&bad_s).0);
    assert!(text(&bad_s).0.contains("Sugerencia:"), "{}", text(&bad_s).0);
    let bad_c = motor(&["check", &bad_empty, &m1, "--json"]);
    assert_eq!(bad_c.status.code(), Some(2), "{}", text(&bad_c).0);
}
