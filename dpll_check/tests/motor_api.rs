// La API de solver.rs tal como la usa otro programa.
use motor_core::dimacs::Formula;
use motor_core::gen_ramsey;
use motor_core::hybrid::cdcl::{CubeVerdict, RecubeConfig};
use motor_core::hybrid::verify_model;
use motor_core::solver::{solve, solve_with, Event, Extras, Halt, Options, Problem, SolveError, Status, StopToken};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

fn unchecked() -> Options {
    Options { certify: false, ..Options::default() }
}

// Sin simetria ni paridad, el palomar no termina a tiempo.
fn pigeonhole(holes: i32) -> Problem {
    let variable = |pigeon: i32, hole: i32| pigeon * holes + hole + 1;
    let mut formula: Formula = (0..=holes).map(|pigeon| (0..holes).map(|hole| variable(pigeon, hole)).collect()).collect();
    for hole in 0..holes {
        for first in 0..=holes {
            for second in first + 1..=holes {
                formula.push(vec![-variable(first, hole), -variable(second, hole)]);
            }
        }
    }
    Problem::cnf(formula).unwrap()
}

fn hard_options() -> Options {
    Options { symmetry: false, parity: false, ..unchecked() }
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

fn random_formula(next: &mut impl FnMut(u64) -> u64, variables: u64, clauses: u64) -> Formula {
    (0..clauses).map(|_| (0..1 + next(3)).map(|_| {
        let id = 1 + next(variables) as i32;
        if next(2) == 0 { id } else { -id }
    }).collect()).collect()
}

fn satisfiable_by_brute_force(formula: &Formula, variables: u64) -> bool {
    (0..1_u32 << variables).any(|bits| formula.iter().all(|clause| clause.iter().any(|&literal| {
        (bits >> (literal.unsigned_abs() - 1) & 1 == 1) == (literal > 0)
    })))
}

#[test]
fn the_answer_matches_brute_force_in_series_and_with_the_swarm() {
    let mut next = generator(0x9E37_79B9_7F4A_7C15);
    for round in 0..300 {
        let clauses = 4 + next(24);
        let formula = random_formula(&mut next, 6, clauses);
        let expected = satisfiable_by_brute_force(&formula, 6);
        let problem = Problem::cnf(formula.clone()).unwrap();
        for workers in [None, Some(3)] {
            let solution = solve(&problem, &Options { workers, ..unchecked() }).unwrap();
            assert_eq!(solution.status, if expected { Status::Sat } else { Status::Unsat }, "{round}: {formula:?}");
            assert_eq!(solution.halt, None);
            assert!(!solution.proof_checked);
            assert_eq!(solution.model_checked, expected);
            if let Some(model) = &solution.model {
                assert!(verify_model(&formula, model), "{round}: {formula:?}");
            }
        }
    }
}

#[test]
fn bad_input_is_an_error_not_a_verdict() {
    assert!(matches!(Problem::cnf(vec![vec![1, 0]]), Err(SolveError::Input(_))));
    assert!(matches!(Problem::cnf(vec![vec![i32::MIN]]), Err(SolveError::Input(_))));
    assert!(matches!(Problem::dimacs("1 x 0"), Err(SolveError::Input(_))));
    assert!(matches!(Problem::opb("+1 x1 x2 >= 1 ;"), Err(SolveError::Input(_))));
    assert!(matches!(Problem::from_file("no-existe.cnf"), Err(SolveError::Io(_))));
    let bad = motor_core::opb::Problem {
        variables: 1, objective: None,
        constraints: vec![motor_core::opb::Constraint { terms: vec![(1, 2)], degree: 1 }],
    };
    assert!(matches!(Problem::pb(bad), Err(SolveError::Input(_))));
}

#[test]
fn a_time_limit_is_never_an_unsat_in_series_or_with_the_swarm() {
    let problem = pigeonhole(15);
    for workers in [None, Some(2)] {
        let start = Instant::now();
        let options = Options { workers, timeout: Some(Duration::from_millis(300)), ..hard_options() };
        let solution = solve(&problem, &options).unwrap();
        assert_eq!(solution.status, Status::Unknown);
        assert_eq!(solution.halt, Some(Halt::Timeout));
        assert_eq!(solution.exit_code(), 124);
        assert!(start.elapsed() < Duration::from_secs(10), "{:?}", start.elapsed());
    }
}

#[test]
fn stop_works_from_another_thread_and_the_token_can_be_reused() {
    let problem = pigeonhole(15);
    for workers in [None, Some(2)] {
        let token = StopToken::default();
        let stopper = {
            let token = token.clone();
            std::thread::spawn(move || {
                std::thread::sleep(Duration::from_millis(200));
                token.stop();
            })
        };
        let options = Options { workers, stop: Some(token.clone()), ..hard_options() };
        let solution = solve(&problem, &options).unwrap();
        stopper.join().unwrap();
        assert_eq!((solution.status, solution.halt), (Status::Unknown, Some(Halt::Cancelled)));
        token.clear();
        let easy = Problem::dimacs("p cnf 1 1\n1 0\n").unwrap();
        assert_eq!(solve(&easy, &options).unwrap().status, Status::Sat);
    }
}

#[test]
fn stopping_the_dynamic_swarm_is_not_a_failed_coverage_check() {
    let problem = pigeonhole(15);
    let options = Options { workers: Some(2), timeout: Some(Duration::from_millis(300)), ..hard_options() };
    let extras = Extras { recube: Some(RecubeConfig { max_conflicts_per_cube: 200, ..RecubeConfig::default() }), ..Extras::default() };
    let solution = solve_with(&problem, &options, extras).unwrap();
    assert_eq!((solution.status, solution.halt), (Status::Unknown, Some(Halt::Timeout)));
}

#[test]
fn progress_is_reported_while_searching() {
    let beats = Arc::new(Mutex::new(Vec::new()));
    let seen = Arc::clone(&beats);
    let options = Options {
        timeout: Some(Duration::from_millis(400)), progress_interval: Some(Duration::from_millis(50)),
        on_event: Some(Arc::new(move |event: &Event| {
            if let Event::Progress(progress) = event {
                seen.lock().unwrap().push((progress.conflicts, progress.stopping));
            }
        })),
        ..hard_options()
    };
    solve(&pigeonhole(15), &options).unwrap();
    let beats = beats.lock().unwrap();
    assert!(beats.len() >= 2, "{beats:?}");
    assert!(beats.iter().any(|&(conflicts, _)| conflicts > 0), "{beats:?}");
    assert!(beats.iter().any(|&(_, stopping)| stopping), "{beats:?}");
}

#[test]
fn an_objective_reports_each_improvement_and_the_optimum() {
    let problem = Problem::opb("min: +3 x1 +2 x2 +4 x3 ;\n+1 x1 +1 x2 +1 x3 >= 2 ;\n+2 x1 -1 ~x3 <= 1 ;\n").unwrap();
    for workers in [None, Some(2)] {
        let costs = Arc::new(Mutex::new(Vec::new()));
        let seen = Arc::clone(&costs);
        let options = Options {
            workers,
            on_event: Some(Arc::new(move |event: &Event| {
                if let Event::Improved { cost } = event {
                    seen.lock().unwrap().push(*cost);
                }
            })),
            ..unchecked()
        };
        let solution = solve(&problem, &options).unwrap();
        assert_eq!(solution.status, Status::Optimum);
        assert_eq!(solution.cost, Some(5));
        assert_eq!(solution.model, Some(vec![1, 2, -3]));
        assert!(solution.model_checked && !solution.proof_checked);
        assert_eq!(costs.lock().unwrap().last(), Some(&5));
    }
}

#[test]
fn a_panic_inside_the_engine_does_not_reach_the_caller() {
    let problem = pigeonhole(6);
    let mut filter = |_: &[Vec<i32>]| -> Vec<CubeVerdict> { panic!("prefiltro roto") };
    let options = Options { workers: Some(2), ..hard_options() };
    let extras = Extras { filter: Some(&mut filter), ..Extras::default() };
    let error = solve_with(&problem, &options, extras).unwrap_err();
    assert!(matches!(&error, SolveError::Internal(message) if message.contains("prefiltro roto")), "{error}");
}

#[test]
fn the_json_is_one_line_with_the_result() {
    let solution = solve(&Problem::dimacs("p cnf 2 2\n1 2 0\n-1 0\n").unwrap(), &unchecked()).unwrap();
    let json = solution.to_json();
    assert!(!json.contains('\n'));
    assert!(json.starts_with("{\"status\":\"SAT\",\"model\":[-1,2],\"cost\":null,\"model_checked\":true,\"proof_checked\":false,\"reason\":null,"), "{json}");
    assert!(json.ends_with("}}"), "{json}");
}

#[test]
fn cnf_unsat_core_extracts_reduced_unsat_subset_when_requested() {
    let clauses: Vec<Vec<i32>> = vec![
        vec![10, 11],
        vec![12, 13],
        vec![1, 2],
        vec![14, 15],
        vec![-1, 2],
        vec![16, 17],
        vec![1, -2],
        vec![-1, -2],
        vec![18, 19],
    ];
    let problem = Problem::cnf(clauses.clone()).unwrap();

    // Por defecto (core: false), unsat_core es None.
    let plain = solve(&problem, &unchecked()).unwrap();
    assert_eq!(plain.status, Status::Unsat);
    assert_eq!(plain.unsat_core, None);

    // Con core: true, extrae exactamente las 4 clausulas inconsistentes sobre x1, x2: {3, 5, 7, 8}.
    let opts = Options { core: true, ..unchecked() };
    let with_core = solve(&problem, &opts).unwrap();
    assert_eq!(with_core.status, Status::Unsat);
    let core = with_core.unsat_core.expect("esperado unsat_core");
    assert_eq!(core, vec![3, 5, 7, 8]);
    let sub: Vec<Vec<i32>> = core.iter().map(|&idx| clauses[idx - 1].clone()).collect();
    let check = solve(&Problem::cnf(sub).unwrap(), &unchecked()).unwrap();
    assert_eq!(check.status, Status::Unsat);
}

#[test]
fn unsat_with_core_never_becomes_timeout_and_respects_budget_on_large_cnf() {
    // 1. Formula grande de 3000 clausulas con un nucleo disperso de 8 clausulas sobre x1..x3.
    let core_seed: Vec<Vec<i32>> = vec![
        vec![1, 2, 3], vec![-1, 2, 3], vec![1, -2, 3], vec![-1, -2, 3],
        vec![1, 2, -3], vec![-1, 2, -3], vec![1, -2, -3], vec![-1, -2, -3],
    ];
    let mut state = 0x1234_5678_9abc_def1u64;
    let mut next = |bound: u64| {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (state >> 17) % bound
    };
    let mut clauses: Vec<Vec<i32>> = Vec::with_capacity(3000);
    for _ in 0..(3000 - core_seed.len()) {
        let a = 10 + next(400) as i32;
        let b = 10 + next(400) as i32;
        let c = 10 + next(400) as i32;
        clauses.push(vec![a, b, c]);
    }
    let step = clauses.len() / core_seed.len();
    for (i, cl) in core_seed.into_iter().enumerate() {
        clauses.insert(i * step + i, cl);
    }
    let problem = Problem::cnf(clauses.clone()).unwrap();

    // Con core_timeout = 0: jamas se convierte en Timeout (124); devuelve UNSAT (20) con core = None.
    let zero_opts = Options {
        core: true,
        core_timeout: Some(Duration::ZERO),
        ..unchecked()
    };
    let zero_sol = solve(&problem, &zero_opts).unwrap();
    assert_eq!(zero_sol.status, Status::Unsat);
    assert_eq!(zero_sol.halt, None);
    assert_eq!(zero_sol.exit_code(), 20);
    assert_eq!(zero_sol.unsat_core, None);

    // Con timeout = 1s: respeta el limite, devuelve UNSAT (20) y reduce las 3000 clausulas a 8.
    let fast_opts = Options {
        core: true,
        timeout: Some(Duration::from_secs(1)),
        ..unchecked()
    };
    let sol = solve(&problem, &fast_opts).unwrap();
    assert_eq!(sol.status, Status::Unsat);
    assert_eq!(sol.halt, None);
    assert_eq!(sol.exit_code(), 20);
    assert!(sol.elapsed < Duration::from_secs(1), "excedio timeout: {:?}", sol.elapsed);
    let core = sol.unsat_core.expect("esperado core reducido");
    assert_eq!(core.len(), 8, "esperado nucleo exacto de 8 clausulas, obtenido {}", core.len());
    let sub: Vec<Vec<i32>> = core.iter().map(|&idx| clauses[idx - 1].clone()).collect();
    let check = solve(&Problem::cnf(sub).unwrap(), &unchecked()).unwrap();
    assert_eq!(check.status, Status::Unsat);

    // 2. Instancia UNSAT densa (~3000 clausulas) con presupuesto de core muy ajustado (150ms):
    // debe terminar cerca del limite sin bloquearse y devolviendo siempre rc=20 (UNSAT).
    let tight_opts = Options {
        core: true,
        timeout: Some(Duration::from_secs(2)),
        core_timeout: Some(Duration::from_millis(150)),
        ..unchecked()
    };
    let tight_sol = solve(&problem, &tight_opts).unwrap();
    assert_eq!(tight_sol.status, Status::Unsat);
    assert_eq!(tight_sol.halt, None);
    assert_eq!(tight_sol.exit_code(), 20);
    assert!(tight_sol.elapsed < Duration::from_millis(1000), "core excedio presupuesto: {:?}", tight_sol.elapsed);
    if let Some(c) = tight_sol.unsat_core {
        assert!(!c.is_empty() && c.len() <= clauses.len());
        let sub: Vec<Vec<i32>> = c.iter().map(|&idx| clauses[idx - 1].clone()).collect();
        assert_eq!(solve(&Problem::cnf(sub).unwrap(), &unchecked()).unwrap().status, Status::Unsat);
    }
}

#[test]
fn quickxplain_reduces_large_coloring_cnf_core_and_guarantees_rc20() {
    // 5-coloreado UNSAT de 100 vertices con un K6 incrustado de forma dispersa y ~450 aristas extra (~2400 clausulas).
    const N: usize = 100;
    const K: usize = 5;
    let mut next = generator(0x7171_cafe_babe_0005);
    let mut edges: Vec<(usize, usize)> = Vec::new();
    let clique = [4, 19, 37, 52, 73, 91];
    for i in 0..clique.len() {
        for j in i + 1..clique.len() {
            edges.push((clique[i], clique[j]));
        }
    }
    while edges.len() < 465 {
        let u = next(N as u64) as usize;
        let v = next(N as u64) as usize;
        if u == v {
            continue;
        }
        let e = if u < v { (u, v) } else { (v, u) };
        edges.push(e);
    }
    edges.sort_unstable();
    edges.dedup();

    let mut clauses: Formula = Vec::new();
    for v in 0..N {
        clauses.push((0..K).map(|c| (v * K + c + 1) as i32).collect());
    }
    for &(u, v) in &edges {
        for c in 0..K {
            clauses.push(vec![-((u * K + c + 1) as i32), -((v * K + c + 1) as i32)]);
        }
    }
    // Mezclar deterministamente para dispersar el K6 por toda la formula.
    for i in (1..clauses.len()).rev() {
        let j = next((i + 1) as u64) as usize;
        clauses.swap(i, j);
    }
    let total = clauses.len();
    assert!(total > 2000, "esperadas >2000 clausulas, obtenidas {total}");
    let problem = Problem::cnf(clauses.clone()).unwrap();

    // 1. Con timeout ajustado de 2 s: QuickXplain + CDCL incremental debe reducir >95% (<= 100 clausulas).
    let opts = Options {
        core: true,
        timeout: Some(Duration::from_secs(2)),
        ..unchecked()
    };
    let sol = solve(&problem, &opts).unwrap();
    assert_eq!(sol.status, Status::Unsat);
    assert_eq!(sol.halt, None);
    assert_eq!(sol.exit_code(), 20);
    assert!(sol.elapsed < Duration::from_secs(2), "excedio timeout: {:?}", sol.elapsed);
    let core = sol.unsat_core.expect("esperado unsat_core reducido");
    assert!(core.len() <= 100, "QuickXplain debio reducir a <=100 clausulas (obtuvo {} de {total})", core.len());
    let sub: Formula = core.iter().map(|&idx| clauses[idx - 1].clone()).collect();
    assert_eq!(solve(&Problem::cnf(sub).unwrap(), &unchecked()).unwrap().status, Status::Unsat);

    // 2. Presupuesto de core extremo (30 ms): jamas degrada a Timeout (124); siempre rc=20 y core valido si existe.
    let ultra_tight = Options {
        core: true,
        timeout: Some(Duration::from_secs(2)),
        core_timeout: Some(Duration::from_millis(30)),
        ..unchecked()
    };
    let sol_tight = solve(&problem, &ultra_tight).unwrap();
    assert_eq!(sol_tight.status, Status::Unsat);
    assert_eq!(sol_tight.halt, None);
    assert_eq!(sol_tight.exit_code(), 20);
    if let Some(c) = sol_tight.unsat_core {
        assert!(!c.is_empty() && c.len() <= total);
        let sub: Formula = c.iter().map(|&idx| clauses[idx - 1].clone()).collect();
        assert_eq!(solve(&Problem::cnf(sub).unwrap(), &unchecked()).unwrap().status, Status::Unsat);
    }
}

#[test]
fn core_labels_and_core_minimal_respect_sticky_labels_and_budget_exhaustion() {
    let cnf = concat!(
        "p cnf 6 9\n",
        "5 6 0\n",
        "c @label   regla_externa  \n",
        "-5 6 0\n",
        "c @label  regla_alfa \n",
        "1 2 0\n",
        "-1 2 0\n",
        "c comentario normal que no borra la etiqueta activa\n",
        "3 4 0\n",
        "c @label regla_beta\n",
        "1 -2 0\n",
        "-1 -2 0\n",
        "c @label otra_externa\n",
        "-3 -4 0\n",
        "3 -4 0\n",
    );
    let problem = Problem::dimacs(cnf).unwrap();

    // Sin --core: core y core_labels son null y core_minimal es false.
    let no_core = solve(&problem, &unchecked()).unwrap();
    assert_eq!(no_core.status, Status::Unsat);
    assert_eq!(no_core.exit_code(), 20);
    assert_eq!(no_core.unsat_core, None);
    assert_eq!(no_core.core_labels, None);
    assert!(!no_core.core_minimal);
    let no_core_json = no_core.to_json();
    assert!(no_core_json.contains("\"core\":null,\"core_labels\":null,\"core_minimal\":false"), "{no_core_json}");

    // Con --core y presupuesto holgado: extrae MUS exacto {3, 4, 6, 7}, core_labels sin duplicados en orden, core_minimal = true.
    let with_core = solve(&problem, &Options { core: true, ..unchecked() }).unwrap();
    assert_eq!(with_core.status, Status::Unsat);
    assert_eq!(with_core.exit_code(), 20);
    assert_eq!(with_core.unsat_core, Some(vec![3, 4, 6, 7]));
    assert_eq!(with_core.core_labels, Some(vec!["regla_alfa".to_owned(), "regla_beta".to_owned()]));
    assert!(with_core.core_minimal);
    let json = with_core.to_json();
    assert!(json.contains("\"core\":[3,4,6,7],\"core_labels\":[\"regla_alfa\",\"regla_beta\"],\"core_minimal\":true"), "{json}");

    // Con core_timeout agotado (0 ms): mantiene rc = 20 (Status::Unsat) y marca core_minimal = false.
    let exhausted = solve(
        &problem,
        &Options { core: true, core_timeout: Some(Duration::ZERO), ..unchecked() },
    )
    .unwrap();
    assert_eq!(exhausted.status, Status::Unsat);
    assert_eq!(exhausted.halt, None);
    assert_eq!(exhausted.exit_code(), 20);
    assert_eq!(exhausted.unsat_core, None);
    assert_eq!(exhausted.core_labels, None);
    assert!(!exhausted.core_minimal);
    let exh_json = exhausted.to_json();
    assert!(exh_json.contains("\"core\":null,\"core_labels\":null,\"core_minimal\":false"), "{exh_json}");
}

#[test]
fn wbo_and_wcnf_api_compute_exact_cost_soft_violated_and_hide_aux_vars() {
    use motor_core::solver::SoftViolation;

    // 1. CNF/OPB planos sin blandas -> soft_violated == None ("soft_violated":null).
    let plain = solve(&Problem::dimacs("p cnf 2 1\n1 2 0\n").unwrap(), &unchecked()).unwrap();
    assert_eq!(plain.soft_violated, None);
    assert!(plain.to_json().contains("\"soft_violated\":null"));

    // 2. WBO con blandas `[peso]` y tope `soft: 6 ;` (coste optimo 5 < 6) + etiqueta persistente: variables auxiliares ocultas.
    let wbo = Problem::wbo(concat!(
        "soft: 6 ;\n",
        "+1 x1 +1 x2 >= 1 ;\n",
        "* @label penal_x1\n",
        "[8] +1 ~x1 >= 1 ;\n",
        "* @label penal_x2\n",
        "[5] +1 ~x2 >= 1 ;\n",
    ))
    .unwrap();
    assert_eq!(wbo.variables(), 2);
    let sol_wbo = solve(&wbo, &unchecked()).unwrap();
    assert_eq!(sol_wbo.status, Status::Optimum);
    assert_eq!(sol_wbo.cost, Some(5));
    assert_eq!(sol_wbo.lower_bound, Some(5));
    assert_eq!(sol_wbo.model, Some(vec![-1, 2]));
    assert_eq!(
        sol_wbo.soft_violated,
        Some(vec![SoftViolation {
            index: 2,
            weight: 5,
            label: Some("penal_x2".into()),
        }])
    );

    // Con tope `soft: 5 ;`, el coste minimo (5) alcanza el tope (>= 5) -> UNSAT (rc = 20).
    let wbo_unsat = Problem::wbo(concat!(
        "soft: 5 ;\n",
        "+1 x1 +1 x2 >= 1 ;\n",
        "[8] +1 ~x1 >= 1 ;\n",
        "[5] +1 ~x2 >= 1 ;\n",
    ))
    .unwrap();
    let sol_unsat = solve(&wbo_unsat, &unchecked()).unwrap();
    assert_eq!(sol_unsat.status, Status::Unsat);
    assert_eq!(sol_unsat.exit_code(), 20);

    // 3. WCNF MaxSAT 2022 con clausula vacia blanda y tautologia blanda.
    let wcnf = Problem::wcnf(concat!(
        "h 1 0\n",
        "c @label tautologia\n",
        "99 1 -1 0\n",
        "c @label siempre_rota\n",
        "7 0\n",
        "c @label pref_neg1\n",
        "4 -1 0\n",
    ))
    .unwrap();
    assert_eq!(wcnf.variables(), 1);
    let sol_wcnf = solve(&wcnf, &unchecked()).unwrap();
    assert_eq!(sol_wcnf.status, Status::Optimum);
    assert_eq!(sol_wcnf.cost, Some(11));
    assert!(sol_wcnf.lower_bound.unwrap() <= sol_wcnf.cost.unwrap());
    assert_eq!(sol_wcnf.model, Some(vec![1]));
    assert_eq!(
        sol_wcnf.soft_violated,
        Some(vec![
            SoftViolation { index: 2, weight: 7, label: Some("siempre_rota".into()) },
            SoftViolation { index: 3, weight: 4, label: Some("pref_neg1".into()) },
        ])
    );
}

#[test]
#[ignore = "requiere veripb"]
fn a_formula_in_memory_comes_out_certified() {
    let problem = Problem::dimacs("p cnf 2 4\n1 2 0\n-1 2 0\n1 -2 0\n-1 -2 0\n").unwrap();
    for workers in [None, Some(2)] {
        let solution = solve(&problem, &Options { workers, ..Options::default() }).unwrap();
        assert_eq!((solution.status, solution.proof_checked), (Status::Unsat, true));
    }
    let optimum = Problem::opb("min: +1 x1 +1 x2 ;\n+1 x1 +1 x2 >= 1 ;\n").unwrap();
    let solution = solve(&optimum, &Options::default()).unwrap();
    assert_eq!((solution.status, solution.cost, solution.proof_checked), (Status::Optimum, Some(1), true));
}

// Cada resolucion tiene sus ficheros: a la vez y con trazas distintas, ninguna pisa a otra.
#[test]
#[ignore = "requiere veripb"]
fn several_certified_solves_can_run_at_the_same_time() {
    let handles: Vec<_> = (0..8).map(|index| std::thread::spawn(move || {
        let holes = 3 + index % 3;
        let solution = solve(&pigeonhole(holes), &Options::default()).unwrap();
        assert_eq!((solution.status, solution.proof_checked), (Status::Unsat, true), "{holes}");
    })).collect();
    for handle in handles {
        handle.join().unwrap();
    }
}

// R(3,5) en K14 es UNSAT, y parar a mitad de la comprobacion no puede salir como tal.
#[test]
#[ignore = "requiere veripb"]
fn stopping_during_the_check_gives_no_verdict() {
    let directory = std::env::temp_dir().join(format!("motor_api_check_{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    let path = directory.join("r35.cnf");
    let arguments = ["14".to_owned(), path.to_string_lossy().into_owned(), "--cliques".to_owned(), "3".to_owned(), "5".to_owned()];
    gen_ramsey::run(&arguments).unwrap();
    let problem = Problem::from_file(&path).unwrap();
    let certified = solve(&problem, &Options::default()).unwrap();
    assert_eq!((certified.status, certified.proof_checked), (Status::Unsat, true));
    // Con el tiempo justo para buscar y no para comprobar.
    let limit = Duration::from_secs_f64(certified.stats.search_ms / 1000.0 + certified.stats.symmetry.ms / 1000.0 + 0.05);
    let solution = solve(&problem, &Options { timeout: Some(limit), ..Options::default() }).unwrap();
    std::fs::remove_dir_all(&directory).unwrap();
    assert_eq!(solution.status, Status::Unknown, "{limit:?}: {}", solution.to_json());
    assert_eq!(solution.halt, Some(Halt::Timeout));
    assert!(!solution.proof_checked);
}

#[test]
fn b7_api_actionable_errors_and_structured_warnings() {
    // 1. Errores DIMACS/WCNF/hint con linea, descripcion y sugerencia.
    let err_missing_zero = Problem::dimacs("p cnf 2 1\n1 -2\n").unwrap_err().to_string();
    assert!(err_missing_zero.contains("linea 2"), "{err_missing_zero}");
    assert!(err_missing_zero.contains("no termina en '0'"), "{err_missing_zero}");
    assert!(err_missing_zero.contains("Sugerencia:"), "{err_missing_zero}");

    let err_bad_hdr = Problem::dimacs("p cnf 2\n1 2 0\n").unwrap_err().to_string();
    assert!(err_bad_hdr.contains("linea 1") && err_bad_hdr.contains("Sugerencia:"), "{err_bad_hdr}");

    let err_var_range = Problem::dimacs("p cnf 2 1\n1 4 0\n").unwrap_err().to_string();
    assert!(err_var_range.contains("linea 2") && err_var_range.contains("p cnf 4 1") && err_var_range.contains("Sugerencia:"), "{err_var_range}");

    let err_wcnf = Problem::wcnf("h 1 2\n").unwrap_err().to_string();
    assert!(err_wcnf.contains("linea 1") && err_wcnf.contains("no termina en '0'") && err_wcnf.contains("Sugerencia:"), "{err_wcnf}");

    let err_hint = motor_core::solver::parse_hint("v 1 0 extra\n").unwrap_err().to_string();
    assert!(err_hint.contains("linea 1") && err_hint.contains("extra") && err_hint.contains("Sugerencia:"), "{err_hint}");

    // 2. Avisos no fatales expuestos en `Problem::warnings()`, `Solution.warnings` y `Solution::to_json()`.
    let problem = Problem::dimacs("p cnf 4 2\n1 2 0\n1 -1 0\n").unwrap();
    let codes: Vec<&str> = problem.warnings().iter().map(|w| w.code.as_str()).collect();
    assert!(codes.contains(&"unused_variable"), "{:?}", problem.warnings());
    assert!(codes.contains(&"tautological_clause"), "{:?}", problem.warnings());
    let sol = solve(&problem, &unchecked()).unwrap();
    assert_eq!(sol.status, Status::Sat);
    assert_eq!(sol.exit_code(), 10);
    assert_eq!(sol.warnings, problem.warnings());
    let json = sol.to_json();
    assert!(json.contains("\"schema\":1"), "{json}");
    assert!(json.contains("\"warnings\":[{"), "{json}");
    assert!(json.contains("\"code\":\"unused_variable\""), "{json}");
    assert!(json.contains("\"code\":\"tautological_clause\""), "{json}");

    // 3. Problema limpio -> `warnings` vacio (`"warnings":[]`).
    let clean = Problem::dimacs("p cnf 2 2\n1 2 0\n-1 0\n").unwrap();
    assert!(clean.warnings().is_empty());
    let clean_sol = solve(&clean, &unchecked()).unwrap();
    assert!(clean_sol.warnings.is_empty());
    assert!(clean_sol.to_json().contains("\"warnings\":[]"), "{}", clean_sol.to_json());
}

#[test]
fn b6_api_json_model_supports_feasibility_optimization_and_named_values() {
    use motor_core::solver::NamedValue;

    // 1. Factibilidad pura (sin objetivo ni blandas) -> Status::Sat, cost = None, values con nombres originales.
    let sat_prob = Problem::json(
        r#"{
          "variables": [
            {"name": "a", "type": "bool"},
            {"name": "b", "type": "bool"},
            {"name": "slot", "type": "int", "min": 1, "max": 3, "count": 3}
          ],
          "constraints": [
            {"type": "implies", "if": "a", "then": "b"},
            {"type": "at_least", "vars": ["a"], "k": 1},
            {"type": "all_different", "vars": ["slot_0", "slot_1", "slot_2"]}
          ]
        }"#,
    )
    .unwrap();
    assert!(sat_prob.is_json_model());
    assert!(sat_prob.warnings().is_empty());
    let sat_sol = solve(&sat_prob, &unchecked()).unwrap();
    assert_eq!(sat_sol.status, Status::Sat);
    assert_eq!(sat_sol.exit_code(), 10);
    assert_eq!(sat_sol.cost, None);
    assert!(sat_sol.model_checked);
    let vals = sat_sol.values.as_ref().expect("esperados valores con nombres originales");
    assert_eq!(vals[0], ("a".into(), NamedValue::Bool(true)));
    assert_eq!(vals[1], ("b".into(), NamedValue::Bool(true)));
    let slots: Vec<i64> = vals[2..5]
        .iter()
        .map(|(_, v)| match *v {
            NamedValue::Int(n) => n,
            _ => panic!("esperado entero"),
        })
        .collect();
    assert!(slots.iter().all(|&x| (1..=3).contains(&x)));
    assert_ne!(slots[0], slots[1]);
    assert_ne!(slots[0], slots[2]);
    assert_ne!(slots[1], slots[2]);
    let json = sat_sol.to_json();
    assert!(json.contains("\"schema\":1") && json.contains("\"values\":{\"a\":true,\"b\":true,"), "{json}");

    // 2. Optimizacion `min` con variable entera de rango desplazamiento (min=5, max=10) -> offset exacto.
    let opt_prob = Problem::json(
        r#"{
          "variables": [
            {"name": "t1", "type": "int", "min": 5, "max": 10},
            {"name": "t2", "type": "int", "min": 5, "max": 10}
          ],
          "constraints": [
            {"type": "no_overlap", "tasks": [{"start": "t1", "duration": 3}, {"start": "t2", "duration": 2}]}
          ],
          "objective": {
            "sense": "min",
            "terms": [{"var": "t1", "coeff": 2}, {"var": "t2", "coeff": 1}]
          }
        }"#,
    )
    .unwrap();
    // Min 2*t1 + t2 con t1,t2 >= 5 y no solape (d1=3, d2=2):
    // t1=5, t2=8 => 10 + 8 = 18; t2=5, t1=7 => 14 + 5 = 19. Optimo = 18 en (t1=5, t2=8).
    let opt_sol = solve(&opt_prob, &unchecked()).unwrap();
    assert_eq!(opt_sol.status, Status::Optimum);
    assert_eq!(opt_sol.cost, Some(18));
    assert_eq!(opt_sol.lower_bound, Some(18));
    assert_eq!(
        opt_sol.values,
        Some(vec![
            ("t1".into(), NamedValue::Int(5)),
            ("t2".into(), NamedValue::Int(8)),
        ])
    );
}
