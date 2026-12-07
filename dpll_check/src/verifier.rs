// Comprobacion externa de un UNSAT: el motor solo escribe la prueba y la juzga VeriPB.
use std::io::Read;
use std::path::Path;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Duration;

const VERIFIER: &str = "veripb";
// Unica linea que acepta un UNSAT; cualquier otra salida deja el resultado sin certificar.
const ACCEPTED: &str = "s VERIFIED UNSATISFIABLE";

#[derive(Debug, PartialEq)]
pub enum ProofCheck {
    Verified,
    Rejected(String),
    Stopped,
}

// Se pregunta antes de buscar: no tiene sentido gastar horas en un UNSAT que no se podra comprobar.
// Localiza el ejecutable en PATH sin lanzar un subproceso `veripb --version` en cada llamada.
pub fn ensure_available() -> Result<(), String> {
    let found = std::env::var_os("PATH").is_some_and(|paths| {
        std::env::split_paths(&paths).any(|dir| {
            #[cfg(windows)]
            let names: [&str; 4] = ["veripb.exe", "veripb.cmd", "veripb.bat", "veripb"];
            #[cfg(not(windows))]
            let names: [&str; 1] = [VERIFIER];
            names.iter().any(|name| {
                let candidate = dir.join(name);
                #[cfg(unix)]
                {
                    use std::os::unix::fs::PermissionsExt;
                    candidate.metadata().is_ok_and(|m| m.is_file() && (m.permissions().mode() & 0o111) != 0)
                }
                #[cfg(not(unix))]
                {
                    candidate.is_file()
                }
            })
        })
    });
    if found {
        Ok(())
    } else {
        Err(format!(
            "No se pudo ejecutar {VERIFIER} (no encontrado en PATH). Instalalo como indica el README, seccion Instalacion, o usa --no-verify para aceptar un UNSAT sin certificado"
        ))
    }
}

fn read_all(mut pipe: impl Read + Send + 'static) -> std::thread::JoinHandle<String> {
    std::thread::spawn(move || {
        let mut bytes = Vec::new();
        // Una lectura cortada deja la salida incompleta y la linea de aceptacion no aparece.
        let _ = pipe.read_to_end(&mut bytes);
        String::from_utf8_lossy(&bytes).into_owned()
    })
}

fn run_veripb(
    mode_flag: &str,
    input: &Path,
    proof: &Path,
    accepted: &str,
    stop: Option<&AtomicBool>,
) -> Result<ProofCheck, String> {
    let mut child = Command::new(VERIFIER)
        .arg(mode_flag).arg(input).arg(proof)
        .stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::piped())
        .spawn()
        .map_err(|error| format!("No se pudo ejecutar {VERIFIER}: {error}"))?;
    let stdout = read_all(child.stdout.take().expect("stdout con pipe"));
    let stderr = read_all(child.stderr.take().expect("stderr con pipe"));
    let mut poll_ms = 1_u64;
    let status = loop {
        if let Some(status) = child.try_wait().map_err(|error| error.to_string())? {
            break status;
        }
        if stop.is_some_and(|flag| flag.load(Ordering::Acquire)) {
            let _ = child.kill();
            let _ = child.wait();
            return Ok(ProofCheck::Stopped);
        }
        std::thread::sleep(Duration::from_millis(poll_ms));
        poll_ms = (poll_ms * 2).min(20);
    };
    let (stdout, stderr) = (stdout.join().unwrap_or_default(), stderr.join().unwrap_or_default());
    if status.success() && stdout.lines().chain(stderr.lines()).any(|line| line.trim() == accepted) {
        return Ok(ProofCheck::Verified);
    }
    let last = stdout.lines().chain(stderr.lines()).filter(|line| !line.trim().is_empty()).last().unwrap_or("sin salida");
    Ok(ProofCheck::Rejected(format!("{status}: {last}")))
}

// `stop` corta la comprobacion: mata a VeriPB y no da veredicto.
pub fn check_unsat_proof(cnf: &Path, proof: &Path, stop: Option<&AtomicBool>) -> Result<ProofCheck, String> {
    run_veripb("--cnf", cnf, proof, ACCEPTED, stop)
}

/// Comprueba una prueba VeriPB 3.0.2 nativa directamente contra un fichero `.opb`.
pub fn check_opb_proof(
    opb: &Path,
    proof: &Path,
    expected_optimum: Option<i128>,
    has_objective: bool,
    stop: Option<&AtomicBool>,
) -> Result<ProofCheck, String> {
    let accepted = match (has_objective, expected_optimum) {
        (false, _) => ACCEPTED.to_string(),
        (true, None) => "s VERIFIED BOUNDS INF <= obj <= INF".to_string(),
        (true, Some(cost)) => format!("s VERIFIED BOUNDS {cost} <= obj <= {cost}"),
    };
    run_veripb("--opb", opb, proof, &accepted, stop)
}
