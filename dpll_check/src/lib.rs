// Nucleo del comando `motor`: lectura DIMACS, solver CDCL hibrido, generadores de formulas,
// comprobacion externa de las pruebas y motores de Ramsey. Para integrarlo en otro programa,
// `solver` es la API; lo demas es interno. `deny` y no `forbid`: gpu_dispatcher.rs permite
// `unsafe` en una sola funcion, la que lanza el nucleo CUDA.
#![deny(unsafe_code)]

pub mod cutting_planes;
pub mod dimacs;
pub mod gen_erdos;
pub mod gen_ramsey;
#[allow(dead_code)]
pub mod gpu_dispatcher;
#[path = "hybrid.rs"]
pub mod hybrid;
pub mod json_model;
#[cfg(feature = "gpu")]
pub mod k43;
#[cfg(feature = "gpu")]
#[path = "ramsey43_gpu.rs"]
pub mod ramsey43_gpu;
pub mod opb;
pub mod ramsey_bench;
pub mod ramsey_ref;
pub mod ramsey_symmetry;
pub mod solver;
pub mod symmetry_breaker;
pub mod trace_bridge;
pub mod verifier;

/// Limite superior de avisos no fatales emitidos por entrada para mantener acotado el JSON.
pub const MAX_INPUT_WARNINGS: usize = 32;

/// Aviso no fatal detectado durante la lectura o analisis del problema.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Warning {
    pub code: String,
    pub line: Option<usize>,
    pub message: String,
    pub suggestion: String,
}

impl Warning {
    pub fn new(
        code: impl Into<String>,
        line: Option<usize>,
        message: impl Into<String>,
        suggestion: impl Into<String>,
    ) -> Self {
        Self {
            code: code.into(),
            line,
            message: message.into(),
            suggestion: suggestion.into(),
        }
    }
}
