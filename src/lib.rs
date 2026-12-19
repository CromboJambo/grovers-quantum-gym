//! Grover's Quantum Gym — classical simulations of quantum algorithms and mathematical structures.
//!
//! This crate implements:
//! - Grover's search algorithm (classical simulation of amplitude amplification)
//! - Shor's factoring algorithm (classical period-finding components)
//! - Applications to NP-hard problems: subset sum, SAT, traveling salesman


/// Per-station version and formalization metadata.
///
/// Versioning policy:
/// - 0.0.x — simulation runs, no formal verification in this repo
/// - 0.1.0 — key claims have audited Lean formalization: explicit target build, axiom-closure output with no sorryAx, and a statement-fidelity note (protocol + results: docs/lean/audit-2026-12-15.md)
/// - 1.0.0 — full theorem coverage for the station's core mathematical claims
pub struct StationMeta {
    pub name: &'static str,
    pub version: &'static str,
    pub formalized: bool,
    pub notes: &'static str,
}

impl StationMeta {
    /// Format for display in the gym session.
    pub fn display(&self) -> String {
        let status = if self.formalized { "✓ formalized" } else { "simulation" };
        format!("{} v{} [{}]", self.name, self.version, status)
    }
}

pub mod abc_conjecture;
pub mod attention;
pub mod bell;
pub mod benchmarks;
pub mod chaitin;
pub mod collapse;
pub mod crypto_economics;
pub mod deutsch;
pub mod euler;
pub mod harmonic_rotation;
pub mod prime_spectrum_harmonic;
pub mod everett;
pub mod experiment_q;
pub use experiment_q::run_experiment_q;
pub mod fft;
pub mod game_theory;
pub mod godel;
pub mod kripke_platek;
pub mod lemper_ziv;
pub mod matmul_exponent;
pub mod schanuel;
pub mod shannon;
pub mod grover;
pub mod grover_coset_search;
pub mod rust_refactoring_test;
pub mod lovelace;
pub mod navier_stokes;
pub mod positional_tracing;
pub mod p_vs_np;
pub mod quantum_circuit_complexity;
pub mod relativity;
pub mod eth;
pub mod problems;
pub mod regex;
pub mod rovelli;
pub mod riemann;
pub mod rsa;
pub mod shor;
pub mod sorting_bounds;
pub mod turing;
pub mod simple_tm;
pub mod label_parity;
pub mod g3_machines;
pub mod cook_levin_formula;
pub mod von_neumann;
pub mod wheeler;
pub mod yang_mills;
pub mod geodesic_tensor_diffusion;
pub mod multidimensional_scaling;
pub mod tensor_rank_geometry;

// ML training data export
pub mod ml_export;

// Shor-Grover composition layer
pub mod composition;

// Re-export main types for convenience
pub use grover::{GroverOracle, grover_search, grover_search_detailed, linear_search};
pub use shor::{classical_period_finding, shor_factor};
pub mod experiment_r;
pub mod ring_lwe;
pub mod coset_explorer;
pub mod tape_multiplication;
pub mod theta_lift_mechanism;
pub mod lattice_energies;
pub mod three_observers;
pub mod projection_convex;
pub mod distance_sets;
pub mod temporal_gravity_research;
pub use experiment_r::run_experiment_r;
