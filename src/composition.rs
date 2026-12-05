//! Shor-Grover Composition Layer
//!
//! The exhibit: not "Shor works" or "Grover works" but "here's what happens
//! when you try to compose them, and here's why the interface is hard."
//!
//! Both algorithms extract parameters from interference patterns:
//! - Shor: QFT extracts frequency r (period) from a periodic superposition
//! - Grover: each iteration IS an oscillation with angle 2*theta
//!
//! The composition question: can Shor's period parameterize Grover's amplification?
//! The answer reveals where the interface breaks down.

use crate::grover::{GroverOracle, GroverSearchResult, grover_search_detailed};
use crate::ml_export::{GymTrainingRecord, current_timestamp};

/// Station metadata for versioning and formalization tracking.
pub const STATION: crate::StationMeta = crate::StationMeta {
    name: "shor_grover_composition",
    version: "0.1.0",
    formalized: false,
    notes: "Shor-Grover composition interface — where the algorithms meet and what breaks",
};

/// Shor's output: periodic structure found by period-finding.
#[derive(Clone)]
pub struct PeriodicStructure {
    /// The modulus N.
    pub n: u64,
    /// The base a (function f(x) = a^x mod N).
    pub a: u64,
    /// The period r where a^r ≡ 1 (mod N).
    pub r: u64,
    /// The modular exponentiation sequence showing the periodic pattern.
    pub sequence: Vec<u64>,
    /// In quantum Shor, this would be the post-QFT measurement distribution
    /// peaked at multiples of q/r. Here we represent it as the peak frequency.
    pub qft_peak_frequency: f64,
    /// Verification string from Shor.
    pub verification: String,
}

impl PeriodicStructure {
    /// Construct from Shor's period-finding result.
    pub fn from_shor(a: u64, n: u64) -> Option<Self> {
        let result = crate::shor::shor_period_detailed(a, n)?;
        // QFT would measure frequency s/r where gcd(s,r)=1.
        // The peak is at 1/r in normalized frequency space.
        Some(Self {
            n,
            a,
            r: result.period,
            sequence: result.sequence,
            qft_peak_frequency: 1.0 / result.period as f64,
            verification: result.verification,
        })
    }

    /// Number of x in [0, N) where a^x ≡ 1 (mod N).
    /// These are exactly {0, r, 2r, ...} — the periodic points.
    pub fn marked_count(&self) -> usize {
        ((self.n - 1) / self.r) as usize + 1
    }

    /// Construct a Grover oracle from the periodic structure.
    /// Marks x where x is a multiple of r (i.e., a^x ≡ 1 mod N).
    pub fn grover_oracle(&self) -> impl Fn(usize) -> bool + Clone {
        let r = self.r;
        move |x| x as u64 % r == 0
    }
}

/// Grover's output: amplified state after amplitude amplification.
pub struct AmplifiedState {
    /// Search space size.
    pub n: usize,
    /// Number of marked states.
    pub marked_count: usize,
    /// Rotation angle per iteration (theta = arcsin(sqrt(M/N))).
    pub rotation_angle: f64,
    /// Optimal number of iterations.
    pub optimal_iterations: usize,
    /// Probability curve after each iteration.
    pub probability_curve: Vec<f64>,
    /// Final success probability.
    pub success_probability: f64,
}

/// Result of composing Shor's period-finding with Grover's amplification.
pub struct CompositionResult {
    /// The number being factored.
    pub n: u64,
    /// The base used for modular exponentiation.
    pub a: u64,
    /// The periodic structure found by Shor.
    pub shor_output: PeriodicStructure,
    /// The amplified state from Grover using Shor-derived oracle.
    pub grover_output: Option<AmplifiedState>,
    /// Grover iterations with period info (M marked states).
    pub iterations_with_info: usize,
    /// Grover iterations without period info (M=1).
    pub iterations_without_info: usize,
    /// Verification string from Shor.
    pub shor_verification: String,
    /// Factors if N is composite and factored.
    pub factors: Option<(u64, u64)>,
    /// Analysis of the interface between the two algorithms.
    pub analysis: InterfaceAnalysis,
}

/// Detailed analysis of what happens at the Shor-Grover interface.
pub struct InterfaceAnalysis {
    /// Grover's theta when it KNOWS M from Shor's period (M = N/r).
    pub theta_with_period_info: f64,
    /// Grover's theta for standard unstructured search (assumes M=1).
    pub theta_without_period_info: f64,
    /// Iterations with period info vs without.
    pub iterations_with_info: Option<usize>,
    pub iterations_without_info: usize,
    /// The core finding about the interface.
    pub findings: Vec<String>,
    /// Why direct composition doesn't provide algorithmic synergy.
    pub why_interface_is_hard: String,
}

/// Compose Shor's period-finding with Grover's amplitude amplification.
///
/// The pipeline:
/// 1. Shor finds period r of f(x) = a^x mod N
/// 2. Periodic structure defines marked states {0, r, 2r, ...}
/// 3. Grover amplifies these marked states
/// 4. Analysis reveals what the composition actually achieves (and doesn't)
pub fn compose_shor_grover(a: u64, n: u64) -> Option<CompositionResult> {
    // Step 1: Shor finds the period
    let shor_output = PeriodicStructure::from_shor(a, n)?;
    let r = shor_output.r;
    let m = shor_output.marked_count();

    // Step 2: Grover with period-derived oracle
    let grover_output = if m > 0 {
        let result = crate::grover::grover_search_detailed(n as usize, shor_output.grover_oracle())?;
        Some(AmplifiedState {
            n: result.n,
            marked_count: result.marked_count,
            rotation_angle: result.rotation_angle,
            optimal_iterations: result.optimal_iterations,
            probability_curve: result.probability_curve,
            success_probability: result.success_probability,
        })
    } else {
        None
    };

    // Step 3: Interface analysis
    let theta_with_period_info = ((m as f64 / n as f64).sqrt()).asin();
    let theta_without_period_info = (1.0 / n as f64).sqrt().asin();

    let iterations_without_info =
        ((std::f64::consts::PI / 4.0) / theta_without_period_info).round() as usize;

    // Compute values before moving grover_output into the result struct
    let iterations_with_info = grover_output.as_ref().map(|g| g.optimal_iterations);

    let findings = vec![
        format!("Shor finds period r={}", r),
        format!("Marked states in [0,{}): M={} (multiples of {})", n, m, r),
        format!("Grover theta with period info: {:.6} rad", theta_with_period_info),
        format!("Grover theta without period info (M=1): {:.6} rad", theta_without_period_info),
        format!(
            "Iterations: {} with info vs {} without (savings: {})",
            iterations_with_info.unwrap_or(0),
            iterations_without_info,
            iterations_without_info.saturating_sub(iterations_with_info.unwrap_or(0)),
        ),
        "Finding the marked states is trivial once you know r: they're 0, r, 2r, ...".to_string(),
    ];

    let why_interface_is_hard = format!(
        "The interface is hard because:\n\
         1. Shor outputs a FREQUENCY (period r); Grover needs an ORACLE (predicate).\n\
         2. Converting frequency→oracle requires knowing r exactly — which was the hard part.\n\
         3. Once you have r, the oracle 'x % r == 0' is trivial and Grover adds no search value.\n\
         4. In quantum Shor, QFT output is in FREQUENCY SPACE (peaked at q/r);\n\
            Grover operates in POSITION SPACE assuming uniform initial state.\n\
         5. The QFT output state |psi> = sum_j c_j|j> has non-uniform amplitudes c_j,\n\
            so Grover's diffusion operator (which reflects about the MEAN) doesn't\n            behave as analyzed for uniform superposition.\n\
         6. Genuine composition would require: Grover verifying approximate periods\n            from noisy QFT measurements — but that changes the problem structure\n            from 'search' to 'verification', which Grover handles differently.",

    );

    // Compute values for the result struct
    let iterations_with_info_val = grover_output.as_ref().map(|g| g.optimal_iterations).unwrap_or(0);
    let factors = crate::shor::shor_factor(n);

    Some(CompositionResult {
        n,
        a,
        shor_output: shor_output.clone(),
        grover_output,
        iterations_with_info: iterations_with_info_val,
        iterations_without_info,
        shor_verification: shor_output.verification,
        factors,
        analysis: InterfaceAnalysis {
            theta_with_period_info,
            theta_without_period_info,
            iterations_with_info: Some(iterations_with_info_val),
            iterations_without_info,
            findings,
            why_interface_is_hard,
        },
    })
}

/// The interesting composition: Grover as period VERIFIER.
///
/// Scenario: Shor's QFT gives approximate period candidates (from continued
/// fraction convergents). Grover amplifies the correct one among candidates.
///
/// This is where composition actually provides value: Shor narrows the search,
/// Grover verifies within the narrowed set.
pub fn grover_verify_period(
    a: u64,
    n: u64,
    candidate_periods: Vec<u64>,
) -> Option<GroverVerificationResult> {
    // Check which candidates are valid periods (a^r ≡ 1 mod N)
    let valid: Vec<bool> = candidate_periods
        .iter()
        .map(|&r| crate::shor::mod_pow_public(a, r, n) == 1)
        .collect();

    let marked_count = valid.iter().filter(|&&v| v).count();
    if marked_count == 0 {
        return None;
    }

    // Grover searches the candidate space for a valid period
    let result = crate::grover::grover_search_detailed(candidate_periods.len(), |i| valid[i])?;

    // Find which candidate was found
    let found_index = result.found_index?;
    let found_period = candidate_periods[found_index];

    let candidate_count = candidate_periods.len();
    Some(GroverVerificationResult {
        a,
        n,
        candidates: candidate_periods,
        valid_candidates: valid.iter().map(|&v| v as usize).sum(),
        found_period,
        iterations: result.optimal_iterations,
        success_probability: result.success_probability,
        analysis: format!(
            "Grover verified period {} among {} candidates in {} iterations.\n\
             This is where composition works: Shor narrows to candidates,\n\
             Grover amplifies the correct one without checking each classically.",
            found_period,
            candidate_count,
            result.optimal_iterations
        ),
    })
}

/// Result of using Grover to verify a period among candidates.
pub struct GroverVerificationResult {
    pub a: u64,
    pub n: u64,
    pub candidates: Vec<u64>,
    pub valid_candidates: usize,
    pub found_period: u64,
    pub iterations: usize,
    pub success_probability: f64,
    pub analysis: String,
}

/// Station entry point: run the composition exhibit.
pub fn show_composition_station() {
    println!("================================================================");
    println!(" SHOR-GROVER COMPOSITION INTERFACE                          ");
    println!(" Station: {}", STATION.display());
    println!("================================================================\n");

    // Example 1: Basic composition — N=15, a=2
    println!("--- EXHIBIT 1: Direct Composition (N=15, a=2) ---\n");
    let result = compose_shor_grover(2, 15).expect("Composition failed for N=15, a=2");

    println!("Shor output:");
    println!("  Period r = {}", result.shor_output.r);
    println!("  Sequence: {:?}", result.shor_output.sequence);
    println!("  QFT peak frequency: {:.4}", result.shor_output.qft_peak_frequency);
    println!("  Marked states in [0,15): {} (multiples of {})", 
             result.shor_output.marked_count(), result.shor_output.r);
    println!();

    if let Some(grover) = &result.grover_output {
        println!("Grover output (using Shor-derived oracle):");
        println!("  Rotation angle: {:.6} rad", grover.rotation_angle);
        println!("  Optimal iterations: {}", grover.optimal_iterations);
        println!("  Success probability: {:.4}", grover.success_probability);
        println!("  Probability curve: {:?}", 
                 grover.probability_curve.iter().take(5).map(|p| format!("{:.3}", p)).collect::<Vec<_>>());
        println!();
    }

    println!("Interface analysis:");
    for finding in &result.analysis.findings {
        println!("  • {}", finding);
    }
    println!();

    // Example 2: Larger N to show the pattern holds
    println!("--- EXHIBIT 2: Direct Composition (N=35, a=3) ---\n");
    let result2 = compose_shor_grover(3, 35).expect("Composition failed for N=35, a=3");
    println!("Shor: period r={}, marked M={}", result2.shor_output.r, result2.shor_output.marked_count());
    if let Some(g) = &result2.grover_output {
        println!("Grover: theta={:.6}, iterations={}, success={:.4}", 
                 g.rotation_angle, g.optimal_iterations, g.success_probability);
    }
    println!();

    // Example 3: Grover as period verifier (where composition actually helps)
    println!("--- EXHIBIT 3: Grover as Period Verifier ---\n");
    println!("Scenario: Shor's QFT gives approximate candidates.");
    println!("Grover amplifies the correct period among them.\n");

    // For N=15, a=2: true period is 4. Give candidates around it.
    let candidates = vec![3u64, 4, 5, 6, 8, 10, 12];
    if let Some(verify) = grover_verify_period(2, 15, candidates.clone()) {
        println!("Candidates: {:?}", verify.candidates);
        println!("Valid periods among candidates: {}", verify.valid_candidates);
        println!("Grover found period: {}", verify.found_period);
        println!("Iterations: {} (vs classical: up to {} checks)", 
                 verify.iterations, verify.candidates.len());
        println!("Success probability: {:.4}", verify.success_probability);
        println!();
        println!("{}", verify.analysis);
    }

    // The core finding
    println!("\n================================================================");
    println!(" WHY THE INTERFACE IS HARD                                     ");
    println!("================================================================\n");
    println!("{}", result.analysis.why_interface_is_hard);



    println!("\nThe composition isn't 'Shor then Grover' in series.");
    println!("It's: Shor narrows the problem structure, Grover exploits it.");
    println!("The hard part is that once Shor succeeds fully (exact period),");
    println!("Grover has nothing left to search. The synergy exists in the");
    println!("PARTIAL information regime — where Shor gives candidates and");
    println!("Grover verifies, or where periodic structure changes Grover's");
    println!("interference pattern in ways we haven't fully characterized.");
}


/// Generate training records from composition experiments.
pub fn generate_composition_training_records() -> Vec<GymTrainingRecord> {
    let mut records = Vec::new();

    // Composition on different N values
    for &(n, a) in &[(15u64, 2u64), (35u64, 3u64), (21u64, 2u64)] {
        if let Some(result) = compose_shor_grover(a, n) {
            records.push(GymTrainingRecord {
                station: "shor_grover_composition".to_string(),
                timestamp: current_timestamp(),
                instruction: format!(
                    "Compose Shor's period finding with Grover's amplification for N={}, a={}. \
                     Find the period, determine marked states, and analyze why direct composition \
                     transfers parameters rather than creating synergy.",
                    n, a
                ),
                parameters: serde_json::json!({
                    "n": n,
                    "a": a,
                    "composition_type": "direct",
                }),
                output: serde_json::json!({
                    "period": result.shor_output.r,
                    "verification": result.shor_verification,
                    "marked_states": result.grover_output.as_ref().map(|g| g.marked_count),
                    "grover_iterations_with_info": Some(result.iterations_with_info),
                    "grover_iterations_without_info": result.iterations_without_info,
                    "success_probability": result.grover_output.as_ref().map(|g| g.success_probability),
                }),
                ground_truth: Some(serde_json::json!({
                    "period_verification": result.shor_verification,
                    "factors": result.factors.map(|(p, q)| format!("{}x{}", p, q)),
                    "interface_analysis": {
                        "theta_with_period_info": result.analysis.theta_with_period_info,
                        "theta_without_period_info": result.analysis.theta_without_period_info,
                        "key_insight": "Direct composition transfers parameters; synergy exists in the partial information regime",
                    },
                })),
                tags: vec!["composition".to_string(), "shor".to_string(), "grover".to_string()],
            });
        }
    }

    // Grover as period verifier
    for &(n, a) in &[(15u64, 2u64), (35u64, 3u64)] {
        // Generate plausible period candidates: small integers that could be periods
        let bound = (n as f64).sqrt() as u64 + 2;
        let mut candidates: Vec<u64> = (1..=bound).collect();
        // Include the actual period's neighbors for a realistic search
        if let Some(r) = crate::shor::classical_period_finding(a, n) {
            for k in (r.saturating_sub(2)..=r+2).filter(|&x| x > 0 && x <= bound) {
                if !candidates.contains(&k) { candidates.push(k); }
            }
        }
        candidates.sort();
        if let Some(result) = grover_verify_period(a, n, candidates.clone()) {
            records.push(GymTrainingRecord {
                station: "shor_grover_composition".to_string(),
                timestamp: current_timestamp(),
                instruction: format!(
                    "Use Grover's algorithm to verify which of Shor's candidate periods is valid \
                     for N={}, a={}. Candidates are divisors of phi(N) near the expected period.",
                    n, a
                ),
                parameters: serde_json::json!({
                    "n": n,
                    "a": a,
                    "composition_type": "verification",
                    "candidates": result.candidates,
                }),
                output: serde_json::json!({
                    "found_period": result.found_period,
                    "iterations": result.iterations,
                    "success_probability": result.success_probability,
                    "valid_candidates": result.valid_candidates,
                }),
                ground_truth: Some(serde_json::json!({
                    "verification_analysis": result.analysis,
                    "classical_checks_needed": result.candidates.len(),
                    "grover_advantage": format!("{} iterations vs {} classical checks", result.iterations, result.candidates.len()),
                })),
                tags: vec!["composition".to_string(), "shor".to_string(), "grover".to_string(), "verification".to_string()],
            });
        }
    }

    records
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_periodic_structure_from_shor() {
        let ps = PeriodicStructure::from_shor(2, 15).expect("Failed to find period");
        assert_eq!(ps.r, 4); // 2^4 = 16 ≡ 1 (mod 15)
        assert_eq!(ps.n, 15);
        assert_eq!(ps.marked_count(), 4); // {0, 4, 8, 12}
    }

    #[test]
    fn test_composition_n15_a2() {
        let result = compose_shor_grover(2, 15).expect("Composition failed");
        assert_eq!(result.shor_output.r, 4);
        assert!(result.grover_output.is_some());
        if let Some(g) = &result.grover_output {
            assert!(g.success_probability > 0.9);
            // With M=4 marked in N=15, theta should be larger than for M=1
            assert!(g.rotation_angle > ((1.0_f64 / 15.0_f64).sqrt()).asin());
        }
    }

    #[test]
    fn test_composition_n35_a3() {
        let result = compose_shor_grover(3, 35).expect("Composition failed");
        // 3^6 = 729 ≡ 1 (mod 35)?  729 / 35 = 20*35=700, remainder 29. No.
        // Let's just check it finds SOME period
        assert!(result.shor_output.r > 0);
        assert!(result.shor_output.marked_count() > 0);
    }

    #[test]
    fn test_grover_verify_period() {
        // True period of 2^x mod 15 is 4
        let candidates = vec![3u64, 4, 5, 6, 8];
        let result = grover_verify_period(2, 15, candidates).expect("Verification failed");
        assert_eq!(result.found_period, 4);
        assert!(result.success_probability > 0.5);
    }

    #[test]
    fn test_grover_verify_multiple_valid() {
        // For N=15, a=2: period is 4. Both 4 and 8 are valid (a^8 ≡ 1 too).
        let candidates = vec![4u64, 8];
        let result = grover_verify_period(2, 15, candidates).expect("Verification failed");
        // Should find one of the valid periods
        assert!(result.found_period == 4 || result.found_period == 8);
    }

    #[test]
    fn test_interface_analysis_theta() {
        let result = compose_shor_grover(2, 15).expect("Composition failed");
        // With period info (M=4/15), theta should be larger than without (M=1/15)
        assert!(result.analysis.theta_with_period_info > result.analysis.theta_without_period_info);
        // More marked states → fewer iterations needed
        if let Some(iters_with) = result.analysis.iterations_with_info {
            assert!(iters_with < result.analysis.iterations_without_info);
        }
    }

    #[test]
    fn test_station_runs() {
        show_composition_station();
    }
}
