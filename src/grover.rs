//! Grover's search algorithm - classical simulation of amplitude amplification.
//!
//! Demonstrates O(√N) speedup over classical O(N) linear search for unstructured
//! search problems, using probability amplitude manipulation.

/// Oracle trait: given a candidate index, returns true if it's the target.

/// Station metadata for versioning and formalization tracking.
pub const STATION: crate::StationMeta = crate::StationMeta {
    name: "grover",
    version: "0.0.1",
    formalized: false,
    notes: "Grover's search — O(√N) amplitude amplification",
};


pub trait GroverOracle {
    fn evaluate(&self, x: usize) -> bool;
}

/// Classical linear search baseline.
pub fn linear_search<F>(n: usize, oracle: F) -> Option<usize>
where
    F: Fn(usize) -> bool,
{
    for i in 0..n {
        if oracle(i) {
            return Some(i);
        }
    }
    None
}

/// Grover's search algorithm (classical simulation).
///
/// Simulates the quantum circuit using probability amplitudes as complex numbers.
/// Returns the found index, or None if iterations exhausted.
pub fn grover_search<F>(n: usize, oracle: F) -> Option<usize>
where
    F: Fn(usize) -> bool + Clone,
{
    // Count marked states to determine optimal iterations
    let mut marked_count = 0;
    for i in 0..n {
        if oracle(i) {
            marked_count += 1;
        }
    }

    if marked_count == 0 {
        return None;
    }

    // Optimal iterations: π/4 * sqrt(N/M) where M is number of marked states
    let iterations =
        ((std::f64::consts::PI / 4.0) * (n as f64 / marked_count as f64).sqrt()) as usize;
    if iterations < 1 {
        return Some(0); // Trivial case
    }

    // Initialize uniform superposition: all amplitudes equal
    let mut amplitudes = vec![1.0 / (n as f64).sqrt(); n];

    for _ in 0..iterations {
        // Oracle step: flip phase of marked state(s)
        for i in 0..n {
            if oracle(i) {
                amplitudes[i] = -amplitudes[i];
            }
        }

        // Diffusion operator: reflect about mean
        let mean: f64 = amplitudes.iter().sum::<f64>() / (n as f64);
        for i in 0..n {
            amplitudes[i] = 2.0 * mean - amplitudes[i];
        }
    }

    // Measure: find index with highest probability amplitude
    let mut best_idx = 0;
    let mut best_prob = f64::NEG_INFINITY;
    for (i, &amp) in amplitudes.iter().enumerate() {
        let prob = amp * amp;
        if prob > best_prob {
            best_prob = prob;
            best_idx = i;
        }
    }

    // Verify the result satisfies the oracle
    if oracle(best_idx) {
        Some(best_idx)
    } else {
        None
    }
}

/// Detailed Grover search result with full probability curve.
pub struct GroverSearchResult {
    pub n: usize,
    pub marked_count: usize,
    pub optimal_iterations: usize,
    pub found_index: Option<usize>,
    pub success_probability: f64,
    /// Probability of measuring a marked state after each iteration (0..=optimal_iterations).
    pub probability_curve: Vec<f64>,
    /// Rotation angle θ = arcsin(√(M/N)) in radians.
    pub rotation_angle: f64,
}

/// Grover's search with detailed output for ML training data generation.
///
/// Returns the full probability curve after each iteration, enabling
/// analysis of amplitude amplification dynamics and generation of
/// structured training records with ground truth.
pub fn grover_search_detailed<F>(n: usize, oracle: F) -> Option<GroverSearchResult>
where
    F: Fn(usize) -> bool + Clone,
{
    // Count marked states
    let mut marked_count = 0;
    for i in 0..n {
        if oracle(i) {
            marked_count += 1;
        }
    }
    if marked_count == 0 {
        return None;
    }

    // Rotation angle: θ = arcsin(√(M/N))
    let sin_theta = (marked_count as f64 / n as f64).sqrt();
    let rotation_angle = sin_theta.asin();

    // Optimal iterations: π/(4θ) ≈ k*π/(4√N) for small M/N
    let optimal_iterations = ((std::f64::consts::PI / 4.0) / rotation_angle).round() as usize;
    if optimal_iterations < 1 {
        return None;
    }

    // Initialize uniform superposition
    let mut amplitudes = vec![1.0 / (n as f64).sqrt(); n];

    // Track probability of marked states after each iteration
    let mut probability_curve = Vec::with_capacity(optimal_iterations + 1);

    // Initial state (iteration 0): all probabilities equal
    let initial_marked_prob = marked_count as f64 / n as f64;
    probability_curve.push(initial_marked_prob);

    for _ in 0..optimal_iterations {
        // Oracle step: flip phase of marked states
        for i in 0..n {
            if oracle(i) {
                amplitudes[i] = -amplitudes[i];
            }
        }

        // Diffusion operator: reflect about mean
        let mean: f64 = amplitudes.iter().sum::<f64>() / (n as f64);
        for i in 0..n {
            amplitudes[i] = 2.0 * mean - amplitudes[i];
        }

        // Compute probability of measuring a marked state
        let marked_prob: f64 = amplitudes.iter()
            .enumerate()
            .filter(|(i, _)| oracle(*i))
            .map(|(_, &amp)| amp * amp)
            .sum();
        probability_curve.push(marked_prob);
    }

    // Find the best index (highest amplitude)
    let mut best_idx = 0;
    let mut best_prob = f64::NEG_INFINITY;
    for (i, &amp) in amplitudes.iter().enumerate() {
        let prob = amp * amp;
        if prob > best_prob {
            best_prob = prob;
            best_idx = i;
        }
    }

    let found_index = if oracle(best_idx) { Some(best_idx) } else { None };
    let success_probability = probability_curve.last().copied().unwrap_or(0.0);

    Some(GroverSearchResult {
        n,
        marked_count,
        optimal_iterations,
        found_index,
        success_probability,
        probability_curve,
        rotation_angle,
    })
}

/// Generate ML training records from Grover's search across parameter space.
///
/// Produces structured data with ground truth: each record contains the
/// full probability curve and independently verifiable expected values.
pub fn generate_grover_training_records() -> Vec<crate::ml_export::GymTrainingRecord> {
    use crate::ml_export::GymTrainingRecord;

    let mut records = Vec::new();

    // Parameter space: various N and k (marked count) combinations
    let configs: Vec<(usize, usize)> = vec![
        (16, 1), (16, 2), (16, 4),
        (64, 1), (64, 2), (64, 4), (64, 8),
        (256, 1), (256, 2), (256, 4),
        (1024, 1), (1024, 2),
    ];

    for (n, k) in configs {
        // Oracle: first k states are marked
        let result = grover_search_detailed(n, |x| x < k);
        let Some(result) = result else { continue };

        // Ground truth: expected optimal iterations from the formula
        let expected_iterations = (std::f64::consts::PI * 0.25 / (k as f64 / n as f64).sqrt().asin())
            .round() as usize;

        records.push(
            GymTrainingRecord::new(
                "grover",
                format!(
                    "Run Grover's search on N={} items with k={} marked solutions. \
                     Report the rotation angle, optimal iterations, success probability, \
                     and the probability of measuring a marked state after each iteration.",
                    n, k
                ),
                serde_json::json!({"N": n, "k": k}),
                serde_json::json!({
                    "rotation_angle_rad": result.rotation_angle,
                    "optimal_iterations": result.optimal_iterations,
                    "success_probability": result.success_probability,
                    "found_index": result.found_index,
                    "probability_curve": result.probability_curve,
                    "classical_baseline_iterations": n / k,  // Expected linear search cost
                }),
                vec!["quantum".into(), "grover".into(), "amplitude_amplification".into()],
            )
            .with_ground_truth(serde_json::json!({
                "expected_optimal_iterations_formula": "round(pi/(4*arcsin(sqrt(k/N))))",
                "expected_optimal_iterations": expected_iterations,
                "classical_expected_queries": n / k,
                    "quantum_iterations": result.optimal_iterations,
                    "speedup_vs_classical": format!("~{}x (Grover: {} iters vs classical: {} queries)",
                        ((n / k) as f64 / result.optimal_iterations as f64).round() as usize,
                        result.optimal_iterations, n / k),
                "verification": format!("k={} marked states in N={}, sin(theta)={:.6}", k, n, (k as f64 / n as f64).sqrt()),
            })),
        );
    }

    records
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_linear_search_basic() {
        let result = linear_search(10, |x| x == 7);
        assert_eq!(result, Some(7));
    }

    #[test]
    fn test_grover_search_small() {
        // Search for value 3 in space of size 8
        let result = grover_search(8, |x| x == 3);
        assert_eq!(result, Some(3));
    }

    #[test]
    fn test_grover_search_larger() {
        // Search for value 42 in space of size 100
        let result = grover_search(100, |x| x == 42);
        assert_eq!(result, Some(42));
    }

    #[test]
    fn test_grover_multiple_targets() {
        // Multiple marked states: multiples of 3 in range [0, 9)
        // Grover should find one of them
        let result = grover_search(10, |x| x % 3 == 0);
        assert!(result.is_some());
        // Verify it's actually a multiple of 3
        let found = result.unwrap();
        assert_eq!(found % 3, 0, "Found {} which is not a multiple of 3", found);
    }
}
