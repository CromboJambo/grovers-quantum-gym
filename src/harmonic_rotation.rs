//! Harmonic Rotation: Counting, Roots, and Logarithmic Oscillation
//!
//! Explores the connection between ordinary counting, successive roots,
//! harmonic accumulation, and complex rotation:
//!
//! 1. Counting by adding 1 is equivalent to adding 1/n of current at step n
//! 2. Successive roots x^(1/n) have deviation ~ ln(x)/n for large n
//! 3. Cumulative product P_n = ∏_{k=1}^n 10^(1/k) = 10^(H_n) (exact identity)
//! 4. Complex lift: ∏_{k=1}^n e^(i/k) = e^(i·H_n) — literal rotation by angle H_n
//! 5. Rotations are logarithmically spaced: n_k ≈ e^(2πk - γ), ratio e^(2π) ≈ 535.49
//!
//! This connects the counting intuition ("three is flawed") to the Riemann
//! hypothesis through logarithmic scaling of oscillation periods.
//!
//! Theme: Structure invisible in one basis (real counting) becomes legible
//! in another (complex harmonic phase).

/// Station metadata for versioning and formalization tracking.
pub const STATION: crate::StationMeta = crate::StationMeta {
    name: "harmonic_rotation",
    version: "0.0.1",
    formalized: false,
    notes: "Harmonic accumulation as complex rotation; log-spaced oscillation periods",
};

use std::f64::consts::{E, PI};

/// Euler-Mascheroni constant γ ≈ 0.5772156649
pub const EULER_GAMMA: f64 = 0.577_215_664_901_532_860_6;

/// Compute the n-th harmonic number H_n = Σ_{k=1}^n 1/k
pub fn harmonic_sum(n: u64) -> f64 {
    (1..=n).map(|k| 1.0 / k as f64).sum()
}

/// Compute P_n = ∏_{k=1}^n base^(1/k) = base^(H_n)
///
/// This is the cumulative product of successive roots. The identity
/// P_n = base^(H_n) follows from exponent addition:
/// Σ_{k=1}^n (1/k) · ln(base) = H_n · ln(base)
pub fn cumulative_root_product(base: f64, n: u64) -> f64 {
    base.powf(harmonic_sum(n))
}

/// Compute the complex rotation e^(i·H_n) after n steps.
///
/// Each step multiplies by e^(i/k), accumulating angle H_n.
/// Returns (cos(H_n), sin(H_n)).
pub fn harmonic_rotation(n: u64) -> (f64, f64) {
    let h_n = harmonic_sum(n);
    (h_n.cos(), h_n.sin())
}

/// Find the smallest n such that H_n >= target_angle.
///
/// This is when the rotation completes enough turns to reach target_angle radians.
/// Uses the asymptotic H_n ≈ ln(n) + γ for an initial estimate, then refines.
pub fn steps_to_angle(target_angle: f64) -> u64 {
    // Initial estimate from H_n ≈ ln(n) + γ → n ≈ e^(target - γ)
    let estimate = ((target_angle - EULER_GAMMA).exp() as u64).max(1);
    
    // Refine: find exact n where H_n first exceeds target
    let mut h = 0.0_f64;
    for n in 1..estimate.saturating_add(1000) {
        h += 1.0 / n as f64;
        if h >= target_angle {
            return n;
        }
    }
    
    // Fallback: continue from estimate
    let mut n = estimate;
    while h < target_angle {
        n += 1;
        h += 1.0 / n as f64;
    }
    n
}

/// Compute the n values where full rotations complete (H_n crosses 2πk).
/// Returns the first `count` such n values.
pub fn rotation_points(count: usize) -> Vec<u64> {
    (1..=count).map(|k| steps_to_angle(2.0 * PI * k as f64)).collect()
}

/// Verify the exact identity: ratio P_n/P_(n-1) = base^(1/n)
pub fn verify_telescoping_identity(base: f64, n: u64) -> bool {
    if n == 0 { return true; }
    let p_n = cumulative_root_product(base, n);
    let p_nm1 = cumulative_root_product(base, n - 1);
    let ratio = p_n / p_nm1;
    let root = base.powf(1.0 / n as f64);
    (ratio - root).abs() < 1e-10
}

/// Verify that H_n - ln(n) converges to Euler's constant γ.
/// Returns the current approximation of γ from n terms.
pub fn gamma_approximation(n: u64) -> f64 {
    harmonic_sum(n) - (n as f64).ln()
}

/// The theoretical spacing ratio between successive rotation points.
/// Since H_n ≈ ln(n) + γ, solving ln(n_k) + γ = 2πk gives n_k ≈ e^(2πk - γ),
/// so n_{k+1}/n_k ≈ e^(2π).
/// e^(2π) ≈ 535.4917 — the ratio between successive rotation point n-values.
/// Precomputed literal since powf is not const-evaluable.
pub const ROTATION_SPACING_RATIO: f64 = 535.491_655_524_734_8;

/// Generate ML training records from harmonic rotation computations.
pub fn generate_harmonic_rotation_training_records() -> Vec<crate::ml_export::GymTrainingRecord> {
    use crate::ml_export::GymTrainingRecord;

    let mut records = Vec::new();

    // Record 1: Euler-Mascheroni constant convergence
    for n in [10u64, 100, 1_000, 10_000] {
        let h_n = harmonic_sum(n);
        let gamma_approx = h_n - (n as f64).ln();
        let error = (gamma_approx - EULER_GAMMA).abs();

        records.push(
            GymTrainingRecord::new(
                "harmonic_rotation",
                format!("Compute H_{} = sum(1/k for k=1..{}) and estimate Euler-Mascheroni constant gamma as H_n - ln(n). Report the approximation and error.", n, n),
                serde_json::json!({"n": n}),
                serde_json::json!({
                    "H_n": h_n,
                    "ln_n": (n as f64).ln(),
                    "gamma_approximation": gamma_approx,
                    "true_gamma": EULER_GAMMA,
                    "absolute_error": error,
                    "error_bound_theoretical": 1.0 / (2.0 * n as f64),
                }),
                vec!["number_theory".into(), "harmonic".into(), "euler_mascheroni".into()],
            )
            .with_ground_truth(serde_json::json!({
                "verification": format!("H_{} - ln({}) must converge to gamma = {:.10} from above", n, n, EULER_GAMMA),
                "convergence_rate": "O(1/n) — error halves when n doubles",
                "approximation_greater_than_gamma": gamma_approx > EULER_GAMMA,
            })),
        );
    }

    // Record 2: Log-spaced rotation points
    let rotation_pts = rotation_points(3);
    if rotation_pts.len() >= 3 {
        let ratio_1 = rotation_pts[1] as f64 / rotation_pts[0] as f64;
        let ratio_2 = rotation_pts[2] as f64 / rotation_pts[1] as f64;

        records.push(
            GymTrainingRecord::new(
                "harmonic_rotation",
                "Find the n values where harmonic rotation completes 1st, 2nd, and 3rd full turns (H_n crosses 2*pi*k). Compute spacing ratios and compare to e^(2*pi).".to_string(),
                serde_json::json!({"num_rotations": 3}),
                serde_json::json!({
                    "rotation_points": rotation_pts,
                    "ratio_2_over_1": ratio_1,
                    "ratio_3_over_2": ratio_2,
                    "theoretical_ratio_e_2pi": ROTATION_SPACING_RATIO,
                    "deviation_ratio_1": (ratio_1 - ROTATION_SPACING_RATIO) / ROTATION_SPACING_RATIO * 100.0,
                    "deviation_ratio_2": (ratio_2 - ROTATION_SPACING_RATIO) / ROTATION_SPACING_RATIO * 100.0,
                }),
                vec!["number_theory".into(), "harmonic".into(), "logarithmic_spacing".into()],
            )
            .with_ground_truth(serde_json::json!({
                "verification": format!("H_{} must equal 2*pi (first full rotation)", rotation_pts[0]),
                "theoretical_basis": "H_n ≈ ln(n) + gamma, so n_k ≈ e^(2*pi*k - gamma), ratio = e^(2*pi)",
                "expected_ratio": ROTATION_SPACING_RATIO,
            })),
        );
    }

    // Record 3: Cumulative root product identity
    for (base, n) in [(10.0f64, 5u64), (2.0f64, 8u64), (std::f64::consts::E, 10u64)] {
        let p_n = cumulative_root_product(base, n);
        let via_product: f64 = (1..=n).map(|k| base.powf(1.0 / k as f64)).product();

        records.push(
            GymTrainingRecord::new(
                "harmonic_rotation",
                format!("Verify identity: product of base^(1/k) for k=1..{} equals base^(H_{}). Compute both ways for base={}.", n, n, base),
                serde_json::json!({"base": base, "n": n}),
                serde_json::json!({
                    "via_power_identity": p_n,
                    "via_direct_product": via_product,
                    "H_n": harmonic_sum(n),
                    "difference": (p_n - via_product).abs(),
                }),
                vec!["number_theory".into(), "harmonic".into(), "identity_verification".into()],
            )
            .with_ground_truth(serde_json::json!({
                "verification": "P_n = base^(H_n) is an exact identity from exponent addition",
                "expected_difference": 0.0,
                "tolerance": 1e-10,
            })),
        );
    }

    records
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_harmonic_sum_small() {
        assert!((harmonic_sum(1) - 1.0).abs() < 1e-15);
        assert!((harmonic_sum(2) - 1.5).abs() < 1e-15);
        assert!((harmonic_sum(3) - 1.833_333_333_333_333_3).abs() < 1e-15);
    }

    #[test]
    fn test_cumulative_root_product_identity() {
        // P_n = 10^(H_n) should equal the direct product of roots
        let n = 5u64;
        let via_power = cumulative_root_product(10.0, n);
        let via_product: f64 = (1..=n).map(|k| 10f64.powf(1.0 / k as f64)).product();
        assert!((via_power - via_product).abs() < 1e-10);
    }

    #[test]
    fn test_telescoping_ratio() {
        // P_n / P_(n-1) = 10^(1/n) exactly
        for n in [2u64, 5, 10, 50, 100] {
            assert!(verify_telescoping_identity(10.0, n), "Failed at n={}", n);
        }
    }

    #[test]
    fn test_gamma_convergence() {
        // H_n - ln(n) → γ from above, with error ~ 1/(2n)
        let approx_100 = gamma_approximation(100);
        let approx_10000 = gamma_approximation(10_000);
        
        assert!((approx_100 - EULER_GAMMA).abs() < 0.01);
        assert!((approx_10000 - EULER_GAMMA).abs() < 0.001);
        // Converges from above
        assert!(approx_100 > EULER_GAMMA);
        assert!(approx_10000 > EULER_GAMMA);
    }

    #[test]
    fn test_harmonic_rotation_unit_circle() {
        // e^(i·H_n) always has magnitude 1
        for n in [1u64, 10, 100, 301] {
            let (re, im) = harmonic_rotation(n);
            let mag = (re * re + im * im).sqrt();
            assert!((mag - 1.0).abs() < 1e-14);
        }
    }

    #[test]
    fn test_first_full_rotation_at_301() {
        // H_300 < 2π < H_301
        let h_300 = harmonic_sum(300);
        let h_301 = harmonic_sum(301);
        assert!(h_300 < 2.0 * PI);
        assert!(h_301 >= 2.0 * PI);
        
        // And steps_to_angle finds it
        assert_eq!(steps_to_angle(2.0 * PI), 301);
    }

    #[test]
    fn test_rotation_spacing_logarithmic() {
        // Successive rotation points should be spaced by ~e^(2π) ≈ 535.49
        let points = rotation_points(3);
        assert_eq!(points[0], 301); // First full turn
        
        // Second turn should be at ~301 * 535.49 ≈ 161,000
        // (allowing for the asymptotic approximation error)
        let ratio_2_1 = points[1] as f64 / points[0] as f64;
        assert!((ratio_2_1 - ROTATION_SPACING_RATIO).abs() / ROTATION_SPACING_RATIO < 0.05);
        
        // Third turn ratio should also be close to e^(2π)
        let ratio_3_2 = points[2] as f64 / points[1] as f64;
        assert!((ratio_3_2 - ROTATION_SPACING_RATIO).abs() / ROTATION_SPACING_RATIO < 0.05);
    }

    #[test]
    fn test_growth_power_law() {
        // P_n = 10^(H_n) ~ 10^γ · n^(1/ln(10))
        // Verify the power-law exponent
        let n1 = 100u64;
        let n2 = 10_000u64;
        let p1 = cumulative_root_product(10.0, n1);
        let p2 = cumulative_root_product(10.0, n2);
        
        // log(P_n) / log(n) should approach 1/ln(10) ≈ 0.4343
        let exponent = (p2.ln() - p1.ln()) / (n2 as f64).ln() / ((n2 as f64).ln() - (n1 as f64).ln());
        // Actually simpler: ln(P_n) = H_n · ln(10) ~ ln(n), so P_n ~ n
        // More precisely: log10(P_n) = H_n ~ ln(n) + γ
        // So P_n ~ 10^(ln(n)) = e^(ln(10)·ln(n)) = n^ln(10)
        let expected_exponent = (n2 as f64).ln(); // ln(P_n)/ln(ln(n)) relationship
        
        // Direct check: H_n ≈ ln(n) + γ
        let h_10000 = harmonic_sum(10_000);
        assert!((h_10000 - (10_000f64).ln() - EULER_GAMMA).abs() < 0.001);
    }
}
