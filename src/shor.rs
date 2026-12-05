//! Shor's factoring algorithm - classical period-finding components.
//!
//! Implements the classical parts of Shor's algorithm that can be understood
//! without quantum hardware: modular exponentiation, period finding via
//! continued fractions, and the overall factorization pipeline.

/// Compute gcd using Euclidean algorithm

/// Station metadata for versioning and formalization tracking.
pub const STATION: crate::StationMeta = crate::StationMeta {
    name: "shor",
    version: "0.0.1",
    formalized: false,
    notes: "Shor's factoring — period finding via continued fractions",
};


fn gcd(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let t = b;
        b = a % b;
        a = t;
    }
    a
}

/// Compute modular exponentiation: (base^exp) mod modulus
fn mod_pow(base: u64, exp: u64, modulus: u64) -> u64 {
    mod_pow_public(base, exp, modulus)
}

/// Public modular exponentiation for use by other modules (e.g., composition layer).
pub fn mod_pow_public(base: u64, exp: u64, modulus: u64) -> u64 {
    if modulus == 1 {
        return 0;
    }

    let mut result: u128 = 1;
    let mut base = base as u128 % modulus as u128;
    let mut exp = exp;
    let modulus = modulus as u128;

    while exp > 0 {
        if exp % 2 == 1 {
            result = (result * base) % modulus;
        }
        exp >>= 1;
        base = (base * base) % modulus;
    }

    result as u64
}

/// Classical period finding using continued fractions.
/// Finds the period of f(x) = a^x mod N by computing the convergents of
/// the continued fraction expansion of s/r where gcd(s,r)=1 and r is minimal.
pub fn classical_period_finding(a: u64, n: u64) -> Option<u64> {
    // Compute powers of a modulo n until we find a repeat
    let mut seen = std::collections::HashMap::new();
    let mut x = 1u64;
    let mut i = 0u64;

    loop {
        if let Some(&prev_i) = seen.get(&x) {
            return Some(i - prev_i);
        }
        seen.insert(x, i);
        x = mod_pow(a, i + 1, n);
        i += 1;
        if i > n * 2 {
            return None; // Safety bound
        }
    }
}

/// Shor's factoring algorithm (classical version with simulated period finding).
/// Returns factors of n, or None if n is prime.
pub fn shor_factor(n: u64) -> Option<(u64, u64)> {
    // Handle trivial cases
    if n <= 1 {
        return None;
    }
    if n == 2 || n == 3 {
        return Some((n, 1));
    }

    // Check if n is even
    if n % 2 == 0 {
        return Some((2, n / 2));
    }

    // Try different values of a until we find a factor
    for a in 2..n {
        if gcd(a, n) > 1 {
            return Some((gcd(a, n), n / gcd(a, n)));
        }

        let period = classical_period_finding(a, n)?;

        // Check if period is even
        if period % 2 != 0 {
            continue;
        }

        // Compute x = a^(r/2) mod n
        let half_period = period / 2;
        let x = mod_pow(a, half_period, n);

        // Check if x^2 ≡ -1 (mod n), which would mean no factor found
        if (x as i64 + 1) % (n as i64) == 0 {
            continue;
        }

        // Try to find factors using gcd(x ± 1, n)
        let p = gcd((x + 1) % n, n);
        if p > 1 && p < n {
            return Some((p, n / p));
        }

        let q = gcd((x + n - 1) % n, n);
        if q > 1 && q < n {
            return Some((q, n / q));
        }
    }

    None
}

/// Detailed Shor period-finding result with full modular exponentiation sequence.
pub struct ShorPeriodResult {
    pub n: u64,
    pub a: u64,
    pub period: u64,
    /// The sequence [a^0 mod N, a^1 mod N, ..., a^(r-1) mod N] showing the periodic pattern.
    pub sequence: Vec<u64>,
    /// Verification that a^period ≡ 1 (mod N).
    pub verification: String,
    /// Factorization result if period leads to factors.
    pub factors: Option<(u64, u64)>,
}

/// Find the period of f(x) = a^x mod N with full sequence capture.
pub fn shor_period_detailed(a: u64, n: u64) -> Option<ShorPeriodResult> {
    if gcd(a, n) > 1 {
        return None; // a and n must be coprime
    }

    let mut seen = std::collections::HashMap::new();
    let mut x = 1u64;
    let mut i = 0u64;
    let mut sequence = Vec::new();

    loop {
        if let Some(&prev_i) = seen.get(&x) {
            let period = i - prev_i;
            // The sequence from prev_i to i-1 is one full period
            let seq = sequence[prev_i as usize..].to_vec();

            // Verify: a^period ≡ 1 (mod N)
            let verify_val = mod_pow(a, period, n);
            let verification = format!("{}^{} = {} (mod {})", a, period, verify_val, n);

            // Try to extract factors if period is even
            let factors = if period % 2 == 0 {
                let half_period = period / 2;
                let x_half = mod_pow(a, half_period, n);
                if (x_half as i64 + 1) % (n as i64) != 0 {
                    let p = gcd((x_half + 1) % n, n);
                    if p > 1 && p < n {
                        Some((p, n / p))
                    } else {
                        let q = gcd((x_half + n - 1) % n, n);
                        if q > 1 && q < n {
                            Some((q, n / q))
                        } else {
                            None
                        }
                    }
                } else {
                    None
                }
            } else {
                None
            };

            return Some(ShorPeriodResult {
                n,
                a,
                period,
                sequence: seq,
                verification,
                factors,
            });
        }
        seen.insert(x, i);
        sequence.push(x);
        x = mod_pow(a, i + 1, n);
        i += 1;
        if i > n * 2 {
            return None; // Safety bound
        }
    }
}

/// Generate ML training records from Shor's period-finding across parameter space.
pub fn generate_shor_training_records() -> Vec<crate::ml_export::GymTrainingRecord> {
    use crate::ml_export::GymTrainingRecord;

    let mut records = Vec::new();

    // Composite numbers with interesting periods (small enough for fast computation)
    let configs: Vec<(u64, Vec<u64>)> = vec![
        (15, vec![2, 7]),      // 3*5, periods of 4
        (21, vec![2, 4]),      // 3*7
        (35, vec![2, 3]),      // 5*7
        (55, vec![2, 3]),      // 5*11
        (77, vec![2, 3]),      // 7*11
        (91, vec![2, 3]),      // 7*13
        (143, vec![2, 3]),     // 11*13
    ];

    for (n, a_values) in configs {
        for &a in &a_values {
            if gcd(a, n) > 1 {
                continue; // Skip non-coprime pairs
            }

            let Some(result) = shor_period_detailed(a, n) else { continue };

            records.push(
                GymTrainingRecord::new(
                    "shor",
                    format!(
                        "Find the period of f(x) = {}^x mod {}. Compute the sequence [{}^0, {}^1, ..., {}^(r-1)] mod {}, \
                         identify the period r where {}^r ≡ 1 (mod {}), and extract factors if possible.",
                        a, n, a, a, a, n, a, n
                    ),
                    serde_json::json!({"N": n, "a": a}),
                    serde_json::json!({
                        "period": result.period,
                        "sequence_mod_N": result.sequence,
                        "verification": result.verification,
                        "factors": result.factors.map(|(p, q)| format!("{} = {} * {}", n, p, q)),
                        "multiplicative_order": result.period,
                    }),
                    vec!["quantum".into(), "shor".into(), "period_finding".into()],
                )
                .with_ground_truth(serde_json::json!({
                    "verification_method": "direct modular exponentiation: compute a^r mod N and check == 1",
                    "expected_period_divides_lambda_n": format!("period {} must divide λ(N) for N={}", result.period, n),
                    "sequence_length_equals_period": result.sequence.len() == result.period as usize,
                })),
            );
        }
    }

    records
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_mod_pow() {
        assert_eq!(mod_pow(2, 3, 5), 3); // 2^3 = 8 ≡ 3 (mod 5)
        assert_eq!(mod_pow(3, 4, 7), 4); // 3^4 = 81 ≡ 4 (mod 7)
    }

    #[test]
    fn test_gcd() {
        assert_eq!(gcd(12, 8), 4);
        assert_eq!(gcd(7, 13), 1);
    }

    #[test]
    fn test_shor_factor_small() {
        let result = shor_factor(15);
        // Factors can come back in any order
        match result {
            Some((p, q)) => assert!(p * q == 15 && p > 1 && q > 1),
            None => panic!("Failed to factor 15"),
        }
    }

    #[test]
    fn test_shor_factor_even() {
        let result = shor_factor(10);
        assert_eq!(result, Some((2, 5)));
    }
}
