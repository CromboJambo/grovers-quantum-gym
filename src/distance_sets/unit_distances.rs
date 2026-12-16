//! Section 3 — Unit distances and two squares (paper 04 / family 167).
//!
//! Paper 04 thm:main (verified against upstream build/ LaTeX): there are
//! absolute constants 0 < C < ∞ and 1 ≤ β < 4/3 such that u(n) ≤ C·n^β for
//! every n ≥ 0, where u(n) = max unit-distance unordered pairs over n-point
//! planar sets. Equivalent to O(n^(4/3−δ)) for an absolute δ > 0 (the paper
//! states the equivalence). External formalization: lean/docs/167.md →
//! PlanarUnitDistances.lean (C·n^β form, 1 ≤ β < 4/3 — matches exactly).
//!
//! Exact-arithmetic design: unit-distance pairs on integer lattices are
//! squared-distance-1 pairs — fully decidable integer arithmetic. The
//! counting machinery is certified by two CLASSICAL identities (not from the
//! vendored papers; labeled as classical checks of our counter):
//! - Jacobi's two-square theorem: r₂(s) = 4·(d₁(s) − d₃(s)) for s ≥ 1,
//!   verified against brute-force representation counts for all s ≤ S.
//! - Gauss circle partial-sum identity: Σ_{s=0}^{N} r₂(s) = #{(a,b) ∈ ℤ² :
//!   a²+b² ≤ N}, verified for all N ≤ N₀.
//! Box-restricted pair counts at squared distance s are then exact weighted
//! refinements of r₂: count_unordered(s) = Σ_{v·v=s} (m−|vₓ|)(m−|v_y|)/2.
//! Lattice sparsity note: the m×m lattice has exactly 2m(m−1) ~ 2n unit
//! pairs — far below any n^(4/3−δ) worst case; the paper's δ is NOT
//! extractable from finite data (labeled).

use super::exact::{divisor_diff_mod4, gauss_circle_count, r2_bruteforce};

/// Unordered unit-distance pairs in the m×m integer lattice {0..m−1}²:
/// brute-force count and the closed formula 2m(m−1) (grid-graph edges).
pub fn unit_pairs_lattice(m: usize) -> (i128, i128) {
    let pts: Vec<(i128, i128)> = (0..(m as i128))
        .flat_map(|y| (0..(m as i128)).map(move |x| (x, y)))
        .collect();
    let mut brute = 0i128;
    for i in 0..pts.len() {
        for j in (i + 1)..pts.len() {
            let dx = pts[i].0 - pts[j].0;
            let dy = pts[i].1 - pts[j].1;
            if dx * dx + dy * dy == 1 {
                brute += 1;
            }
        }
    }
    let formula = 2i128 * (m as i128) * ((m - 1) as i128);
    (brute, formula)
}

/// Jacobi two-square verification: r₂(s) = 4·(d₁(s) − d₃(s)) for all 1 ≤ s ≤ S.
/// Returns (number of s checked, all-consistent flag) — records, never panics.
pub fn jacobi_check(S: i128) -> (usize, bool) {
    let mut checked = 0usize;
    let mut ok = true;
    for s in 1..=S {
        let brute = r2_bruteforce(s, super::exact::isqrt(s) + 1);
        ok &= brute == 4 * divisor_diff_mod4(s);
        checked += 1;
    }
    (checked, ok)
}

/// Gauss circle partial-sum verification: Σ_{s=0}^{N} r₂(s) = #{(a,b): a²+b² ≤ N}
/// for all 0 ≤ N ≤ N₀. Returns (number of N checked, all-consistent flag).
pub fn gauss_circle_check(N0: i128) -> (usize, bool) {
    let mut checked = 0usize;
    let mut ok = true;
    for N in 0..=N0 {
        let mut sum = 0i128;
        for s in 0..=N {
            sum += r2_bruteforce(s, super::exact::isqrt(s) + 1);
        }
        ok &= sum == gauss_circle_count(N);
        checked += 1;
    }
    (checked, ok)
}

/// Unordered pairs at squared distance s in the m×m lattice via difference
/// vectors: Σ_{v·v = s, |vᵢ| ≤ m−1} (m−|vₓ|)(m−|v_y|) / 2. Exact integer
/// arithmetic; each unordered pair is counted once per orientation, hence /2.
pub fn pairs_at_squared_distance(m: usize, s: i128) -> i128 {
    assert!(m >= 1 && s >= 1, "pairs_at_squared_distance: bad inputs");
    let bound = (m - 1) as i128;
    let mut total = 0i128;
    for vx in -bound..=bound {
        let rem = s - vx * vx;
        if rem < 0 {
            continue;
        }
        // vy² = rem; count both signs when vy ≠ 0.
        let vy = super::exact::isqrt(rem);
        if vy * vy != rem {
            continue;
        }
        if vy > bound {
            continue; // representation doesn't fit the box (would give negative positions)
        }
        for &sign in &[1i128, -1] {
            let vyy = sign * vy;
            if sign == -1 && vy == 0 {
                continue; // avoid double-counting vy = 0
            }
            total += (bound + 1 - vx.abs()) * (bound + 1 - vyy.abs());
        }
    }
    total / 2
}

/// Brute-force cross-check of `pairs_at_squared_distance` (O(m⁴), small m only).
pub fn pairs_at_squared_distance_bruteforce(m: usize, s: i128) -> i128 {
    let pts: Vec<(i128, i128)> = (0..(m as i128))
        .flat_map(|y| (0..(m as i128)).map(move |x| (x, y)))
        .collect();
    let mut count = 0i128;
    for i in 0..pts.len() {
        for j in (i + 1)..pts.len() {
            let dx = pts[i].0 - pts[j].0;
            let dy = pts[i].1 - pts[j].1;
            if dx * dx + dy * dy == s {
                count += 1;
            }
        }
    }
    count
}

/// Display section 3. Returns true when every exact check passed.
pub fn print_unit_section() -> bool {
    let mut ok = true;
    println!();
    println!("── 3. UNIT DISTANCES AND TWO SQUARES (paper 04, family 167) ───────────");
    println!("   thm:main (verified vs upstream LaTeX): ∃ absolute 0 < C < ∞ and");
    println!("   1 ≤ β < 4/3 with u(n) ≤ C·n^β for every n ≥ 0 — a fixed power saving");
    println!("   over the classical 4/3 exponent (equivalently O(n^(4/3−δ))).");
    println!("   External formalization: lean/docs/167.md → PlanarUnitDistances.lean,");
    println!("   in exactly this C·n^β form with 1 ≤ β < 4/3.");
    println!();

    // 3a. Jacobi certification of the counting machinery.
    println!("   3a. COUNTING-MACHINERY CERTIFICATION — two classical identities");
    println!("       (classical theorems, NOT from the vendored papers; they certify our");
    println!("        exact distance counters against known mathematics):");
    println!();
    let (n_jacobi, jacobi_ok) = jacobi_check(300);
    ok &= jacobi_ok;
    println!(
        "       Jacobi two-square: r₂(s) = 4·(d₁(s) − d₃(s)) verified for all {} s ≤ 300 {}",
        n_jacobi,
        if jacobi_ok { "✓" } else { "✗ MISMATCH" }
    );
    let (n_gauss, gauss_ok) = gauss_circle_check(150);
    ok &= gauss_ok;
    println!(
        "       Gauss circle partial sums: Σ_{{s≤N}} r₂(s) = #{{(a,b): a²+b² ≤ N}} verified for every N ≤ 150 ({} values) {}",
        n_gauss,
        if gauss_ok { "✓" } else { "✗ MISMATCH" }
    );
    println!();

    // 3b. Unit-distance pairs on lattices: formula vs brute force.
    println!("   3b. UNIT-PAIR COUNTS ON INTEGER LATTICES (exact; squared distance = 1");
    println!("       is fully decidable — no irrational arithmetic anywhere):");
    println!();
    println!("       {:>4} {:>8} {:>10} {:>12} {:>10}", "m", "n=m²", "brute", "2m(m−1)", "pairs/n");
    for m in [2usize, 3, 5, 8, 12, 16, 20] {
        let (brute, formula) = unit_pairs_lattice(m);
        ok &= brute == formula;
        let n = (m * m) as i128;
        println!(
            "       {:>4} {:>8} {:>10} {:>12} {:>10.3}",
            m,
            n,
            brute,
            formula,
            brute as f64 / n as f64
        );
    }
    println!();
    println!("       The lattice unit-distance graph has ~2n edges — LINEAR in n, far");
    println!("       below any n^(4/3−δ) worst case. Lattices are nowhere near the");
    println!("       extremal configurations paper 04 bounds; the theorem's δ is a");
    println!("       worst-case constant and is NOT extractable from finite data.");
    println!();

    // 3c. Box-restricted pair counts as weighted refinements of r₂.
    println!("   3c. PAIRS AT SQUARED DISTANCE s IN THE 16×16 LATTICE");
    println!("       (difference-vector formula Σ_(v·v=s) (m−|vₓ|)(m−|v_y|)/2, exact;");
    println!("        cross-checked against brute force; r₂(s) shown for context):");
    println!();
    println!(
        "       {:>4} {:>10} {:>12} {:>10} {:>14}",
        "s", "r₂(s)", "pairs (m=16)", "ratio", "brute ✓"
    );
    let m = 16usize;
    for s in [1i128, 2, 5, 10, 25, 50] {
        let pairs = pairs_at_squared_distance(m, s);
        let brute = pairs_at_squared_distance_bruteforce(m, s);
        ok &= pairs == brute;
        let r2 = r2_bruteforce(s, super::exact::isqrt(s) + 1);
        // Weighted-refinement context: pairs ≈ r₂·m²/2 when the box is large.
        let ideal = r2 * (m as i128) * (m as i128) / 2;
        println!(
            "       {:>4} {:>10} {:>12} {:>10.3} {:>14}",
            s,
            r2,
            pairs,
            if ideal > 0 { pairs as f64 / ideal as f64 } else { 0.0 },
            if pairs == brute { "✓" } else { "✗" }
        );
    }
    println!();
    println!("       The ratio column approaches 1 as the box outgrows sqrt(s): each");
    println!("       representation v of s contributes (m−|vₓ|)(m−|v_y|) positions, so");
    println!("       box counts are exact weighted refinements of r₂ — the same integer");
    println!("       function that certifies Section 2's circle configurations.");
    ok
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unit_pair_formula_matches_brute() {
        for m in [2usize, 3, 4, 5, 8, 12] {
            let (brute, formula) = unit_pairs_lattice(m);
            assert_eq!(brute, formula, "m={}", m);
            assert_eq!(formula, 2 * (m as i128) * ((m - 1) as i128));
        }
    }

    #[test]
    fn jacobi_and_gauss_checks_pass() {
        let (n, ok) = jacobi_check(80);
        assert_eq!(n, 80);
        assert!(ok);
        let (n, ok) = gauss_circle_check(40);
        assert_eq!(n, 41); // N = 0..=40 inclusive
        assert!(ok);
    }

    #[test]
    fn difference_vector_matches_bruteforce() {
        for m in [3usize, 5, 8] {
            for s in [1i128, 2, 4, 5, 8, 9, 10, 16, 25] {
                let a = pairs_at_squared_distance(m, s);
                let b = pairs_at_squared_distance_bruteforce(m, s);
                assert_eq!(a, b, "m={} s={}", m, s);
            }
        }
    }

    #[test]
    fn known_small_counts() {
        // 5×5 lattice, s=1: grid graph edges = 2·5·4 = 40.
        assert_eq!(pairs_at_squared_distance(5, 1), 40);
        // 5×5 lattice, s=2 (diagonal neighbors): 2·4·4 = 32... verify via
        // difference vectors: v ∈ {(±1,±1)}: each contributes (5−1)(5−1) = 16;
        // 4 representations → 64 ordered → 32 unordered.
        assert_eq!(pairs_at_squared_distance(5, 2), 32);
        // s=4: v ∈ {(±2,0),(0,±2)}: each (5−2)(5) = 15 → 60 ordered → 30.
        assert_eq!(pairs_at_squared_distance(5, 4), 30);
    }

    #[test]
    fn r2_known_values() {
        // r₂(1) = 4 (±1,0),(0,±1); r₂(25) = 12; r₂(0) = 1.
        assert_eq!(r2_bruteforce(0, 1), 1);
        assert_eq!(r2_bruteforce(1, 2), 4);
        assert_eq!(r2_bruteforce(25, 6), 12);
        // Jacobi cross-check on those.
        assert_eq!(4 * divisor_diff_mod4(25), 12);
    }
}