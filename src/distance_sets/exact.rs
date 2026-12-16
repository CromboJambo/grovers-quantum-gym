//! Exact integer helpers for the distance_sets station.
//!
//! Helper-core pattern copied from `src/projection_convex/exact.rs` (the
//! regression-tested core); this station's claims are integer-only — squared
//! distances between lattice points are integers, and sqrt is injective on
//! nonnegatives, so distinctness of squared distances matches the papers'
//! ‖·‖₂ convention exactly. No rational arithmetic needed here.
//!
//! Two pinned pitfalls carried over from projection_convex (regression-tested
//! there, must not regress here):
//! - `ipow` must skip the base squaring once the exponent is exhausted — an
//!   unconditional final square overflows even when the result fits
//!   (ipow(20,20): 20³² > i128::MAX).
//! - Integer roots are computed with checked arithmetic and verified by
//!   squaring back (see `isqrt`/`iroot`).

/// Integer power with checked multiplication. Right-to-left binary
/// exponentiation; the base squaring is skipped once the exponent is exhausted.
pub fn ipow(base: i128, e: u32) -> i128 {
    let mut acc = 1i128;
    let mut b = base;
    let mut e = e;
    while e > 0 {
        if e & 1 == 1 {
            acc = acc.checked_mul(b).expect("ipow overflow");
        }
        e >>= 1;
        if e > 0 {
            b = b.checked_mul(b).expect("ipow overflow");
        }
    }
    acc
}

/// Exact integer square root (floor), Newton iteration with a bit-length seed.
pub fn isqrt(n: i128) -> i128 {
    assert!(n >= 0, "isqrt: negative input");
    if n == 0 {
        return 0;
    }
    // Seed from bit length: x = 2^ceil(bitlen/2) ≥ sqrt(n). Since n < 2^127,
    // x ≤ 2^64 — no overflow in the seed or the first Newton step. (A doubling
    // seed with an overflow guard can stall BELOW sqrt for huge n, and this
    // iteration pattern only descends — boundary-tested at n = 2^126.)
    let bl = 128 - (n as u128).leading_zeros();
    let mut x: i128 = 1i128 << ((bl + 1) / 2);
    // Newton from above: iterates stay in [sqrt(n), x₀], monotonically
    // descending; break at the first x with x² ≤ n, which is floor(sqrt(n)).
    loop {
        let y = (x + n / x) / 2;
        if y >= x {
            break;
        }
        x = y;
    }
    // Verify: x² ≤ n, and x is maximal when (x+1)² cannot overflow.
    debug_assert!(x * x <= n, "isqrt: under-estimate");
    if x < (1i128 << 62) {
        debug_assert!((x + 1) * (x + 1) > n, "isqrt: over-estimate");
    }
    x
}

/// Largest t ≥ 0 with t^k ≤ n (exact integer k-th root, floor). Binary search
/// with checked powers; k small (2..=8 in this station).
pub fn iroot(n: i128, k: u32) -> i128 {
    assert!(n >= 0 && k >= 1, "iroot: bad input");
    if n == 0 || k == 1 {
        return n;
    }
    // Upper bound: double while the power still fits and stays ≤ n.
    let mut hi: i128 = 2;
    while hi <= n && ipow_checked(hi, k).is_some() && ipow_checked(hi, k).unwrap() <= n {
        hi *= 2;
    }
    // Binary search on [lo, hi): find largest t with t^k ≤ n.
    let mut lo = 0i128;
    while lo + 1 < hi {
        let mid = lo + (hi - lo) / 2;
        match ipow_checked(mid, k) {
            Some(v) if v <= n => lo = mid,
            _ => hi = mid,
        }
    }
    lo
}

/// Checked integer power for the root search (None on overflow).
fn ipow_checked(base: i128, e: u32) -> Option<i128> {
    let mut acc = 1i128;
    let mut b = base;
    let mut e = e;
    while e > 0 {
        if e & 1 == 1 {
            acc = acc.checked_mul(b)?;
        }
        e >>= 1;
        if e > 0 {
            b = b.checked_mul(b)?;
        }
    }
    Some(acc)
}

/// Sign of a divisor's residue mod 4: +1 for d ≡ 1, −1 for d ≡ 3, 0 for even.
fn mod4_sign(d: i128) -> i128 {
    match d % 4 {
        1 => 1,
        3 => -1,
        _ => 0,
    }
}

/// d₁(s) − d₃(s): divisors of s congruent to 1 mod 4 minus those congruent to
/// 3 mod 4 (even divisors contribute 0). Jacobi's two-square theorem states
/// r₂(s) = 4·(d₁(s) − d₃(s)) for s ≥ 1.
pub fn divisor_diff_mod4(s: i128) -> i128 {
    assert!(s >= 1, "divisor_diff_mod4: need s ≥ 1");
    let mut diff = 0i128;
    let mut d = 1i128;
    while d * d <= s {
        if s % d == 0 {
            diff += mod4_sign(d);
            let other = s / d;
            if other != d {
                diff += mod4_sign(other);
            }
        }
        d += 1;
    }
    diff
}

/// Brute-force count of ORDERED integer pairs (a,b) with a² + b² = s, over the
/// full lattice (ground truth for verifying Jacobi at small s). `bound` must
/// satisfy bound² ≥ s so no representation is missed.
pub fn r2_bruteforce(s: i128, bound: i128) -> i128 {
    assert!(s >= 0 && bound * bound >= s, "r2_bruteforce: bad inputs");
    let mut count = 0i128;
    for a in -bound..=bound {
        let rem = s - a * a;
        if rem < 0 {
            continue;
        }
        let b = isqrt(rem);
        if b * b == rem {
            // (a, ±b): two orderings unless b = 0.
            count += if b == 0 { 1 } else { 2 };
        }
    }
    count
}

/// #{(a,b) ∈ ℤ² : a² + b² ≤ N} — one side of the Gauss circle partial-sum
/// identity Σ_{s=0}^{N} r₂(s).
pub fn gauss_circle_count(N: i128) -> i128 {
    assert!(N >= 0, "gauss_circle_count: negative N");
    let bound = isqrt(N);
    let mut count = 0i128;
    for a in -bound..=bound {
        let rem = N - a * a;
        if rem < 0 {
            continue;
        }
        let b = isqrt(rem);
        // b ranges over −b..=b → 2b+1 values.
        count += 2 * b + 1;
    }
    count
}

/// All lattice points (a,b) ∈ ℤ² with a² + b² = r², including signs and order
/// variants — the Gaussian-integer representation count r₂(r²).
pub fn circle_lattice_points(r: i128) -> Vec<(i128, i128)> {
    assert!(r >= 0, "circle_lattice_points: negative radius");
    let mut pts = Vec::new();
    for a in -r..=r {
        let rem = r * r - a * a;
        if rem < 0 {
            continue;
        }
        let b = isqrt(rem);
        if b * b == rem {
            pts.push((a, b));
            if b != 0 {
                pts.push((a, -b));
            }
        }
    }
    pts
}

/// Squared distance between two integer points.
pub fn sq_dist(p: (i128, i128), q: (i128, i128)) -> i128 {
    let dx = p.0 - q.0;
    let dy = p.1 - q.1;
    dx * dx + dy * dy
}

/// Number of distinct nonzero squared distances among all pairs of points in P
/// (the |Δ(P)| count, in squared-distance form). Exact integer arithmetic.
pub fn distinct_squared_distances(points: &[(i128, i128)]) -> i128 {
    let mut set = std::collections::BTreeSet::new();
    for i in 0..points.len() {
        for j in (i + 1)..points.len() {
            set.insert(sq_dist(points[i], points[j]));
        }
    }
    set.len() as i128
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ipow_regression() {
        // projection_convex pinned bugs must not regress here.
        assert_eq!(ipow(20, 20), 104857600000000000000000000); // 20²⁰ = 1.048576×10²⁶
        assert_eq!(ipow(2, 62), 4611686018427387904);
        assert_eq!(ipow(5, 0), 1);
        assert_eq!(ipow(3, 40), 12157665459056928801);
    }

    #[test]
    fn isqrt_exact() {
        assert_eq!(isqrt(0), 0);
        assert_eq!(isqrt(1), 1);
        assert_eq!(isqrt(10 * 10), 10);
        assert_eq!(isqrt(99), 9);
        assert_eq!(isqrt(100), 10);
        // boundary: (2⁶³)² = 2¹²⁶ fits i128; sqrt is exactly 2⁶³.
        assert_eq!(isqrt(ipow(2, 126)), ipow(2, 63));
        // exact squares and near-squares
        for x in [1i128, 2, 3, 10, 99, 1000, 12345] {
            assert_eq!(isqrt(x * x), x);
            assert_eq!(isqrt(x * x - 1), x - 1);
        }
    }

    #[test]
    fn iroot_exact() {
        assert_eq!(iroot(0, 3), 0);
        assert_eq!(iroot(27, 3), 3);
        assert_eq!(iroot(28, 3), 3);
        assert_eq!(iroot(16, 4), 2);
        assert_eq!(iroot(80, 4), 2); // 3⁴ = 81 > 80
        assert_eq!(iroot(81, 4), 3);
    }

    #[test]
    fn jacobi_two_square_on_small_range() {
        // r₂(s) = 4·(d₁(s) − d₃(s)) — verify against brute force for all s ≤ 120.
        for s in 1..=120i128 {
            let brute = r2_bruteforce(s, isqrt(s) + 1);
            assert_eq!(brute, 4 * divisor_diff_mod4(s), "Jacobi failed at s={}", s);
        }
    }

    #[test]
    fn gauss_circle_partial_sum_identity() {
        // Σ_{s=0}^{N} r₂(s) = #{(a,b) : a²+b² ≤ N} for all N ≤ 60.
        for N in 0..=60i128 {
            let mut sum = 0i128;
            for s in 0..=N {
                sum += r2_bruteforce(s, isqrt(s) + 1);
            }
            assert_eq!(sum, gauss_circle_count(N), "Gauss circle identity failed at N={}", N);
        }
    }

    #[test]
    fn circle_points_match_jacobi() {
        // Lattice points on x²+y² = r² must equal r₂(r²) = 4(d₁ − d₃).
        for r in [1i128, 5, 25, 65] {
            let pts = circle_lattice_points(r);
            assert_eq!(pts.len() as i128, 4 * divisor_diff_mod4(r * r), "r={}", r);
        }
        // Known values: r=5 → 12 points (±3,±4),(±4,±3),(±5,0),(0,±5).
        assert_eq!(circle_lattice_points(5).len(), 12);
    }

    #[test]
    fn distinct_distance_counts() {
        // Right isosceles triple (0,0),(1,0),(0,1): squared distances {1, 2} → 2.
        let tri = [(0i128, 0i128), (1, 0), (0, 1)];
        assert_eq!(distinct_squared_distances(&tri), 2);
        // Unit square: side² = 1, diagonal² = 2 → {1, 2} = 2 distinct.
        let sq = [(0i128, 0i128), (1, 0), (1, 1), (0, 1)];
        assert_eq!(distinct_squared_distances(&sq), 2);
        // Collinear 0,3,6: pair distances² = {9, 36, 9} → {9, 36} = 2 distinct.
        let line = [(0i128, 0i128), (3, 0), (6, 0)];
        assert_eq!(distinct_squared_distances(&line), 2);
        // Single point: no pairs → 0.
        assert_eq!(distinct_squared_distances(&[(0i128, 0i128)]), 0);
    }
}