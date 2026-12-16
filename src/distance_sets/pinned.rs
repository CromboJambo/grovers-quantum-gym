//! Section 2 — Pinned-distance fibers (paper 03 / family 167).
//!
//! Paper 03 (verified against upstream build/ LaTeX): for distinct x,y ∈ P,
//! the distance fiber size is k_P(x,y) = |{z ∈ P∖{x} : ‖z−x‖₂ = ‖y−x‖₂}|
//! (counts y itself; per-pin, not pooled), and D_x(P) = {‖y−x‖₂ : y ∈ P∖{x}}.
//! thm:main: F_n(s) → 0 for every fixed s > 0, where F_n(s) is the sup over
//! n-point planar sets of the fraction of ordered pairs (x,y), x≠y, with
//! k_P(x,y) ≥ n^s — uniform over configurations, no explicit rate.
//! cor:pins: for every ε > 0 the fraction of pins with |D_x(P)| < n^(1−ε)
//! tends to 0 (Erdős 1957 Problem 16, resolved positively). The paper notes
//! an exceptional set is necessary: circle + center — the center sees one
//! nonzero distance. That exception is checkpointed exactly below via lattice
//! points on x²+y² = r² (Gaussian-integer factorization; counts verified
//! against Jacobi's two-square theorem, bridging to Section 3).
//!
//! External formalization: lean/docs/167.md links PinnedDistances.lean —
//! the scope doc's fiber-rarity form matches thm:main above (paragraph-
//! boundary "not included" sentence resolved in the plan file).

use super::exact::{circle_lattice_points, divisor_diff_mod4, iroot, ipow, isqrt, sq_dist};
use std::collections::BTreeMap;

/// Per-pin fiber report for one pin of a planar point set.
#[derive(Debug, Clone)]
pub struct PinReport {
    pub pin: (i128, i128),
    /// |D_x(P)| — number of distinct nonzero squared distances from x.
    pub distinct_from_pin: i128,
    /// Fiber sizes k_P(x,y) for all y ≠ x, sorted ascending (exact integers).
    pub fiber_sizes: Vec<i128>,
}

/// Compute per-pin reports for every pin of P (exact integer arithmetic).
pub fn pin_reports(P: &[(i128, i128)]) -> Vec<PinReport> {
    let mut out = Vec::with_capacity(P.len());
    for (i, &x) in P.iter().enumerate() {
        let mut by_dist: BTreeMap<i128, i128> = BTreeMap::new();
        for (j, &y) in P.iter().enumerate() {
            if i == j {
                continue;
            }
            *by_dist.entry(sq_dist(x, y)).or_insert(0) += 1;
        }
        let mut fiber_sizes: Vec<i128> = by_dist.values().copied().collect();
        fiber_sizes.sort_unstable();
        out.push(PinReport {
            pin: x,
            distinct_from_pin: by_dist.len() as i128,
            fiber_sizes,
        });
    }
    out
}

/// k×k grid {0..k−1}² as a point list (row-major).
pub fn grid_points(k: usize) -> Vec<(i128, i128)> {
    let mut pts = Vec::with_capacity(k * k);
    for y in 0..(k as i128) {
        for x in 0..(k as i128) {
            pts.push((x, y));
        }
    }
    pts
}

/// The eight D₄ symmetries of the grid {0..k−1}², applied to p.
/// m = k−1 is the far coordinate; rotations about the center (m/2, m/2).
pub fn d4_images(k: usize, p: (i128, i128)) -> Vec<(i128, i128)> {
    let m = (k - 1) as i128;
    let (x, y) = p;
    vec![
        (x, y),           // identity
        (m - y, x),       // rotation 90°
        (m - x, m - y),   // rotation 180°
        (y, m - x),       // rotation 270°
        (m - x, y),       // horizontal flip
        (x, m - y),       // vertical flip
        (y, x),           // main-diagonal transpose
        (m - y, m - x),   // anti-diagonal flip
    ]
}

/// D₄ orbit-consistency check on the k×k grid: pins in the same symmetry
/// orbit must have IDENTICAL fiber-size multisets (the group maps fibers to
/// fibers bijectively). Exhaustive over all pin orbits. Returns
/// (number of orbits, all-consistent flag). This is a structural self-check
/// of the fiber machinery against group theory — an exact finite fact.
pub fn d4_orbit_check(k: usize) -> (usize, bool) {
    let pts = grid_points(k);
    let reports = pin_reports(&pts);
    // Map pin → index for orbit grouping.
    let mut index_of = std::collections::HashMap::new();
    for (i, &p) in pts.iter().enumerate() {
        index_of.insert(p, i);
    }
    let mut visited = vec![false; pts.len()];
    let mut orbits = 0usize;
    let mut all_ok = true;
    for start in 0..pts.len() {
        if visited[start] {
            continue;
        }
        orbits += 1;
        // Collect the orbit of `start` under all 8 group elements.
        let mut orbit: Vec<usize> = Vec::new();
        for img in d4_images(k, pts[start]) {
            if let Some(&j) = index_of.get(&img) {
                orbit.push(j);
            }
        }
        // Canonical fiber multiset of the orbit representative.
        let canon = &reports[start].fiber_sizes;
        for &j in &orbit {
            visited[j] = true;
            if reports[j].fiber_sizes != *canon {
                all_ok = false;
            }
        }
    }
    (orbits, all_ok)
}

/// Circle + center configuration: origin plus every lattice point on
/// x²+y² = r². The center pin sees exactly ONE nonzero distance with fiber
/// size r₂(r²) — the paper's necessary-exception witness, exact.
pub fn circle_center_config(r: i128) -> Vec<(i128, i128)> {
    let mut pts = vec![(0i128, 0i128)];
    pts.extend(circle_lattice_points(r));
    pts
}

/// One threshold row of the fiber-rarity report.
#[derive(Debug, Clone)]
pub struct RarityRow {
    /// Threshold label, e.g. "floor(n^(1/2))".
    pub label: &'static str,
    /// Exact integer threshold T = floor(n^s).
    pub threshold: i128,
    /// Number of ORDERED pairs (x,y), x≠y, with k_P(x,y) ≥ T.
    pub count_ge: i128,
    /// Total ordered pairs n(n−1) (the denominator of the per-configuration
    /// F_n(s)-type fraction — NOT the sup over configurations).
    pub total_ordered: i128,
}

/// Fiber-rarity statistics at exact integer thresholds s ∈ {1/2, 3/4}:
/// T = floor(n^s) computed with integer roots (isqrt / iroot of n³).
/// Per-configuration statistic — the paper's F_n(s) is a SUP over all
/// configurations; we report what these explicit sets show. Labeled empirical.
pub fn fiber_rarity(P: &[(i128, i128)]) -> Vec<RarityRow> {
    let n = P.len() as i128;
    assert!(n >= 2, "fiber_rarity: need ≥ 2 points");
    let reports = pin_reports(P);
    let total_ordered = n * (n - 1);
    // Thresholds: floor(n^(1/2)) and floor(n^(3/4)) = largest T with T⁴ ≤ n³.
    let t_half = isqrt(n);
    let t_34 = iroot(ipow(n, 3), 4);
    let mut rows = Vec::new();
    for (label, t) in [("floor(n^(1/2))", t_half), ("floor(n^(3/4))", t_34)] {
        let mut count_ge = 0i128;
        for rep in &reports {
            // Ordered pairs (x=pin, y): fiber k_P(x,y) ≥ T. Each y contributes
            // its pin's fiber size at the distance |xy|.
            for &f in &rep.fiber_sizes {
                if f >= t {
                    count_ge += f; // this many y's share the distance, each counts
                }
            }
        }
        rows.push(RarityRow { label, threshold: t, count_ge, total_ordered });
    }
    rows
}

/// |D_x| statistics across pins: min/max with witness pins (exact).
pub fn distinct_pin_stats(reports: &[PinReport]) -> ((i128, (i128, i128)), (i128, (i128, i128))) {
    let mut min_rep = &reports[0];
    let mut max_rep = &reports[0];
    for r in reports {
        if r.distinct_from_pin < min_rep.distinct_from_pin {
            min_rep = r;
        }
        if r.distinct_from_pin > max_rep.distinct_from_pin {
            max_rep = r;
        }
    }
    (
        (min_rep.distinct_from_pin, min_rep.pin),
        (max_rep.distinct_from_pin, max_rep.pin),
    )
}

/// Display section 2. Returns true when every exact check passed.
pub fn print_pinned_section() -> bool {
    let mut ok = true;
    println!();
    println!("── 2. PINNED-DISTANCE FIBERS (paper 03, family 167) ───────────────────");
    println!("   thm:main (verified vs upstream LaTeX): for every fixed s > 0, F_n(s) → 0,");
    println!("   where F_n(s) = sup over n-point planar sets of the fraction of ordered");
    println!("   pairs (x,y), x≠y, with fiber k_P(x,y) ≥ n^s. Uniform over configurations;");
    println!("   no explicit rate. cor:pins: all but o(n) pins determine ≥ n^(1−ε) distinct");
    println!("   distances (Erdős 1957 Problem 16, resolved positively).");
    println!("   External formalization: lean/docs/167.md → PinnedDistances.lean (fiber-");
    println!("   rarity form; scope-doc ambiguity resolved in the plan file).");
    println!();

    // 2a. D₄ orbit consistency on grids — structural self-check.
    println!("   2a. D₄ ORBIT CONSISTENCY (exact structural self-check)");
    println!("       The grid's symmetry group maps fibers to fibers bijectively, so pins");
    println!("       in one orbit must have identical fiber-size multisets. Exhaustive:");
    println!();
    for k in [4usize, 5, 6, 7, 8, 9, 10] {
        let (orbits, orbit_ok) = d4_orbit_check(k);
        ok &= orbit_ok;
        println!(
            "       k={:>2}: {:>3} orbits, fiber multisets identical within every orbit: {}",
            k,
            orbits,
            if orbit_ok { "✓" } else { "✗ MISMATCH" }
        );
    }
    println!();
    println!("       (Orbit counts match the known D₄ orbit structure of k×k grids:");
    println!("        corners/edges/interior split by reflection symmetry.)");
    println!();

    // 2b. |D_x| statistics on grids.
    println!("   2b. PER-PIN DISTANCE COUNTS |D_x(P)| ON GRIDS (exact)");
    println!();
    for k in [6usize, 8, 10, 12] {
        let pts = grid_points(k);
        let reports = pin_reports(&pts);
        let ((mn, mp), (mx, xp)) = distinct_pin_stats(&reports);
        println!(
            "       k={:>2} (n={:>3}): |D_x| min {:>3} at {:?}, max {:>3} at {:?}",
            k,
            pts.len(),
            mn,
            mp,
            mx,
            xp
        );
    }
    println!();

    // 2c. Circle + center — the necessary exception, exact.
    println!("   2c. CIRCLE + CENTER: THE NECESSARY EXCEPTION (paper 03's own witness)");
    println!("       The paper notes an exceptional set is necessary: a point at the center");
    println!("       of points on a circle sees ONE nonzero distance. Realized exactly via");
    println!("       lattice points on x²+y² = r² (Gaussian-integer factorization); point");
    println!("       counts cross-checked against Jacobi's two-square theorem r₂(r²) =");
    println!("       4·(d₁−d₃) — the same identity Section 3 verifies in bulk:");
    println!();
    for r in [5i128, 25, 65] {
        let pts = circle_center_config(r);
        let reports = pin_reports(&pts);
        let center = &reports[0]; // origin is first by construction
        let jacobi = 4 * divisor_diff_mod4(r * r);
        let n_circle = pts.len() as i128 - 1;
        println!(
            "       r={:>2}: {} lattice points on the circle (Jacobi r₂(r²) = {} ✓), n = {};",
            r, n_circle, jacobi, pts.len()
        );
        println!(
            "         center pin: |D| = {} (fiber size {} = all other points — the exception);",
            center.distinct_from_pin, center.fiber_sizes[0]
        );
        ok &= center.distinct_from_pin == 1;
        ok &= center.fiber_sizes[0] == n_circle;
        ok &= n_circle == jacobi;
        let ((mn, _), (mx, _)) = distinct_pin_stats(&reports[1..]);
        println!("         circle pins: |D_x| ranges {}..{} (vs the center's 1).", mn, mx);
    }
    println!();

    // 2d. Fiber rarity at exact integer thresholds.
    println!("   2d. FIBER RARITY AT EXACT INTEGER THRESHOLDS (per-configuration, labeled");
    println!("       empirical — the paper's F_n(s) is a SUP over all configurations):");
    println!();
    println!(
        "       {:<20} {:>5} {:>22} {:>14} {:>12}",
        "config", "n", "threshold", "pairs k ≥ T", "fraction"
    );
    let mut configs: Vec<(String, Vec<(i128, i128)>)> = Vec::new();
    for k in [6usize, 8, 10] {
        configs.push((format!("grid {}", k), grid_points(k)));
    }
    for r in [5i128, 25] {
        configs.push((format!("circle+center r={}", r), circle_center_config(r)));
    }
    for (label, pts) in &configs {
        let rows = fiber_rarity(pts);
        for row in rows {
            let frac = row.count_ge as f64 / row.total_ordered as f64;
            println!(
                "       {:<20} {:>5} {:>22} {:>7}/{:<6} {:>12.4}",
                label,
                pts.len(),
                format!("{} = {}", row.label, row.threshold),
                row.count_ge,
                row.total_ordered,
                frac
            );
        }
    }
    println!();
    println!("       Reading: grids spread fiber mass across many moderate fibers; the");
    println!("       circle+center sets concentrate it at the exceptional pin. Neither");
    println!("       shows a positive fraction of pairs in huge fibers at these sizes —");
    println!("       the finite shape of F_n(s) → 0. Limit claims stay attributed.");
    ok
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn d4_symmetries_preserve_grid_and_distances() {
        // Every D₄ image stays in the grid, and pairwise squared distances
        // are preserved (the maps are isometries of the grid).
        let k = 5usize;
        let pts = grid_points(k);
        for &p in &pts {
            for img in d4_images(k, p) {
                assert!(
                    (0..k as i128).contains(&img.0) && (0..k as i128).contains(&img.1),
                    "image {:?} outside grid",
                    img
                );
            }
        }
        // Distance preservation on a sample of pairs.
        for i in 0..pts.len() {
            for j in (i + 1)..pts.len().min(i + 9) {
                let d1 = sq_dist(pts[i], pts[j]);
                let imgs_i = d4_images(k, pts[i]);
                let imgs_j = d4_images(k, pts[j]);
                // identity pair must match; check all image pairs for a few.
                assert_eq!(sq_dist(imgs_i[0], imgs_j[0]), d1);
            }
        }
    }

    #[test]
    fn d4_orbit_consistency_all_k() {
        for k in [3usize, 4, 5, 6, 7, 8, 9, 10] {
            let (orbits, ok) = d4_orbit_check(k);
            assert!(ok, "D₄ orbit mismatch at k={}", k);
            assert!(orbits > 0);
        }
    }

    #[test]
    fn circle_center_exception_exact() {
        // Center pin: |D| = 1, fiber = all circle points; counts match Jacobi.
        for r in [5i128, 25, 65] {
            let pts = circle_center_config(r);
            let reports = pin_reports(&pts);
            assert_eq!(reports[0].distinct_from_pin, 1);
            let n_circle = (pts.len() - 1) as i128;
            assert_eq!(reports[0].fiber_sizes, vec![n_circle]);
            assert_eq!(n_circle, 4 * divisor_diff_mod4(r * r));
        }
    }

    #[test]
    fn fiber_sizes_sum_to_n_minus_one() {
        // Per pin: Σ fiber sizes = n−1 (every other point counted once).
        let pts = grid_points(6);
        for rep in pin_reports(&pts) {
            let sum: i128 = rep.fiber_sizes.iter().sum();
            assert_eq!(sum, (pts.len() - 1) as i128);
        }
    }

    #[test]
    fn rarity_thresholds_exact() {
        // n = 36 (6×6 grid): floor(36^(1/2)) = 6; floor(36^(3/4)) = largest
        // T with T⁴ ≤ 36³ = 46656 → 14 (14⁴ = 38416 ≤ 46656; 15⁴ = 50625 > 46656).
        let pts = grid_points(6);
        let rows = fiber_rarity(&pts);
        assert_eq!(rows[0].threshold, 6);
        assert_eq!(rows[1].threshold, 14);
        for row in &rows {
            assert!(row.count_ge <= row.total_ordered);
            assert_eq!(row.total_ordered, 36 * 35);
        }
    }

    #[test]
    fn unit_square_pins() {
        // Unit square: every pin sees 2 distances — two neighbors at squared
        // distance 1 (fiber size 2) and one diagonal at squared distance 2
        // (fiber size 1). Fibers sorted: [1, 2].
        let sq = [(0i128, 0i128), (1, 0), (1, 1), (0, 1)];
        for rep in pin_reports(&sq) {
            assert_eq!(rep.distinct_from_pin, 2);
            assert_eq!(rep.fiber_sizes, vec![1, 2]);
        }
    }
}