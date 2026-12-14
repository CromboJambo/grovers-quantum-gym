//! Multidimensional Scaling — Identifying Geometry from Distances Alone
//!
//! # The question this station asks
//!
//! Given only the pairwise distances between a collection of points — no
//! coordinates, no origin, no axes — can you recover the geometry they live in?
//! And what does "position" even mean when you've never fixed a reference point?
//!
//! Classical MDS (Torgerson 1952, Gower 1966) answers the first question: the
//! distance matrix alone determines the configuration up to a rigid motion
//! (rotation, reflection, translation). The second question is subtler, and it
//! is where the interesting structure lives — magnitude measured *from an origin*
//! versus magnitude measured *to the whole set* are different things, and they
//! only coincide under symmetry.
//!
//! # A note on terminology
//!
//! The framing here was sparked by the "pleccative numbers" internet meme — a
//! joke about a supposed third sign for numbers. We found the meme genuinely
//! funny, and it pointed at a real idea: that an object's identity might be
//! better described by its relations to everything else than by a single
//! coordinate. But the mathematics in this station is standard distance
//! geometry and classical MDS — no new algebra, no third sign. The meme gave us
//! the question; the math answers it. We'd rather be honest about that than dress
//! up known results in new vocabulary.
//!
//! # Experiments
//!
//! 1. **1D recovery** — reconstruct positions on a line from distances alone.
//! 2. **2D recovery & the two-anchor trick** — recover a plane, and show that the
//!    difference of squared distances to two fixed anchors recovers position along
//!    their axis, independent of perpendicular offset (the cancellation behind
//!    bipolar/elliptic coordinates).
//! 3. **Magnitude: origin vs set** — compare |x| (needs an origin) with the total
//!    distance to every member of a set (needs only the set). When do they agree,
//!    and when do they rank points differently?
//! 4. **Symmetry & orientation** — in a symmetric set you cannot recover sign from
//!    relations alone; the reconstruction is ambiguous up to reflection.
//! 5. **Realizability (Schoenberg)** — a distance matrix corresponds to actual
//!    Euclidean points iff its centered Gram matrix has no negative eigenvalues.
//!    Count them and know when your geometry is real.

/// Station metadata for the registry.
pub const STATION: crate::StationMeta = crate::StationMeta {
    name: "multidimensional_scaling",
    version: "0.0.1",
    formalized: false,
    notes: "Classical MDS — recover geometry from pairwise distances; magnitude relative to a set vs an origin; symmetry ambiguity; Schoenberg realizability test",
};

/// A square matrix of f64.
type Matrix = Vec<Vec<f64>>;

// ---------------------------------------------------------------------------
// Distance utilities
// ---------------------------------------------------------------------------

/// Euclidean distance between two points.
fn euclidean_dist(a: &[f64], b: &[f64]) -> f64 {
    a.iter()
        .zip(b.iter())
        .map(|(x, y)| (x - y) * (x - y))
        .sum::<f64>()
        .sqrt()
}

/// Pairwise Euclidean distance matrix for a set of points.
fn distance_matrix(points: &[Vec<f64>]) -> Matrix {
    let n = points.len();
    (0..n)
        .map(|i| {
            (0..n)
                .map(|j| euclidean_dist(&points[i], &points[j]))
                .collect()
        })
        .collect()
}

/// Squared pairwise distance matrix.
fn squared_distance_matrix(points: &[Vec<f64>]) -> Matrix {
    let n = points.len();
    (0..n)
        .map(|i| {
            (0..n)
                .map(|j| {
                    points[i]
                        .iter()
                        .zip(points[j].iter())
                        .map(|(x, y)| (x - y) * (x - y))
                        .sum::<f64>()
                })
                .collect()
        })
        .collect()
}

/// Mean of a slice.
fn mean(v: &[f64]) -> f64 {
    if v.is_empty() {
        0.0
    } else {
        v.iter().sum::<f64>() / v.len() as f64
    }
}

/// Maximum absolute entrywise difference between two matrices.
fn max_abs_diff(a: &Matrix, b: &Matrix) -> f64 {
    let mut m: f64 = 0.0;
    for (i, ra) in a.iter().enumerate() {
        for (j, x) in ra.iter().enumerate() {
            m = m.max((x - b[i][j]).abs());
        }
    }
    m
}

// ---------------------------------------------------------------------------
// Classical MDS core
// ---------------------------------------------------------------------------

/// Double-center a squared distance matrix into a Gram matrix.
///
/// B = -1/2 * J D² J, where J = I - (1/n) 11ᵀ is the centering matrix.
/// For symmetric D² this equals the Gram matrix of the centered coordinates.
fn double_center(d2: &Matrix) -> Matrix {
    let n = d2.len();
    let nf = n as f64;
    // For a symmetric distance matrix, row means == column means.
    let row_mean: Vec<f64> = d2.iter().map(|row| row.iter().sum::<f64>() / nf).collect();
    let grand: f64 = row_mean.iter().sum::<f64>() / nf;
    (0..n)
        .map(|i| {
            (0..n)
                .map(|j| -0.5 * (d2[i][j] - row_mean[i] - row_mean[j] + grand))
                .collect()
        })
        .collect()
}

/// Symmetric eigendecomposition via cyclic Jacobi rotations.
///
/// Returns `(eigenvalues, eigenvectors)` with eigenvalues sorted ascending and
/// `eigenvectors[i][j]` the i-th component of the j-th eigenvector (columns).
/// Self-contained: no external linear-algebra dependency.
fn jacobi_eigen(a: &Matrix) -> (Vec<f64>, Matrix) {
    let n = a.len();
    let mut m = a.to_vec();
    // Eigenvector accumulator, initialized to the identity.
    let mut v: Matrix = (0..n)
        .map(|i| (0..n).map(|j| if i == j { 1.0 } else { 0.0 }).collect())
        .collect();

    for _ in 0..100 {
        // Stop when the off-diagonal mass is negligible.
        let mut off = 0.0;
        for i in 0..n {
            for j in 0..n {
                if i != j {
                    off += m[i][j] * m[i][j];
                }
            }
        }
        if off.sqrt() < 1e-12 {
            break;
        }

        for p in 0..n {
            for q in (p + 1)..n {
                let apq = m[p][q];
                if apq.abs() < 1e-15 {
                    continue;
                }
                // Rotation that annihilates m[p][q].
                let tau = (m[q][q] - m[p][p]) / (2.0 * apq);
                let t = if tau > 0.0 {
                    1.0 / (tau + (tau * tau + 1.0).sqrt())
                } else if tau < 0.0 {
                    -1.0 / (-tau + (tau * tau + 1.0).sqrt())
                } else {
                    1.0 // tau == 0 -> 45-degree rotation
                };
                let c = 1.0 / (t * t + 1.0).sqrt();
                let s = t * c;

                let app = m[p][p];
                let aqq = m[q][q];
                m[p][p] = c * c * app - 2.0 * s * c * apq + s * s * aqq;
                m[q][q] = s * s * app + 2.0 * s * c * apq + c * c * aqq;
                m[p][q] = 0.0;
                m[q][p] = 0.0;
                for i in 0..n {
                    if i != p && i != q {
                        let (aip, aiq) = (m[i][p], m[i][q]);
                        m[i][p] = c * aip - s * aiq;
                        m[p][i] = m[i][p];
                        m[i][q] = s * aip + c * aiq;
                        m[q][i] = m[i][q];
                    }
                }
                // Accumulate eigenvectors: v <- v J (rotate columns p, q).
                for i in 0..n {
                    let (vip, viq) = (v[i][p], v[i][q]);
                    v[i][p] = c * vip - s * viq;
                    v[i][q] = s * vip + c * viq;
                }
            }
        }
    }

    // Sort eigenvalues ascending, permuting eigenvector columns to match.
    let mut order: Vec<usize> = (0..n).collect();
    order.sort_by(|&i, &j| m[i][i].partial_cmp(&m[j][j]).unwrap());
    let eigenvalues: Vec<f64> = order.iter().map(|&i| m[i][i]).collect();
    let eigenvectors: Matrix = (0..n)
        .map(|i| order.iter().map(|&col| v[i][col]).collect())
        .collect();
    (eigenvalues, eigenvectors)
}

/// Classical MDS: recover k-dimensional coordinates from a squared distance matrix.
///
/// Returns n points in R^k, determined up to rigid motion. Only the k largest
/// eigenvalues of the centered Gram matrix are used; negative ones are clamped.
fn classical_mds(d2: &Matrix, k: usize) -> Vec<Vec<f64>> {
    let n = d2.len();
    let gram = double_center(d2);
    let (eig, vecs) = jacobi_eigen(&gram);
    // `eig` is ascending; the largest eigenvalue sits at index n-1.
    let mut coords: Vec<Vec<f64>> = (0..n).map(|_| vec![0.0; k]).collect();
    for dim in 0..k {
        if dim >= n {
            break;
        }
        let col = n - 1 - dim; // descending eigenvalue order
        let lambda = eig[col].max(0.0).sqrt();
        for i in 0..n {
            coords[i][dim] = vecs[i][col] * lambda;
        }
    }
    coords
}

// ---------------------------------------------------------------------------
// Relational vs positional magnitude
// ---------------------------------------------------------------------------

/// Total distance from x to every member of a set (relational magnitude).
fn relational_magnitude(x: f64, set: &[f64]) -> f64 {
    set.iter().map(|t| (x - t).abs()).sum()
}

/// Usual absolute value — distance from the origin.
fn positional_magnitude(x: f64) -> f64 {
    x.abs()
}

/// Recover the coordinate along the axis through two anchors from the difference
/// of squared distances, independent of perpendicular offset.
///
/// Anchors at (-a, 0) and (a, 0); point (x, y). Then d1² - d2² = 4 a x, so
/// x = (d1² - d2²) / (4 a). The y² terms cancel — this is the cancellation
/// behind bipolar/elliptic coordinates.
fn two_anchor_x(d1: f64, d2: f64, a: f64) -> f64 {
    (d1 * d1 - d2 * d2) / (4.0 * a)
}

// ---------------------------------------------------------------------------
// Deterministic configurations
// ---------------------------------------------------------------------------

/// Points on a line at 0, 1, ..., n-1 (as 1D vectors).
fn line_points(n: usize) -> Vec<Vec<f64>> {
    (0..n).map(|i| vec![i as f64]).collect()
}

/// Corners of an axis-aligned square of side s.
fn square_points(s: f64) -> Vec<Vec<f64>> {
    vec![vec![0.0, 0.0], vec![s, 0.0], vec![s, s], vec![0.0, s]]
}

// ---------------------------------------------------------------------------
// Experiments
// ---------------------------------------------------------------------------

fn exp1_1d_recovery() {
    println!("\n── Experiment 1: Recovering a Line from Distances ──");
    let true_pts = line_points(6); // 0..5 on a line
    let d2 = squared_distance_matrix(&true_pts);
    let recovered = classical_mds(&d2, 1);

    let true_xs: Vec<f64> = true_pts.iter().map(|p| p[0]).collect();
    let rec_xs: Vec<f64> = recovered.iter().map(|p| p[0]).collect();
    println!("  True positions:        {:?}", true_xs);
    println!("  Recovered (MDS, k=1):  {:?}", rec_xs);

    // Coordinates are only determined up to translation + reflection, so compare
    // the distance matrices (which ARE invariant) rather than raw coordinates.
    let d_rec = distance_matrix(&recovered);
    let d_true = distance_matrix(&true_pts);
    let dist_err = max_abs_diff(&d_rec, &d_true);
    println!(
        "  Max distance-matrix reconstruction error: {:.2e}",
        dist_err
    );
    println!("  (Recovered coords may be reflected/translated; distances are exact.)");
}

fn exp2_2d_recovery_and_two_anchor() {
    println!("\n── Experiment 2: Recovering a Plane & the Two-Anchor Trick ──");
    let true_pts = square_points(2.0);
    let d2 = squared_distance_matrix(&true_pts);
    let recovered = classical_mds(&d2, 2);
    let d_rec = distance_matrix(&recovered);
    let d_true = distance_matrix(&true_pts);
    println!("  Square (side 2) recovered from distances via MDS (k=2):");
    println!(
        "    Max distance-matrix error: {:.2e}",
        max_abs_diff(&d_rec, &d_true)
    );

    // Two-anchor cancellation: anchors at ±a on the x-axis.
    let a: f64 = 3.0;
    println!(
        "\n  Anchors at (-{:.0},0) and (+{:.0},0); recover x from (d1²-d2²)/4a:",
        a, a
    );
    println!(
        "  {:>14} {:>8} {:>8} {:>14} {:>8}",
        "point (x,y)", "d1", "d2", "(d1²-d2²)/4a", "true x"
    );
    for &(x, y) in &[(1.0, 0.5), (-2.0, 3.0), (0.0, 7.0), (2.5, -1.0)] {
        let d1 = ((x + a).powi(2) + y * y).sqrt();
        let d2v = ((x - a).powi(2) + y * y).sqrt();
        let x_rec = two_anchor_x(d1, d2v, a);
        println!(
            "  {:>14} {:>8.3} {:>8.3} {:>14.4} {:>8.1}",
            format!("({},{})", x, y),
            d1,
            d2v,
            x_rec,
            x
        );
    }
    println!("  → The y² terms cancel; x is recovered exactly regardless of height.");
}

fn exp3_magnitude_origin_vs_set() {
    println!("\n── Experiment 3: Magnitude from an Origin vs from the Set ──");
    let symmetric = vec![-3.0, -2.0, -1.0, 0.0, 1.0, 2.0, 3.0];
    let asymmetric = vec![0.0, 1.0, 2.0, 3.0, 4.0, 5.0];

    println!("  Symmetric set S = {:?}:", symmetric);
    println!("  {:>6} {:>14} {:>16}", "x", "|x| (origin)", "Σ|x-t| (set)");
    for &x in &symmetric {
        println!(
            "  {:>6.0} {:>14.1} {:>16.1}",
            x,
            positional_magnitude(x),
            relational_magnitude(x, &symmetric)
        );
    }
    println!("  → Relational magnitude is even here (R(x)=R(-x)) and minimized at the center.");

    println!("\n  Asymmetric set T = {:?}:", asymmetric);
    println!("  {:>6} {:>14} {:>16}", "x", "|x| (origin)", "Σ|x-t| (set)");
    for &x in &asymmetric {
        println!(
            "  {:>6.0} {:>14.1} {:>16.1}",
            x,
            positional_magnitude(x),
            relational_magnitude(x, &asymmetric)
        );
    }
    println!("  → |x| is minimized at 0; the relational sum is minimized at the median.");
    println!("    Without symmetry, the two notions of 'magnitude' rank points differently.");
}

fn exp4_symmetry_and_orientation() {
    println!("\n── Experiment 4: When Relations Can't Recover Orientation ──");
    let symmetric_pts = vec![vec![-2.0], vec![-1.0], vec![1.0], vec![2.0]];
    let d2 = squared_distance_matrix(&symmetric_pts);
    let recovered = classical_mds(&d2, 1);
    println!("  Symmetric set {{-2,-1,1,2}}; MDS recovers it only up to reflection.");
    println!(
        "  Recovered x-coords: {:?}",
        recovered.iter().map(|p| p[0]).collect::<Vec<f64>>()
    );
    println!(
        "  (Either {{-2,-1,1,2}} or its mirror {{2,1,-1,-2}} fits the distances equally well.)"
    );

    let s = vec![-3.0, -2.0, -1.0, 0.0, 1.0, 2.0, 3.0];
    println!("\n  On a symmetric set, relational magnitude cannot see sign:");
    for &x in &[1.0, 2.0, 3.0] {
        println!(
            "    R({:>2}) = R({:>2}) = {:.1}",
            x,
            -x,
            relational_magnitude(x, &s)
        );
    }
    println!("  → Orientation is unrecoverable from relations alone on a symmetric set.");

    let asym = vec![0.0, 1.0, 2.0, 3.0, 4.0];
    println!("\n  On an asymmetric set {{0..4}} there is no reflection to exploit:");
    for &x in &[1.0, 2.0, 3.0] {
        println!(
            "    R({}) = {:.1}   (no mirror partner with the same value)",
            x,
            relational_magnitude(x, &asym)
        );
    }
}

fn exp5_realizability() {
    println!("\n── Experiment 5: Is This Distance Matrix Real? (Schoenberg) ──");
    // Euclidean case: points spanning R^3.
    let pts3 = vec![
        vec![0.0, 0.0, 0.0],
        vec![1.0, 0.0, 0.0],
        vec![0.0, 1.0, 0.0],
        vec![0.0, 0.0, 1.0],
        vec![1.0, 1.0, 1.0],
    ];
    let d2 = squared_distance_matrix(&pts3);
    let gram = double_center(&d2);
    let (eig, _) = jacobi_eigen(&gram);
    let n_pos = eig.iter().filter(|&&e| e > 1e-9).count();
    let n_neg = eig.iter().filter(|&&e| e < -1e-9).count();
    println!("  Euclidean config in R³ (5 points):");
    println!(
        "    Gram eigenvalues: [{}]",
        eig.iter()
            .map(|e| format!("{:.3}", e))
            .collect::<Vec<_>>()
            .join(", ")
    );
    println!(
        "    positive: {}, negative: {} → realizable in {} dimensions",
        n_pos, n_neg, n_pos
    );

    // Non-Euclidean case: a star metric (center + 3 leaves).
    // d(center, leaf) = 1, d(leaf, leaf') = 2. The three leaves would have to be
    // pairwise antipodal on a unit sphere — impossible — so this is not embeddable.
    let star_d2: Matrix = vec![
        vec![0.0, 1.0, 1.0, 1.0],
        vec![1.0, 0.0, 4.0, 4.0],
        vec![1.0, 4.0, 0.0, 4.0],
        vec![1.0, 4.0, 4.0, 0.0],
    ];
    let gram_star = double_center(&star_d2);
    let (eig_star, _) = jacobi_eigen(&gram_star);
    let n_neg_star = eig_star.iter().filter(|&&e| e < -1e-9).count();
    println!("\n  Star metric (center + 3 leaves, leaf-leaf distance 2):");
    println!(
        "    Gram eigenvalues: [{}]",
        eig_star
            .iter()
            .map(|e| format!("{:.3}", e))
            .collect::<Vec<_>>()
            .join(", ")
    );
    println!(
        "    negative eigenvalues: {} → NOT Euclidean-embeddable",
        n_neg_star
    );
}

/// Run the full Multidimensional Scaling station.
pub fn show_multidimensional_scaling_station() {
    println!();
    println!("═══════════════════════════════════════════════════════════");
    println!("  MULTIDIMENSIONAL SCALING — Geometry from Distances Alone");
    println!("═══════════════════════════════════════════════════════════");
    println!();
    println!("Given only pairwise distances — no coordinates, no origin — can you");
    println!("recover the geometry? Classical MDS says yes, up to rigid motion.");
    println!("The deeper question: what is 'position' without a reference point?");

    exp1_1d_recovery();
    exp2_2d_recovery_and_two_anchor();
    exp3_magnitude_origin_vs_set();
    exp4_symmetry_and_orientation();
    exp5_realizability();

    println!();
    println!("═══════════════════════════════════════════════════════════");
    println!("  WHAT THIS STATION SHOWS");
    println!("═══════════════════════════════════════════════════════════");
    println!("  1. Distances determine geometry up to rigid motion (MDS works).");
    println!("  2. A distance pair to two anchors fixes position along their axis,");
    println!("     cancelling perpendicular offset (bipolar coordinates).");
    println!("  3. 'Magnitude from an origin' and 'magnitude to the whole set' are");
    println!("     different measurements; they coincide only under symmetry.");
    println!("  4. On symmetric sets, relations cannot recover orientation/sign.");
    println!("  5. Negative Gram eigenvalues certify a distance matrix is not Euclidean.");
    println!();
    println!("The framing was sparked by the 'pleccative numbers' meme — which we");
    println!("found genuinely funny and which pointed at a real idea about relational");
    println!("identity. But the mathematics here is standard distance geometry and");
    println!("classical MDS. The meme asked the question; the math answers it.");
    println!("═══════════════════════════════════════════════════════════");
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_euclidean_dist() {
        assert!((euclidean_dist(&[0.0, 0.0], &[3.0, 4.0]) - 5.0).abs() < 1e-10);
    }

    #[test]
    fn test_distance_matrix_symmetric_zero_diag() {
        let pts = square_points(2.0);
        let d = distance_matrix(&pts);
        for i in 0..d.len() {
            assert!(d[i][i].abs() < 1e-12);
            for j in 0..d.len() {
                assert!((d[i][j] - d[j][i]).abs() < 1e-12);
            }
        }
    }

    #[test]
    fn test_jacobi_diagonal_matrix() {
        let m = vec![vec![2.0, 0.0], vec![0.0, 5.0]];
        let (eig, _) = jacobi_eigen(&m);
        assert!((eig[0] - 2.0).abs() < 1e-9);
        assert!((eig[1] - 5.0).abs() < 1e-9);
    }

    #[test]
    fn test_jacobi_known_2x2() {
        // [[2,1],[1,2]] has eigenvalues 1 and 3.
        let m = vec![vec![2.0, 1.0], vec![1.0, 2.0]];
        let (eig, vecs) = jacobi_eigen(&m);
        assert!((eig[0] - 1.0).abs() < 1e-9);
        assert!((eig[1] - 3.0).abs() < 1e-9);
        // Eigenvector columns must be orthonormal.
        let dot = vecs[0][0] * vecs[0][1] + vecs[1][0] * vecs[1][1];
        assert!(dot.abs() < 1e-9);
    }

    #[test]
    fn test_jacobi_eigen_equation() {
        // Verify A v = λ v for every eigenpair of a 3x3 symmetric matrix.
        let m = vec![
            vec![4.0, 1.0, 0.0],
            vec![1.0, 3.0, 1.0],
            vec![0.0, 1.0, 2.0],
        ];
        let (eig, vecs) = jacobi_eigen(&m);
        for j in 0..3 {
            for i in 0..3 {
                let av = m[i][0] * vecs[0][j] + m[i][1] * vecs[1][j] + m[i][2] * vecs[2][j];
                assert!(
                    (av - eig[j] * vecs[i][j]).abs() < 1e-8,
                    "A v = λ v failed for column {}",
                    j
                );
            }
        }
    }

    #[test]
    fn test_classical_mds_1d_roundtrip() {
        let pts = line_points(6);
        let d2 = squared_distance_matrix(&pts);
        let rec = classical_mds(&d2, 1);
        let d_rec = distance_matrix(&rec);
        let d_true = distance_matrix(&pts);
        assert!(max_abs_diff(&d_rec, &d_true) < 1e-8);
    }

    #[test]
    fn test_classical_mds_2d_roundtrip() {
        let pts = square_points(2.0);
        let d2 = squared_distance_matrix(&pts);
        let rec = classical_mds(&d2, 2);
        let d_rec = distance_matrix(&rec);
        let d_true = distance_matrix(&pts);
        assert!(max_abs_diff(&d_rec, &d_true) < 1e-8);
    }

    #[test]
    fn test_two_anchor_recovers_x() {
        let a: f64 = 3.0;
        for &(x, y) in &[(1.0, 0.5), (-2.0, 3.0), (0.0, 7.0), (2.5, -1.0)] {
            let d1 = ((x + a).powi(2) + y * y).sqrt();
            let d2v = ((x - a).powi(2) + y * y).sqrt();
            assert!((two_anchor_x(d1, d2v, a) - x).abs() < 1e-9);
        }
    }

    #[test]
    fn test_relational_magnitude_even_on_symmetric_set() {
        let s = vec![-3.0, -2.0, -1.0, 0.0, 1.0, 2.0, 3.0];
        for &x in &[1.0, 2.0, 3.0] {
            assert!((relational_magnitude(x, &s) - relational_magnitude(-x, &s)).abs() < 1e-12);
        }
    }

    #[test]
    fn test_relational_magnitude_minimized_at_center() {
        let s = vec![-3.0, -2.0, -1.0, 0.0, 1.0, 2.0, 3.0];
        let center_val = relational_magnitude(0.0, &s);
        for &x in &[-3.0, -1.0, 1.0, 3.0] {
            assert!(relational_magnitude(x, &s) >= center_val - 1e-12);
        }
    }

    #[test]
    fn test_euclidean_gram_no_negative_eigenvalues() {
        let pts = vec![
            vec![0.0, 0.0, 0.0],
            vec![1.0, 0.0, 0.0],
            vec![0.0, 1.0, 0.0],
            vec![0.0, 0.0, 1.0],
            vec![1.0, 1.0, 1.0],
        ];
        let d2 = squared_distance_matrix(&pts);
        let gram = double_center(&d2);
        let (eig, _) = jacobi_eigen(&gram);
        assert!(
            eig.iter().all(|&e| e > -1e-9),
            "Euclidean config produced a negative eigenvalue"
        );
        // The config spans R³, so the centered Gram matrix has rank 3.
        let n_pos = eig.iter().filter(|&&e| e > 1e-9).count();
        assert_eq!(n_pos, 3);
    }

    #[test]
    fn test_star_metric_not_euclidean() {
        // Center + 3 leaves: d(c,l)=1, d(l,l')=2 → not embeddable in any R^n.
        let star_d2: Matrix = vec![
            vec![0.0, 1.0, 1.0, 1.0],
            vec![1.0, 0.0, 4.0, 4.0],
            vec![1.0, 4.0, 0.0, 4.0],
            vec![1.0, 4.0, 4.0, 0.0],
        ];
        let gram = double_center(&star_d2);
        let (eig, _) = jacobi_eigen(&gram);
        assert!(
            eig.iter().any(|&e| e < -1e-9),
            "star metric should produce a negative eigenvalue"
        );
    }
}
