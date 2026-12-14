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
//! 6. **Leinster magnitude** — solve Z w = 1 with Z_ij = e^−d(i,j); |X| = Σ w behaves
//!    like a cardinality. Two-point closed form, the equilateral n-point formula
//!    n/(1+(n−1)e^−L) with unique constant weighting, and per-point weights that tie
//!    each point to the whole space at once.
//! 7. **Embedding dimension & kernel witnesses** — Schoenberg's criterion read off the
//!    centered Gram spectrum; a negative eigenvalue is a certificate of non-embeddability.
//! 8. **Realizability vs magnitude are independent** — the star metric has strictly
//!    positive Leinster magnitude yet is not of negative type: no Euclidean embedding exists.
//! 9. **Reference profiles & the magnitude fiber** — each row of D is a viewpoint
//!    P_r; row-equality classes detect symmetry (one class = vertex-transitive).
//!    The unique equilateral triangle sharing the star's magnitude is realizable
//!    in the plane, so a single magnitude value straddles the realizability divide.
//!
//! # Formalization
//!
//! The key claims behind experiments 3 and 5–9 are formalized in Lean 4 + Mathlib in
//! `lean/MagnitudeGeometry.lean` (32 theorems, no `sorry`): two-point magnitude with
//! unique Leinster weighting, the n-point equilateral generalization
//! |X_n| = n/(1+(n−1)e^−L) with constant unique weighting for L > 0, the
//! star-metric independence certificate, and the fiber structure — L ↦ |X_n(L)| is
//! strictly increasing with explicit log witness, so magnitude does not determine
//! realizability. The Rust experiments here are the numerical checkpoints; the Lean
//! file is the proof record.

/// Station metadata for the registry.
pub const STATION: crate::StationMeta = crate::StationMeta {
    name: "multidimensional_scaling",
    version: "0.2.0",
    formalized: true,
    notes: "Classical MDS — recover geometry from distances; naive vs Leinster magnitude; embedding dimension (Schoenberg); realizability and magnitude as independent invariants; magnitude fibers straddle realizability. Lean: MagnitudeGeometry",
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
// Leinster magnitude & Schoenberg depth (established theory)
// ---------------------------------------------------------------------------

/// Similarity matrix for Leinster's magnitude: Z_ij = exp(-d(i,j)).
///
/// Solving Z w = 1 and summing w gives the magnitude of the metric space
/// (Leinster, "The magnitude of metric spaces", Documenta Math. 2011).
fn similarity_matrix(d: &Matrix) -> Matrix {
    d.iter()
        .map(|row| row.iter().map(|&x| (-x).exp()).collect())
        .collect()
}

/// Solve A x = b by Gaussian elimination with partial pivoting.
/// Returns None if the system is (numerically) singular.
fn solve_linear(a_in: &Matrix, b: &[f64]) -> Option<Vec<f64>> {
    let n = a_in.len();
    if n != b.len() {
        return None;
    }
    let mut aug: Matrix = (0..n)
        .map(|i| {
            let mut row = a_in[i].clone();
            row.push(b[i]);
            row
        })
        .collect();

    for col in 0..n {
        // Partial pivoting: largest-magnitude entry in this column.
        let mut pivot = col;
        let mut best = aug[col][col].abs();
        for r in (col + 1)..n {
            if aug[r][col].abs() > best {
                best = aug[r][col].abs();
                pivot = r;
            }
        }
        if best < 1e-12 {
            return None;
        }
        aug.swap(col, pivot);

        for r in (col + 1)..n {
            let factor = aug[r][col] / aug[col][col];
            for c in col..=n {
                aug[r][c] -= factor * aug[col][c];
            }
        }
    }

    // Back substitution.
    let mut x = vec![0.0; n];
    for i in (0..n).rev() {
        let mut sum = aug[i][n];
        for j in (i + 1)..n {
            sum -= aug[i][j] * x[j];
        }
        x[i] = sum / aug[i][i];
    }
    Some(x)
}

/// Leinster magnitude of a finite metric space given its distance matrix.
///
/// Returns `(magnitude, weighting)` where the weighting `w` solves
/// `Z w = 1` with `Z_ij = exp(-d(i,j))`, and `magnitude = Σ w`. Returns None
/// when the similarity matrix is singular (no weighting exists).
fn leinster_magnitude(d: &Matrix) -> Option<(f64, Vec<f64>)> {
    let n = d.len();
    let z = similarity_matrix(d);
    let ones = vec![1.0; n];
    let w = solve_linear(&z, &ones)?;
    let mag: f64 = w.iter().sum();
    Some((mag, w))
}

/// Embedding dimension of a metric given its squared distance matrix: the rank
/// of the centered Gram B = -1/2 J D² J (count of positive eigenvalues).
/// This is Schoenberg's characterization (Ann. of Math. 1935).
fn embedding_dimension(d2: &Matrix) -> usize {
    let gram = double_center(&d2);
    let (eig, _) = jacobi_eigen(&gram);
    eig.iter().filter(|&&e| e > 1e-9).count()
}

/// Gaussian (RBF) kernel matrix K_ij = exp(-λ · d(i,j)²).
///
/// Schoenberg: a metric embeds in Hilbert space iff this kernel is positive
/// semidefinite for every λ > 0. A second witness of realizability.
fn gaussian_kernel_matrix(d: &Matrix, lambda: f64) -> Matrix {
    d.iter()
        .map(|row| row.iter().map(|&x| (-lambda * x * x).exp()).collect())
        .collect()
}

/// Smallest eigenvalue of a symmetric matrix (Jacobi sorts ascending).
fn min_eigenvalue(a: &Matrix) -> f64 {
    let (eig, _) = jacobi_eigen(a);
    eig[0]
}

/// Worst (most negative) smallest eigenvalue of exp(-λ d²) over a few λ.
/// A negative value certifies the metric is not embeddable.
fn gaussian_kernel_witness(d: &Matrix) -> f64 {
    let mut worst = f64::INFINITY;
    for &lambda in &[0.5_f64, 1.0, 2.0] {
        let k = gaussian_kernel_matrix(d, lambda);
        worst = worst.min(min_eigenvalue(&k));
    }
    worst
}

/// Origin + three unit axes + (1,1,1): a configuration spanning R³.
fn r3_spanning_points() -> Vec<Vec<f64>> {
    vec![
        vec![0.0, 0.0, 0.0],
        vec![1.0, 0.0, 0.0],
        vec![0.0, 1.0, 0.0],
        vec![0.0, 0.0, 1.0],
        vec![1.0, 1.0, 1.0],
    ]
}

/// Star metric as a distance matrix: center + 3 leaves with d(c,l)=1 and
/// d(l,l')=2. Not Euclidean-embeddable (leaves would be mutually antipodal).
fn star_distance_matrix() -> Matrix {
    vec![
        vec![0.0, 1.0, 1.0, 1.0],
        vec![1.0, 0.0, 2.0, 2.0],
        vec![1.0, 2.0, 0.0, 2.0],
        vec![1.0, 2.0, 2.0, 0.0],
    ]
}

/// Elementwise square of a matrix (turns a distance matrix into D²).
fn square_matrix(m: &Matrix) -> Matrix {
    m.iter()
        .map(|row| row.iter().map(|&x| x * x).collect())
        .collect()
}

/// Equilateral distance matrix on `n` points at mutual distance `l`.
fn equilateral_matrix(n: usize, l: f64) -> Matrix {
    (0..n)
        .map(|i| (0..n).map(|j| if i == j { 0.0 } else { l }).collect())
        .collect()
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

fn exp6_leinster_magnitude() {
    println!("\n── Experiment 6: Leinster Magnitude (the real invariant) ──");
    println!("  Experiment 3 used total distance Σ|x-t|. The deep invariant is");
    println!("  Leinster's magnitude: solve Z w = 1 with Z_ij = exp(-d(i,j)),");
    println!("  then |X| = Σ w. It behaves like a cardinality / Euler characteristic.");

    println!("\n  (a) Two points separated by L — closed form |X| = 2/(1+e^-L):");
    println!("      {:>8} {:>14} {:>14}", "L", "computed", "2/(1+e^-L)");
    for &l in &[0.5, 1.0, 2.0, 5.0] {
        let d = vec![vec![0.0, l], vec![l, 0.0]];
        let (mag, _) = leinster_magnitude(&d).expect("2-point Z is invertible");
        let closed = 2.0 / (1.0 + (-l).exp());
        println!("      {:>8.1} {:>14.6} {:>14.6}", l, mag, closed);
    }
    println!("      L→∞ gives 2 (two isolated points); L→0 gives 1 (they merge).");

    let far: Vec<Vec<f64>> = (0..4).map(|i| vec![i as f64 * 100.0]).collect();
    let d_far = distance_matrix(&far);
    let (mag_far, _) = leinster_magnitude(&d_far).expect("well-separated Z invertible");
    println!(
        "\n  (b) 4 points spaced 100 apart: magnitude = {:.6} ≈ 4 (cardinality recovery).",
        mag_far
    );

    let pts = line_points(5);
    let d = distance_matrix(&pts);
    if let Some((mag, w)) = leinster_magnitude(&d) {
        println!(
            "\n  (c) Collinear points {{0,1,2,3,4}}: magnitude = {:.6}",
            mag
        );
        println!("      Per-point weighting w(x) — each weight is fixed by relations");
        println!("      to ALL other points at once (a global, not local, quantity):");
        for (i, p) in pts.iter().enumerate() {
            println!("        w({}) = {:>10.6}", p[0] as i64, w[i]);
        }
    }

    // (d) Equilateral n-point space — every pair at distance L. No embedding needed:
    // magnitude is computed from distances alone. Lean theorem (MagnitudeGeometry):
    // |X_n| = n/(1+(n-1)e^-L), and for L > 0 the unique Leinster weighting is
    // CONSTANT — vertex-transitivity made formal: identical similarity rows force
    // identical weights, so no point is distinguished by its magnitude data.
    println!("\n  (d) Equilateral n points at mutual distance L — closed form");
    println!("      |X_n| = n/(1+(n-1)e^-L); unique weighting constant:");
    println!(
        "      {:>4} {:>6} {:>14} {:>14}  weights constant",
        "n", "L", "computed", "closed form"
    );
    for &n in &[3usize, 4, 5] {
        let nf = n as f64;
        for &l in &[1.0f64, 2.0] {
            let d_eq: Matrix = (0..n)
                .map(|i| (0..n).map(|j| if i == j { 0.0 } else { l }).collect())
                .collect();
            let (mag, w) = leinster_magnitude(&d_eq).expect("equilateral Z is invertible");
            let closed = nf / (1.0 + (nf - 1.0) * (-l).exp());
            let spread = w.iter().cloned().fold(f64::NEG_INFINITY, f64::max)
                - w.iter().cloned().fold(f64::INFINITY, f64::min);
            let tag = if spread < 1e-9 { "yes" } else { "NO" };
            println!(
                "      {:>4} {:>6.1} {:>14.6} {:>14.6}  {}",
                n, l, mag, closed, tag
            );
        }
    }
    println!(
        "      L→∞ recovers cardinality n; L→0 merges toward 1 (n=2 gives the two-point case)."
    );
}

fn exp7_schoenberg_depth() {
    println!("\n── Experiment 7: Embedding Dimension & the Kernel Witness ──");
    println!("  Schoenberg: D embeds in R^r iff the centered Gram B = -1/2 J D² J is");
    println!("  PSD with rank r. So embedding dimension = rank(B) = #positive eigenvalues.");

    let configs: Vec<(&str, Vec<Vec<f64>>)> = vec![
        ("line(5)", line_points(5)),
        ("square", square_points(2.0)),
        ("R^3 (5pt)", r3_spanning_points()),
    ];
    println!(
        "\n      {:<12} {:>5} {:>12} {:>6}",
        "config", "dim", "minGramEig", "PSD?"
    );
    for (name, pts) in &configs {
        let d2 = squared_distance_matrix(pts);
        let dim = embedding_dimension(&d2);
        let me = min_eigenvalue(&double_center(&d2));
        println!(
            "      {:<12} {:>5} {:>12.4} {:>6}",
            name,
            dim,
            me,
            if me > -1e-9 { "yes" } else { "no" }
        );
    }

    let star_d = star_distance_matrix();
    let me_star = min_eigenvalue(&double_center(&square_matrix(&star_d)));
    println!(
        "      {:<12} {:>5} {:>12.4} {:>6}",
        "star",
        0,
        me_star,
        if me_star > -1e-9 { "yes" } else { "NO" }
    );
    println!("      → the star's negative Gram eigenvalue certifies non-embeddability.");

    println!("\n  Kernel witness K_ij = exp(-λ d²); worst min-eigenvalue over λ ∈ {{0.5,1,2}}:");
    let sq_d = distance_matrix(&square_points(2.0));
    println!(
        "      {:<12} {:>12.4}",
        "square",
        gaussian_kernel_witness(&sq_d)
    );
    println!(
        "      {:<12} {:>12.4}",
        "star",
        gaussian_kernel_witness(&star_d)
    );
    println!("      Note: an RBF kernel can stay PSD at moderate λ even when a metric is");
    println!("      non-embeddable — one kernel sample proves nothing. The finite Gram");
    println!("      rank test above is the definitive criterion (Schoenberg, 1935).");
}

fn exp8_realizability_vs_magnitude() {
    println!("\n── Experiment 8: Realizability vs Magnitude — Two Independent Invariants ──");
    println!("  Both are built from the same distance data via kernels, but they");
    println!("  measure different things. A metric can fail Euclidean realizability");
    println!("  and still have a perfectly good Leinster magnitude.");

    let mut rows: Vec<(String, String, String, f64, String)> = Vec::new();
    let cases: Vec<(&str, Vec<Vec<f64>>)> = vec![
        ("line(5)", line_points(5)),
        ("square", square_points(2.0)),
        ("R^3 (5pt)", r3_spanning_points()),
    ];
    for (name, pts) in &cases {
        let d = distance_matrix(&pts);
        let d2 = squared_distance_matrix(&pts);
        let embeddable = min_eigenvalue(&double_center(&d2)) > -1e-9;
        let dim = embedding_dimension(&d2);
        let (mag, w) = leinster_magnitude(&d).expect("similarity matrix invertible");
        let all_pos = w.iter().all(|&x| x > 0.0);
        rows.push((
            name.to_string(),
            if embeddable {
                "yes".into()
            } else {
                "no".into()
            },
            dim.to_string(),
            mag,
            if all_pos { "yes".into() } else { "no".into() },
        ));
    }

    let star_d = star_distance_matrix();
    let embeddable_star = min_eigenvalue(&double_center(&square_matrix(&star_d))) > -1e-9;
    let (mag_star, w_star) = leinster_magnitude(&star_d).expect("star Z invertible");
    let all_pos_star = w_star.iter().all(|&x| x > 0.0);
    rows.push((
        "star".to_string(),
        if embeddable_star {
            "yes".into()
        } else {
            "no".into()
        },
        "n/a".to_string(),
        mag_star,
        if all_pos_star {
            "yes".into()
        } else {
            "no".into()
        },
    ));

    println!(
        "\n      {:<12} {:>10} {:>6} {:>11} {:>12}",
        "metric", "Euclidean?", "dim", "magnitude", "weights>0?"
    );
    for (name, e, dstr, mag, p) in &rows {
        println!(
            "      {:<12} {:>10} {:>6} {:>11.4} {:>12}",
            name, e, dstr, mag, p
        );
    }
    println!("\n  → The star is NOT Euclidean-embeddable, yet its magnitude exists with");
    println!("    strictly positive weights. Realizability and magnitude are independent:");
    println!("    two rigorous lenses on the same distance data, not redundant readings.");
}

/// Symmetry classes of distance-matrix rows: two points share a class iff
/// d(i,j) = d(i',j) for every third party j (self and mutual columns excluded).
/// The discrete shadow of vertex-transitivity — one class means every reference
/// point sees the same world.
fn profile_classes(d: &Matrix) -> Vec<Vec<usize>> {
    let n = d.len();
    let mut classes: Vec<Vec<usize>> = Vec::new();
    'outer: for i in 0..n {
        for class in classes.iter_mut() {
            let j0 = class[0];
            if (0..n).all(|j| j == i || j == j0 || (d[i][j] - d[j0][j]).abs() < 1e-9) {
                class.push(i);
                continue 'outer;
            }
        }
        classes.push(vec![i]);
    }
    classes
}

fn exp9_reference_profiles() {
    println!("\n── Experiment 9: Reference Profiles & the Magnitude Fiber ──");
    println!("  Row i of D is the similarity profile P_i — the whole space as seen from");
    println!("  reference point i. Identical rows mean no reference is distinguished;");
    println!("  differing rows make each point's disposition reference-dependent.");

    let star_d = star_distance_matrix();
    let (mag_star, _) = leinster_magnitude(&star_d).expect("star Z invertible");

    // (a) Profiles and their symmetry classes (equilateral shown at any L > 0 —
    // the class structure is scale-invariant).
    println!("\n  (a) Reference profiles — symmetry classes of row-equality");
    println!(
        "      (two points see the same world iff their distances to all third parties agree):"
    );
    for (name, d) in [
        ("star          ", star_d.clone()),
        ("equilateral(3)", equilateral_matrix(3, 1.0)),
    ] {
        let classes = profile_classes(&d);
        println!("      {} — {} class(es):", name.trim_end(), classes.len());
        for class in &classes {
            let row = &d[class[0]];
            let cells: Vec<String> = row.iter().map(|x| format!("{:.4}", x)).collect();
            let sum: f64 = row.iter().sum();
            println!(
                "        {:?} -> [{}]  (row sum {:.1})",
                class,
                cells.join(", "),
                sum
            );
        }
    }
    println!("      The star's center and leaves see different worlds (row sums 3 vs 5);");
    println!("      an equilateral space has ONE class — every reference sees the same");
    println!("      distances to everyone else, which is why its unique Leinster weighting");
    println!("      is constant.");

    // (b) The fiber over |star|: exactly one triangle side length attains it.
    // Lean: equilateralMagnitude_strictMono + equilateralMagnitude_fiber give the
    // explicit witness L = log(m(n-1)/(n-m)); star_magnitude_range puts |star| in (1,3).
    println!("\n  (b) Fiber collision — L ↦ |X₃(L)| is strictly increasing, and");
    println!(
        "      |star| ≈ {:.6} ∈ (1, 3), so exactly one side length attains it:",
        mag_star
    );
    let l0 = (2.0 * mag_star / (3.0 - mag_star)).ln();
    println!("      L₀ = log(2m/(3−m)) = {:.9}", l0);
    let d_tri = equilateral_matrix(3, l0);
    let (mag_tri, w_tri) = leinster_magnitude(&d_tri).expect("equilateral Z invertible");
    let closed = 3.0 / (1.0 + 2.0 * (-l0).exp());
    let spread = w_tri.iter().cloned().fold(f64::NEG_INFINITY, f64::max)
        - w_tri.iter().cloned().fold(f64::INFINITY, f64::min);
    println!(
        "      |X₃(L₀)|: solver {:.12} = closed form {:.12} = |star| {:.12}",
        mag_tri, closed, mag_star
    );
    println!(
        "      collision exact to {:.1e}; weighting constant (spread {:.1e}).",
        (mag_tri - mag_star).abs(),
        spread
    );

    // (c) The punchline: same magnitude value, opposite sides of Schoenberg's line.
    // Lean: star_fiber_realizable — the triangle side embeds in the plane
    // (triPoint), the star embeds nowhere (star_no_euclidean_embedding).
    println!("\n  (c) One magnitude value, two geometries — the fiber straddles the");
    println!("      realizability divide:");
    let d2_tri = square_matrix(&d_tri);
    let me_tri = min_eigenvalue(&double_center(&d2_tri));
    let dim_tri = embedding_dimension(&d2_tri);
    let me_star = min_eigenvalue(&double_center(&square_matrix(&star_d)));
    println!(
        "      X₃(L₀): min Gram eigenvalue {:+.6}, rank {} → planar embedding exists",
        me_tri, dim_tri
    );
    println!("              (Lean: triPoint gives explicit coordinates in the plane)");
    println!(
        "      star  : min Gram eigenvalue {:+.6} → no Euclidean embedding anywhere",
        me_star
    );
    println!("              (Lean: star_no_euclidean_embedding)");
    println!("      Distance sets {{0, L₀}} vs {{0, 1, 2}} also differ, so the spaces are not");
    println!("      isometric. Collapsing geometry to its magnitude loses Schoenberg's");
    println!("      line entirely — |X| alone cannot tell real from unrealizable.");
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
    exp6_leinster_magnitude();
    exp7_schoenberg_depth();
    exp8_realizability_vs_magnitude();
    exp9_reference_profiles();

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
    println!("  6. Leinster's magnitude solves Z w = 1 (Z_ij = e^-d) and sums w; it acts");
    println!("     like a cardinality, and each weight w(x) ties a point to the whole space.");
    println!("  7. Embedding dimension = rank of the centered Gram matrix (Schoenberg).");
    println!("  8. Realizability and magnitude are independent invariants: the star metric");
    println!("     is not Euclidean, yet still has a positive Leinster magnitude.");
    println!("  9. Magnitude does not determine geometry: over the star's magnitude value sits");
    println!("     a realizable planar triangle, while the star itself embeds nowhere.");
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
    fn test_equilateral_magnitude_closed_form() {
        // Numerical checkpoint for the Lean theorem equilateralMagnitude_eq:
        // |X_n| = n/(1+(n-1)e^-L), with constant unique Leinster weighting.
        let n = 4usize;
        let l = 1.5f64;
        let d_eq: Matrix = (0..n)
            .map(|i| (0..n).map(|j| if i == j { 0.0 } else { l }).collect())
            .collect();
        let (mag, w) = leinster_magnitude(&d_eq).expect("equilateral Z is invertible");
        let nf = n as f64;
        let closed = nf / (1.0 + (nf - 1.0) * (-l).exp());
        assert!(
            (mag - closed).abs() < 1e-9,
            "magnitude {} vs closed form {}",
            mag,
            closed
        );
        let spread = w.iter().cloned().fold(f64::NEG_INFINITY, f64::max)
            - w.iter().cloned().fold(f64::INFINITY, f64::min);
        assert!(spread < 1e-9, "weights not constant: spread {}", spread);
    }

    #[test]
    fn test_profile_classes() {
        // Star: center alone, leaves together — the vertex orbits.
        let star = star_distance_matrix();
        assert_eq!(profile_classes(&star), vec![vec![0], vec![1, 2, 3]]);
        // Equilateral: one class — every reference sees the same world.
        let eq3 = equilateral_matrix(3, 1.0);
        assert_eq!(profile_classes(&eq3), vec![vec![0, 1, 2]]);
    }

    #[test]
    fn test_star_fiber_collision() {
        // Numerical checkpoint for the Lean theorem star_fiber_realizable:
        // the unique equilateral triangle sharing the star's magnitude is
        // realizable in the plane, while the star embeds nowhere.
        let star_d = star_distance_matrix();
        let (mag_star, _) = leinster_magnitude(&star_d).expect("star Z invertible");
        // |star| = 2(2e-1)/(e+1) — closed form vs solver.
        let e = std::f64::consts::E;
        let closed_star = 2.0 * (2.0 * e - 1.0) / (e + 1.0);
        assert!(
            (mag_star - closed_star).abs() < 1e-9,
            "star magnitude {} vs closed form {}",
            mag_star,
            closed_star
        );
        // Fiber witness L₀ = log(2m/(3-m)) reproduces |star| through the solver.
        let l0 = (2.0 * mag_star / (3.0 - mag_star)).ln();
        assert!(l0 > 0.0, "fiber side length should be positive: {}", l0);
        let d_tri = equilateral_matrix(3, l0);
        let (mag_tri, _) = leinster_magnitude(&d_tri).expect("equilateral Z invertible");
        assert!(
            (mag_tri - mag_star).abs() < 1e-9,
            "collision off: {} vs {}",
            mag_tri,
            mag_star
        );
        // Realizability split: triangle Gram is PSD with rank 2 (planar),
        // the star's Gram has a strictly negative eigenvalue.
        let d2_tri = square_matrix(&d_tri);
        assert!(
            min_eigenvalue(&double_center(&d2_tri)) > -1e-9,
            "triangle Gram should be PSD"
        );
        assert_eq!(embedding_dimension(&d2_tri), 2, "triangle should be planar");
        let me_star = min_eigenvalue(&double_center(&square_matrix(&star_d)));
        assert!(
            me_star < -1e-9,
            "star Gram should have a negative eigenvalue: {}",
            me_star
        );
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

    #[test]
    fn test_solve_linear_identity() {
        let a = vec![vec![2.0, 0.0], vec![0.0, 4.0]];
        let b = vec![1.0, 1.0];
        let x = solve_linear(&a, &b).expect("solvable");
        assert!((x[0] - 0.5).abs() < 1e-12);
        assert!((x[1] - 0.25).abs() < 1e-12);
    }

    #[test]
    fn test_solve_linear_singular() {
        let a = vec![vec![1.0, 2.0], vec![2.0, 4.0]]; // singular
        assert!(solve_linear(&a, &vec![1.0, 1.0]).is_none());
    }

    #[test]
    fn test_leinster_two_point_formula() {
        for &l in &[0.5, 1.0, 2.0, 5.0] {
            let d = vec![vec![0.0, l], vec![l, 0.0]];
            let (mag, _) = leinster_magnitude(&d).expect("invertible");
            let closed = 2.0 / (1.0 + (-l).exp());
            assert!(
                (mag - closed).abs() < 1e-9,
                "magnitude {} != closed form {}",
                mag,
                closed
            );
        }
    }

    #[test]
    fn test_leinster_cardinality_recovery() {
        // Far-apart points behave like isolated points: magnitude ≈ number of points.
        let far: Vec<Vec<f64>> = (0..5).map(|i| vec![i as f64 * 100.0]).collect();
        let d = distance_matrix(&far);
        let (mag, _) = leinster_magnitude(&d).expect("invertible");
        assert!((mag - 5.0).abs() < 1e-6);
    }

    #[test]
    fn test_leinster_invariant_under_relabeling() {
        // Magnitude is a metric invariant: permuting points must not change it.
        let pts = square_points(2.0);
        let d = distance_matrix(&pts);
        let (mag, _) = leinster_magnitude(&d).expect("invertible");
        let mut perm: Vec<Vec<f64>> = pts.clone();
        perm.reverse();
        let d_perm = distance_matrix(&perm);
        let (mag_perm, _) = leinster_magnitude(&d_perm).expect("invertible");
        assert!((mag - mag_perm).abs() < 1e-9);
    }

    #[test]
    fn test_embedding_dimension_line_square_r3() {
        assert_eq!(
            embedding_dimension(&squared_distance_matrix(&line_points(5))),
            1
        );
        assert_eq!(
            embedding_dimension(&squared_distance_matrix(&square_points(2.0))),
            2
        );
        assert_eq!(
            embedding_dimension(&squared_distance_matrix(&r3_spanning_points())),
            3
        );
    }

    #[test]
    fn test_star_metric_magnitude_exists_despite_non_embeddability() {
        // The star is not Euclidean-embeddable, but its Leinster magnitude still
        // exists with strictly positive weights — the two invariants are independent.
        let star_d = star_distance_matrix();
        let (mag, w) = leinster_magnitude(&star_d).expect("star Z invertible");
        assert!(
            w.iter().all(|&x| x > 0.0),
            "star weighting should be positive"
        );
        assert!(mag > 0.0);
        // And it is genuinely non-embeddable:
        let me = min_eigenvalue(&double_center(&square_matrix(&star_d)));
        assert!(me < -1e-9, "star should have a negative Gram eigenvalue");
    }
}
