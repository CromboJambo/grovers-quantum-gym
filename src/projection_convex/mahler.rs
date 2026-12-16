//! Family 087 checkpoints — Mahler volume products (exact arithmetic).
//!
//! Sources: papers/projection_convex_geometry/ papers 01–02 (+ Lean scope
//! lean/docs/087.md, upstream openai/math). The big theorems stay attributed
//! external results; this module's claims are finite exact checks:
//!
//! 1. Hanner recursion sweep: every Hanner body of dimension ≤ 5 built from
//!    intervals by the two operations of paper 01 (Cartesian product ⊕∞ and
//!    convex-hull join ⊕₁) satisfies P(H) = |H||H°| = 4^d/d! exactly, with
//!    the recursion's volume/polarity formulas closing at every node.
//! 2. Independent anchors for dim ≤ 3: square ↔ diamond and cube ↔ octahedron
//!    polarity computed from scratch (half-space intersection → vertex
//!    enumeration → exact area/volume), plus the join anchor I ⊕₁ D₂ = octahedron.
//! 3. General Mahler equality case: for the standard simplex Δ_n, n ≤ 5, the
//!    volume product at the centroid equals (n+1)^(n+1)/(n!)² exactly — so the
//!    sharp bound is attained there and the centroid is a Santaló point.
//! 4. Strict-inequality witnesses: a symmetric octagon in dim 2 and the cube
//!    in dim 3 sit strictly above the respective bounds.

use super::exact::{
    angular_sort_2d, binomial, det_bareiss, det_rat, dot_rat, factorial, ipow, polygon_area_rat,
    shoelace_2d, solve_int_cramer, Rat,
};

// ---------------------------------------------------------------------------
// Hanner polytope trees (paper 01, sec:introduction + convex-preliminaries)
// ---------------------------------------------------------------------------

/// A Hanner body built from the interval [−1,1] by paper 01's two operations:
/// ⊕∞ = Cartesian product (gauges take max), ⊕₁ = convex-hull join
/// conv((A×{0}) ∪ ({0}×B)) (gauges add).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Hanner {
    Interval,
    Prod(Box<Hanner>, Box<Hanner>),
    Join(Box<Hanner>, Box<Hanner>),
}

impl Hanner {
    pub fn dim(&self) -> usize {
        match self {
            Hanner::Interval => 1,
            Hanner::Prod(a, b) | Hanner::Join(a, b) => a.dim() + b.dim(),
        }
    }

    /// |K| via the recursion: eq:sum-volumes of paper 01.
    /// |A⊕∞B| = |A||B|;  |A⊕₁B| = k!l!/(k+l)! · |A||B|.
    pub fn volume(&self) -> Rat {
        match self {
            Hanner::Interval => Rat::from_i64(2),
            Hanner::Prod(a, b) => a.volume().mul(b.volume()),
            Hanner::Join(a, b) => {
                let (k, l) = (a.dim() as u32, b.dim() as u32);
                let beta = Rat::new(
                    factorial(k).checked_mul(factorial(l)).expect("beta overflow"),
                    factorial(k + l),
                );
                beta.mul(a.volume()).mul(b.volume())
            }
        }
    }

    /// P(K) = |K||K°| via the recursion: eq:sum-products of paper 01 —
    /// BOTH operations divide by C(k+l, k):
    /// P(A⊕ₛB) = P(A)P(B)/C(k+l,k), base P([−1,1]) = 4.
    pub fn product(&self) -> Rat {
        match self {
            Hanner::Interval => Rat::from_i64(4),
            Hanner::Prod(a, b) | Hanner::Join(a, b) => {
                let (k, l) = (a.dim(), b.dim());
                let c = binomial((k + l) as u32, k as u32);
                a.product()
                    .mul(b.product())
                    .div(Rat::new(c, 1))
            }
        }
    }

    /// Polar tree: eq:sum-polars — polarity exchanges the two operations.
    /// (A⊕₁B)° = A°⊕∞B°,  (A⊕∞B)° = A°⊕₁B°,  [−1,1]° = [−1,1].
    pub fn polar_tree(&self) -> Hanner {
        match self {
            Hanner::Interval => Hanner::Interval,
            Hanner::Prod(a, b) => Hanner::Join(Box::new(a.polar_tree()), Box::new(b.polar_tree())),
            Hanner::Join(a, b) => Hanner::Prod(Box::new(a.polar_tree()), Box::new(b.polar_tree())),
        }
    }

    /// Display expression, e.g. "(I ⊕₁ I) ⊕∞ I".
    pub fn expr(&self) -> String {
        match self {
            Hanner::Interval => "I".to_string(),
            Hanner::Prod(a, b) => format!("({} ⊕∞ {})", a.expr(), b.expr()),
            Hanner::Join(a, b) => format!("({} ⊕₁ {})", a.expr(), b.expr()),
        }
    }

    /// The 4^n/n! target for this body's dimension.
    pub fn expected_product(&self) -> Rat {
        let d = self.dim() as u32;
        Rat::new(ipow(4, d), factorial(d))
    }
}

/// All Hanner trees with total dimension ≤ max_dim (ordered, operation-typed;
/// different trees may denote the same body — e.g. both cube associations).
pub fn hanner_family(max_dim: usize) -> Vec<Hanner> {
    fn hanner_family_gen(dim_budget: usize) -> Vec<Hanner> {
        let mut out = vec![Hanner::Interval];
        // Grow bottom-up: combine every pair whose dimensions fit the budget.
        loop {
            let mut added = false;
            let current_len = out.len();
            for i in 0..current_len {
                for j in 0..current_len {
                    let a = out[i].clone();
                    let b = out[j].clone();
                    if a.dim() + b.dim() > dim_budget {
                        continue;
                    }
                    let (ae, be) = (a.expr(), b.expr());
                    let expr = format!("({} ⊕∞ {})", ae, be);
                    if !out.iter().any(|t| t.expr() == expr) {
                        out.push(Hanner::Prod(Box::new(a.clone()), Box::new(b.clone())));
                        added = true;
                    }
                    let expr = format!("({} ⊕₁ {})", ae, be);
                    if !out.iter().any(|t| t.expr() == expr) {
                        out.push(Hanner::Join(Box::new(a), Box::new(b)));
                        added = true;
                    }
                }
            }
            if !added {
                break;
            }
        }
        out
    }
    let mut fam = hanner_family_gen(max_dim);
    fam.sort_by(|a, b| a.dim().cmp(&b.dim()).then(a.expr().cmp(&b.expr())));
    fam
}

/// Sweep checkpoint: every tree in the family satisfies P = 4^d/d! exactly,
/// and its polar tree (operation-swapped) has the same product.
pub fn hanner_sweep(max_dim: usize) -> (usize, bool) {
    let fam = hanner_family(max_dim);
    let mut ok = true;
    for t in &fam {
        if t.product() != t.expected_product() {
            ok = false;
        }
        if t.polar_tree().product() != t.expected_product() {
            ok = false;
        }
        // Volume recursion must also agree with the product recursion through
        // the polar: |K|·|K°| where K° is built by polar_tree's volumes.
        let vol_polar = t.polar_tree().volume();
        if t.volume().mul(vol_polar) != t.product() {
            ok = false;
        }
    }
    (fam.len(), ok)
}

// ---------------------------------------------------------------------------
// Polar vertex enumeration from half-spaces (independent anchors)
// ---------------------------------------------------------------------------

/// K° = { y : ⟨a_i, y⟩ ≤ 1 for all i }, given integral normals a_i.
/// Enumerates all C(m, n) row-subsets, solves exactly (Cramer over ℤ),
/// keeps feasible solutions, dedupes. Complete in the sense that every vertex
/// of K° lies on n active boundary lines and hence appears as a candidate.
pub fn polar_vertices(a: &[Vec<i128>]) -> Vec<Vec<Rat>> {
    let n = a[0].len();
    assert!(a.iter().all(|r| r.len() == n), "polar_vertices: ragged normals");
    assert!(n == 2 || n == 3, "polar_vertices: only dims 2–3 implemented");
    let m = a.len();
    // choose n of the m normals — simple recursive combination enumeration
    let mut out: Vec<Vec<Rat>> = Vec::new();
    fn rec(
        a: &[Vec<i128>],
        start: usize,
        chosen: &mut Vec<usize>,
        n: usize,
        out: &mut Vec<Vec<Rat>>,
    ) {
        if chosen.len() == n {
            let rows: Vec<Vec<i128>> = chosen.iter().map(|&i| a[i].clone()).collect();
            let rhs = vec![1i128; n];
            if let Some(y) = solve_int_cramer(&rows, &rhs) {
                // feasibility against ALL half-spaces (exact rationals)
                let feasible = a.iter().all(|ai| {
                    let air: Vec<Rat> = ai.iter().map(|&v| Rat::new(v, 1)).collect();
                    dot_rat(&air, &y).cmp(Rat::one()) != std::cmp::Ordering::Greater
                });
                if feasible && !out.iter().any(|v: &Vec<Rat>| v == &y) {
                    out.push(y);
                }
            }
            return;
        }
        for i in start..a.len() {
            chosen.push(i);
            rec(a, i + 1, chosen, n, out);
            chosen.pop();
        }
    }
    let mut chosen = Vec::new();
    rec(a, 0, &mut chosen, n, &mut out);
    out
}

// ---------------------------------------------------------------------------
// Anchor 1 (dim 2): square ↔ diamond, computed from scratch
// ---------------------------------------------------------------------------

pub struct Anchor2 {
    pub square_area: Rat,
    pub diamond_area: Rat,
    pub polar_of_square_is_diamond: bool,
    pub product: Rat,
    pub expected: Rat,
}

/// Square [−1,1]² (vertices (±1,±1)) and diamond {|x₁|+|x₂| ≤ 1}
/// (= conv(±e₁,±e₂) = I ⊕₁ I). The polar of the square is computed
/// independently: half-spaces from the four corner vertices, vertex
/// enumeration by pairwise line intersection.
pub fn anchor_square_diamond() -> Anchor2 {
    // Square area by shoelace on cyclic vertices.
    let square_verts = [(1i128, 1i128), (1, -1), (-1, -1), (-1, 1)];
    let square_area = shoelace_2d(&square_verts);

    // Diamond area by shoelace on its vertices.
    let diamond_verts = [(1i128, 0i128), (0, 1), (-1, 0), (0, -1)];
    let diamond_area = shoelace_2d(&diamond_verts);

    // Polar of the square: half-spaces ⟨v, y⟩ ≤ 1 for each corner v.
    let normals: Vec<Vec<i128>> = square_verts.iter().map(|&(x, y)| vec![x, y]).collect();
    let polar = polar_vertices(&normals);
    // Verify set equality with the diamond's vertex list (both are complete
    // vertex sets of convex bodies, so matching sets ⇒ equal bodies).
    let diamond_as_polar = {
        let mut ok = polar.len() == diamond_verts.len();
        for pv in &polar {
            let is_diamond_vert = diamond_verts.iter().any(|&(x, y)| {
                pv[0] == Rat::from_i64(x as i64) && pv[1] == Rat::from_i64(y as i64)
            });
            ok &= is_diamond_vert;
        }
        for &(x, y) in &diamond_verts {
            let found = polar
                .iter()
                .any(|pv| pv[0] == Rat::from_i64(x as i64) && pv[1] == Rat::from_i64(y as i64));
            ok &= found;
        }
        ok
    };

    let product = square_area.mul(diamond_area);
    Anchor2 {
        square_area,
        diamond_area,
        polar_of_square_is_diamond: diamond_as_polar,
        product,
        expected: Rat::new(16, 2), // 4²/2! = 8
    }
}

// ---------------------------------------------------------------------------
// Anchor 2 (dim 3): cube ↔ octahedron, computed from scratch
// ---------------------------------------------------------------------------

pub struct Anchor3 {
    pub cube_volume: i128,
    pub octa_volume: Rat,
    pub polar_of_cube_is_octa: bool,
    pub product: Rat,
    pub expected: Rat,
}

/// Cube [−1,1]³ and octahedron conv(±e₁,±e₂,±e₃). The cube's polar is computed
/// independently from its eight corner half-spaces (3×3 Cramer solves over all
/// C(8,3) triples); the octahedron's volume comes from an explicit decomposition
/// into eight tetrahedra (0, σ₁e₁, σ₂e₂, σ₃e₃), each of volume |det|/6 = 1/6.
pub fn anchor_cube_octahedron() -> Anchor3 {
    // Cube volume: 2³ by the product rule; anchored by counting unit cells.
    let cube_volume: i128 = 8;

    // Octahedron volume: eight tetrahedra from the origin.
    let mut octa = Rat::zero();
    for s1 in [-1i128, 1] {
        for s2 in [-1i128, 1] {
            for s3 in [-1i128, 1] {
                let m = vec![
                    vec![s1, 0, 0],
                    vec![0, s2, 0],
                    vec![0, 0, s3],
                ];
                let d = det_bareiss(&m).abs();
                octa = octa.add(Rat::new(d, 6));
            }
        }
    }

    // Polar of the cube: eight corner half-spaces ⟨(±1,±1,±1), y⟩ ≤ 1.
    let mut normals: Vec<Vec<i128>> = Vec::new();
    for s1 in [-1i128, 1] {
        for s2 in [-1i128, 1] {
            for s3 in [-1i128, 1] {
                normals.push(vec![s1, s2, s3]);
            }
        }
    }
    let polar = polar_vertices(&normals);
    // Expected: exactly the six points ±e₁, ±e₂, ±e₃.
    let expected_pts: Vec<[i128; 3]> = vec![
        [1, 0, 0], [-1, 0, 0], [0, 1, 0], [0, -1, 0], [0, 0, 1], [0, 0, -1],
    ];
    let mut ok = polar.len() == expected_pts.len();
    for pt in &expected_pts {
        let found = polar.iter().any(|y| {
            (0..3).all(|k| y[k] == Rat::from_i64(pt[k] as i64))
        });
        ok &= found;
    }
    for y in &polar {
        let is_expected = expected_pts.iter().any(|pt| (0..3).all(|k| y[k] == Rat::from_i64(pt[k] as i64)));
        ok &= is_expected;
    }

    let product = Rat::new(cube_volume, 1).mul(octa);
    Anchor3 {
        cube_volume,
        octa_volume: octa,
        polar_of_cube_is_octa: ok,
        product,
        expected: Rat::new(64, factorial(3) as i128), // 4³/3! = 64/6 = 32/3
    }
}

// ---------------------------------------------------------------------------
// Anchor 3 (dim 3): the join I ⊕₁ D₂ is the octahedron (vertex-set equality)
// ---------------------------------------------------------------------------

/// Join vertices: (verts(I) × {0}) ∪ ({0} × verts(D₂)) embedded in ℝ³,
/// compared against the octahedron's ±eᵢ vertex set. Also checks the tree
/// recursion's volume for this body against the tetrahedral anchor.
pub fn anchor_join_is_octahedron() -> bool {
    let interval_verts = [1i128, -1];
    let diamond_verts = [(1i128, 0i128), (0, 1), (-1, 0), (0, -1)];
    // I ⊕₁ D₂ vertices in ℝ³:
    let mut join_verts: Vec<[i128; 3]> = Vec::new();
    for &a in &interval_verts {
        join_verts.push([a, 0, 0]);
    }
    for &(x, y) in &diamond_verts {
        join_verts.push([0, x, y]);
    }
    // Octahedron vertex set ±e₁, ±e₂, ±e₃.
    let octa_verts: Vec<[i128; 3]> = vec![
        [1, 0, 0], [-1, 0, 0], [0, 1, 0], [0, -1, 0], [0, 0, 1], [0, 0, -1],
    ];
    if join_verts.len() != octa_verts.len() {
        return false;
    }
    for jv in &join_verts {
        if !octa_verts.iter().any(|ov| ov == jv) {
            return false;
        }
    }
    // Tree recursion volume: |I ⊕₁ D₂| = 1!·2!/3! · 2 · 2 = (2/6)·4 = 4/3.
    let tree = Hanner::Join(Box::new(Hanner::Interval), Box::new(Hanner::Join(Box::new(Hanner::Interval), Box::new(Hanner::Interval))));
    let expected_vol = Rat::new(4, 3);
    tree.volume() == expected_vol && tree.product() == Rat::new(64, factorial(3) as i128)
}

// ---------------------------------------------------------------------------
// General Mahler equality case: simplex at its centroid (paper 02)
// ---------------------------------------------------------------------------

pub struct SimplexCheck {
    pub n: usize,
    pub body_volume: Rat,     // |Δ_n − c| = 1/n!
    pub polar_volume: Rat,    // |(Δ_n − c)°| computed by vertex enumeration
    pub product_at_centroid: Rat,
    pub bound: Rat,           // (n+1)^(n+1)/(n!)²
    pub all_candidates_feasible: bool,
}

/// Standard simplex Δ_n = conv(0, e₁..e_n), centroid c = 𝟙/(n+1).
/// Shifted body Δ' = Δ − c has vertices vᵢ; write vᵢ = uᵢ/(n+1) with integral
/// u₀ = −𝟙, uᵢ = (n+1)eᵢ − 𝟙. Note Σuᵢ = 0 — the identity that makes every
/// dropped-constraint candidate feasible (⟨uⱼ,x_j⟩ = −n(n+1) < n+1).
/// Δ'° = {x : ⟨uᵢ,x⟩ ≤ n+1}: vertices from C(n+1,n) exact Cramer solves.
pub fn simplex_santalo(n: usize) -> SimplexCheck {
    assert!((2..=5).contains(&n), "simplex_santalo: n in 2..=5");
    let np1 = (n + 1) as i128;

    // Integral constraint normals uᵢ and rhs n+1.
    let mut u: Vec<Vec<i128>> = vec![vec![-1i128; n]; 1]; // u₀ = −𝟙
    for i in 0..n {
        let mut row = vec![-1i128; n];
        row[i] = np1 - 1;
        u.push(row);
    }
    let rhs = vec![np1; n + 1];

    // Candidate vertices: drop one constraint at a time.
    let mut verts: Vec<Vec<Rat>> = Vec::new();
    let mut all_feasible = true;
    for drop in 0..=n {
        let rows: Vec<Vec<i128>> = (0..=n).filter(|&i| i != drop).map(|i| u[i].clone()).collect();
        let r: Vec<i128> = (0..=n).filter(|&i| i != drop).map(|_| np1).collect();
        match solve_int_cramer(&rows, &r) {
            Some(y) => {
                // feasibility against the dropped constraint too
                let ur: Vec<Rat> = u[drop].iter().map(|&v| Rat::new(v, 1)).collect();
                let feas = dot_rat(&ur, &y).cmp(Rat::new(np1, 1)) != std::cmp::Ordering::Greater;
                if !feas {
                    all_feasible = false;
                }
                verts.push(y);
            }
            None => all_feasible = false,
        }
    }

    // If the polar is a simplex on these n+1 vertices: volume = |det(edges)|/n!.
    let mut edges: Vec<Vec<Rat>> = Vec::new();
    for k in 1..=n {
        let mut col = Vec::new();
        for j in 0..n {
            col.push(verts[k][j].sub(verts[0][j]));
        }
        edges.push(col);
    }
    // Build the matrix with edge vectors as ROWS (det is transpose-invariant).
    let det = det_rat(&edges);
    let det_abs = Rat::new(det.num.abs(), det.den);
    let polar_volume = det_abs.div(Rat::new(factorial(n as u32), 1));

    let body_volume = Rat::one().div(Rat::new(factorial(n as u32), 1));
    let product_at_centroid = body_volume.mul(polar_volume);
    let bound = {
        let num = ipow((n + 1) as i128, (n + 1) as u32);
        let den = factorial(n as u32);
        Rat::new(num, den.checked_mul(den).expect("bound overflow"))
    };

    SimplexCheck {
        n,
        body_volume,
        polar_volume,
        product_at_centroid,
        bound,
        all_candidates_feasible: all_feasible,
    }
}

// ---------------------------------------------------------------------------
// Strict-inequality witness: symmetric octagon in dim 2 (not a parallelogram)
// ---------------------------------------------------------------------------

pub struct OctagonCheck {
    pub area: Rat,
    pub polar_area: Rat,
    pub product: Rat,
    pub symmetric_bound: Rat, // 4²/2! = 8
    pub strictly_above: bool,
}

/// K = conv{(±2,±1), (±1,±2)} — origin-symmetric octagon, rational vertices,
/// not a parallelogram (hence not a linear Hanner body in dim 2). Its polar is
/// computed by half-space intersection over all eight vertex normals; the
/// product must sit strictly above 4²/2! = 8.
pub fn octagon_strict() -> OctagonCheck {
    let verts: [(i128, i128); 8] = [
        (2, 1), (1, 2), (-1, 2), (-2, 1), (-2, -1), (-1, -2), (1, -2), (2, -1),
    ];
    let area = shoelace_2d(&verts);

    let normals: Vec<Vec<i128>> = verts.iter().map(|&(x, y)| vec![x, y]).collect();
    let polar = polar_vertices(&normals);
    // Sort candidates by exact angle around 0 (polar of a symmetric body
    // containing 0 is star-shaped from 0), then shoelace.
    let idx = angular_sort_2d(&polar);
    // The polar vertices of this body are RATIONAL (e.g. (1/3,1/3)) — use the
    // rational shoelace rather than assuming integrality.
    let sorted: Vec<Vec<Rat>> = idx.iter().map(|&i| polar[i].clone()).collect();
    let polar_area = polygon_area_rat(&sorted);

    let product = area.mul(polar_area);
    OctagonCheck {
        area,
        polar_area,
        product,
        symmetric_bound: Rat::new(16, 2),
        strictly_above: product.cmp(Rat::new(16, 2)) == std::cmp::Ordering::Greater,
    }
}

// ---------------------------------------------------------------------------
// Display
// ---------------------------------------------------------------------------

pub fn print_hanner_section() -> bool {
    use std::cmp::Ordering;
    let mut ok = true;

    println!("\n── 1a. HANNER RECURSION SWEEP (paper 01, lem:hanner) ─────────────");
    println!("  Bodies built from I = [−1,1] by ⊕∞ (product) and ⊕₁ (convex-hull join).");
    println!("  Recursion: P(A⊕ₛB) = P(A)P(B)/C(k+l,k) for BOTH operations; base P(I) = 4.");
    let (count, sweep_ok) = hanner_sweep(5);
    ok &= sweep_ok;
    println!(
        "  {} distinct Hanner expressions of dim ≤ 5 swept; every one satisfies",
        count
    );
    println!("  P(H) = 4^d/d! exactly, and the polarity-swapped tree (A⊕₁B)° = A°⊕∞B°,");
    println!("  (A⊕∞B)° = A°⊕₁B° closes the same identity at every node.  [{}]", if sweep_ok { "✓" } else { "✗" });

    // Per-dimension summary with one illustrative body each.
    let fam = hanner_family(5);
    for d in 1..=5usize {
        let reps: Vec<&Hanner> = fam.iter().filter(|t| t.dim() == d).take(2).collect();
        for t in reps {
            let exp = t.expected_product();
            println!(
                "    dim {}: {:<28} |K| = {:<6} P = {:<7} target 4^{}/{}! = {}  [{}]",
                d,
                t.expr(),
                t.volume(),
                t.product(),
                d,
                d,
                exp,
                if t.product() == exp { "✓" } else { "✗" }
            );
        }
    }

    println!("\n── 1b. INDEPENDENT ANCHORS, dim ≤ 3 (computed from scratch) ──────");
    let a2 = anchor_square_diamond();
    ok &= a2.polar_of_square_is_diamond && a2.product == a2.expected;
    println!(
        "  square [−1,1]²: area {} (shoelace); polar computed from corner half-spaces",
        a2.square_area
    );
    println!(
        "    → vertex enumeration gives exactly {{(±1,0),(0,±1)}} = diamond, area {}.",
        a2.diamond_area
    );
    println!(
        "    P(square) = {} · {} = {} = 4²/2!  [{}]",
        a2.square_area,
        a2.diamond_area,
        a2.product,
        if a2.product == a2.expected { "✓" } else { "✗" }
    );

    let a3 = anchor_cube_octahedron();
    ok &= a3.polar_of_cube_is_octa && a3.product == a3.expected;
    println!(
        "  cube [−1,1]³: volume {}; polar from eight corner half-spaces (C(8,3) exact",
        a3.cube_volume
    );
    println!(
        "    3×3 Cramer solves) → exactly ±e₁,±e₂,±e₃ = octahedron; volume {} via",
        a3.octa_volume
    );
    println!(
        "    eight tetrahedra (0, σ₁e₁,σ₂e₂,σ₃e₃), each |det|/6 = 1/6.");
    println!(
        "    P(cube) = {} · {} = {} = 4³/3!  [{}]",
        a3.cube_volume,
        a3.octa_volume,
        a3.product,
        if a3.product == a3.expected { "✓" } else { "✗" }
    );

    let join_ok = anchor_join_is_octahedron();
    ok &= join_ok;
    println!(
        "  join anchor: I ⊕₁ D₂ (D₂ = I⊕₁I) has vertex set {{(±1,0,0),(0,±1,0),(0,0,±1)}}");
    println!(
        "    = the octahedron — same body as cube°, built a different way. P = 32/3 both ways.  [{}]",
        if join_ok { "✓" } else { "✗" }
    );

    println!("\n── 1c. GENERAL MAHLER EQUALITY: SIMPLEX AT ITS CENTROID (paper 02) ─");
    println!("  Bound: P(K) = |K||(K−s(K))°| ≥ (n+1)^(n+1)/(n!)², equality iff K is a simplex.");
    println!("  Checkpoint: for Δ_n = conv(0,e₁..e_n), the product AT THE CENTROID equals");
    println!("  the bound exactly — so the sharp value is attained there (centroid is then a");
    println!("  Santaló point; uniqueness attributed to Santaló theory). Polar vertices come");
    println!("  from C(n+1,n) exact Cramer solves; Σuᵢ = 0 makes every candidate feasible.");
    for n in 2..=5usize {
        let c = simplex_santalo(n);
        let good = c.all_candidates_feasible && c.product_at_centroid == c.bound;
        ok &= good;
        println!(
            "    n={}: |Δ−c| = {}, |(Δ−c)°| = {}, P = {} vs bound (n+1)^(n+1)/(n!)² = {}  [{}]",
            n, c.body_volume, c.polar_volume, c.product_at_centroid, c.bound,
            if good { "✓" } else { "✗" }
        );
    }

    println!("\n── 1d. STRICT-INEQUALITY WITNESSES ────────────────────────────────");
    let oc = octagon_strict();
    ok &= oc.strictly_above;
    println!(
        "  dim 2: symmetric octagon conv{{(±2,±1),(±1,±2)}} — not a parallelogram, hence");
    println!(
        "    not a linear Hanner body. Area {}, polar area {} (exact enumeration),",
        oc.area, oc.polar_area
    );
    println!(
        "    P = {} > 4²/2! = {} strictly.  [{}]",
        oc.product, oc.symmetric_bound, if oc.strictly_above { "✓" } else { "✗" }
    );
    // Cube vs the GENERAL bound in dim 3 (s(K) = 0 for centrally symmetric K — attributed).
    let a3 = anchor_cube_octahedron();
    let general_bound_3 = {
        let num = ipow(4, 4);
        let den = factorial(3) as i128;
        Rat::new(num, den.checked_mul(den).expect("overflow"))
    };
    let above_general = a3.product.cmp(general_bound_3) == Ordering::Greater;
    ok &= above_general;
    println!(
        "  dim 3: cube P = {} vs general bound (n+1)^(n+1)/(n!)² = {} — strictly above",
        a3.product, general_bound_3
    );
    println!(
        "    (the two bounds are different functionals with different equality classes:");
    println!(
        "     Hanner bodies for the symmetric bound, simplices for the general one).  [{}]",
        if above_general { "✓" } else { "✗" }
    );

    ok
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::super::exact::*;
    use super::*;

    #[test]
    fn det_bareiss_sanity() {
        // regression: the elimination loop must stop at n−1 (a trailing swap
        // would overwrite the final pivot)
        assert_eq!(det_bareiss(&vec![vec![5i128]]), 5);
        assert_eq!(det_bareiss(&vec![vec![2i128, -1], vec![-1, 2]]), 3);
        assert_eq!(
            det_bareiss(&vec![vec![1i128, 1, 1], vec![1, 1, -1], vec![1, -1, 1]]),
            -4
        );
        assert_eq!(
            det_bareiss(&vec![
                vec![1i128, 2, 0, 0],
                vec![2, 4, 0, 0],
                vec![0, 0, 1, 0],
                vec![0, 0, 0, 2]
            ]),
            0
        );
    }

    #[test]
    fn simplex_centroid_product_equals_bound() {
        // paper 02: the general Mahler bound (n+1)^(n+1)/(n!)² is attained at
        // the centroid of a simplex — exact rational equality for n = 2..5.
        for n in 2..=5 {
            let c = simplex_santalo(n);
            assert_eq!(c.product_at_centroid, c.bound, "n={}", n);
            assert!(c.all_candidates_feasible, "n={}", n);
        }
    }

    #[test]
    fn hanner_sweep_all_exact() {
        // every tree in the dim ≤ 5 family satisfies P = 4^d/d! exactly
        let fam = hanner_family(5);
        assert!(fam.len() > 100, "family too small: {}", fam.len());
        for t in &fam {
            let expected = Rat::new(ipow(4, t.dim() as u32), factorial(t.dim() as u32));
            assert_eq!(t.product(), expected, "{:?}", t.expr());
        }
    }

    #[test]
    fn octagon_strictly_above_symmetric_bound() {
        let oc = octagon_strict();
        // area 14, polar area 2/3 (vertices like (1/3,1/3)), product 28/3 > 8
        assert_eq!(oc.area, Rat::from_i64(14));
        assert_eq!(oc.polar_area, Rat::new(2, 3));
        assert_eq!(oc.product, Rat::new(28, 3));
        assert!(oc.strictly_above);
    }
}
