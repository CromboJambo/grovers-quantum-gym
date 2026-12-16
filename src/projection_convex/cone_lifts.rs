//! Family 095 checkpoints — hyperbolicity cones and the Lax counterexample
//! (exact structural checks).
//!
//! Sources: papers/projection_convex_geometry/ papers 06, 08 (+ Lean scope
//! lean/docs/095.md, upstream openai/math). The big theorems stay attributed
//! external results — p is homogeneous of degree 20 in 23 variables,
//! hyperbolic w.r.t. e = (I₄,I₄,0), and its cone K has NO finite semidefinite
//! representation in the original coordinates (paper 06 thm:main; formalized
//! per lean/docs/095.md, HyperbolicCones.lean). Paper 08 then builds an exact
//! SDP lift WITH auxiliary variables: A₁..A₂₃, B₁..B₃₀₇ ∈ Sym¹⁰⁰ representing
//! the entire closed cone including singular X (sizes explicit bounds, no
//! minimality claim). This module's own claims are finite exact checks on the
//! polynomial construction:
//!
//! 1. Choi–Lam triple identity: b(z,y) (eq:form sum) = z^TQ(y)z = y^TM(z)y
//!    at integer sample points, plus the paper's proof landmarks
//!    b(eᵢ,eᵢ) = 1 and b(σ,σ) = 0 on sign vectors, and M(z) ⪰ 0 illustrated
//!    by exact principal-minor nonnegativity.
//! 2. Φ_y three-way agreement: block rule (eq:phi) = Σ Q_ij K_iTK_j^T =
//!    C(Q(y)⊗T)C^T at sample points.
//! 3. Endpoint values p(e) = q(e) = 1 exactly.
//! 4. Factorization p = (det X)·q at all samples INCLUDING singular X.
//! 5. Schur cross-check: p = (det X)⁴·det(Z − Φ_y(X^{-1})) for invertible X
//!    (rational arithmetic via denominator clearing).
//! 6. Slice identity q(X,Z,0) = (det X)³·det Z; evenness in y; homogeneity
//!    p(tX,tZ,ty) = t²⁰p and q(tX,tZ,ty) = t¹⁶q at t = 2.
//! 7. Dimension/degree bookkeeping: dim 𝒱 = 10+10+3 = 23; entry degree 5 →
//!    deg p = 4·5 = 20 → deg q = 16.
//! 8. PSD slice table: exact principal-minor classification of sample (X,Z)
//!    with the slice identity, illustrating the paper's cone-slice argument
//!    (the characterization itself is attributed).

use super::exact::{adjugate, det_bareiss, det_rat, identity, ipow, kron, mat_mul, transpose, Rat, IMat};

// ---------------------------------------------------------------------------
// Deterministic sample generation (fixed-seed LCG — no PRNG in assertions)
// ---------------------------------------------------------------------------

pub struct Lcg(u64);

impl Lcg {
    pub fn new(seed: u64) -> Self {
        Lcg(seed | 1)
    }
    pub fn next_u64(&mut self) -> i128 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (self.0 >> 33) as i128
    }
    pub fn next_range(&mut self, lo: i128, hi: i128) -> i128 {
        lo + (self.next_u64().unsigned_abs() % ((hi - lo + 1) as u128)) as i128
    }
}

/// Random symmetric integer matrix with entries in [lo, hi] (upper triangle
/// filled, mirrored).
pub fn rand_sym(lcg: &mut Lcg, n: usize, lo: i128, hi: i128) -> IMat {
    let mut m = vec![vec![0i128; n]; n];
    for i in 0..n {
        for j in i..n {
            let v = lcg.next_range(lo, hi);
            m[i][j] = v;
            m[j][i] = v;
        }
    }
    m
}

// ---------------------------------------------------------------------------
// The Choi–Lam form: three equivalent expressions (papers 06)
// ---------------------------------------------------------------------------

/// Q(y) ∈ Sym³: Q_ii = yᵢ² + y_{i+1}², Q_ij = −yᵢyⱼ (cyclic indices).
pub fn q_mat(y: &[i128; 3]) -> IMat {
    let mut q = vec![vec![0i128; 3]; 3];
    for i in 0..3 {
        q[i][i] = y[i] * y[i] + y[(i + 1) % 3] * y[(i + 1) % 3];
        for j in (i + 1)..3 {
            q[i][j] = -y[i] * y[j];
            q[j][i] = q[i][j];
        }
    }
    q
}

/// b(z,y) from eq:form (paper 06): Σzᵢ²yᵢ² − 2Σ_{i<j}zᵢyᵢzⱼyⱼ + Σzᵢ²y_{i+1}².
pub fn b_form(z: &[i128; 3], y: &[i128; 3]) -> i128 {
    let mut s = 0i128;
    for i in 0..3 {
        s += z[i] * z[i] * y[i] * y[i];
        s += z[i] * z[i] * y[(i + 1) % 3] * y[(i + 1) % 3];
    }
    for i in 0..3 {
        for j in (i + 1)..3 {
            s -= 2 * z[i] * y[i] * z[j] * y[j];
        }
    }
    s
}

/// M(z) from paper 06 sec:form — the matrix of b(z,·) as a quadratic form in y.
pub fn m_mat(z: &[i128; 3]) -> IMat {
    let a = [z[0] * z[0], z[1] * z[1], z[2] * z[2]];
    vec![
        vec![a[0] + a[2], -z[0] * z[1], -z[0] * z[2]],
        vec![-z[1] * z[0], a[1] + a[0], -z[1] * z[2]],
        vec![-z[2] * z[0], -z[2] * z[1], a[2] + a[1]],
    ]
}

/// All nonempty principal minors of a symmetric integer matrix (exact).
pub fn principal_minors(m: &[Vec<i128>]) -> Vec<i128> {
    let n = m.len();
    let mut out = Vec::new();
    for mask in 1u32..(1u32 << n) {
        let idx: Vec<usize> = (0..n).filter(|&k| mask & (1 << k) != 0).collect();
        let sub: IMat = idx
            .iter()
            .map(|&i| idx.iter().map(|&j| m[i][j]).collect())
            .collect();
        out.push(det_bareiss(&sub));
    }
    out
}

/// PSD classification via Sylvester's criterion for semidefiniteness:
/// A ⪰ 0 ⟺ ALL principal minors ≥ 0 (exact integers).
pub fn is_psd(m: &[Vec<i128>]) -> bool {
    principal_minors(m).iter().all(|&d| d >= 0)
}

// ---------------------------------------------------------------------------
// K_i, C, and Φ_y in three forms (papers 06)
// ---------------------------------------------------------------------------

/// K_i = [[0, eᵢ^T], [−eᵢ, 0]] ∈ ℝ^{4×4}.
pub fn k_mat(i: usize) -> IMat {
    let mut k = vec![vec![0i128; 4]; 4];
    k[0][1 + i] = 1;
    k[1 + i][0] = -1;
    k
}

/// C = [K₁ K₂ K₃] ∈ ℝ^{4×12}.
pub fn c_mat() -> IMat {
    let mut c = vec![vec![0i128; 12]; 4];
    for i in 0..3 {
        let ki = k_mat(i);
        for r in 0..4 {
            for col in 0..4 {
                c[r][4 * i + col] = ki[r][col];
            }
        }
    }
    c
}

/// Φ_y by the block rule (eq:phi): T = [[a, r^T],[r, T₃]] ↦
/// [[tr(Q(y)T₃), −r^TQ(y)], [−Q(y)r, a·Q(y)]]. Integral input → integral output.
pub fn phi_block(y: &[i128; 3], t: &IMat) -> IMat {
    let q = q_mat(y);
    // tr(Q T₃) with T₃ the lower-right 3×3 block
    let mut tr = 0i128;
    for i in 0..3 {
        for j in 0..3 {
            tr += q[i][j] * t[1 + i][1 + j];
        }
    }
    // r^T Q (row vector) and Q r (column)
    let mut rtq = vec![0i128; 3];
    let mut qr = vec![0i128; 3];
    for i in 0..3 {
        for j in 0..3 {
            rtq[j] += t[0][1 + i] * q[i][j];
            qr[i] += q[i][j] * t[1 + j][0];
        }
    }
    let a = t[0][0];
    let mut out = vec![vec![0i128; 4]; 4];
    out[0][0] = tr;
    for j in 0..3 {
        out[0][1 + j] = -rtq[j];
        out[1 + j][0] = -qr[j];
    }
    for i in 0..3 {
        for j in 0..3 {
            out[1 + i][1 + j] = a * q[i][j];
        }
    }
    out
}

/// Φ_y by the Kronecker sum: Σᵢⱼ Q(y)_ij K_i T K_j^T.
pub fn phi_kron_sum(y: &[i128; 3], t: &IMat) -> IMat {
    let q = q_mat(y);
    let mut out = vec![vec![0i128; 4]; 4];
    for i in 0..3 {
        for j in 0..3 {
            let coeff = q[i][j];
            if coeff == 0 {
                continue;
            }
            let term = mat_mul(&mat_mul(&k_mat(i), t), &transpose(&k_mat(j)));
            for r in 0..4 {
                for c in 0..4 {
                    out[r][c] += coeff * term[r][c];
                }
            }
        }
    }
    out
}

/// Φ_y by the C-factorization: C(Q(y)⊗T)C^T.
pub fn phi_kron_c(y: &[i128; 3], t: &IMat) -> IMat {
    let q = q_mat(y);
    let qt = kron(&q, t); // 12×12
    let c = c_mat();
    mat_mul(&mat_mul(&c, &qt), &transpose(&c))
}

// ---------------------------------------------------------------------------
// The polynomials p and q (papers 06)
// ---------------------------------------------------------------------------

/// p(X,Z,y) = det((det X)·Z − Φ_y(adj X)) — integral input → integral output.
pub fn poly_p(x: &IMat, z: &IMat, y: &[i128; 3]) -> i128 {
    let dx = det_bareiss(x);
    let adj = adjugate(x);
    let phi = phi_block(y, &adj);
    let mut m = vec![vec![0i128; 4]; 4];
    for i in 0..4 {
        for j in 0..4 {
            m[i][j] = dx * z[i][j] - phi[i][j];
        }
    }
    det_bareiss(&m)
}

/// q(X,Z,y) = det [[I₃⊗X, C^T], [C(Q(y)⊗I₄), Z]] — the 16×16 block determinant.
pub fn poly_q(x: &IMat, z: &IMat, y: &[i128; 3]) -> i128 {
    let q = q_mat(y);
    let c = c_mat();
    // C(Q⊗I₄): 4×12
    let qi = kron(&q, &identity(4));
    let bl = mat_mul(&c, &qi);
    // assemble 16×16
    let mut m = vec![vec![0i128; 16]; 16];
    let ix = kron(&identity(3), x); // I₃⊗X, 12×12
    for i in 0..12 {
        for j in 0..12 {
            m[i][j] = ix[i][j];
        }
    }
    let ct = transpose(&c); // 12×4
    for i in 0..12 {
        for j in 0..4 {
            m[i][12 + j] = ct[i][j];
        }
    }
    for i in 0..4 {
        for j in 0..12 {
            m[12 + i][j] = bl[i][j];
        }
    }
    for i in 0..4 {
        for j in 0..4 {
            m[12 + i][12 + j] = z[i][j];
        }
    }
    det_bareiss(&m)
}

/// Φ_y over rationals (for the Schur cross-check with X^{-1}).
pub fn phi_block_rat(y: &[i128; 3], t: &[Vec<Rat>]) -> Vec<Vec<Rat>> {
    let q = q_mat(y);
    let qr: Vec<Vec<Rat>> = q.iter().map(|row| row.iter().map(|&v| Rat::from_i64(v as i64)).collect()).collect();
    let mut tr = Rat::zero();
    for i in 0..3 {
        for j in 0..3 {
            tr = tr.add(qr[i][j].mul(t[1 + i][1 + j]));
        }
    }
    let mut rtq = vec![Rat::zero(); 3];
    let mut qr_col = vec![Rat::zero(); 3];
    for i in 0..3 {
        for j in 0..3 {
            rtq[j] = rtq[j].add(t[0][1 + i].mul(qr[i][j]));
            qr_col[i] = qr_col[i].add(qr[i][j].mul(t[1 + j][0]));
        }
    }
    let a = t[0][0];
    let mut out = vec![vec![Rat::zero(); 4]; 4];
    out[0][0] = tr;
    for j in 0..3 {
        out[0][1 + j] = rtq[j].neg();
        out[1 + j][0] = qr_col[j].neg();
    }
    for i in 0..3 {
        for j in 0..3 {
            out[1 + i][1 + j] = a.mul(qr[i][j]);
        }
    }
    out
}

// ---------------------------------------------------------------------------
// Sample points (deterministic)
// ---------------------------------------------------------------------------

pub struct SampleSet {
    pub fixed: Vec<(IMat, IMat, [i128; 3])>,
    pub swept: Vec<(IMat, IMat, [i128; 3])>,
}

/// Fixed samples exercise the structural landmarks (endpoint e, singular X,
/// singular Z, indefinite X); the LCG sweep adds generic points. Entries stay
/// in {−1,0,1} for the sweep to keep the 16×16 Bareiss intermediates small
/// (checked arithmetic panics loudly if that ever stops being true).
pub fn sample_set() -> SampleSet {
    let i4 = identity(4);
    let mut fixed: Vec<(IMat, IMat, [i128; 3])> = Vec::new();

    // endpoint e = (I₄, I₄, 0)
    fixed.push((i4.clone(), i4.clone(), [0, 0, 0]));

    // singular X: block diag [[1,2],[2,4]] ⊕ diag(1,2) — det = 0
    let x_sing: IMat = vec![
        vec![1, 2, 0, 0],
        vec![2, 4, 0, 0],
        vec![0, 0, 1, 0],
        vec![0, 0, 0, 2],
    ];
    // singular Z: diag(1,1,0,0)
    let z_sing: IMat = vec![
        vec![1, 0, 0, 0],
        vec![0, 1, 0, 0],
        vec![0, 0, 0, 0],
        vec![0, 0, 0, 0],
    ];
    // indefinite X: diag(−1,1,1,1), det = −1
    let x_indef: IMat = vec![
        vec![-1, 0, 0, 0],
        vec![0, 1, 0, 0],
        vec![0, 0, 1, 0],
        vec![0, 0, 0, 1],
    ];
    let z_2i: IMat = {
        let mut m = vec![vec![0i128; 4]; 4];
        for k in 0..4 {
            m[k][k] = 2;
        }
        m
    };
    let z_diag: IMat = vec![
        vec![1, 0, 0, 0],
        vec![0, 2, 0, 0],
        vec![0, 0, 3, 0],
        vec![0, 0, 0, 4],
    ];

    fixed.push((x_sing.clone(), i4.clone(), [1, 0, 0]));
    fixed.push((x_sing.clone(), z_diag.clone(), [0, 1, -1]));
    fixed.push((i4.clone(), z_sing.clone(), [1, 1, 1]));
    fixed.push((x_indef.clone(), i4.clone(), [0, 0, 1]));
    fixed.push((x_indef.clone(), z_2i.clone(), [2, -1, 1]));
    fixed.push((i4.clone(), z_diag.clone(), [-1, 2, -2]));

    // LCG sweep: entries in {−1,0,1}, y in {−1,0,1}³
    let mut lcg = Lcg::new(0x5EED_C0DE);
    let mut swept = Vec::new();
    for _ in 0..24 {
        let x = rand_sym(&mut lcg, 4, -1, 1);
        let z = rand_sym(&mut lcg, 4, -1, 1);
        let y = [
            lcg.next_range(-1, 1),
            lcg.next_range(-1, 1),
            lcg.next_range(-1, 1),
        ];
        swept.push((x, z, y));
    }

    SampleSet { fixed, swept }
}

// ---------------------------------------------------------------------------
// Checkpoint functions (pure; display lives in the station shell)
// ---------------------------------------------------------------------------

pub struct ChoiLamCheck {
    pub triple_ok: bool,
    pub landmarks_ok: bool,
    pub minors_ok: bool,
    pub n_points: usize,
}

/// b(z,y) three ways + proof landmarks + M(z) ⪰ 0 via principal minors.
pub fn choi_lam_check() -> ChoiLamCheck {
    let mut lcg = Lcg::new(0xB16B_00B5);
    let mut triple_ok = true;
    let mut minors_ok = true;
    let mut n_points = 0usize;

    // fixed points: coordinate vectors and sign vectors (paper's landmarks)
    let mut pts: Vec<([i128; 3], [i128; 3])> = Vec::new();
    for i in 0..3 {
        let mut e = [0i128; 3];
        e[i] = 1;
        pts.push((e, e));
    }
    for s1 in [-1i128, 1] {
        for s2 in [-1i128, 1] {
            for s3 in [-1i128, 1] {
                pts.push(([s1, s2, s3], [s1, s2, s3]));
            }
        }
    }
    for _ in 0..64 {
        let z = [lcg.next_range(-2, 2), lcg.next_range(-2, 2), lcg.next_range(-2, 2)];
        let y = [lcg.next_range(-2, 2), lcg.next_range(-2, 2), lcg.next_range(-2, 2)];
        pts.push((z, y));
    }

    for (z, y) in &pts {
        n_points += 1;
        let b = b_form(z, y);
        let q = q_mat(y);
        // z^T Q(y) z
        let mut bzq = 0i128;
        for i in 0..3 {
            for j in 0..3 {
                bzq += z[i] * q[i][j] * z[j];
            }
        }
        // y^T M(z) y
        let m = m_mat(z);
        let mut bym = 0i128;
        for i in 0..3 {
            for j in 0..3 {
                bym += y[i] * m[i][j] * y[j];
            }
        }
        if b != bzq || b != bym {
            triple_ok = false;
        }
        // M(z) ⪰ 0 illustration: all principal minors ≥ 0
        if !principal_minors(&m).iter().all(|&d| d >= 0) {
            minors_ok = false;
        }
    }

    // landmarks from the paper's proof: b(eᵢ,eᵢ) = 1; b(σ,σ) = 0
    let mut landmarks_ok = true;
    for i in 0..3 {
        let mut e = [0i128; 3];
        e[i] = 1;
        if b_form(&e, &e) != 1 {
            landmarks_ok = false;
        }
    }
    for s1 in [-1i128, 1] {
        for s2 in [-1i128, 1] {
            for s3 in [-1i128, 1] {
                let s = [s1, s2, s3];
                if b_form(&s, &s) != 0 {
                    landmarks_ok = false;
                }
            }
        }
    }

    ChoiLamCheck { triple_ok, landmarks_ok, minors_ok, n_points }
}

pub struct PhiCheck {
    pub three_way_ok: bool,
    pub symmetry_ok: bool,
    pub n_points: usize,
}

/// Φ_y block rule vs Kronecker sum vs C-factorization at sample (T, y).
pub fn phi_check() -> PhiCheck {
    let samples = sample_set();
    let mut three_way_ok = true;
    let mut symmetry_ok = true;
    let mut n_points = 0usize;

    let all: Vec<(IMat, [i128; 3])> = samples
        .fixed
        .iter()
        .map(|(x, _, y)| (x.clone(), *y))
        .chain(samples.swept.iter().map(|(x, _, y)| (x.clone(), *y)))
        .collect();

    for (t, y) in &all {
        n_points += 1;
        let a = phi_block(y, t);
        let b = phi_kron_sum(y, t);
        let c = phi_kron_c(y, t);
        if a != b || a != c {
            three_way_ok = false;
        }
        // symmetry of the output (it must land in Sym⁴)
        for i in 0..4 {
            for j in 0..4 {
                if a[i][j] != a[j][i] {
                    symmetry_ok = false;
                }
            }
        }
    }

    PhiCheck { three_way_ok, symmetry_ok, n_points }
}

pub struct EndpointCheck {
    pub p_e: i128,
    pub q_e: i128,
    pub ok: bool,
}

/// p(e) = q(e) = 1 at e = (I₄, I₄, 0).
pub fn endpoint_check() -> EndpointCheck {
    let i4 = identity(4);
    let y0 = [0i128; 3];
    let p_e = poly_p(&i4, &i4, &y0);
    let q_e = poly_q(&i4, &i4, &y0);
    EndpointCheck { p_e, q_e, ok: p_e == 1 && q_e == 1 }
}

pub struct FactorizationCheck {
    pub ok: bool,
    pub n_points: usize,
    pub n_singular_x: usize,
}

/// p(X,Z,y) = (det X)·q(X,Z,y) at every sample, including singular X.
pub fn factorization_check() -> FactorizationCheck {
    let samples = sample_set();
    let mut ok = true;
    let mut n_points = 0usize;
    let mut n_singular_x = 0usize;
    for (x, z, y) in samples.fixed.iter().chain(samples.swept.iter()) {
        n_points += 1;
        if det_bareiss(x) == 0 {
            n_singular_x += 1;
        }
        let p = poly_p(x, z, y);
        let q = poly_q(x, z, y);
        let dx = det_bareiss(x);
        if p != dx * q {
            ok = false;
        }
    }
    FactorizationCheck { ok, n_points, n_singular_x }
}

pub struct SchurCheck {
    pub ok: bool,
    pub n_points: usize,
}

/// For invertible X: p = (det X)⁴·det(Z − Φ_y(X^{-1})) — the Schur-complement
/// route (eq:inverse-formula), computed with rational arithmetic.
pub fn schur_check() -> SchurCheck {
    let samples = sample_set();
    let mut ok = true;
    let mut n_points = 0usize;
    for (x, z, y) in samples.fixed.iter().chain(samples.swept.iter()) {
        let dx = det_bareiss(x);
        if dx == 0 {
            continue; // singular X excluded from this route
        }
        n_points += 1;
        let adj = adjugate(x);
        // X^{-1} = adj(X)/det(X) as rationals
        let xinv: Vec<Vec<Rat>> = adj
            .iter()
            .map(|row| row.iter().map(|&v| Rat::new(v, dx)).collect())
            .collect();
        let phi = phi_block_rat(y, &xinv);
        // Z − Φ_y(X^{-1})
        let diff: Vec<Vec<Rat>> = (0..4)
            .map(|i| {
                (0..4)
                    .map(|j| Rat::from_i64(z[i][j] as i64).sub(phi[i][j]))
                    .collect()
            })
            .collect();
        let det_diff = det_rat(&diff);
        let lhs = Rat::new(poly_p(x, z, y), 1);
        let rhs = Rat::new(ipow(dx, 4), 1).mul(det_diff);
        if lhs != rhs {
            ok = false;
        }
    }
    SchurCheck { ok, n_points }
}

pub struct SliceCheck {
    pub ok: bool,
    pub evenness_ok: bool,
    pub homogeneity_ok: bool,
    pub n_points: usize,
}

/// q(X,Z,0) = (det X)³·det Z; evenness in y; homogeneity at t = 2.
pub fn slice_check() -> SliceCheck {
    let samples = sample_set();
    let mut ok = true;
    let mut evenness_ok = true;
    let mut homogeneity_ok = true;
    let mut n_points = 0usize;

    for (x, z, y) in samples.fixed.iter().chain(samples.swept.iter()) {
        n_points += 1;
        // slice identity at y = 0
        let y0 = [0i128; 3];
        let q0 = poly_q(x, z, &y0);
        let dx = det_bareiss(x);
        let dz = det_bareiss(z);
        if q0 != ipow(dx, 3) * dz {
            ok = false;
        }
        // evenness in y (both polynomials)
        let yn = [-y[0], -y[1], -y[2]];
        if poly_p(x, z, &yn) != poly_p(x, z, y) {
            evenness_ok = false;
        }
        if poly_q(x, z, &yn) != poly_q(x, z, y) {
            evenness_ok = false;
        }
        // homogeneity at t = 2 (p: degree 20; q: degree 16)
        let scale = |m: &IMat| -> IMat { m.iter().map(|row| row.iter().map(|&v| 2 * v).collect()).collect() };
        let x2 = scale(x);
        let z2 = scale(z);
        let y2 = [2 * y[0], 2 * y[1], 2 * y[2]];
        let p_base = poly_p(x, z, y);
        let p_scaled = poly_p(&x2, &z2, &y2);
        if p_scaled != ipow(2, 20).checked_mul(p_base).expect("homogeneity overflow") {
            homogeneity_ok = false;
        }
        let q_base = poly_q(x, z, y);
        let q_scaled = poly_q(&x2, &z2, &y2);
        if q_scaled != ipow(2, 16).checked_mul(q_base).expect("homogeneity overflow") {
            homogeneity_ok = false;
        }
    }

    SliceCheck { ok, evenness_ok, homogeneity_ok, n_points }
}

pub struct BookkeepingCheck {
    pub dim_ok: bool,
    pub degrees_ok: bool,
    pub entry_degree: i128,
}

/// dim 𝒱 = dim Sym⁴ + dim Sym⁴ + 3 = 23; entry degree of the p-determinant
/// matrix is 5 → deg p = 4·5 = 20 → deg q = 20 − 4 = 16.
pub fn bookkeeping_check() -> BookkeepingCheck {
    let dim_sym4: usize = 4 * 5 / 2; // upper-triangular entries of Sym⁴
    let dim_v = dim_sym4 + dim_sym4 + 3;
    // entry degree: (det X)·Z has degree 4+1 = 5; Φ_y(adj X): adjugate degree 3,
    // Q(y) degree 2 → 5. The 4×4 determinant multiplies by 4.
    let entry_degree = 5i128;
    let deg_p = 4 * entry_degree;
    let deg_q = deg_p - 4;
    BookkeepingCheck {
        dim_ok: dim_v == 23,
        degrees_ok: deg_p == 20 && deg_q == 16,
        entry_degree,
    }
}

pub struct SliceTableRow {
    pub x_psd: bool,
    pub z_psd: bool,
    pub det_x: i128,
    pub det_z: i128,
    pub q_slice: i128,
    pub identity_ok: bool,
}

// ---------------------------------------------------------------------------
// Display shell for family 095
// ---------------------------------------------------------------------------

pub fn print_cone_section() -> bool {
    let mut ok = true;

    println!("\n── 3a. CHOI–LAM FORM: THREE EXPRESSIONS (paper 06) ──────────────");
    let cl = choi_lam_check();
    ok &= cl.triple_ok && cl.landmarks_ok && cl.minors_ok;
    println!(
        "  b(z,y) [eq:form sum] = z^TQ(y)z = y^TM(z)y at {} integer points  [{}]",
        cl.n_points,
        if cl.triple_ok { "✓" } else { "✗" }
    );
    println!(
        "  proof landmarks: b(eᵢ,eᵢ) = 1 and b(σ,σ) = 0 on all sign vectors  [{}]",
        if cl.landmarks_ok { "✓" } else { "✗" }
    );
    println!(
        "  M(z) ⪰ 0 illustration: all principal minors ≥ 0 (exact)  [{}] — the",
        if cl.minors_ok { "✓" } else { "✗" }
    );
    println!("  nonnegativity mechanism of paper 06's lemma is exact arithmetic here.");

    println!("\n── 3b. Φ_y THREE WAYS (paper 06) ────────────────────────────────");
    let pc = phi_check();
    ok &= pc.three_way_ok && pc.symmetry_ok;
    println!(
        "  block rule (eq:phi) = Σ Q_ij K_iTK_j^T = C(Q(y)⊗T)C^T at {} points  [{}]",
        pc.n_points,
        if pc.three_way_ok { "✓" } else { "✗" }
    );
    println!(
        "  outputs land in Sym⁴ (symmetry exact)  [{}] — Φ_y is integral on",
        if pc.symmetry_ok { "✓" } else { "✗" }
    );
    println!("  integral inputs, so p stays a polynomial over ℤ.");

    println!("\n── 3c. ENDPOINT VALUES (paper 06) ───────────────────────────────");
    let ep = endpoint_check();
    ok &= ep.ok;
    println!(
        "  e = (I₄,I₄,0): p(e) = {} and q(e) = {} exactly — the hyperbolicity",
        ep.p_e, ep.q_e
    );
    println!("  direction is admissible (p(e) ≠ 0 required).  [{}]", if ep.ok { "✓" } else { "✗" });

    println!("\n── 3d. FACTORIZATION p = (det X)·q (paper 06, incl. singular X) ─");
    let fc = factorization_check();
    ok &= fc.ok;
    println!(
        "  p(X,Z,y) = det(X)·q(X,Z,y) at {} samples, {} with det X = 0  [{}]",
        fc.n_points,
        fc.n_singular_x,
        if fc.ok { "✓" } else { "✗" }
    );
    println!(
        "  — q is the polynomial part; p is its det(X)-multiple, integral even where");
    println!("  X^{{-1}} does not exist. This resolves the paper-06 abstract (q, degree 16)");
    println!("  vs lean/docs/095.md (p, degree 20) headline: same cone K, two polynomials.");

    println!("\n── 3e. SCHUR CROSS-CHECK p = (det X)⁴·det(Z − Φ_y(X^{{-1}})) ──────");
    let sc = schur_check();
    ok &= sc.ok;
    println!(
        "  verified on {} invertible-X samples via exact rational arithmetic  [{}]",
        sc.n_points,
        if sc.ok { "✓" } else { "✗" }
    );

    println!("\n── 3f. SLICE IDENTITY · EVENNESS · HOMOGENEITY (paper 06) ───────");
    let sl = slice_check();
    ok &= sl.ok && sl.evenness_ok && sl.homogeneity_ok;
    println!(
        "  q(X,Z,0) = (det X)³·det Z at {} samples  [{}]",
        sl.n_points,
        if sl.ok { "✓" } else { "✗" }
    );
    println!(
        "  evenness in y: p(X,Z,−y) = p(X,Z,y), q likewise  [{}]",
        if sl.evenness_ok { "✓" } else { "✗" }
    );
    println!(
        "  homogeneity at t=2: p scales by 2²⁰, q by 2¹⁶  [{}] — deg p = 20,",
        if sl.homogeneity_ok { "✓" } else { "✗" }
    );
    println!("  deg q = 16 confirmed by evaluation, not just bookkeeping.");

    println!("\n── 3g. DIMENSION / DEGREE BOOKKEEPING ───────────────────────────");
    let bk = bookkeeping_check();
    ok &= bk.dim_ok && bk.degrees_ok;
    println!(
        "  dim 𝒱 = dim Sym⁴ + dim Sym⁴ + 3 = 10+10+3 = {}  [{}]",
        23,
        if bk.dim_ok { "✓" } else { "✗" }
    );
    println!(
        "  determinant entries homogeneous of degree {} → deg p = 4·{} = {}, deg q = {}  [{}]",
        bk.entry_degree,
        bk.entry_degree,
        20,
        16,
        if bk.degrees_ok { "✓" } else { "✗" }
    );

    println!("\n── 3h. PSD SLICE TABLE (paper 06 slice argument; characterization ATTRIBUTED) ─");
    println!("  y = 0 slice: q(X,Z,0) = (det X)³·det Z; PSD classification by ALL principal minors:");
    for row in slice_table() {
        ok &= row.identity_ok;
        println!(
            "    X⪰0: {:<5} Z⪰0: {:<5} detX = {:>4}  detZ = {:>4}  q(X,Z,0) = {:>6}  identity [{}]",
            if row.x_psd { "yes" } else { "no" },
            if row.z_psd { "yes" } else { "no" },
            row.det_x,
            row.det_z,
            row.q_slice,
            if row.identity_ok { "✓" } else { "✗" }
        );
    }
    println!("  (the slice cone's characterization as {{X⪰0, Z⪰0}} uses Garding hyperbolicity —");
    println!("   attributed to paper 06 / HyperbolicCones.lean, not re-verified here).");

    println!("\n── 3i. EXACT SDP LIFT RECORD (paper 08; theorem ATTRIBUTED) ─────");
    println!("  Theorem thm:main (paper 08): fixed A₁..A₂₃, B₁..B₃₀₇ ∈ Sym¹⁰⁰ with");
    println!("    x ∈ K ⟺ ∃v ∈ ℝ³⁰⁷: Σx_νA_ν + ΣvⱼBⱼ ⪰ 0   (whole closed cone,");
    println!("    including singular X — the equivalence is NOT restricted to X ≻ 0).");
    println!("  Sizes are explicit bounds; no minimality claim. Coordinate identification:");
    println!("  upper-triangular entries of X, then Z (lexicographic), then y₁,y₂,y₃ → ℝ²³.");
    println!("  Formalized per lean/docs/095.md: HyperbolicCones.lean (+ companion files).");

    ok
}

/// Slice table at y = 0 for structured samples (PSD classification exact via
/// all principal minors). Illustrates the paper's slice argument; the cone
/// characterization {X⪰0, Z⪰0} itself is attributed.
pub fn slice_table() -> Vec<SliceTableRow> {
    let i4 = identity(4);
    let x_sing: IMat = vec![
        vec![1, 2, 0, 0],
        vec![2, 4, 0, 0],
        vec![0, 0, 1, 0],
        vec![0, 0, 0, 2],
    ];
    let x_indef: IMat = vec![
        vec![-1, 0, 0, 0],
        vec![0, 1, 0, 0],
        vec![0, 0, 1, 0],
        vec![0, 0, 0, 1],
    ];
    let z_sing: IMat = vec![
        vec![1, 0, 0, 0],
        vec![0, 1, 0, 0],
        vec![0, 0, 0, 0],
        vec![0, 0, 0, 0],
    ];
    let z_neg: IMat = vec![
        vec![-1, 0, 0, 0],
        vec![0, -2, 0, 0],
        vec![0, 0, -3, 0],
        vec![0, 0, 0, -4],
    ];
    let pairs = [
        (i4.clone(), i4.clone()),
        (i4.clone(), z_sing.clone()),
        (x_sing.clone(), i4.clone()),
        (x_indef.clone(), i4.clone()),
        (i4.clone(), z_neg.clone()),
        (x_sing.clone(), z_neg.clone()),
    ];
    let y0 = [0i128; 3];
    pairs
        .iter()
        .map(|(x, z)| {
            let dx = det_bareiss(x);
            let dz = det_bareiss(z);
            let q0 = poly_q(x, z, &y0);
            SliceTableRow {
                x_psd: is_psd(x),
                z_psd: is_psd(z),
                det_x: dx,
                det_z: dz,
                q_slice: q0,
                identity_ok: q0 == ipow(dx, 3) * dz,
            }
        })
        .collect()
}

// ---------------------------------------------------------------------------
// Tests — pin the finite certificates (exact arithmetic, deterministic)
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn choi_lam_triple_identity() {
        let c = choi_lam_check();
        assert!(c.triple_ok, "b(z,y) three-way mismatch");
        assert!(c.landmarks_ok, "proof landmarks failed");
        assert!(c.minors_ok, "M(z) principal minors not all ≥ 0");
    }

    #[test]
    fn phi_three_way_agreement() {
        let c = phi_check();
        assert!(c.three_way_ok, "Φ_y block vs Kronecker-sum vs C-form mismatch");
        assert!(c.symmetry_ok, "Φ_y output not symmetric");
    }

    #[test]
    fn endpoint_values_are_one() {
        let c = endpoint_check();
        assert_eq!(c.p_e, 1);
        assert_eq!(c.q_e, 1);
        assert!(c.ok);
    }

    #[test]
    fn factorization_holds_including_singular_x() {
        let c = factorization_check();
        assert!(c.ok, "p = det(X)·q failed");
        assert!(c.n_singular_x > 0, "sample set must include singular X");
    }

    #[test]
    fn schur_crosscheck_invertible_samples() {
        let c = schur_check();
        assert!(c.ok, "p = (det X)⁴·det(Z − Φ_y(X⁻¹)) failed");
        assert!(c.n_points > 0);
    }

    #[test]
    fn slice_evenness_homogeneity() {
        let c = slice_check();
        assert!(c.ok, "slice identity q(X,Z,0) = (det X)³·det Z failed");
        assert!(c.evenness_ok, "evenness in y failed");
        assert!(c.homogeneity_ok, "homogeneity at t=2 failed");
    }

    #[test]
    fn dimension_and_degree_bookkeeping() {
        let c = bookkeeping_check();
        assert!(c.dim_ok, "dim 𝒱 ≠ 23");
        assert!(c.degrees_ok, "degree bookkeeping mismatch (expect deg p = 20, deg q = 16)");
    }

    #[test]
    fn psd_classification_sanity() {
        // Sylvester-for-semidefiniteness: all principal minors ≥ 0 ⟺ PSD
        let i4 = identity(4);
        assert!(is_psd(&i4));
        let neg = vec![
            vec![-1i128, 0, 0, 0],
            vec![0, 1, 0, 0],
            vec![0, 0, 1, 0],
            vec![0, 0, 0, 1],
        ];
        assert!(!is_psd(&neg));
        // singular PSD: principal minors all ≥ 0 but det = 0
        let sing = vec![
            vec![1i128, 2, 0, 0],
            vec![2, 4, 0, 0],
            vec![0, 0, 1, 0],
            vec![0, 0, 0, 2],
        ];
        assert!(is_psd(&sing));
        assert_eq!(det_bareiss(&sing), 0);
    }

    #[test]
    fn slice_table_identities() {
        for row in slice_table() {
            assert!(row.identity_ok, "slice identity failed on a table row");
        }
    }
}
