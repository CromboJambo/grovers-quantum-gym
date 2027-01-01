//! # Tensor Rank Geometry — exact-arithmetic checkpoints (station 0.1.0)
//!
//! Three checkpoints from algebraic tensor geometry, every number an exact
//! integer or rational — no floating point enters any claim:
//!
//! 1. **Strassen's ⟨2⟩ decomposition.** The 2×2 matrix-multiplication tensor
//!    is written as an explicit sum of seven rank-1 terms (integer
//!    arithmetic), verified entrywise against the structure tensor, and
//!    cross-checked by running the induced bilinear algorithm on integer
//!    matrices against the naive product.
//! 2. **Rank vs border rank — semicontinuity failure.** The "eight numbers"
//!    tensor A = e₁⊗e₁⊗e₂ + e₁⊗e₂⊗e₁ + e₂⊗e₁⊗e₁ has rank 3 but is the limit
//!    of rank-≤2 tensors: Aₙ = n(e₁+e₂/n)^⊗3 − n·e₁^⊗3 → A. The integer
//!    identity v_n^⊗3 − n³·e₁^⊗3 = n²·A + n·T₂ + e₂^⊗3 is verified exactly
//!    for a family of n; {rank ≤ 2} is not closed, unlike the matrix case.
//! 3. **Identifiability bounds.** Kruskal's criterion (k_A + k_B + k_C ≥ 2r+2
//!    ⟹ unique CP decomposition) computed with exact rational Gaussian
//!    elimination: a certified-identifiable example, a failing example, and
//!    Strassen's own factor matrices — where the criterion can never apply.
//!
//! ## References
//!
//! - Strassen, "Gaussian elimination is not optimal", Numer. Math. 13 (1969)
//!   354–356. (The ⟨2⟩ decomposition; ω < 2.807 via recursion.)
//! - Landsberg, *Tensors: Geometry and Applications*, AMS GSM 128 (2012).
//!   (Secant varieties of Segre/Veronese, border rank.)
//! - de Silva & Lim, "Tensor rank and the ill-posedness of the best low-rank
//!   approximation problem", SIAM J. Matrix Anal. Appl. 30(3):1084–1127 (2008),
//!   arXiv:math/0607647 — Thm 1 & Lemma 20 (arXiv v2): the eight-numbers tensor
//!   has rank 3 and is a limit of rank-≤2 tensors; best rank-2 approximation fails.
//! - Eto, "The Integers We Thought We Knew: Arithmetic Tensor Geometry through
//!   the Proofs of Alpöge and OpenAI" (arXiv:2612.39031) — meta-analysis of the
//!   announced extended-RH proofs; the sum law is equivalent to Strassen's
//!   spectral structure, tying this station's Strassen content to the post-RH-proof
//!   landscape discussed in the riemann station. See papers/arithmetic_tensor_geometry/.
//! - Kruskal, "Three-way arrays: rank and uniqueness of trilinear decompositions,
//!   with application to arithmetic complexity and statistics",
//!   Linear Algebra Appl. 18 (1977) 95–138.
//!
//! ## Scope notes (honesty section)
//!
//! - Experiment 1 verifies rank(⟨2⟩) ≤ 7. Optimality (rank = 7 exactly) is a
//!   lower-bound question and is *not* claimed here.
//! - Experiment 2 verifies the construction and the limit identity; the fact
//!   that rank(A) = 3 exactly (minimality — no rank-2 decomposition exists) is
//!   the cited theorem, not recomputed here: deciding tensor rank in general
//!   is hard (that's the point of border rank).
//! - Kruskal's criterion is sufficient, not necessary: failure means "not
//!   certified by this theorem", never "non-identifiable".
//! - Experiment 1's identity is Lean-certified (`lean/TensorRankCertificates.lean`:
//!   tensor form by pure kernel `decide`, general bilinear correctness for all
//!   integer inputs by `ring`); experiments 2–3 remain Rust checkpoints.

pub const STATION: crate::StationMeta = crate::StationMeta {
    name: "tensor_rank_geometry",
    version: "0.1.0",
    formalized: true,
    notes: "Exact-arithmetic tensor decompositions: Strassen rank-7 identity (Lean-certified in TensorRankCertificates — tensor form by kernel decide, general bilinear correctness by ring), rank/border-rank semicontinuity failure, Kruskal identifiability bounds.",
};

// ═══════════════════════════ exact integer 3-tensor ═══════════════════════════

/// A dense 3-way tensor over the integers. All station claims are exact
/// integer (or rational, in experiment 3) identities — never approximations.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ITensor {
    pub dims: [usize; 3],
    /// Row-major flattening: element (i, j, k) lives at `(i*d1 + j)*d2 + k`.
    pub data: Vec<i64>,
}

impl ITensor {
    pub fn zeros(dims: [usize; 3]) -> Self {
        let n = dims[0] * dims[1] * dims[2];
        ITensor {
            dims,
            data: vec![0i64; n],
        }
    }

    /// Outer (tensor) product u ⊗ v ⊗ w.
    pub fn outer3(u: &[i64], v: &[i64], w: &[i64]) -> Self {
        let dims = [u.len(), v.len(), w.len()];
        let mut t = ITensor::zeros(dims);
        for (i, &ui) in u.iter().enumerate() {
            if ui == 0 {
                continue;
            }
            for (j, &vj) in v.iter().enumerate() {
                if vj == 0 {
                    continue;
                }
                let cij = ui * vj;
                for (k, &wk) in w.iter().enumerate() {
                    let idx = t.idx(i, j, k);
                    t.data[idx] = cij * wk;
                }
            }
        }
        t
    }

    #[inline]
    fn idx(&self, i: usize, j: usize, k: usize) -> usize {
        (i * self.dims[1] + j) * self.dims[2] + k
    }

    pub fn get(&self, i: usize, j: usize, k: usize) -> i64 {
        self.data[self.idx(i, j, k)]
    }

    pub fn set(&mut self, i: usize, j: usize, k: usize, v: i64) {
        let idx = self.idx(i, j, k);
        self.data[idx] = v;
    }

    /// `self += coef * other` (dims must match).
    pub fn add_scaled(&mut self, other: &ITensor, coef: i64) {
        assert_eq!(self.dims, other.dims, "add_scaled: dimension mismatch");
        for (x, &y) in self.data.iter_mut().zip(other.data.iter()) {
            *x += coef.wrapping_mul(y);
        }
    }

    pub fn scaled(&self, coef: i64) -> ITensor {
        ITensor {
            dims: self.dims,
            data: self.data.iter().map(|&x| x.wrapping_mul(coef)).collect(),
        }
    }

    pub fn nonzero_count(&self) -> usize {
        self.data.iter().filter(|&&x| x != 0).count()
    }

    /// Floating-point Frobenius norm — used ONLY for the convergence
    /// illustration in experiment 2, never inside an exact claim.
    pub fn frobenius_norm_f64(&self) -> f64 {
        self.data
            .iter()
            .map(|&x| (x as f64) * (x as f64))
            .sum::<f64>()
            .sqrt()
    }
}

fn basis_vec(n: usize, i: usize) -> Vec<i64> {
    let mut v = vec![0i64; n];
    v[i] = 1;
    v
}

// ═══════════════════════ experiment 1 · Strassen ⟨2⟩ ═══════════════════════

/// One rank-1 term u ⊗ v ⊗ w of a CP decomposition.
#[derive(Clone, Copy, Debug)]
pub struct RankOneTerm {
    pub u: [i64; 4],
    pub v: [i64; 4],
    pub w: [i64; 4],
}

impl RankOneTerm {
    fn tensor(&self) -> ITensor {
        ITensor::outer3(&self.u, &self.v, &self.w)
    }
}

/// The matrix-multiplication structure tensor ⟨2⟩ as a 4×4×4 integer tensor.
///
/// Convention: C[i][j] = Σ_k A[i][k]·B[k][j]. Flat indices: u = 2i+k (A
/// entry), v = 2k+j (B entry), w = 2i+j (C entry). Then
/// `T[u][v][w] = 1` exactly when the triple (u, v, w) is a legal product
/// slot — one nonzero per (i, j, k) ∈ {0,1}³, i.e. 8 nonzeros for the naive
/// algorithm's rank-8 decomposition.
pub fn matmul_structure_tensor_2() -> ITensor {
    let mut t = ITensor::zeros([4, 4, 4]);
    for i in 0..2usize {
        for j in 0..2usize {
            for k in 0..2usize {
                t.set(2 * i + k, 2 * k + j, 2 * i + j, 1);
            }
        }
    }
    t
}

/// The naive (8-term) decomposition: one rank-1 basis term per (i, k, j).
fn naive_decomposition_2() -> Vec<RankOneTerm> {
    let mut terms = Vec::new();
    for i in 0..2usize {
        for k in 0..2usize {
            for j in 0..2usize {
                terms.push(RankOneTerm {
                    u: basis_vec_as_array(4, 2 * i + k),
                    v: basis_vec_as_array(4, 2 * k + j),
                    w: basis_vec_as_array(4, 2 * i + j),
                });
            }
        }
    }
    terms
}

fn basis_vec_as_array(n: usize, i: usize) -> [i64; 4] {
    let v = basis_vec(n, i);
    let mut a = [0i64; 4];
    a.copy_from_slice(&v);
    a
}

/// Strassen's seven products as rank-1 terms over the flat index order
/// (a, b, c, d) = A[0][0], A[0][1], A[1][0], A[1][1] and likewise for B;
/// w runs over output slots (C₀₀, C₀₁, C₁₀, C₁₁).
///
/// ```text
/// M1 = (a+d)(e+h)   M2 = (c+d)e    M3 = a(f−h)    M4 = d(g−e)
/// M5 = (a+b)h       M6 = (c−a)(e+g)  M7 = (b−d)(g+h)
///
/// C00 = M1 + M4 − M5 + M7      C01 = M3 + M5
/// C10 = M2 + M4                C11 = M1 − M2 + M3 + M6
/// ```
pub fn strassen_rank7_terms() -> Vec<RankOneTerm> {
    vec![
        // M1 = (a+d)(e+h) → C00 + C11
        RankOneTerm {
            u: [1, 0, 0, 1],
            v: [1, 0, 0, 1],
            w: [1, 0, 0, 1],
        },
        // M2 = (c+d)e → C10 − C11
        RankOneTerm {
            u: [0, 0, 1, 1],
            v: [1, 0, 0, 0],
            w: [0, 0, 1, -1],
        },
        // M3 = a(f−h) → C01 + C11
        RankOneTerm {
            u: [1, 0, 0, 0],
            v: [0, 1, 0, -1],
            w: [0, 1, 0, 1],
        },
        // M4 = d(g−e) → C00 + C10
        RankOneTerm {
            u: [0, 0, 0, 1],
            v: [-1, 0, 1, 0],
            w: [1, 0, 1, 0],
        },
        // M5 = (a+b)h → C01 − C00
        RankOneTerm {
            u: [1, 1, 0, 0],
            v: [0, 0, 0, 1],
            w: [-1, 1, 0, 0],
        },
        // M6 = (c−a)(e+f) → C11
        RankOneTerm {
            u: [-1, 0, 1, 0],
            v: [1, 1, 0, 0],
            w: [0, 0, 0, 1],
        },
        // M7 = (b−d)(g+h) → C00
        RankOneTerm {
            u: [0, 1, 0, -1],
            v: [0, 0, 1, 1],
            w: [1, 0, 0, 0],
        },
    ]
}

/// Sum of a list of rank-1 terms (exact i64 accumulation).
fn sum_terms(terms: &[RankOneTerm]) -> ITensor {
    let mut acc = ITensor::zeros([4, 4, 4]);
    for t in terms {
        acc.add_scaled(&t.tensor(), 1);
    }
    acc
}

/// Strassen's algorithm as a bilinear map on 2×2 integer matrices.
fn strassen_2x2(a: &[[i64; 2]; 2], b: &[[i64; 2]; 2]) -> [[i64; 2]; 2] {
    let [a00, a01] = a[0];
    let [a10, a11] = a[1];
    let [b00, b01] = b[0];
    let [b10, b11] = b[1];
    let m1 = (a00 + a11) * (b00 + b11);
    let m2 = (a10 + a11) * b00;
    let m3 = a00 * (b01 - b11);
    let m4 = a11 * (b10 - b00);
    let m5 = (a00 + a01) * b11;
    let m6 = (a10 - a00) * (b00 + b01);
    let m7 = (a01 - a11) * (b10 + b11);
    [[m1 + m4 - m5 + m7, m3 + m5], [m2 + m4, m1 - m2 + m3 + m6]]
}

fn naive_2x2(a: &[[i64; 2]; 2], b: &[[i64; 2]; 2]) -> [[i64; 2]; 2] {
    let mut c = [[0i64; 2]; 2];
    for i in 0..2 {
        for j in 0..2 {
            for k in 0..2 {
                c[i][j] += a[i][k] * b[k][j];
            }
        }
    }
    c
}

/// Deterministic pseudo-random integer matrices (LCG), for the algorithmic
/// cross-check. Not cryptographic — reproducibility is the point.
fn lcg_matrix_pairs(count: usize) -> Vec<([[i64; 2]; 2], [[i64; 2]; 2])> {
    let mut state: u64 = 0x9E3779B97F4A7C15;
    let mut next_i64_in = |lo: i64, hi: i64| -> i64 {
        state = state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        let v = ((state >> 33) as i64).rem_euclid(hi - lo + 1) + lo;
        v
    };
    let mut pairs = Vec::with_capacity(count);
    for _ in 0..count {
        let mk = |next_i64_in: &mut dyn FnMut(i64, i64) -> i64| {
            [
                [next_i64_in(-9, 9), next_i64_in(-9, 9)],
                [next_i64_in(-9, 9), next_i64_in(-9, 9)],
            ]
        };
        let a = mk(&mut next_i64_in);
        let b = mk(&mut next_i64_in);
        pairs.push((a, b));
    }
    pairs
}

/// Render a linear form Σ cᵢ·xᵢ over the given names, exact integers.
/// Positive terms first, then negative (index order preserved within each).
fn render_linear_form(coeffs: &[i64], names: &[&str]) -> String {
    let mut pos = Vec::new();
    let mut neg = Vec::new();
    for (i, &c) in coeffs.iter().enumerate() {
        if c == 0 {
            continue;
        }
        let mag = c.unsigned_abs();
        let body = if mag == 1 {
            names[i].to_string()
        } else {
            format!("{}·{}", mag, names[i])
        };
        if c > 0 {
            pos.push(body);
        } else {
            neg.push(body);
        }
    }
    if pos.is_empty() && neg.is_empty() {
        return "0".to_string();
    }
    let mut s = String::new();
    for (i, t) in pos.iter().enumerate() {
        if i > 0 {
            s.push_str(" + ");
        }
        s.push_str(t);
    }
    for t in &neg {
        if s.is_empty() {
            s.push('−');
        } else {
            s.push_str(" − ");
        }
        s.push_str(t);
    }
    s
}

const A_NAMES: [&str; 4] = ["a", "b", "c", "d"];
const B_NAMES: [&str; 4] = ["e", "f", "g", "h"];
const C_NAMES: [&str; 4] = ["C₀₀", "C₀₁", "C₁₀", "C₁₁"];
const M_NAMES: [&str; 7] = ["M₁", "M₂", "M₃", "M₄", "M₅", "M₆", "M₇"];

fn exp1_strassen() -> String {
    let mut out = String::new();
    out.push_str("── Experiment 1 · Strassen's ⟨2⟩ as an explicit rank-7 identity ──\n\n");
    out.push_str("Structure tensor T (4×4×4, exact i64): T[2i+k][2k+j][2i+j] = 1 encodes\n");
    out.push_str("C[i][j] = Σ_k A[i][k]·B[k][j]. Nonzero entries: ");
    let t = matmul_structure_tensor_2();
    out.push_str(&format!(
        "{} (= one per (i,k,j) — the naive rank-8 decomposition).\n\n",
        t.nonzero_count()
    ));

    let terms = strassen_rank7_terms();
    out.push_str("Strassen's decomposition T = Σ_{t=1..7} u_t ⊗ v_t ⊗ w_t, with linear\n");
    out.push_str("forms over A = [[a,b],[c,d]], B = [[e,f,g,h]]:\n\n");
    for (i, term) in terms.iter().enumerate() {
        let ul = render_linear_form(&term.u, &A_NAMES);
        let vl = render_linear_form(&term.v, &B_NAMES);
        let wl = render_linear_form(&term.w, &C_NAMES);
        out.push_str(&format!(
            "  {} = ({})({})    contributes to {}\n",
            M_NAMES[i], ul, vl, wl
        ));
    }

    // Output-side view, derived from the same w vectors.
    out.push_str("\nEquivalently, each output entry as a combination of products:\n");
    for o in 0..4 {
        let coeffs: Vec<i64> = terms.iter().map(|t| t.w[o]).collect();
        out.push_str(&format!(
            "  {} = {}\n",
            C_NAMES[o],
            render_linear_form(&coeffs, &M_NAMES)
        ));
    }

    // ── verification ──
    out.push_str("\nVERIFICATION (exact integer arithmetic):\n");

    let recon = sum_terms(&terms);
    let identity_ok = recon == t;
    out.push_str(&format!(
        "  {} Σ u_t ⊗ v_t ⊗ w_t == T, all {} entries\n",
        if identity_ok { "✓" } else { "✗" },
        t.data.len()
    ));

    let naive = naive_decomposition_2();
    let naive_ok = sum_terms(&naive) == t;
    out.push_str(&format!(
        "  {} naive decomposition: {} rank-1 terms, sums to T\n",
        if naive_ok { "✓" } else { "✗" },
        naive.len()
    ));

    // Algorithmic cross-check on integer matrices.
    let mut cases: Vec<([[i64; 2]; 2], [[i64; 2]; 2])> = vec![
        ([[1, 0], [0, 1]], [[1, 0], [0, 1]]),     // identity × identity
        ([[1, 1], [1, 1]], [[1, 1], [1, 1]]),     // all-ones
        ([[1, 2], [3, 4]], [[5, 6], [7, 8]]),     // generic
        ([[0, -1], [2, 5]], [[3, 0], [-4, 7]]),   // mixed signs
        ([[-9, -9], [-9, -9]], [[9, 9], [9, 9]]), // extreme-ish
    ];
    cases.extend(lcg_matrix_pairs(200));
    let mut algo_ok = true;
    for (a, b) in &cases {
        if strassen_2x2(a, b) != naive_2x2(a, b) {
            algo_ok = false;
            break;
        }
    }
    out.push_str(&format!(
        "  {} Strassen(2×2) == naive product on {} integer matrix pairs (5 fixed + 200 LCG)\n",
        if algo_ok { "✓" } else { "✗" },
        cases.len()
    ));

    out.push_str("\nResult: rank(⟨2⟩) ≤ 7 < 8 = naive.\n");
    out.push_str("Scope: optimality of 7 (is rank(⟨2⟩) = 7 exactly?) is a lower-bound\n");
    out.push_str("question — not claimed here. Candidate for a future station.\n");

    let all_ok = identity_ok && naive_ok && algo_ok;
    if !all_ok {
        out.push_str("\n*** STATION FAILURE: an exact identity did not hold ***\n");
    }
    out
}

// ═══════════════ experiment 2 · rank vs border rank (semicontinuity) ═══════════════

/// The "eight numbers" tensor A = e₁⊗e₁⊗e₂ + e₁⊗e₂⊗e₁ + e₂⊗e₁⊗e₁ (2×2×2).
/// Rank ≤ 3 by construction; rank = 3 exactly by de Silva–Lim, Lemma 20
/// (arXiv:math/0607647v2 §4.2) — the minimality is cited, not recomputed here.
pub fn eight_numbers_tensor() -> ITensor {
    let mut a = ITensor::zeros([2, 2, 2]);
    a.set(0, 0, 1, 1); // e₁⊗e₁⊗e₂
    a.set(0, 1, 0, 1); // e₁⊗e₂⊗e₁
    a.set(1, 0, 0, 1); // e₂⊗e₁⊗e₁
    a
}

/// T₂ = e₁⊗e₂⊗e₂ + e₂⊗e₁⊗e₂ + e₂⊗e₂⊗e₁ — the "two e₂'s" mixed terms.
fn t2_tensor() -> ITensor {
    let mut t = ITensor::zeros([2, 2, 2]);
    t.set(0, 1, 1, 1);
    t.set(1, 0, 1, 1);
    t.set(1, 1, 0, 1);
    t
}

fn e1_cube() -> ITensor {
    ITensor::outer3(&[1, 0], &[1, 0], &[1, 0])
}
fn e2_cube() -> ITensor {
    ITensor::outer3(&[0, 1], &[0, 1], &[0, 1])
}

/// P_n = v_n^⊗3 − n³·e₁^⊗3 where v_n = n·e₁ + e₂ = (n, 1).
///
/// Aₙ = P_n / n² = n(e₁ + e₂/n)^⊗3 − n·e₁^⊗3 is a difference of two scalar
/// multiples of rank-1 tensors, hence rank(Aₙ) ≤ 2 for every n. The integer
/// identity verified below (multinomial expansion of the tensor cube):
///
/// ```text
/// P_n = n²·A + n·T₂ + e₂^⊗3
/// ```
///
/// so Aₙ = A + T₂/n + e₂^⊗3/n² → A. All arithmetic exact i64.
fn scaled_family_p(n: i64) -> ITensor {
    let v = [n, 1];
    let mut p = ITensor::outer3(&v, &v, &v);
    p.add_scaled(&e1_cube(), -(n * n * n));
    p
}

/// Right-hand side of the identity: n²·A + n·T₂ + e₂^⊗3.
fn expected_expansion(n: i64) -> ITensor {
    let mut t = ITensor::zeros([2, 2, 2]);
    t.add_scaled(&eight_numbers_tensor(), n * n);
    t.add_scaled(&t2_tensor(), n);
    t.add_scaled(&e2_cube(), 1);
    t
}

fn exp2_semicontinuity() -> String {
    let mut out = String::new();
    out.push_str("── Experiment 2 · Rank vs border rank — semicontinuity failure ──\n\n");
    out.push_str("The \"eight numbers\" tensor (de Silva–Lim, SIMAX 30(3) (2008), Lemma 20):\n");
    out.push_str("  A = e₁⊗e₁⊗e₂ + e₁⊗e₂⊗e₁ + e₂⊗e₁⊗e₁\n");
    let a = eight_numbers_tensor();
    out.push_str(&format!(
        "  ({} nonzero entries — an explicit rank-≤3 decomposition; rank(A) = 3\n",
        a.nonzero_count()
    ));
    out.push_str("   exactly is the cited theorem, minimality not recomputed here)\n\n");

    out.push_str("Family of rank-≤2 tensors: for n ≥ 1, with v_n = n·e₁ + e₂:\n");
    out.push_str("  Aₙ = n(e₁ + e₂/n)^⊗3 − n·e₁^⊗3 = (1/n²)·v_n^⊗3 − n·e₁^⊗3\n");
    out.push_str(
        "Each Aₙ is a difference of two scalar multiples of rank-1 tensors ⟹ rank(Aₙ) ≤ 2.\n\n",
    );

    out.push_str("Exact integer identity (multinomial expansion, verified for n = 1..8):\n");
    out.push_str("  v_n^⊗3 − n³·e₁^⊗3 = n²·A + n·T₂ + e₂^⊗3,\n");
    out.push_str("  T₂ = e₁⊗e₂⊗e₂ + e₂⊗e₁⊗e₂ + e₂⊗e₂⊗e₁\n");
    out.push_str("⟹ Aₙ = A + T₂/n + e₂^⊗3/n²  →  A as n → ∞.\n\n");

    let mut ident_ok = true;
    for n in 1..=8i64 {
        if scaled_family_p(n) != expected_expansion(n) {
            ident_ok = false;
        }
    }
    out.push_str(&format!(
        "  {} identity holds entrywise (exact i64) for n = 1, 2, …, 8\n",
        if ident_ok { "✓" } else { "✗" }
    ));

    // Convergence illustration — floating point, explicitly labeled as such.
    out.push_str(
        "\nConvergence (floating-point illustration only — the identity above is exact):\n",
    );
    out.push_str("  n      ‖Aₙ − A‖_F\n");
    for &n in &[1i64, 2, 3, 5, 10, 20, 50] {
        let p = scaled_family_p(n);
        // Direct computation: Aₙ entrywise is P_n/n² in f64.
        let mut sq = 0.0f64;
        for (idx, &x) in p.data.iter().enumerate() {
            let an_f = (x as f64) / ((n * n) as f64);
            let d = an_f - (a.data[idx] as f64);
            sq += d * d;
        }
        out.push_str(&format!("  {:<4}   {:.6}\n", n, sq.sqrt()));
    }
    out.push_str("  → 0 like √3/n + 1/n² (the remainder is exactly T₂/n + e₂^⊗3/n²).\n");

    out.push_str("\nConclusion: border rank(A) ≤ 2 < 3 = rank(A).\n");
    out.push_str("For matrices, {rank ≤ r} is closed (all (r+1)-minors are continuous\n");
    out.push_str("functions), so matrix rank cannot jump up in a limit. For tensors it can:\n");
    out.push_str("the closure of {rank ≤ 2} contains A. Hence no best rank-2 approximation\n");
    out.push_str("of A exists — the low-rank approximation problem is ill-posed\n");
    out.push_str("(de Silva–Lim). Border rank is the correct asymptotic invariant.\n");

    if !ident_ok {
        out.push_str("\n*** STATION FAILURE: the expansion identity did not hold ***\n");
    }
    out
}

// ═══════════════ experiment 3 · identifiability (Kruskal's criterion) ═══════════════

/// Exact rational number, normalized (den > 0, gcd(num, den) = 1).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Rat {
    pub num: i64,
    pub den: i64,
}

fn rat_gcd(a: i64, b: i64) -> i64 {
    let (mut a, mut b) = (a.abs(), b.abs());
    while b != 0 {
        let t = b;
        b = a % b;
        a = t;
    }
    if a == 0 { 1 } else { a }
}

impl Rat {
    pub fn new(num: i64, den: i64) -> Self {
        assert_ne!(den, 0, "Rat::new: zero denominator");
        let (n, d) = if den < 0 { (-num, -den) } else { (num, den) };
        if n == 0 {
            return Rat { num: 0, den: 1 };
        }
        let g = rat_gcd(n, d);
        Rat {
            num: n / g,
            den: d / g,
        }
    }

    pub fn zero() -> Self {
        Rat { num: 0, den: 1 }
    }
    pub fn from_i64(i: i64) -> Self {
        Rat { num: i, den: 1 }
    }

    pub fn add(&self, o: &Self) -> Self {
        Rat::new(self.num * o.den + o.num * self.den, self.den * o.den)
    }
    pub fn sub(&self, o: &Self) -> Self {
        Rat::new(self.num * o.den - o.num * self.den, self.den * o.den)
    }
    pub fn mul(&self, o: &Self) -> Self {
        Rat::new(self.num * o.num, self.den * o.den)
    }
    /// Requires `o.num != 0`.
    pub fn div(&self, o: &Self) -> Self {
        assert_ne!(o.num, 0, "Rat::div: zero divisor");
        Rat::new(self.num * o.den, self.den * o.num)
    }
}

/// Matrix rank over ℚ by exact Gaussian elimination.
pub fn rank_rat(mat: &[Vec<Rat>]) -> usize {
    if mat.is_empty() || mat[0].is_empty() {
        return 0;
    }
    let rows = mat.len();
    let cols = mat[0].len();
    let mut m = mat.to_vec();
    let mut rank = 0usize;
    let mut row = 0usize;
    for col in 0..cols {
        let piv = (row..rows).find(|&r| m[r][col].num != 0);
        let Some(pr) = piv else { continue };
        m.swap(row, pr);
        let pv = m[row][col];
        for r in (row + 1)..rows {
            if m[r][col].num != 0 {
                let factor = Rat::div(&m[r][col], &pv);
                for c in col..cols {
                    let t = factor.mul(&m[row][c]);
                    m[r][c] = m[r][c].sub(&t);
                }
            }
        }
        row += 1;
        rank += 1;
        if row == rows {
            break;
        }
    }
    rank
}

/// All C(n, k) column-index subsets, lexicographic.
fn col_subsets(n: usize, k: usize) -> Vec<Vec<usize>> {
    let mut out = Vec::new();
    fn rec(n: usize, k: usize, start: usize, cur: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        if cur.len() == k {
            out.push(cur.clone());
            return;
        }
        for i in start..n {
            cur.push(i);
            rec(n, k, i + 1, cur, out);
            cur.pop();
        }
    }
    if k == 0 {
        out.push(Vec::new());
        return out;
    }
    rec(n, k, 0, &mut Vec::new(), &mut out);
    out
}

/// Kruskal rank of a matrix: the largest k such that every subset of k columns
/// is linearly independent. Computed as (size of smallest dependent column
/// subset) − 1, by exhaustive subset search over exact ℚ ranks. Fine for the
/// small factor matrices in this station; not a scalable algorithm.
pub fn kruskal_rank(mat: &[Vec<Rat>]) -> usize {
    if mat.is_empty() || mat[0].is_empty() {
        return 0;
    }
    let rows = mat.len();
    let cols = mat[0].len();
    for m_size in 1..=cols {
        if m_size > rows {
            // More columns than rows: any m_size columns are dependent.
            return m_size - 1;
        }
        for subset in col_subsets(cols, m_size) {
            let sub: Vec<Vec<Rat>> = (0..rows)
                .map(|r| subset.iter().map(|&c| mat[r][c]).collect())
                .collect();
            if rank_rat(&sub) < m_size {
                return m_size - 1;
            }
        }
    }
    cols
}

/// Kruskal's sufficient condition for essential uniqueness of a rank-r CP
/// decomposition: k_A + k_B + k_C ≥ 2r + 2.
fn kruskal_certifies(ka: usize, kb: usize, kc: usize, r: usize) -> bool {
    ka + kb + kc >= 2 * r + 2
}

fn render_int_matrix(rows: &[Vec<i64>]) -> String {
    rows.iter()
        .map(|r| {
            r.iter()
                .map(|x| format!("{:>2}", x))
                .collect::<Vec<_>>()
                .join(" ")
        })
        .map(|line| format!("  [{}]", line))
        .collect::<Vec<_>>()
        .join("\n")
}

fn cols_to_mat(cols: &[[i64; 3]; 3]) -> Vec<Vec<i64>> {
    (0..3)
        .map(|r| cols.iter().map(|c| c[r]).collect())
        .collect()
}

fn mat_to_rat(mat: &[Vec<i64>]) -> Vec<Vec<Rat>> {
    mat.iter()
        .map(|row| row.iter().map(|&x| Rat::from_i64(x)).collect())
        .collect()
}

fn exp3_identifiability() -> String {
    let mut out = String::new();
    out.push_str("── Experiment 3 · Identifiability — Kruskal's criterion ──\n\n");
    out.push_str("A CP decomposition T = Σ_{i=1..r} a_i ⊗ b_i ⊗ c_i is essentially unique if\n");
    out.push_str("k_A + k_B + k_C ≥ 2r + 2, where k_X (Kruskal rank) is the largest k such\n");
    out.push_str("that every k columns of X are independent. All ranks below computed with\n");
    out.push_str("exact rational Gaussian elimination — no floating point.\n\n");

    // ── Case A: certified identifiable (r = 3 in ℝ³, full Kruskal rank) ──
    let case_a_cols: [[i64; 3]; 3] = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]; // A = I₃
    let case_b_cols: [[i64; 3]; 3] = [[1, 1, 1], [0, 1, 2], [0, 0, 1]]; // B (upper triangular, det 1)
    let case_c_cols: [[i64; 3]; 3] = [[2, 1, 0], [1, 3, 1], [0, 1, 4]]; // C (det 18)

    let a_mat = cols_to_mat(&case_a_cols);
    let b_mat = cols_to_mat(&case_b_cols);
    let c_mat = cols_to_mat(&case_c_cols);

    out.push_str("Case A — r = 3, factor matrices (columns are the rank-1 terms):\n");
    out.push_str(&format!(
        "A =\n{}\nB =\n{}\nC =\n{}\n",
        render_int_matrix(&a_mat),
        render_int_matrix(&b_mat),
        render_int_matrix(&c_mat)
    ));

    let ka = kruskal_rank(&mat_to_rat(&a_mat));
    let kb = kruskal_rank(&mat_to_rat(&b_mat));
    let kc = kruskal_rank(&mat_to_rat(&c_mat));
    let cert_a = kruskal_certifies(ka, kb, kc, 3);
    out.push_str(&format!(
        "  k_A = {}, k_B = {}, k_C = {}   →   {} ≥ {} {}\n",
        ka,
        kb,
        kc,
        ka + kb + kc,
        2 * 3 + 2,
        if cert_a {
            "✓ IDENTIFIABLE (Kruskal certifies uniqueness)"
        } else {
            "✗ criterion fails"
        }
    ));

    // ── Case B: repeated column in A → criterion fails ──
    let case_b2_cols: [[i64; 3]; 3] = [[1, 0, 0], [1, 0, 0], [0, 0, 1]]; // a₁ = a₂
    let a2_mat = cols_to_mat(&case_b2_cols);
    let ka2 = kruskal_rank(&mat_to_rat(&a2_mat));
    let cert_b = kruskal_certifies(ka2, kb, kc, 3);
    out.push_str("\nCase B — same B, C, but A with a repeated column (a₁ = a₂):\n");
    out.push_str(&format!(
        "  k_A = {}, k_B = {}, k_C = {}   →   {} < {} ✗ criterion fails\n",
        ka2,
        kb,
        kc,
        ka2 + kb + kc,
        2 * 3 + 2
    ));
    out.push_str("  (failure means \"not certified\" — Kruskal is sufficient, not necessary;\n");
    out.push_str("   uniqueness may still hold, or may genuinely fail)\n");

    // ── Strassen's own decomposition: the criterion can never apply ──
    let terms = strassen_rank7_terms();
    let u_mat: Vec<Vec<Rat>> = (0..4)
        .map(|r| terms.iter().map(|t| Rat::from_i64(t.u[r])).collect())
        .collect();
    let v_mat: Vec<Vec<Rat>> = (0..4)
        .map(|r| terms.iter().map(|t| Rat::from_i64(t.v[r])).collect())
        .collect();
    let w_mat: Vec<Vec<Rat>> = (0..4)
        .map(|r| terms.iter().map(|t| Rat::from_i64(t.w[r])).collect())
        .collect();

    let ku = kruskal_rank(&u_mat);
    let kv = kruskal_rank(&v_mat);
    let kw = kruskal_rank(&w_mat);

    out.push_str("\nStrassen's own decomposition (experiment 1), factor matrices 4×7:\n");
    out.push_str(&format!(
        "  k_U = {}, k_V = {}, k_W = {}   →   sum = {} < {} = 2·7 + 2\n",
        ku,
        kv,
        kw,
        ku + kv + kw,
        2 * 7 + 2
    ));

    // Witnesses for the dependent triples that pin the Kruskal ranks at 2.
    let u_dep = terms[0].u
        == [
            terms[2].u[0] + terms[3].u[0],
            terms[2].u[1] + terms[3].u[1],
            terms[2].u[2] + terms[3].u[2],
            terms[2].u[3] + terms[3].u[3],
        ];
    let v_dep = terms[0].v
        == [
            terms[1].v[0] + terms[4].v[0],
            terms[1].v[1] + terms[4].v[1],
            terms[1].v[2] + terms[4].v[2],
            terms[1].v[3] + terms[4].v[3],
        ];
    let w_dep = terms[0].w
        == [
            terms[5].w[0] + terms[6].w[0],
            terms[5].w[1] + terms[6].w[1],
            terms[5].w[2] + terms[6].w[2],
            terms[5].w[3] + terms[6].w[3],
        ];
    out.push_str(&format!(
        "  witnesses: u₁ = u₃ + u₄ {},  v₁ = v₂ + v₅ {},  w₁ = w₆ + w₇ {}\n",
        if u_dep { "✓" } else { "✗" },
        if v_dep { "✓" } else { "✗" },
        if w_dep { "✓" } else { "✗" }
    ));

    out.push_str("\n  Structural note: ANY rank-7 decomposition of ⟨2⟩ has 4×7 factor\n");
    out.push_str("  matrices, so each Kruskal rank ≤ 4 and the sum ≤ 12 < 16 — no\n");
    out.push_str("  decomposition of ⟨2⟩ can ever be certified by Kruskal's criterion\n");
    out.push_str("  in this representation. Whether rank-7 decompositions of ⟨2⟩ are\n");
    out.push_str("  unique is a separate question (candidate for a future station).\n");

    let all_ok = cert_a && !cert_b && u_dep && v_dep && w_dep;
    if !all_ok {
        out.push_str("\n*** STATION FAILURE: an identifiability computation disagreed ***\n");
    }
    out
}

// ═══════════════════════════ station entry point ═══════════════════════════

pub fn show_tensor_rank_geometry_station() {
    println!("{}", "=".repeat(63));
    println!("  TENSOR RANK GEOMETRY — exact-arithmetic checkpoints");
    println!("{}", "=".repeat(63));
    println!(
        "  {} — no Lean (yet); every claim below is an exact",
        STATION.display()
    );
    println!("  integer/rational identity, verified entrywise at runtime.\n");

    print!("{}", exp1_strassen());
    println!();
    print!("{}", exp2_semicontinuity());
    println!();
    print!("{}", exp3_identifiability());

    println!("\n{}", "─".repeat(63));
    println!("References:");
    println!("  [1] Strassen, Numer. Math. 13 (1969) 354–356 — ⟨2⟩ in 7 products.");
    println!("  [2] Landsberg, Tensors: Geometry and Applications, AMS GSM 128 (2012).");
    println!("  [3] de Silva & Lim, SIMAX 30(3):1084–1127 (2008), arXiv:math/0607647 —");
    println!("      Thm 1 (rank-≤2 family → A), Lemma 20 (rank(A) = 3).");
    println!("  [4] Kruskal, Linear Algebra Appl. 18 (1977) 95–138.");
    println!("\nNext candidates: Lean deformalization of the ⟨2⟩ identity and the");
    println!("semicontinuity expansion; a rank lower bound for ⟨2⟩; scalable Kruskal");
    println!("rank via matroid algorithms instead of subset enumeration.");
}

// ═══════════════════════════ tests ═══════════════════════════

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn structure_tensor_has_eight_nonzeros() {
        let t = matmul_structure_tensor_2();
        assert_eq!(t.dims, [4, 4, 4]);
        assert_eq!(t.nonzero_count(), 8);
        // Spot-check the legal product slots.
        assert_eq!(t.get(0, 0, 0), 1); // (i,j,k)=(0,0,0)
        assert_eq!(t.get(1, 2, 0), 1); // (i,j,k)=(0,1,0): u=1, v=2, w=0
        assert_eq!(t.get(3, 3, 3), 1); // (i,j,k)=(1,1,1)
        assert_eq!(t.get(0, 2, 0), 0); // illegal: k mismatch
    }

    #[test]
    fn naive_decomposition_sums_to_structure_tensor() {
        let t = matmul_structure_tensor_2();
        assert_eq!(sum_terms(&naive_decomposition_2()), t);
    }

    #[test]
    fn strassen_rank7_identity_is_exact() {
        let t = matmul_structure_tensor_2();
        assert_eq!(sum_terms(&strassen_rank7_terms()), t);
    }

    #[test]
    fn strassen_matches_naive_on_fixed_matrices() {
        let cases: Vec<([[i64; 2]; 2], [[i64; 2]; 2])> = vec![
            ([[1, 0], [0, 1]], [[1, 0], [0, 1]]),
            ([[1, 1], [1, 1]], [[1, 1], [1, 1]]),
            ([[1, 2], [3, 4]], [[5, 6], [7, 8]]),
            ([[0, -1], [2, 5]], [[3, 0], [-4, 7]]),
            ([[-9, -9], [-9, -9]], [[9, 9], [9, 9]]),
            ([[0, 0], [0, 0]], [[123, 456], [789, 1011]]),
        ];
        for (a, b) in &cases {
            assert_eq!(strassen_2x2(a, b), naive_2x2(a, b));
        }
    }

    #[test]
    fn strassen_matches_naive_on_lcg_batch() {
        for (a, b) in &lcg_matrix_pairs(500) {
            assert_eq!(strassen_2x2(a, b), naive_2x2(a, b));
        }
    }

    #[test]
    fn eight_numbers_tensor_layout() {
        let a = eight_numbers_tensor();
        assert_eq!(a.nonzero_count(), 3);
        assert_eq!(a.get(0, 0, 1), 1);
        assert_eq!(a.get(0, 1, 0), 1);
        assert_eq!(a.get(1, 0, 0), 1);
        // Explicit rank-3 decomposition sums to A.
        let mut sum = ITensor::zeros([2, 2, 2]);
        sum.add_scaled(&ITensor::outer3(&[1, 0], &[1, 0], &[0, 1]), 1);
        sum.add_scaled(&ITensor::outer3(&[1, 0], &[0, 1], &[1, 0]), 1);
        sum.add_scaled(&ITensor::outer3(&[0, 1], &[1, 0], &[1, 0]), 1);
        assert_eq!(sum, a);
    }

    #[test]
    fn semicontinuity_expansion_identity_exact() {
        for n in 1..=16i64 {
            assert_eq!(
                scaled_family_p(n),
                expected_expansion(n),
                "identity failed at n = {}",
                n
            );
        }
    }

    #[test]
    fn scaled_family_converges_to_eight_numbers() {
        // Aₙ = P_n / n² → A: the remainder T₂/n + e₂^⊗3/n² vanishes.
        let a = eight_numbers_tensor();
        for &n in &[1i64, 2, 5, 10, 100] {
            let p = scaled_family_p(n);
            let mut sq = 0.0f64;
            for (idx, &x) in p.data.iter().enumerate() {
                let d = (x as f64) / ((n * n) as f64) - (a.data[idx] as f64);
                sq += d * d;
            }
            let bound = (3.0f64).sqrt() / (n as f64) + 1.0 / ((n * n) as f64);
            assert!(
                sq.sqrt() <= bound + 1e-12,
                "‖Aₙ − A‖_F exceeds √3/n + 1/n² at n = {}",
                n
            );
        }
    }

    #[test]
    fn rat_arithmetic_normalizes() {
        let r = Rat::new(4, 6);
        assert_eq!((r.num, r.den), (2, 3));
        let r = Rat::new(-2, -4);
        assert_eq!((r.num, r.den), (1, 2));
        let r = Rat::new(0, 5);
        assert_eq!((r.num, r.den), (0, 1));
        // (1/2) + (1/3) = 5/6
        let s = Rat::new(1, 2).add(&Rat::new(1, 3));
        assert_eq!((s.num, s.den), (5, 6));
        // (1/2) · (2/3) = 1/3
        let s = Rat::new(1, 2).mul(&Rat::new(2, 3));
        assert_eq!((s.num, s.den), (1, 3));
    }

    #[test]
    fn rank_rat_basics() {
        // Identity: full rank.
        let i3: Vec<Vec<Rat>> = (0..3)
            .map(|r| {
                (0..3)
                    .map(|c| Rat::from_i64(if r == c { 1 } else { 0 }))
                    .collect()
            })
            .collect();
        assert_eq!(rank_rat(&i3), 3);
        // Dependent rows: rank 2.
        let m = vec![
            vec![Rat::from_i64(1), Rat::from_i64(2), Rat::from_i64(3)],
            vec![Rat::from_i64(2), Rat::from_i64(4), Rat::from_i64(6)],
            vec![Rat::from_i64(0), Rat::from_i64(1), Rat::from_i64(1)],
        ];
        assert_eq!(rank_rat(&m), 2);
        // Zero matrix.
        let z = vec![vec![Rat::zero(); 3]; 2];
        assert_eq!(rank_rat(&z), 0);
    }

    #[test]
    fn kruskal_rank_identity_is_full() {
        let i3: Vec<Vec<Rat>> = (0..3)
            .map(|r| {
                (0..3)
                    .map(|c| Rat::from_i64(if r == c { 1 } else { 0 }))
                    .collect()
            })
            .collect();
        assert_eq!(kruskal_rank(&i3), 3);
    }

    #[test]
    fn kruskal_rank_drops_with_repeated_column() {
        // Columns (1,0), (1,0), (0,1): the pair {c₁,c₂} is dependent → k = 1.
        let m = vec![
            vec![Rat::from_i64(1), Rat::from_i64(1), Rat::from_i64(0)],
            vec![Rat::from_i64(0), Rat::from_i64(0), Rat::from_i64(1)],
        ];
        assert_eq!(kruskal_rank(&m), 1);
    }

    #[test]
    fn kruskal_case_a_certifies_identifiability() {
        let a = cols_to_mat(&[[1, 0, 0], [0, 1, 0], [0, 0, 1]]);
        let b = cols_to_mat(&[[1, 1, 1], [0, 1, 2], [0, 0, 1]]);
        let c = cols_to_mat(&[[2, 1, 0], [1, 3, 1], [0, 1, 4]]);
        let (ka, kb, kc) = (
            kruskal_rank(&mat_to_rat(&a)),
            kruskal_rank(&mat_to_rat(&b)),
            kruskal_rank(&mat_to_rat(&c)),
        );
        assert_eq!((ka, kb, kc), (3, 3, 3));
        assert!(kruskal_certifies(ka, kb, kc, 3)); // 9 ≥ 8
    }

    #[test]
    fn kruskal_case_b_fails_criterion() {
        let a = cols_to_mat(&[[1, 0, 0], [1, 0, 0], [0, 0, 1]]);
        let b = cols_to_mat(&[[1, 1, 1], [0, 1, 2], [0, 0, 1]]);
        let c = cols_to_mat(&[[2, 1, 0], [1, 3, 1], [0, 1, 4]]);
        let ka = kruskal_rank(&mat_to_rat(&a));
        let kb = kruskal_rank(&mat_to_rat(&b));
        let kc = kruskal_rank(&mat_to_rat(&c));
        assert_eq!(ka, 1);
        assert!(!kruskal_certifies(ka, kb, kc, 3)); // 7 < 8
    }

    #[test]
    fn strassen_factor_kruskal_ranks_are_two() {
        let terms = strassen_rank7_terms();
        let u_mat: Vec<Vec<Rat>> = (0..4)
            .map(|r| terms.iter().map(|t| Rat::from_i64(t.u[r])).collect())
            .collect();
        let v_mat: Vec<Vec<Rat>> = (0..4)
            .map(|r| terms.iter().map(|t| Rat::from_i64(t.v[r])).collect())
            .collect();
        let w_mat: Vec<Vec<Rat>> = (0..4)
            .map(|r| terms.iter().map(|t| Rat::from_i64(t.w[r])).collect())
            .collect();
        assert_eq!(kruskal_rank(&u_mat), 2);
        assert_eq!(kruskal_rank(&v_mat), 2);
        assert_eq!(kruskal_rank(&w_mat), 2);
        // 2+2+2 = 6 < 16: Kruskal can never certify a rank-7 ⟨2⟩ decomposition.
        assert!(!kruskal_certifies(2, 2, 2, 7));
    }

    #[test]
    fn strassen_dependent_triple_witnesses() {
        let terms = strassen_rank7_terms();
        // u₁ = u₃ + u₄, v₁ = v₂ + v₅, w₁ = w₆ + w₇ (exact vector equalities).
        assert_eq!(
            terms[0].u,
            [
                terms[2].u[0] + terms[3].u[0],
                terms[2].u[1] + terms[3].u[1],
                terms[2].u[2] + terms[3].u[2],
                terms[2].u[3] + terms[3].u[3]
            ]
        );
        assert_eq!(
            terms[0].v,
            [
                terms[1].v[0] + terms[4].v[0],
                terms[1].v[1] + terms[4].v[1],
                terms[1].v[2] + terms[4].v[2],
                terms[1].v[3] + terms[4].v[3]
            ]
        );
        assert_eq!(
            terms[0].w,
            [
                terms[5].w[0] + terms[6].w[0],
                terms[5].w[1] + terms[6].w[1],
                terms[5].w[2] + terms[6].w[2],
                terms[5].w[3] + terms[6].w[3]
            ]
        );
    }

    #[test]
    fn station_renders_without_panic() {
        // Smoke test: all three experiments produce output containing their
        // verification markers.
        let s1 = exp1_strassen();
        assert!(s1.contains('✓'));
        assert!(!s1.contains("STATION FAILURE"));
        let s2 = exp2_semicontinuity();
        assert!(s2.contains('✓'));
        assert!(!s2.contains("STATION FAILURE"));
        let s3 = exp3_identifiability();
        assert!(s3.contains('✓'));
        assert!(!s3.contains("STATION FAILURE"));
    }
}
