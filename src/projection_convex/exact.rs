//! Exact arithmetic for the projection-convex station (self-contained; no nalgebra).
//!
//! Everything the station claims is computed here in exact integer/rational
//! arithmetic over i128. Checked operations panic loudly on overflow rather
//! than wrapping — a silent wrap would be a false certificate.

// ---------------------------------------------------------------------------
// Rational numbers: num/den normalized (den > 0, gcd = 1)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rat {
    pub num: i128,
    pub den: i128,
}

pub fn gcd_i128(a: i128, b: i128) -> i128 {
    let (mut a, mut b) = (a.abs(), b.abs());
    while b != 0 {
        let t = b;
        b = a % b;
        a = t;
    }
    if a == 0 {
        1
    } else {
        a
    }
}

impl Rat {
    pub fn new(num: i128, den: i128) -> Self {
        assert!(den != 0, "Rat::new: zero denominator");
        let (mut n, mut d) = if den < 0 { (-num, -den) } else { (num, den) };
        let g = gcd_i128(n, d);
        n /= g;
        d /= g;
        Rat { num: n, den: d }
    }

    pub fn from_i64(v: i64) -> Self {
        Rat::new(v as i128, 1)
    }

    pub fn zero() -> Self {
        Rat { num: 0, den: 1 }
    }

    pub fn one() -> Self {
        Rat { num: 1, den: 1 }
    }

    pub fn neg(self) -> Self {
        Rat { num: -self.num, den: self.den }
    }

    pub fn is_zero(self) -> bool {
        self.num == 0
    }

    pub fn sign(self) -> i32 {
        if self.num > 0 {
            1
        } else if self.num < 0 {
            -1
        } else {
            0
        }
    }

    pub fn add(self, o: Self) -> Self {
        let n = self
            .num
            .checked_mul(o.den)
            .and_then(|a| o.num.checked_mul(self.den).map(move |b| a + b))
            .expect("Rat::add overflow");
        let d = self
            .den
            .checked_mul(o.den)
            .expect("Rat::add overflow (denominator)");
        Rat::new(n, d)
    }

    pub fn sub(self, o: Self) -> Self {
        self.add(o.neg())
    }

    pub fn mul(self, o: Self) -> Self {
        let n = self.num.checked_mul(o.num).expect("Rat::mul overflow (num)");
        let d = self.den.checked_mul(o.den).expect("Rat::mul overflow (den)");
        Rat::new(n, d)
    }

    pub fn div(self, o: Self) -> Self {
        assert!(!o.is_zero(), "Rat::div by zero");
        let n = self.num.checked_mul(o.den).expect("Rat::div overflow (num)");
        let d = self.den.checked_mul(o.num).expect("Rat::div overflow (den)");
        Rat::new(n, d)
    }

    /// Non-negative integer power.
    pub fn pow(self, mut e: u32) -> Self {
        let mut acc = Rat::one();
        let mut base = self;
        while e > 0 {
            if e & 1 == 1 {
                acc = acc.mul(base);
            }
            base = base.mul(base);
            e >>= 1;
        }
        acc
    }

    /// Exact comparison via cross multiplication (checked).
    pub fn cmp(self, o: Self) -> std::cmp::Ordering {
        let lhs = self.num.checked_mul(o.den).expect("Rat::cmp overflow");
        let rhs = o.num.checked_mul(self.den).expect("Rat::cmp overflow");
        lhs.cmp(&rhs)
    }

    pub fn to_f64_display(self) -> f64 {
        (self.num as f64) / (self.den as f64)
    }
}

impl std::fmt::Display for Rat {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if self.den == 1 {
            write!(f, "{}", self.num)
        } else {
            write!(f, "{}/{}", self.num, self.den)
        }
    }
}

// ---------------------------------------------------------------------------
// Factorials and binomials (i128; capped where i128 stops being safe)
// ---------------------------------------------------------------------------

/// n! for n ≤ 33 (34! overflows i128). Panics above the cap.
pub fn factorial(n: u32) -> i128 {
    assert!(n <= 33, "factorial: {}! overflows i128 (cap 33)", n);
    let mut acc: i128 = 1;
    for k in 2..=n as i128 {
        acc = acc.checked_mul(k).expect("factorial overflow");
    }
    acc
}

/// C(n, k) via factorial ratio with exact division. Panics if n > 33 or the
/// intermediate products overflow (they do not for n ≤ 33).
pub fn binomial(n: u32, k: u32) -> i128 {
    assert!(k <= n, "binomial: k > n");
    let num = factorial(n);
    let den = factorial(k)
        .checked_mul(factorial(n - k))
        .expect("binomial overflow (den)");
    assert!(num % den == 0, "binomial: inexact division");
    num / den
}

/// Integer power with checked multiplication (i128 has no inherent .pow).
/// Right-to-left binary exponentiation; the base squaring is skipped once the
/// exponent is exhausted (an unconditional final square can overflow even when
/// the result fits, e.g. ipow(20, 20)).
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

// ---------------------------------------------------------------------------
// Integer matrices + Bareiss fraction-free determinant
// ---------------------------------------------------------------------------

pub type IMat = Vec<Vec<i128>>;

pub fn identity(n: usize) -> IMat {
    let mut m = vec![vec![0i128; n]; n];
    for i in 0..n {
        m[i][i] = 1;
    }
    m
}

/// Bareiss fraction-free determinant over ℤ (exact; panics on overflow or a
/// broken exact-division invariant). Intermediate values are minors of the
/// input, so Hadamard-bounded — keep inputs small.
pub fn det_bareiss(mat: &[Vec<i128>]) -> i128 {
    let n = mat.len();
    assert!(n > 0 && mat.iter().all(|r| r.len() == n), "det_bareiss: not square");
    let mut m = mat.to_vec();
    let mut sign: i128 = 1;
    let mut prev: i128 = 1;
    // Eliminate below each of the first n−1 pivots. The loop must NOT run to
    // n−1 inclusive: the trailing swap(prev, m[k][k]) would overwrite the
    // final pivot (which IS the determinant under the Bareiss invariant).
    for k in 0..(n - 1) {
        if m[k][k] == 0 {
            let swap_row = (k + 1..n).find(|&i| m[i][k] != 0);
            match swap_row {
                Some(i) => {
                    m.swap(k, i);
                    sign = -sign;
                }
                None => return 0, // whole column zero → singular
            }
        }
        for i in (k + 1)..n {
            for j in (k + 1)..n {
                let v = m[i][j]
                    .checked_mul(m[k][k])
                    .and_then(|a| m[i][k].checked_mul(m[k][j]).map(|b| a - b))
                    .expect("det_bareiss: intermediate overflow");
                assert!(v % prev == 0, "det_bareiss: exact-division invariant broken");
                m[i][j] = v / prev;
            }
            m[i][k] = 0;
        }
        std::mem::swap(&mut prev, &mut m[k][k]);
    }
    sign * m[n - 1][n - 1]
}

pub fn mat_mul(a: &[Vec<i128>], b: &[Vec<i128>]) -> IMat {
    let (n, k, m) = (a.len(), b.len(), b[0].len());
    assert!(a.iter().all(|r| r.len() == k), "mat_mul: shape mismatch");
    let mut out = vec![vec![0i128; m]; n];
    for i in 0..n {
        for j in 0..m {
            let mut s = 0i128;
            for t in 0..k {
                s += a[i][t] * b[t][j];
            }
            out[i][j] = s;
        }
    }
    out
}

pub fn transpose(a: &[Vec<i128>]) -> IMat {
    let (n, m) = (a.len(), a[0].len());
    (0..m).map(|j| (0..n).map(|i| a[i][j]).collect()).collect()
}

/// Kronecker product: blocks a[i][j] * b.
pub fn kron(a: &[Vec<i128>], b: &[Vec<i128>]) -> IMat {
    let (n, m) = (a.len(), a[0].len());
    let (p, q) = (b.len(), b[0].len());
    let mut out = vec![vec![0i128; m * q]; n * p];
    for i in 0..n {
        for j in 0..m {
            for u in 0..p {
                for v in 0..q {
                    out[i * p + u][j * q + v] = a[i][j] * b[u][v];
                }
            }
        }
    }
    out
}

/// Adjugate (classical adjoint) via cofactors: adj(A)[i][j] = (−1)^{i+j} det(minor_ji).
pub fn adjugate(a: &[Vec<i128>]) -> IMat {
    let n = a.len();
    assert!(a.iter().all(|r| r.len() == n), "adjugate: not square");
    let mut out = vec![vec![0i128; n]; n];
    for i in 0..n {
        for j in 0..n {
            // minor(j, i): delete row j, column i
            let mut minor = Vec::with_capacity(n - 1);
            for r in 0..n {
                if r == j {
                    continue;
                }
                let mut row = Vec::with_capacity(n - 1);
                for c in 0..n {
                    if c == i {
                        continue;
                    }
                    row.push(a[r][c]);
                }
                minor.push(row);
            }
            let d = if n == 1 { 1 } else { det_bareiss(&minor) };
            out[i][j] = if (i + j) % 2 == 0 { d } else { -d };
        }
    }
    out
}

/// Rational determinant via common-denominator scaling: det(A) = det(D·A)/Dⁿ
/// where D = lcm of all denominators. Keeps Bareiss inputs integral and small.
pub fn det_rat(mat: &[Vec<Rat>]) -> Rat {
    let n = mat.len();
    assert!(mat.iter().all(|r| r.len() == n), "det_rat: not square");
    let mut d: i128 = 1;
    for row in mat {
        for c in row {
            // lcm(d, c.den) with checked ops
            let g = gcd_i128(d, c.den);
            d = d / g * c.den;
            assert!(d > 0, "det_rat: lcm overflow");
        }
    }
    let scaled: IMat = mat
        .iter()
        .map(|row| row.iter().map(|c| c.num * (d / c.den)).collect())
        .collect();
    let det_int = det_bareiss(&scaled);
    let d_pow: i128 = {
        let mut acc: i128 = 1;
        for _ in 0..n {
            acc = acc.checked_mul(d).expect("det_rat: D^n overflow");
        }
        acc
    };
    Rat::new(det_int, d_pow)
}

/// Cramer solve of an integral system A x = rhs. Returns None if det(A) = 0.
pub fn solve_int_cramer(a: &[Vec<i128>], rhs: &[i128]) -> Option<Vec<Rat>> {
    let n = a.len();
    let det_a = det_bareiss(a);
    if det_a == 0 {
        return None;
    }
    let mut x = Vec::with_capacity(n);
    for col in 0..n {
        let mut replaced = a.to_vec();
        for r in 0..n {
            replaced[r][col] = rhs[r];
        }
        let num = det_bareiss(&replaced);
        x.push(Rat::new(num, det_a));
    }
    Some(x)
}

// ---------------------------------------------------------------------------
// Exact planar geometry helpers (integer vertices → exact rational area)
// ---------------------------------------------------------------------------

/// Shoelace area of a simple polygon with RATIONAL vertices, given in cyclic
/// (angularly sorted) order. Returns |sum|/2 exactly.
pub fn polygon_area_rat(verts: &[Vec<Rat>]) -> Rat {
    let n = verts.len();
    assert!(n >= 3, "polygon_area_rat: need ≥3 vertices");
    let mut s = Rat::zero();
    for i in 0..n {
        let cross = verts[i][0]
            .mul(verts[(i + 1) % n][1])
            .sub(verts[(i + 1) % n][0].mul(verts[i][1]));
        s = s.add(cross);
    }
    if s.num < 0 {
        s.neg()
    } else {
        s
    }
    .div(Rat::new(2, 1))
}

/// Shoelace area of a simple polygon with integer vertices, given in cyclic
/// order. Returns |sum|/2 exactly.
pub fn shoelace_2d(verts: &[(i128, i128)]) -> Rat {
    let n = verts.len();
    assert!(n >= 3, "shoelace_2d: need ≥3 vertices");
    let mut s: i128 = 0;
    for i in 0..n {
        let (x1, y1) = verts[i];
        let (x2, y2) = verts[(i + 1) % n];
        s += x1 * y2 - x2 * y1;
    }
    Rat::new(s.abs(), 2)
}

/// Dot product of two rational vectors.
pub fn dot_rat(a: &[Rat], b: &[Rat]) -> Rat {
    a.iter().zip(b).map(|(x, y)| x.mul(*y)).fold(Rat::zero(), |acc, t| acc.add(t))
}

/// Exact angular sort of nonzero rational 2D vectors around the origin
/// (half-plane + cross-product comparator — no floats). Returns indices into
/// `vecs` ordered by angle in [0, 2π) starting from the positive x-axis.
pub fn angular_sort_2d(vecs: &[Vec<Rat>]) -> Vec<usize> {
    // half(v): 0 for v in upper half-plane or positive x-axis (y > 0, or y == 0 && x > 0),
    // 1 otherwise (y < 0, or y == 0 && x < 0).
    let half = |v: &Vec<Rat>| -> u8 {
        let y = v[1];
        let x = v[0];
        if y.sign() > 0 || (y.is_zero() && x.sign() > 0) {
            0
        } else {
            1
        }
    };
    let mut idx: Vec<usize> = (0..vecs.len()).collect();
    idx.sort_by(|&i, &j| {
        let (vi, vj) = (&vecs[i], &vecs[j]);
        let hi = half(vi);
        let hj = half(vj);
        if hi != hj {
            return hi.cmp(&hj);
        }
        // cross(vi, vj) > 0 ⇔ vi before vj (counterclockwise)
        let cross = vi[0].mul(vj[1]).sub(vj[0].mul(vi[1]));
        cross.cmp(Rat::zero())
    });
    idx
}

pub fn mark(ok: bool) -> &'static str {
    if ok {
        "✓"
    } else {
        "✗"
    }
}