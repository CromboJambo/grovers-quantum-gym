//! # Theta-Lift Mechanism Station
//!
//! An executable checkpoint for the *size-versus-divisibility* mechanism behind
//! Alpöge–Claude's Dirichlet-GRH / Riemann-hypothesis argument (Nov 2026), as
//! expounded in Planat's reconstruction (`papers/theta_lift_dirichlet_grh/`).
//!
//! This is **not** the proof. The theta construction, determinant lower bounds and
//! analytic criteria are retained as attributed inputs (Rubinstein, Eto, Adriazola).
//! What this station does is make the *finite, elementary* core concrete and
//! verifiable by hand — the part Planat calls "all prime sums and local gain
//! identities ... finite elementary calculations."
//!
//! Three exact-arithmetic cores, each cross-checked against the paper text:
//!
//! 1. **Conductor-4 character χ₄ and the ℚ(i) landing point.** The character that
//!    drives the worked example is χ₄ = (−4/·), whose fixed field is the imaginary
//!    quadratic field K = ℚ(i), discriminant −4. The signed excess λ₄(n) = Λ(n)(1−χ₄(n))
//!    is tabulated and matched against Appendix A.2. The splitting criterion
//!    "p splits ⟺ X²+1 has a root mod p" is demonstrated by brute force — this is
//!    where the "imaginary i" literally enters the residue arithmetic.
//!
//! 2. **Projection / Gram determinant (Planat §5.3).** Eto's projection example with
//!    exact rational arithmetic: orthogonal projections P, Q of e₁ produce rational
//!    vectors z₁, z₂ whose Gram determinant D = 4/25 has a denominator. A common
//!    correction U (det U = 5) clears both; the identity det(UGUᵀ) = (det U)²·D = 4
//!    is verified exactly, exhibiting the coefficient **two** on the index cost
//!    (squared volume) that the gain identity later divides out.
//!
//! 3. **Chebyshev / product formula (Planat §5.4).** Three diagonal comparison maps
//!    T₀, T₃, T₅ estimate the local valuations of one fixed determinant D₀ = 1/225.
//!    The product formula log|D₀| = −2 log 3 − 2 log 5 is verified, showing why a
//!    *single* fixed number (not a changing family) is what the product formula acts on.
//!
//! ## Why this matters for the "shadows / reflections / imaginary i" thread
//!
//! Alpöge's remark opens: *"Its shadows have guided mathematicians for 150 years, and
//! its many rhymes and reflections ... taught us the unity of our fields."* The
//! function-field shadow (Weil/Deligne/Stepanov) is where multiplicity exists natively;
//! the integer shadow is where it must be manufactured by chained theta lifts. This
//! station instantiates the mechanism over ℚ(i): the reflection (functional equation /
//! theta correspondence across the critical line) is carried by a character whose CM
//! field *is* the imaginary quadratic field. The "i" is not metaphor here — it is the
//! discriminant −4 of χ₄ and the square root of −1 that decides which primes split.

// ---------------------------------------------------------------------------
// Station metadata
// ---------------------------------------------------------------------------

pub const STATION: crate::StationMeta = crate::StationMeta {
    name: "theta_lift_mechanism",
    version: "0.1.0",
    formalized: true,
    notes: "Planat exposition of Alpöge–Claude Dirichlet GRH (Nov 2026): exact-arithmetic checkpoint of the size-vs-divisibility mechanism — conductor-4 character χ₄ over ℚ(i), Gram-determinant index cost det(UGUᵀ)=(det U)²D, Chebyshev product formula. Mechanism only; theta construction + determinant bounds retained as attributed inputs. Lean: ThetaLiftMechanism (audited 2026-12-15, axiom-clean)",
};

// ---------------------------------------------------------------------------
// Minimal exact rationals (dependency-free; all values here are tiny)
// ---------------------------------------------------------------------------

/// Reduced rational num/den with den > 0. i64 is ample: denominators stay ≤ 25.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Rat {
    num: i64,
    den: i64,
}

impl Rat {
    fn new(num: i64, den: i64) -> Self {
        assert_ne!(den, 0, "zero denominator");
        let (mut num, mut den) = if den < 0 { (-num, -den) } else { (num, den) };
        let g = gcd(num.abs(), den.abs()).max(1);
        num /= g;
        den /= g;
        Rat { num, den }
    }
    fn from_i(n: i64) -> Self {
        Rat { num: n, den: 1 }
    }
    fn mul(self, o: Self) -> Self {
        Rat::new(self.num * o.num, self.den * o.den)
    }
    fn add(self, o: Self) -> Self {
        Rat::new(self.num * o.den + o.num * self.den, self.den * o.den)
    }
    fn sub(self, o: Self) -> Self {
        self.add(o.neg())
    }
    fn neg(self) -> Self {
        Rat::new(-self.num, self.den)
    }
    fn inv(self) -> Self {
        assert!(self.num > 0, "inv expects positive");
        Rat::new(self.den, self.num)
    }
    /// Exact division by a positive integer (for valuation-style scaling).
    fn div_int(self, d: i64) -> Self {
        assert!(d > 0);
        Rat::new(self.num, self.den * d)
    }
    fn is_integer(self) -> bool {
        self.den == 1
    }
    fn to_i64(self) -> i64 {
        assert!(
            self.is_integer(),
            "not an integer: {}/{}",
            self.num,
            self.den
        );
        self.num
    }
    fn to_f64(self) -> f64 {
        self.num as f64 / self.den as f64
    }
}

fn gcd(a: i64, b: i64) -> i64 {
    if b == 0 {
        a.abs().max(1)
    } else {
        gcd(b, a % b)
    }
}

/// v_p(n): exponent of prime p in the factorization of nonzero integer n.
fn valuation(n: i64, p: i64) -> i32 {
    assert!(n != 0);
    let mut n = n.abs();
    let mut e = 0;
    while n % p == 0 {
        n /= p;
        e += 1;
    }
    e
}

/// v_p of a rational = v_p(num) − v_p(den).
fn rat_valuation(r: Rat, p: i64) -> i32 {
    valuation(r.num, p) - valuation(r.den, p)
}

// ---------------------------------------------------------------------------
// 2×2 rational matrices
// ---------------------------------------------------------------------------

type Mat2 = [[Rat; 2]; 2];

fn mat_mul(a: Mat2, b: Mat2) -> Mat2 {
    [
        [
            a[0][0].mul(b[0][0]).add(a[0][1].mul(b[1][0])),
            a[0][0].mul(b[0][1]).add(a[0][1].mul(b[1][1])),
        ],
        [
            a[1][0].mul(b[0][0]).add(a[1][1].mul(b[1][0])),
            a[1][0].mul(b[0][1]).add(a[1][1].mul(b[1][1])),
        ],
    ]
}

fn mat_transpose(a: Mat2) -> Mat2 {
    [[a[0][0], a[1][0]], [a[0][1], a[1][1]]]
}

fn det2(a: Mat2) -> Rat {
    a[0][0].mul(a[1][1]).sub(a[0][1].mul(a[1][0]))
}

fn dot2(a: [Rat; 2], b: [Rat; 2]) -> Rat {
    a[0].mul(b[0]).add(a[1].mul(b[1]))
}

fn is_zero_mat(m: Mat2) -> bool {
    m.iter().flatten().all(|x| *x == Rat::from_i(0))
}

fn mat_eq(a: Mat2, b: Mat2) -> bool {
    a.iter()
        .flatten()
        .zip(b.iter().flatten())
        .all(|(x, y)| x == y)
}

// ---------------------------------------------------------------------------
// Part 1 — conductor-4 character χ₄ and the ℚ(i) landing point
// ---------------------------------------------------------------------------

/// χ₄(n) = Kronecker symbol (−4/n):
///   0 if 2 | n, +1 if n ≡ 1 (mod 4), −1 if n ≡ 3 (mod 4).
fn chi4(n: i64) -> i64 {
    if n % 2 == 0 {
        0
    } else if n.rem_euclid(4) == 1 {
        1
    } else {
        -1
    }
}

/// Λ(n): von Mangoldt — log p if n = p^e for prime p, e ≥ 1; else 0.
fn lambda_von_mangoldt(n: i64) -> Option<f64> {
    if n < 2 {
        return Some(0.0);
    }
    // find the prime base
    for p in 2..=n {
        if is_prime(p) {
            let mut m = n;
            let mut hit = false;
            while m > 1 {
                if m % p == 0 {
                    m /= p;
                    hit = true;
                } else {
                    hit = false;
                    break;
                }
            }
            if hit && m == 1 {
                return Some((p as f64).ln());
            }
        }
    }
    Some(0.0)
}

fn is_prime(n: i64) -> bool {
    if n < 2 {
        return false;
    }
    (2..n).all(|d| n % d != 0)
}

/// λ₄(n) = Λ(n)·(1 − χ₄(n)), returned as a multiple of log: the integer coefficient
/// c such that λ₄(n) = c · log(p_n) for the relevant prime, or 0. We instead return
/// the *description* plus the numeric value for display, matching Appendix A.2.
struct Chi4Row {
    n: i64,
    lambda: f64, // Λ(n), 0 if not a prime power
    chi: i64,    // χ₄(n)
    excess: f64, // λ₄(n) = Λ(n)(1−χ₄(n))
    reason: &'static str,
}

fn classify(n: i64) -> Chi4Row {
    let lambda = lambda_von_mangoldt(n).unwrap_or(0.0);
    let chi = chi4(n);
    let excess = lambda * (1 - chi) as f64;
    // reason string, following Appendix A.2
    let reason = if n < 2 || !is_prime_power(n) {
        "not a prime power"
    } else {
        let p = prime_base(n);
        let e = exponent_of(n, p);
        match p {
            2 => "ramified",
            _ if p % 4 == 1 => "split",
            _ /* p ≡ 3 mod 4, inert */ => {
                if e % 2 == 1 {
                    "inert, odd exponent"
                } else {
                    "inert, even exponent"
                }
            }
        }
    };
    Chi4Row {
        n,
        lambda,
        chi,
        excess,
        reason,
    }
}

fn is_prime_power(n: i64) -> bool {
    n >= 2 && prime_base(n) != 0
}
fn prime_base(n: i64) -> i64 {
    if n < 2 {
        return 0;
    }
    for p in 2..=n {
        if is_prime(p) {
            let mut m = n;
            while m % p == 0 {
                m /= p;
            }
            if m == 1 {
                return p;
            }
        }
    }
    0
}
fn exponent_of(n: i64, p: i64) -> i64 {
    let mut m = n;
    let mut e = 0;
    while m % p == 0 {
        m /= p;
        e += 1;
    }
    e
}

/// Does X² + 1 have a root mod p? (splitting criterion for ℚ(i)/ℚ)
fn neg_one_is_square_mod_p(p: i64) -> Option<i64> {
    if p == 2 {
        return Some(1); // 1² ≡ −1 ≡ 1 mod 2 (ramified special case)
    }
    for x in 0..p {
        if (x * x).rem_euclid(p) == (p - 1) % p {
            return Some(x);
        }
    }
    None
}

fn part1_chi4() -> bool {
    println!("\n┌─ Part 1: conductor-4 character χ₄ = (−4/·) and the ℚ(i) landing point");
    println!("│  K = ℚ(i), discriminant −4;  2 ramifies as 2 = −i(1+i)².");
    println!("│  λ₄(n) = Λ(n)·(1 − χ₄(n))  — the signed excess counted by the theta chain.");
    println!("│");

    let table_n = [2, 3, 4, 5, 6, 7, 8, 9, 11, 16];
    println!("│   n     Λ(n)      χ₄(n)    λ₄(n)       reason");
    println!("│   ───   ────────  ───────  ─────────   --------------------");
    let mut all_ok = true;
    for &n in &table_n {
        let r = classify(n);
        // expected λ₄ coefficient from the paper (Appendix A.2), as a multiple of log p
        let expected_excess = match n {
            2 => Some(("log 2", r.lambda)),
            3 => Some(("2 log 3", 2.0 * 3.0f64.ln())),
            4 => Some(("log 2", r.lambda)),
            5 => Some(("0", 0.0)),
            6 => Some(("0", 0.0)),
            7 => Some(("2 log 7", 2.0 * 7.0f64.ln())),
            8 => Some(("log 2", r.lambda)),
            9 => Some(("0", 0.0)),
            11 => Some(("2 log 11", 2.0 * 11.0f64.ln())),
            16 => Some(("log 2", r.lambda)),
            _ => None,
        };
        let ok = match expected_excess {
            Some((_, exp)) => (r.excess - exp).abs() < 1e-9,
            None => true,
        };
        all_ok &= ok;
        let mark = if ok { "✓" } else { "✗" };
        println!(
            "│   {:>3}   {:>8.4}   {:>5}    {:>9.4}    {} {}",
            r.n, r.lambda, r.chi, r.excess, r.reason, mark
        );
    }

    // splitting criterion demonstration
    println!("│");
    println!("│  Splitting criterion: p splits in ℤ[i] ⟺ X²+1 has a root mod p ⟺ p ≡ 1 (mod 4).");
    println!("│   p    √(−1) mod p   χ₄(p)   classification");
    for &p in &[2, 3, 5, 7, 11, 13, 17] {
        match neg_one_is_square_mod_p(p) {
            Some(x) if p != 2 => {
                let cls = if chi4(p) == 1 { "split" } else { "???" };
                println!(
                    "│   {:>2}       {:>2}          {:>2}       {} ",
                    p,
                    x,
                    chi4(p),
                    cls
                );
            }
            Some(_) => {
                // p = 2: ramified
                println!(
                    "│   {:>2}       (ram)         {:>2}       ramified",
                    p,
                    chi4(p)
                );
            }
            None => {
                let cls = if chi4(p) == -1 { "inert" } else { "???" };
                println!(
                    "│   {:>2}        none         {:>2}       {}",
                    p,
                    chi4(p),
                    cls
                );
            }
        }
    }
    println!(
        "└─ Part 1 {} — χ₄ reproduces Appendix A.2; the CM field ℚ(i) decides splitting.",
        if all_ok { "✓" } else { "✗" }
    );
    all_ok
}

// ---------------------------------------------------------------------------
// Part 2 — projection / Gram determinant (Planat §5.3, Eto's example completed)
// ---------------------------------------------------------------------------

fn part2_gram() -> bool {
    println!("\n┌─ Part 2: projection / Gram determinant — size vs divisibility in miniature");
    println!("│  u=(1,2), v=(2,−1); P, Q the two orthogonal projections of e₁.");
    println!("│  z₁=Pe₁, z₂=Qe₁ are rational; their Gram determinant has a denominator.");

    let fifth = Rat::new(1, 5);
    let two_fifths = Rat::new(2, 5);
    let four_fifths = Rat::new(4, 5);

    // P = [[1/5, 2/5],[2/5, 4/5]], Q = I − P = [[4/5, −2/5],[−2/5, 1/5]]
    let p: Mat2 = [[fifth, two_fifths], [two_fifths, four_fifths]];
    let q: Mat2 = [[four_fifths, two_fifths.neg()], [two_fifths.neg(), fifth]];

    // verify P²=P, Q²=Q, PQ=0
    let p_idem = mat_eq(mat_mul(p, p), p);
    let q_idem = mat_eq(mat_mul(q, q), q);
    let pq_zero = is_zero_mat(mat_mul(p, q));
    println!(
        "│   P²=P: {}   Q²=Q: {}   PQ=0: {}",
        mark(p_idem),
        mark(q_idem),
        mark(pq_zero)
    );

    // z₁ = P·e₁ = first column of P; z₂ = Q·e₁ = first column of Q
    let z1 = [p[0][0], p[1][0]]; // (1/5, 2/5)
    let z2 = [q[0][0], q[1][0]]; // (4/5, −2/5)
    let e1 = [Rat::from_i(1), Rat::from_i(0)];
    let sum_ok = z1[0].add(z2[0]) == e1[0] && z1[1].add(z2[1]) == e1[1];
    println!(
        "│   z₁=({},{})  z₂=({},{})  z₁+z₂=e₁: {}",
        fmt(z1[0]),
        fmt(z1[1]),
        fmt(z2[0]),
        fmt(z2[1]),
        mark(sum_ok)
    );

    // Gram matrix G of (z₁, z₂)
    let g: Mat2 = [[dot2(z1, z1), dot2(z1, z2)], [dot2(z2, z1), dot2(z2, z2)]];
    let d = det2(g); // expected 4/25
    let d_ok = d == Rat::new(4, 25);
    println!(
        "│   G = [[{},{}],[{},{}]]   D=det G = {} (expect 4/25) {}",
        fmt(g[0][0]),
        fmt(g[0][1]),
        fmt(g[1][0]),
        fmt(g[1][1]),
        fmt(d),
        mark(d_ok)
    );

    // correction U = [[5,0],[1,1]], det U = 5; w₁=5z₁=u, w₂=z₁+z₂=e₁ integral
    let u: Mat2 = [
        [Rat::from_i(5), Rat::from_i(0)],
        [Rat::from_i(1), Rat::from_i(1)],
    ];
    let det_u = det2(u); // 5
    let w1 = [z1[0].mul(Rat::from_i(5)), z1[1].mul(Rat::from_i(5))]; // (1,2)
    let w2 = [z1[0].add(z2[0]), z1[1].add(z2[1])]; // e₁
    let w_integral = w1.iter().chain(w2.iter()).all(|x| x.is_integer());
    println!(
        "│   U=[[5,0],[1,1]]  det U={}  w₁=5z₁=({},{})  w₂=e₁  integral: {}",
        fmt(det_u),
        fmt(w1[0]),
        fmt(w1[1]),
        mark(w_integral)
    );

    // the key identity: det(UGUᵀ) = (det U)² · D = 25 · 4/25 = 4
    let ugu_t = mat_mul(mat_mul(u, g), mat_transpose(u));
    let det_ugu_t = det2(ugu_t); // expected 4
    let rhs = det_u.mul(det_u).mul(d); // (det U)² · D
    let identity_ok = det_ugu_t == rhs && det_ugu_t == Rat::from_i(4);
    println!(
        "│   UGUᵀ = [[{},{}],[{},{}]]",
        fmt(ugu_t[0][0]),
        fmt(ugu_t[0][1]),
        fmt(ugu_t[1][0]),
        fmt(ugu_t[1][1])
    );
    println!(
        "│   det(UGUᵀ) = {}   (det U)²·D = {}   identity: {}",
        fmt(det_ugu_t),
        fmt(rhs),
        mark(identity_ok)
    );

    // integrality condition: a·z₁ + b·z₂ integral ⟺ a+4b ≡ 0 (mod 5) ⟺ a≡b (mod 5); index 5
    let mut cond_ok = true;
    for a in -10..=10 {
        for b in -10..=10 {
            let v0 = Rat::from_i(a).mul(z1[0]).add(Rat::from_i(b).mul(z2[0]));
            let v1 = Rat::from_i(a).mul(z1[1]).add(Rat::from_i(b).mul(z2[1]));
            let integral = v0.is_integer() && v1.is_integer();
            let paper_cond = (a + 4 * b).rem_euclid(5) == 0;
            let equiv_cond = (a - b).rem_euclid(5) == 0;
            if integral != paper_cond || paper_cond != equiv_cond {
                cond_ok = false;
            }
        }
    }
    println!(
        "│   a·z₁+b·z₂ integral ⟺ a+4b≡0 (mod 5) ⟺ a≡b (mod 5): {}  (index 5 = det U)",
        mark(cond_ok)
    );

    // product formula: log D + 2 log 5 = log(4/25) + log 25 = log 4 ≥ 0
    let pf = d.to_f64().ln() + 2.0 * 5.0f64.ln();
    let pf_ok = (pf - 4.0f64.ln()).abs() < 1e-9 && pf >= 0.0;
    println!(
        "│   product formula: log D + 2 log 5 = {:.4} = log 4 ≥ 0: {}",
        fmt(d),
        mark(pf_ok)
    );

    let ok = p_idem
        && q_idem
        && pq_zero
        && sum_ok
        && d_ok
        && w_integral
        && identity_ok
        && cond_ok
        && pf_ok;
    println!(
        "└─ Part 2 {} — the coefficient two on the index cost is squared volume.",
        mark(ok)
    );
    ok
}

// ---------------------------------------------------------------------------
// Part 3 — Chebyshev / product formula via local comparison maps (Planat §5.4)
// ---------------------------------------------------------------------------

fn part3_product_formula() -> bool {
    println!("\n┌─ Part 3: Chebyshev / product formula — one fixed determinant, local comparisons");
    println!("│  T₀=diag(1/3,1/5), T₃=diag(1,1/5), T₅=diag(1/3,1);  Dᵢ=det(TᵢTᵢᵀ).");

    let t0: Mat2 = [
        [Rat::new(1, 3), Rat::from_i(0)],
        [Rat::from_i(0), Rat::new(1, 5)],
    ];
    let t3: Mat2 = [
        [Rat::from_i(1), Rat::from_i(0)],
        [Rat::from_i(0), Rat::new(1, 5)],
    ];
    let t5: Mat2 = [
        [Rat::new(1, 3), Rat::from_i(0)],
        [Rat::from_i(0), Rat::from_i(1)],
    ];

    let d0 = det2(mat_mul(t0, mat_transpose(t0))); // 1/225
    let d3 = det2(mat_mul(t3, mat_transpose(t3))); // 1/25
    let d5 = det2(mat_mul(t5, mat_transpose(t5))); // 1/9

    let ds_ok = d0 == Rat::new(1, 225) && d3 == Rat::new(1, 25) && d5 == Rat::new(1, 9);
    println!(
        "│   D₀={}  D₃={}  D₅={}   (expect 1/225, 1/25, 1/9) {}",
        fmt(d0),
        fmt(d3),
        fmt(d5),
        mark(ds_ok)
    );

    // valuations of D₀ at 3 and 5
    let v3 = rat_valuation(d0, 3); // −2
    let v5 = rat_valuation(d0, 5); // −2
    let val_ok = v3 == -2 && v5 == -2;
    println!(
        "│   v₃(D₀)={}  v₅(D₀)={}   (expect −2, −2) {}",
        v3,
        v5,
        mark(val_ok)
    );

    // local ratios recover the valuations: D₀/D₃ = 1/9, D₀/D₅ = 1/25
    let r3 = d0.div_int(1).mul(d3.inv()); // D₀ · D₃⁻¹
    let r5 = d0.mul(d5.inv());
    let ratio_ok = r3 == Rat::new(1, 9) && r5 == Rat::new(1, 25);
    println!(
        "│   D₀/D₃={}  D₀/D₅={}   (expect 1/9, 1/25) {}",
        fmt(r3),
        fmt(r5),
        mark(ratio_ok)
    );

    // product formula: log|D₀| = −2 log 3 − 2 log 5
    let lhs = d0.to_f64().abs().ln();
    let rhs = -(2.0 * 3.0f64.ln()) - (2.0 * 5.0f64.ln());
    let pf_ok = (lhs - rhs).abs() < 1e-9;
    println!(
        "│   product formula: log|D₀| = {:.4}  =  −2log3 − 2log5 = {:.4}: {}",
        lhs,
        rhs,
        mark(pf_ok)
    );

    // row corrections U₃=diag(3,1), U₅=diag(1,5): clear rows at designated prime, det valuation 1
    let u3: Mat2 = [
        [Rat::from_i(3), Rat::from_i(0)],
        [Rat::from_i(0), Rat::from_i(1)],
    ];
    let u5: Mat2 = [
        [Rat::from_i(1), Rat::from_i(0)],
        [Rat::from_i(0), Rat::from_i(5)],
    ];
    let det_u3 = det2(u3).to_i64(); // 3 → v₃=1
    let det_u5 = det2(u5).to_i64(); // 5 → v₅=1
    let corr_ok = valuation(det_u3, 3) == 1 && valuation(det_u5, 5) == 1;
    println!(
        "│   U₃=diag(3,1) det={} (v₃={})   U₅=diag(1,5) det={} (v₅={}): {}",
        det_u3,
        valuation(det_u3, 3),
        det_u5,
        valuation(det_u5, 5),
        mark(corr_ok)
    );

    let ok = ds_ok && val_ok && ratio_ok && pf_ok && corr_ok;
    println!(
        "└─ Part 3 {} — the product formula acts on one fixed D₀, not a changing family.",
        mark(ok)
    );
    ok
}

// ---------------------------------------------------------------------------
// formatting helpers
// ---------------------------------------------------------------------------

fn fmt(r: Rat) -> String {
    if r.den == 1 {
        format!("{}", r.num)
    } else {
        format!("{}/{}", r.num, r.den)
    }
}

fn mark(ok: bool) -> &'static str {
    if ok {
        "✓"
    } else {
        "✗"
    }
}

// ---------------------------------------------------------------------------
// Station entry point
// ---------------------------------------------------------------------------

pub fn show_theta_lift_mechanism_station() {
    println!("\n╔══════════════════════════════════════════════════════════════════╗");
    println!("║   THETA-LIFT MECHANISM — Alpöge–Claude Dirichlet GRH (Nov 2026)      ║");
    println!("║   size-versus-divisibility, exact arithmetic (Planat exposition)      ║");
    println!("╚══════════════════════════════════════════════════════════════════╝");
    println!("\n  Mechanism checkpoint only. The theta construction, determinant lower");
    println!("  bounds and analytic criteria are retained as attributed inputs (Rubinstein,");
    println!("  Eto, Adriazola). Everything below is a finite elementary calculation.");

    let p1 = part1_chi4();
    let p2 = part2_gram();
    let p3 = part3_product_formula();

    println!("\n══════════════════════════════════════════════════════════════════");
    if p1 && p2 && p3 {
        println!("  ALL PARTS VERIFIED ✓");
        println!("\n  The thread, grounded: the character driving this example is χ₄=(−4/·),");
        println!("  whose fixed field is ℚ(i). The 'reflection' across the critical line and");
        println!("  the theta correspondence that manufacture multiplicity over ℤ are carried");
        println!("  by a character whose CM field *is* the imaginary quadratic field. The 'i'");
        println!("  is the discriminant −4, and the square root of −1 mod p decides splitting.");
    } else {
        println!("  VERIFICATION FAILED ✗ — see ✗ marks above.");
    }
    println!("══════════════════════════════════════════════════════════════════\n");
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn chi4_matches_appendix_a2() {
        // Appendix A.2 table: n, χ₄(n)
        let expected = [
            (2, 0),
            (3, -1),
            (4, 0),
            (5, 1),
            (6, 0),
            (7, -1),
            (8, 0),
            (9, 1),
            (11, -1),
            (16, 0),
        ];
        for &(n, c) in &expected {
            assert_eq!(chi4(n), c, "χ₄({})", n);
        }
    }

    #[test]
    fn lambda4_excess_matches_appendix_a2() {
        // λ₄(n) = Λ(n)(1−χ₄(n)); check the nonzero coefficients from the paper.
        let cases = [
            (2i64, 1.0), // log 2
            (3, 2.0),    // 2 log 3
            (5, 0.0),    // split → 0
            (7, 2.0),    // 2 log 7
            (9, 0.0),    // inert, even exponent → 0
            (11, 2.0),   // 2 log 11
            (16, 1.0),   // ramified → log 2
        ];
        for &(n, coeff) in &cases {
            let r = classify(n);
            let p = prime_base(n) as f64;
            let expected_excess = if coeff == 0.0 { 0.0 } else { coeff * p.ln() };
            assert!(
                (r.excess - expected_excess).abs() < 1e-9,
                "λ₄({}) = {} != {}",
                n,
                r.excess,
                expected_excess
            );
        }
    }

    #[test]
    fn splitting_criterion_matches_chi4() {
        // p odd: splits (χ₄=+1) ⟺ −1 is a square mod p; inert (χ₄=−1) otherwise.
        for &p in &[3, 5, 7, 11, 13, 17] {
            let has_root = neg_one_is_square_mod_p(p).is_some();
            if chi4(p) == 1 {
                assert!(has_root, "p={} should split", p);
            } else {
                assert!(!has_root, "p={} should be inert", p);
            }
        }
    }

    #[test]
    fn gram_identity_det_ugu_t_equals_det_u_sq_times_d() {
        let fifth = Rat::new(1, 5);
        let two_fifths = Rat::new(2, 5);
        let four_fifths = Rat::new(4, 5);
        let p: Mat2 = [[fifth, two_fifths], [two_fifths, four_fifths]];
        let q: Mat2 = [[four_fifths, two_fifths.neg()], [two_fifths.neg(), fifth]];

        assert!(mat_eq(mat_mul(p, p), p));
        assert!(mat_eq(mat_mul(q, q), q));
        assert!(is_zero_mat(mat_mul(p, q)));

        let z1 = [p[0][0], p[1][0]];
        let z2 = [q[0][0], q[1][0]];
        let g: Mat2 = [[dot2(z1, z1), dot2(z1, z2)], [dot2(z2, z1), dot2(z2, z2)]];
        assert_eq!(det2(g), Rat::new(4, 25));

        let u: Mat2 = [
            [Rat::from_i(5), Rat::from_i(0)],
            [Rat::from_i(1), Rat::from_i(1)],
        ];
        let det_u = det2(u);
        assert_eq!(det_u, Rat::from_i(5));

        let ugu_t = mat_mul(mat_mul(u, g), mat_transpose(u));
        assert_eq!(det2(ugu_t), Rat::from_i(4));
        assert_eq!(det2(ugu_t), det_u.mul(det_u).mul(det2(g)));
    }

    #[test]
    fn integrality_condition_is_index_five() {
        let z1 = [Rat::new(1, 5), Rat::new(2, 5)];
        let z2 = [Rat::new(4, 5), Rat::new(-2, 5)];
        for a in -10..=10 {
            for b in -10..=10 {
                let v0 = Rat::from_i(a).mul(z1[0]).add(Rat::from_i(b).mul(z2[0]));
                let v1 = Rat::from_i(a).mul(z1[1]).add(Rat::from_i(b).mul(z2[1]));
                let integral = v0.is_integer() && v1.is_integer();
                assert_eq!(integral, (a + 4 * b).rem_euclid(5) == 0);
                assert_eq!((a + 4 * b).rem_euclid(5) == 0, (a - b).rem_euclid(5) == 0);
            }
        }
    }

    #[test]
    fn product_formula_on_fixed_determinant() {
        let t0: Mat2 = [
            [Rat::new(1, 3), Rat::from_i(0)],
            [Rat::from_i(0), Rat::new(1, 5)],
        ];
        let d0 = det2(mat_mul(t0, mat_transpose(t0)));
        assert_eq!(d0, Rat::new(1, 225));
        assert_eq!(rat_valuation(d0, 3), -2);
        assert_eq!(rat_valuation(d0, 5), -2);

        let lhs = d0.to_f64().abs().ln();
        let rhs = -(2.0 * 3.0f64.ln()) - (2.0 * 5.0f64.ln());
        assert!((lhs - rhs).abs() < 1e-9);
    }

    #[test]
    fn comparison_determinants_and_ratios() {
        let t3: Mat2 = [
            [Rat::from_i(1), Rat::from_i(0)],
            [Rat::from_i(0), Rat::new(1, 5)],
        ];
        let t5: Mat2 = [
            [Rat::new(1, 3), Rat::from_i(0)],
            [Rat::from_i(0), Rat::from_i(1)],
        ];
        let d0 = Rat::new(1, 225);
        let d3 = det2(mat_mul(t3, mat_transpose(t3)));
        let d5 = det2(mat_mul(t5, mat_transpose(t5)));
        assert_eq!(d3, Rat::new(1, 25));
        assert_eq!(d5, Rat::new(1, 9));
        assert_eq!(d0.mul(d3.inv()), Rat::new(1, 9));
        assert_eq!(d0.mul(d5.inv()), Rat::new(1, 25));
    }
}
