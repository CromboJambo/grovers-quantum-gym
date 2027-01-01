//! # Three Observers Station
//!
//! One number line, three rulers. The archimedean observer measures distance by
//! ordinary magnitude; the 2-adic and 3-adic observers measure by divisibility:
//! two numbers are close p-adically when their difference is divisible by a high
//! power of p. Under the 2-adic ruler, 32 is closer to 0 than 1 — "8 is closer
//! to 0 than 4" is not a joke but a consequence of |x|₂ = 2^(−v₂(x)).
//!
//! ## Why exactly these observers
//!
//! Ostrowski's theorem (1916, Acta Mathematica 41:271–284) says the observer list
//! is exhaustive: every nontrivial absolute value on ℚ is equivalent to the usual
//! |·|∞ or to some p-adic |·|ₚ. Hensel built the p-adic completion around 1897;
//! Ostrowski explained twenty years later why it was natural. Our three observers
//! are samples from that complete family — and the product formula ∏ᵥ|x|ᵥ = 1
//! (over all places v of ℚ) says their measurements are not independent: you
//! cannot choose what each observer sees separately.
//!
//! ## What this station checks (all exact arithmetic — no floats)
//!
//! 1. Observer table for n = 0..64: d∞(0,n) = n, d₂ = 2^(−v₂(n)), d₃ = 3^(−v₃(n)).
//! 2. Order inversions: pairs where the archimedean ruler and a p-adic ruler disagree
//!    about which of two integers is closer to 0 — counted and exhibited over all pairs.
//! 3. Ultrametric certificates: strong triangle inequality d(x,z) ≤ max(d(x,y), d(y,z))
//!    verified on every triple in range for both p-adic observers; the archimedean
//!    observer obeys only the weak inequality (violations counted — that contrast is
//!    the "radically different geometry").
//! 4. Product-formula sweep: |x|∞ · ∏ₚ|x|ₚ = 1 verified exactly for every fraction
//!    a/b with 1 ≤ a, b ≤ 64 (4096 certificates).
//! 5. Ball comparison: archimedean balls around 0 are intervals; p-adic balls are
//!    arithmetic progressions — the "tiny" 2-adic ball of radius 1/2 around 0 is all
//!    the even numbers, while the archimedean ball of radius 1/2 contains no positive
//!    integer at all.
//! 6. Convergence contrast: the sequence 1 + 2^k collapses to 1 under |·|₂ and escapes
//!    to infinity under |·|∞ — same sequence, opposite verdicts.
//!
//! ## Historical lineage
//!
//! - Plato's cave (c. 380 BCE): shadows as the only observable — the original "no
//!   mirror, only shadow." MagnitudeGeometry proved its convex-geometry version:
//!   magnitude (shadow count) does not determine geometry (body).
//! - Alberti's window (De pictura, 1435), Kepler's camera obscura (1604): projection
//!   formalized; the observer's position enters the mathematics. Projection bodies ΠK
//!   are the modern form — shadows in every direction, and always centrally symmetric
//!   even when K is not (classical convex geometry, Schneider): the shadow adds a
//!   mirror symmetry the object never had.
//! - Klein's Erlangen program (1872): geometry = invariants of a transformation group.
//!   Metric density is chart-dependent; the cross-ratio survives projection.
//! - Poincaré (Science and Hypothesis, 1902): conventionality of geometry — the ruler
//!   is chosen, not found. Einstein's clocks (1905/1915): proper time literally speeds
//!   up and slows down with the observer; his point-coincidence argument keeps only
//!   invariant coincidences as physical.
//! - Hensel (c. 1897) → Ostrowski (1916, Acta Math. 41:271–284): the exhaustive
//!   observer list — every nontrivial absolute value on ℚ is |·|∞ or some |·|ₚ — and
//!   the product formula that binds all observers into one constraint (Exp 4).
//! - Minkowski → Hasse (1920s): Hasse–Minkowski — a quadratic form over ℚ represents
//!   0 iff it does over every ℚₚ and ℝ. Local shadows determine global existence:
//!   the local-global principle in number-theoretic dress.
//! - Riemann (1859) → Berry–Keating (SIAM Review 41, 1999): primes as waves — the
//!   explicit formula makes zeta zeros the frequencies at which π(x) speeds up and
//!   slows down around Li(x); Berry–Keating speculate the zeros are the spectrum of
//!   H = xp. Montgomery's pair correlation met Dyson's GUE over tea (early 1970s);
//!   Odlyzko confirmed against 8 million zeros near the 10^20-th zero (1989).
//! - Leibniz's infinitesimals → Berkeley's "ghosts of departed quantities" (The
//!   Analyst, 1734) → Robinson's non-standard analysis (1960s): structure hidden
//!   between observable coordinates made rigorous by the transfer principle. Dedekind
//!   cuts and Cantor sequences (1872) are the same move one level down: the real line
//!   as a shadow of patterns in ℚ.
//! - Berkovich spaces (1980s), Arakelov arithmetic surfaces (1970s): the observer
//!   becomes a point of the space — Berkovich points are multiplicative seminorms
//!   extending the base absolute value; Arakelov adds the archimedean place as a
//!   fiber at infinity.
//!
//! Connection to the theta-lift station: size-versus-divisibility there is this
//! station's two rulers in service of one determinant estimate (D₀ = 1/225,
//! v₃ = v₅ = −2 via padicValRat). This station is that mechanism's prehistory: the
//! same rulers, examined alone.
//!
//! ## Version status
//!
//! 0.1.0, `formalized: true`: experiments 1, 3, and 4 are kernel-certified in
//! `lean/ThreeObserversCertificates.lean` — valuation correctness on 1..64 by pure
//! `decide` against a computable mirror of this station's `padic_val` loop; the
//! ultrametric inequality in general form via Mathlib's
//! `padicValRat.min_le_padicValRat_add`; and the product formula over all 4096
//! fractions a/b as one cross-multiplied ℕ sweep (no division anywhere — kernel
//! reduction of ℚ division does not go through under `decide`). Experiments 2, 5,
//! and 6 remain Rust checkpoints (display statistics / limit statements, not finite
//! certificates). Audit: `docs/lean/three-observers-certificates-audit-2027-01-01.md`.

// ---------------------------------------------------------------------------
// Station metadata
// ---------------------------------------------------------------------------

pub const STATION: crate::StationMeta = crate::StationMeta {
    name: "three_observers",
    version: "0.1.0",
    formalized: true,
    notes: "One number line under three metrics — archimedean magnitude vs 2-adic/3-adic divisibility (Ostrowski 1916's exhaustive observer list): exact valuation table for 0..64, order-inversion counts between rulers, ultrametric certificates on all triples, product-formula sweep over every fraction with numerator and denominator ≤ 64, ball-geometry contrast (p-adic balls are sublattices), convergence divergence; historical lineage from Plato's cave to Berkovich. Lean-certified in ThreeObserversCertificates — valuation correctness on 1..64, the ultrametric inequality in general form, and the product-formula sweep over all 4096 fractions; experiments 2/5/6 remain Rust checkpoints.",
};

// ---------------------------------------------------------------------------
// Exact arithmetic helpers (self-contained; theta_lift_mechanism has its own)
// ---------------------------------------------------------------------------

/// p-adic valuation v_p(n): the exponent of p in n. Returns None for n = 0
/// (conventionally v_p(0) = +∞ — every power of p divides 0).
fn padic_val(n: i64, p: i64) -> Option<i32> {
    assert!(p >= 2);
    if n == 0 {
        return None;
    }
    let mut m = if n < 0 { -n } else { n };
    let mut v = 0;
    while m % p == 0 {
        v += 1;
        m /= p;
    }
    Some(v)
}

fn gcd(a: i64, b: i64) -> i64 {
    let (mut x, mut y) = (a.abs(), b.abs());
    while y != 0 {
        let t = x % y;
        x = y;
        y = t;
    }
    x.max(1)
}

/// Exact rational, always normalized (den > 0, gcd(num, den) = 1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Frac {
    num: i64,
    den: i64,
}

impl Frac {
    fn new(num: i64, den: i64) -> Frac {
        assert!(den != 0);
        let (mut n, mut d) = if den < 0 { (-num, -den) } else { (num, den) };
        let g = gcd(n, d);
        n /= g;
        d /= g;
        Frac { num: n, den: d }
    }

    fn mul(&self, other: &Frac) -> Frac {
        Frac::new(self.num * other.num, self.den * other.den)
    }

    fn is_one(&self) -> bool {
        self.num == 1 && self.den == 1
    }
}

fn frac_str(f: &Frac) -> String {
    if f.den == 1 {
        format!("{}", f.num)
    } else {
        format!("{}/{}", f.num, f.den)
    }
}

/// Prime factorization of n ≥ 1 as (prime, exponent) pairs.
fn factorize(n: i64) -> Vec<(i64, i32)> {
    assert!(n >= 1);
    let mut out = Vec::new();
    let mut m = n;
    let mut d = 2i64;
    while d * d <= m {
        if m % d == 0 {
            let mut e = 0;
            while m % d == 0 {
                e += 1;
                m /= d;
            }
            out.push((d, e));
        }
        d += 1;
    }
    if m > 1 {
        out.push((m, 1));
    }
    out
}

/// Format p^(−v) exactly as a display string ("1", "1/8", "9").
fn pdist_str(p: i64, v: i32) -> String {
    if v == 0 {
        "1".to_string()
    } else if v > 0 {
        format!("1/{}", p.pow(v as u32))
    } else {
        format!("{}", p.pow((-v) as u32))
    }
}

fn pow_str(p: i64, k: u32) -> String {
    format!("{}", p.pow(k))
}

// ---------------------------------------------------------------------------
// Experiment kernels (pure — tests assert on these, display prints them)
// ---------------------------------------------------------------------------

/// Product-formula factors for x = a/b (a, b ≥ 1): (place label, |x|_v as Frac).
/// Only the archimedean place and primes dividing a or b contribute non-trivially.
fn product_formula_factors(a: i64, b: i64) -> Vec<(String, Frac)> {
    let mut out = vec![("inf".to_string(), Frac::new(a, b))];
    let mut primes: Vec<i64> = factorize(a).into_iter().map(|(p, _)| p).collect();
    for (p, _) in factorize(b) {
        if !primes.contains(&p) {
            primes.push(p);
        }
    }
    for p in primes {
        let v = padic_val(a, p).unwrap() - padic_val(b, p).unwrap();
        let f = if v >= 0 {
            Frac::new(1, p.pow(v as u32))
        } else {
            Frac::new(p.pow((-v) as u32), 1)
        };
        out.push((format!("p={}", p), f));
    }
    out
}

/// Product formula: |x|∞ · ∏ₚ|x|ₚ = 1 for x = a/b, verified in exact arithmetic.
fn product_formula_holds(a: i64, b: i64) -> bool {
    let mut prod = Frac { num: 1, den: 1 };
    for (_, f) in product_formula_factors(a, b) {
        prod = prod.mul(&f);
    }
    prod.is_one()
}

/// Verify the strong (ultrametric) triangle inequality d(x,z) ≤ max(d(x,y), d(y,z))
/// for the p-adic metric on all triples in [lo..=hi]³ with x ≠ z. Equivalent to
/// v_p(x−z) ≥ min(v_p(x−y), v_p(y−z)); cases where a difference is 0 (v_p = ∞)
/// hold with equality and are skipped. Returns (triples_checked, violations).
fn check_ultrametric(lo: i64, hi: i64, p: i64) -> (usize, usize) {
    let mut checked = 0usize;
    let mut viol = 0usize;
    for x in lo..=hi {
        for y in lo..=hi {
            for z in lo..=hi {
                if x == z {
                    continue; // d(x,z) = 0 ≤ anything
                }
                checked += 1;
                let vxz = padic_val(x - z, p).unwrap(); // x ≠ z so nonzero
                let vxy = padic_val(x - y, p); // None means v_p(0) = +∞
                let vyz = padic_val(y - z, p);
                if let (Some(a), Some(b)) = (vxy, vyz) {
                    if vxz < a.min(b) {
                        viol += 1;
                    }
                }
                // When x == y or y == z one side is +∞ and the inequality holds
                // with equality — no violation possible.
            }
        }
    }
    (checked, viol)
}

/// Archimedean triangle-inequality audit on all triples in [lo..=hi]³:
/// the weak inequality |x−z| ≤ |x−y| + |y−z| must hold everywhere; the strong one
/// fails — count both. Returns (triples, weak_violations, strong_violations).
fn check_archimedean_triangles(lo: i64, hi: i64) -> (usize, usize, usize) {
    let mut weak_viol = 0usize;
    let mut strong_viol = 0usize;
    let mut triples = 0usize;
    for x in lo..=hi {
        for y in lo..=hi {
            for z in lo..=hi {
                triples += 1;
                let dxz = (x - z).abs();
                let dxy = (x - y).abs();
                let dyz = (y - z).abs();
                if dxz > dxy + dyz {
                    weak_viol += 1;
                }
                if dxz > dxy.max(dyz) {
                    strong_viol += 1;
                }
            }
        }
    }
    (triples, weak_viol, strong_viol)
}

/// Order relations between pairs a < b in [lo..=hi] as seen from anchor 0.
/// lo must be ≥ 1 (anchor 0 is closest under every observer — excluded).
/// Returns (inversions, ties, examples): inversions = archimedean says a is closer
/// to 0 but the p-adic observer says b is strictly closer; ties = both observers
/// equidistant from 0.
fn count_order_relations(lo: i64, hi: i64, p: i64) -> (usize, usize, Vec<(i64, i64)>) {
    let mut inversions = 0usize;
    let mut ties = 0usize;
    let mut examples = Vec::new();
    for a in lo..=hi {
        for b in (a + 1)..=hi {
            // a < b: archimedean always says a is strictly closer to 0.
            let va = padic_val(a, p);
            let vb = padic_val(b, p);
            if let (Some(va), Some(vb)) = (va, vb) {
                if va < vb {
                    inversions += 1;
                    if examples.len() < 6 {
                        examples.push((a, b));
                    }
                } else if va == vb {
                    ties += 1;
                }
            }
        }
    }
    (inversions, ties, examples)
}

/// Archimedean ball around 0 of rational radius num/den: integers n in [0..=hi]
/// with n ≤ num/den.
fn arch_ball(hi: i64, num: i64, den: i64) -> Vec<i64> {
    (0..=hi)
        .filter(|&n| (n as i128) * (den as i128) <= num as i128)
        .collect()
}

/// p-adic ball around 0 of radius p^(−k): multiples of p^k in [0..=hi]
/// (0 belongs to every ball).
fn p_adic_ball(hi: i64, p: i64, k: u32) -> Vec<i64> {
    let q = p.pow(k);
    (0..=hi).filter(|&n| n % q == 0).collect()
}

/// Convergence contrast rows: (k, y_k = 1 + 2^k, d∞(1, y_k) = 2^k, v₂(y_k − 1) = k).
fn convergence_rows(kmax: u32) -> Vec<(u32, i64, i64, i32)> {
    (0..kmax)
        .map(|k| {
            let y = 1i64 + (1i64 << k);
            (k, y, 1i64 << k, k as i32)
        })
        .collect()
}

fn preview(v: &[i64]) -> String {
    if v.len() <= 5 {
        v.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(", ")
    } else {
        format!(
            "{}, {}, {}, ... , {}, {}",
            v[0],
            v[1],
            v[2],
            v[v.len() - 2],
            v[v.len() - 1]
        )
    }
}

// ---------------------------------------------------------------------------
// Display
// ---------------------------------------------------------------------------

fn exp1_observer_table(hi: i64) {
    println!();
    println!("--- EXP 1: THE OBSERVER TABLE (n = 0..={}) ---", hi);
    println!();
    println!("  n  | d-inf | v2  |  d2   | v3  |  d3");
    println!("-----+-------+-----+-------+-----+------");
    for n in 0..=hi {
        let v2 = padic_val(n, 2);
        let v3 = padic_val(n, 3);
        let (v2s, d2s) = match v2 {
            Some(v) => (format!("{}", v), pdist_str(2, v)),
            None => ("inf".to_string(), "0".to_string()),
        };
        let (v3s, d3s) = match v3 {
            Some(v) => (format!("{}", v), pdist_str(3, v)),
            None => ("inf".to_string(), "0".to_string()),
        };
        println!("{:4} | {:5} | {:3} | {:5} | {:3} | {}", n, n, v2s, d2s, v3s, d3s);
    }
    println!();
    println!("Reading: the archimedean observer sees 32 as the farthest point in range;");
    println!("the 2-adic observer sees it as the closest nonzero point (d2 = 1/32).");
}

fn exp2_order_inversions(hi: i64) {
    println!();
    println!(
        "--- EXP 2: ORDER INVERSIONS FROM ANCHOR 0 (pairs a < b in 1..={}) ---",
        hi
    );
    for p in [2i64, 3] {
        let (inv, ties, examples) = count_order_relations(1, hi, p);
        let total = (hi * (hi - 1) / 2) as usize;
        println!();
        println!("p = {} observer:", p);
        println!(
            "  inversions (archimedean says a closer, p-adic says b closer): {} of {}",
            inv, total
        );
        println!(
            "  ties (both observers equidistant from 0):                    {} of {}",
            ties, total
        );
        println!(
            "  agreements:                                                   {} of {}",
            total - inv - ties,
            total
        );
        let ex: Vec<String> = examples.iter().map(|(a, b)| format!("({}, {})", a, b)).collect();
        println!("  first inversion examples: {}", ex.join(", "));
    }
    println!();
    println!("Reading: an inversion is a pair the two rulers order differently — no number");
    println!("moved; the ruler changed. The counts above are exact over all pairs.");
}

fn exp3_ultrametric_certificates(hi: i64) {
    println!();
    println!(
        "--- EXP 3: TRIANGLE-INEQUALITY CERTIFICATES (all triples in 0..={}) ---",
        hi
    );
    for p in [2i64, 3] {
        let (checked, viol) = check_ultrametric(0, hi, p);
        println!();
        println!("p-adic observer |.-|{} — strong triangle inequality d(x,z) <= max(d(x,y), d(y,z)):", p);
        println!("  triples checked (x != z): {}   violations: {}", checked, viol);
    }
    let (triples, weak_viol, strong_viol) = check_archimedean_triangles(0, hi);
    println!();
    println!("Archimedean observer |.-|inf:");
    println!(
        "  weak inequality d(x,z) <= d(x,y) + d(y,z):   violations {} of {}",
        weak_viol, triples
    );
    println!(
        "  strong inequality (ultrametric):             violations {} of {} — e.g. x=0, y=1, z=2",
        strong_viol, triples
    );
    println!();
    println!("Reading: the p-adic observers obey the STRONG inequality everywhere — every");
    println!("triangle is isosceles, every ball is a sublattice coset. The archimedean");
    println!("observer obeys only the weak one. Same integers; radically different geometry.");
}

fn exp4_product_formula_sweep(hi: i64) {
    println!();
    println!(
        "--- EXP 4: PRODUCT-FORMULA SWEEP (every fraction a/b, 1 <= a,b <= {}) ---",
        hi
    );
    let mut verified = 0usize;
    let mut failed = 0usize;
    for a in 1..=hi {
        for b in 1..=hi {
            if product_formula_holds(a, b) {
                verified += 1;
            } else {
                failed += 1;
            }
        }
    }
    println!(
        "certificates |x|inf * prod_p |x|_p = 1:  {} verified, {} failed",
        verified, failed
    );
    for (a, b) in [(8i64, 9i64), (15, 28)] {
        println!();
        println!("example x = {}/{}:", a, b);
        let factors = product_formula_factors(a, b);
        let parts: Vec<String> = factors
            .iter()
            .map(|(label, f)| format!("|x|{} = {}", label, frac_str(f)))
            .collect();
        println!("  {}", parts.join("  ·  "));
        let mut prod = Frac { num: 1, den: 1 };
        for (_, f) in &factors {
            prod = prod.mul(f);
        }
        println!("  product = {}", frac_str(&prod));
    }
    println!();
    println!("Reading: the observers are not independent. You cannot choose what each one");
    println!("sees — the product formula binds every measurement into a single constraint.");
}

fn exp5_ball_comparison(hi: i64) {
    println!();
    println!("--- EXP 5: BALLS AROUND 0 (members in 0..={}) ---", hi);
    println!();
    println!("Archimedean balls are intervals:");
    for (rn, rd) in [(1i64, 2i64), (1, 1), (2, 1), (4, 1), (8, 1), (16, 1), (32, 1)] {
        let m = arch_ball(hi, rn, rd);
        println!(
            "  r = {:>3} -> {:2} members: {}",
            frac_str(&Frac::new(rn, rd)),
            m.len(),
            preview(&m)
        );
    }
    println!();
    println!("2-adic balls are arithmetic progressions (multiples of 2^k):");
    for k in 1..=6u32 {
        let m = p_adic_ball(hi, 2, k);
        println!(
            "  r = 1/{:>4} -> {:2} members: {}",
            pow_str(2, k),
            m.len(),
            preview(&m)
        );
    }
    println!();
    println!("3-adic balls (multiples of 3^k):");
    for k in 1..=4u32 {
        let m = p_adic_ball(hi, 3, k);
        println!(
            "  r = 1/{:>4} -> {:2} members: {}",
            pow_str(3, k),
            m.len(),
            preview(&m)
        );
    }
    let evens = p_adic_ball(hi, 2, 1).len();
    println!();
    println!(
        "Reading: same radius label 1/2 — the archimedean ball contains only 0; the"
    );
    println!(
        "2-adic ball of the same label contains every even number in range ({} of {}).",
        evens,
        hi + 1
    );
    println!("P-adic 'small' balls are never small: they are sublattices. The archimedean");
    println!("ruler cannot see them as locations — only as divisibility.");
}

fn exp6_convergence_contrast() {
    println!();
    println!("--- EXP 6: ONE SEQUENCE, TWO VERDICTS (y_k = 1 + 2^k) ---");
    println!();
    println!("   k |  y_k  | d-inf(1, y_k) | d2(1, y_k)");
    println!("  ---+-------+---------------+-----------");
    for (k, y, di, v) in convergence_rows(7) {
        println!("{:3} | {:5} | {:13} | {:>9}", k, y, di, pdist_str(2, v));
    }
    println!();
    println!("Reading: under |.-|2 the sequence collapses to 1 (distances 1, 1/2, 1/4, ...");
    println!("tend to 0). Under |.-|inf it escapes to infinity. Same sequence — the");
    println!("observers disagree about whether it converges at all.");
}

fn print_lineage() {
    println!();
    println!("--- HISTORICAL LINEAGE — analogies that have carried these ideas ---");
    println!();
    println!(" 1. Plato's cave (c. 380 BCE) — shadows on the wall as the only observable:");
    println!("    the original 'no mirror, only shadow.' MagnitudeGeometry proved its");
    println!("    convex-geometry version: magnitude does not determine geometry.");
    println!(" 2. Alberti's window (De pictura, 1435), Kepler's camera obscura (1604) —");
    println!("    projection formalized; the observer's position enters the mathematics.");
    println!("    Projection bodies are the modern form: shadows in every direction, and");
    println!("    always centrally symmetric even when the body is not — the shadow adds");
    println!("    a mirror symmetry the object never had.");
    println!(" 3. Klein's Erlangen program (1872) — geometry = invariants of a transformation");
    println!("    group. Metric density is chart-dependent; the cross-ratio survives projection.");
    println!(" 4. Poincare (Science and Hypothesis, 1902) — conventionality of geometry: the");
    println!("    ruler is chosen, not found. Einstein's clocks (1905/1915) — proper time");
    println!("    literally speeds up and slows down with the observer; his point-coincidence");
    println!("    argument keeps only invariant coincidences as physical.");
    println!(" 5. Hensel (c. 1897) -> Ostrowski (1916, Acta Math. 41:271-284) — the exhaustive");
    println!("    observer list: every nontrivial absolute value on Q is |.|inf or some |.|p.");
    println!("    The product formula binds all observers into one constraint (Exp 4).");
    println!(" 6. Minkowski -> Hasse (1920s) — Hasse-Minkowski: a quadratic form over Q");
    println!("    represents 0 iff it does over every Q_p and R. Local shadows determine");
    println!("    global existence: the local-global principle in number-theoretic dress.");
    println!(" 7. Riemann (1859) -> Berry-Keating (SIAM Review 41, 1999) — primes as waves:");
    println!("    the explicit formula makes zeta zeros the frequencies at which pi(x) speeds");
    println!("    up and slows down around Li(x); Berry-Keating speculate the zeros are the");
    println!("    spectrum of H = xp. Montgomery's pair correlation met Dyson's GUE over tea");
    println!("    (early 1970s); Odlyzko confirmed against 8 million zeros near the 10^20-th.");
    println!(" 8. Leibniz's infinitesimals -> Berkeley's 'ghosts of departed quantities'");
    println!("    (The Analyst, 1734) -> Robinson's non-standard analysis (1960s) — structure");
    println!("    hidden between observable coordinates, made rigorous by the transfer");
    println!("    principle. Dedekind cuts and Cantor sequences (1872): the real line as a");
    println!("    shadow of patterns in Q.");
    println!(" 9. Berkovich spaces (1980s), Arakelov arithmetic surfaces (1970s) — the");
    println!("    observer becomes a point of the space: Berkovich points are multiplicative");
    println!("    seminorms extending the base absolute value; Arakelov adds the archimedean");
    println!("    place as a fiber at infinity.");
}

/// Run the Three Observers station.
pub fn show_three_observers_station() {
    println!();
    println!("{}", "=".repeat(63));
    println!("  THREE OBSERVERS — one number line, three rulers");
    println!("{}", "=".repeat(63));
    println!();
    println!("The archimedean observer measures distance by magnitude. The 2-adic and");
    println!("3-adic observers measure by divisibility: two numbers are close p-adically");
    println!("when their difference is divisible by a high power of p. Ostrowski's theorem");
    println!("(1916) says this observer list is exhaustive — every nontrivial absolute");
    println!("value on Q is |.|inf or some |.|p. All arithmetic below is exact; no floats.");

    exp1_observer_table(64);
    exp2_order_inversions(64);
    exp3_ultrametric_certificates(64);
    exp4_product_formula_sweep(64);
    exp5_ball_comparison(64);
    exp6_convergence_contrast();
    print_lineage();

    println!();
    println!("Connection to the theta-lift station: size-versus-divisibility there is this");
    println!("station's two rulers in service of one determinant estimate (D0 = 1/225,");
    println!("v3 = v5 = -2 via padicValRat). This station is that mechanism's prehistory:");
    println!("the same rulers, examined alone.");
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_padic_val_basics() {
        assert_eq!(padic_val(48, 2), Some(4)); // 48 = 16 * 3
        assert_eq!(padic_val(45, 3), Some(2)); // 45 = 9 * 5
        assert_eq!(padic_val(7, 2), Some(0));
        assert_eq!(padic_val(0, 2), None); // v_p(0) = +inf
        assert_eq!(padic_val(-24, 2), Some(3)); // sign irrelevant
        assert_eq!(padic_val(24, 5), Some(0));
    }

    #[test]
    fn test_frac_normalization_and_signs() {
        let f = Frac::new(8, -9);
        assert_eq!((f.num, f.den), (-8, 9)); // sign normalized into numerator
        let g = Frac::new(-6, 4);
        assert_eq!((g.num, g.den), (-3, 2)); // reduced
        assert!(!Frac::new(0, 5).mul(&Frac::new(5, 1)).is_one());
        let prod = Frac::new(8, 9).mul(&Frac::new(9, 8));
        assert!(prod.is_one());
    }

    #[test]
    fn test_product_formula_curated() {
        assert!(product_formula_holds(8, 9)); // (8/9) * (1/8) * 9 = 1
        assert!(product_formula_holds(15, 28)); // (15/28) * 4 * (1/3) * (1/5) * 7 = 1
        assert!(product_formula_holds(64, 27));
        assert!(product_formula_holds(1, 1));
        assert!(product_formula_holds(7, 64)); // primes from BOTH sides contribute
    }

    #[test]
    fn test_product_formula_sweep_small() {
        for a in 1..=16 {
            for b in 1..=16 {
                assert!(
                    product_formula_holds(a, b),
                    "product formula failed for {}/{}",
                    a,
                    b
                );
            }
        }
    }

    #[test]
    fn test_ultrametric_p_adic_zero_violations() {
        for p in [2i64, 3] {
            let (_, viol) = check_ultrametric(0, 16, p);
            assert_eq!(viol, 0, "ultrametric inequality violated for p={}", p);
        }
    }

    #[test]
    fn test_archimedean_triangle_contrast() {
        let (_triples, weak_viol, strong_viol) = check_archimedean_triangles(0, 16);
        assert_eq!(weak_viol, 0, "weak triangle inequality must always hold");
        assert!(strong_viol > 0, "strong inequality must fail somewhere — e.g. (0,1,2)");
    }

    #[test]
    fn test_inversions_hand_counted() {
        // Pairs a < b in 1..=8 with v2(a) < v2(b), hand-counted:
        //   b=2: (1,2)                          -> 1
        //   b=4: (1,4),(2,4),(3,4)              -> 3
        //   b=6: odd a in 1..5 with v2(a)=0     -> 3
        //   b=8: all a in 1..7 have v2 < 3      -> 7
        // Total 14. Ties (equal valuations): {1,3,5,7} C(4,2)=6 plus (2,6) = 7.
        let (inv, ties, examples) = count_order_relations(1, 8, 2);
        assert_eq!(inv, 14);
        assert_eq!(ties, 7);
        assert_eq!(examples.len(), 6); // capped at 6
        assert!(examples.contains(&(1, 2)));
    }

    #[test]
    fn test_balls_around_zero() {
        assert_eq!(arch_ball(8, 1, 2), vec![0]); // no positive integer <= 1/2
        assert_eq!(arch_ball(8, 1, 1), vec![0, 1]);
        assert_eq!(p_adic_ball(8, 2, 1), vec![0, 2, 4, 6, 8]);
        assert_eq!(p_adic_ball(8, 3, 1), vec![0, 3, 6]);
        assert_eq!(p_adic_ball(8, 2, 2), vec![0, 4, 8]);
    }

    #[test]
    fn test_convergence_rows() {
        let rows = convergence_rows(6);
        assert_eq!(rows.len(), 6);
        for (i, row) in rows.iter().enumerate() {
            let (k, y, di, v) = *row;
            assert_eq!(k, i as u32);
            assert_eq!(y, 1 + (1i64 << i));
            assert_eq!(di, 1i64 << i); // d-inf(1, 1+2^k) = 2^k grows
            assert_eq!(v, i as i32); // v2 of the difference; d2 = 2^-k shrinks
        }
    }

    #[test]
    fn test_pdist_and_pow_str() {
        assert_eq!(pdist_str(2, 0), "1");
        assert_eq!(pdist_str(2, 3), "1/8");
        assert_eq!(pdist_str(3, -2), "9");
        assert_eq!(pow_str(3, 4), "81");
    }
}