//! ABC Conjecture — Effective abc (OpenAI Math Family 383, Dec 2026)
//!
//! The paper: "The abc conjecture", OpenAI Math Release, preprint dated
//! December 11, 2026 (released December 12 among 12 manuscripts),
//! github.com/openai/math @ 0a7d702b, `preprints/The-abc-conjecture-December-11-2026/`.
//! Local copy: `papers/abc_conjecture/` (PDF + extracted text + attribution note).
//!
//! # Claims (from the paper's introduction)
//!
//! - **Theorem A (Effective abc).** For every real ε > 0, with N = 1 + ⌈1/ε⌉ and
//!   tow₀(t) = t, tow_{j+1}(t) = 2^tow_j(t): for all coprime positive a + b = c,
//!   `c ≤ max{ tow₆(10¹⁵·N), rad(abc)^(1+ε) }`. In particular `c ≤ K_ε·rad(abc)^(1+ε)`
//!   with K_ε = tow₆(10¹⁵·N); for rational ε the least possible K_ε is computable.
//! - **Theorem B (Moving binary forms).** For every number field K of degree ≤ d,
//!   squarefree binary form F of degree r ≥ 3, and P ∈ ℙ¹(K) off its zero divisor:
//!   `(r − 2 − η)·h(P) ≤ N_K⁽¹⁾(F, P) + C_{d,r,η}·(1 + h(F) + δ_K)`. For F = XY(X+Y)
//!   this gives abc over every fixed number field.
//! - **Theorem C (Uniform heights on curves).** For smooth geometrically integral
//!   C ⊂ ℙᵐ_K of degree N, genus g, reduced boundary D:
//!   `((2g − 2 + #D)/N − η)·h(P) ≤ N_{D,K}⁽¹⁾(P) + O(H + δ_K)` — the Vojta/Faltings
//!   direction (g ≥ 2, D empty ⇒ height bounds).
//! - **Theorem D (Exceptional ranges).** There is an effectively computable absolute
//!   constant C (one may take C = 10¹²) bounding the number of dyadic intervals
//!   [2ʲ, 2ʲ⁺¹) of log c / log 2 that contain a triple with rad(abc) ≤ c^(1−η),
//!   by `exp(exp(exp(C/η)))`. Exceptional intervals are exactly those containing a
//!   triple with c ≥ rad(abc)^(1+ε).
//!
//! Context the paper itself gives: Alpöge announced proofs of abc over number fields
//! using Claude (announcement December 7, 2026; the Lean archive of that date states
//! the results *without proofs*). This work "makes no claims of priority" and was
//! conducted independently of that announcement. The proof is independent of
//! Mochizuki's inter-universal Teichmüller theory (whose Part III Corollary 3.12 is
//! disputed — Scholze–Stix 2018).
//!
//! # Verification status (external, not in this repo)
//!
//! Andrew Sutherland (MIT) independently rebuilt the Family 383 Lean files on
//! December 12, 2026 (<https://math.mit.edu/~drew/abc/>): 1,189 modules / 248,201
//! lines of Lean (v4.34.1, Mathlib d13f23b7). Of the four comparator challenges:
//! ClassicalABC, EffectiveABC, SharpHigherABC pass every check; MinimalFourTermException
//! fails only `lake comparator`'s proof-term identity check ("Const does not match" —
//! an auto-generated typeclass instance differs in size, 7,881 vs 7,688 chars; the
//! statements are identical and the solution passes con-leche, con-ron, and all eight
//! other kernels). All theorems depend only on propext, Classical.choice, Quot.sound —
//! no sorry, no extra axioms. Sutherland's framing: "machine-checked, not yet
//! accepted" — whether the formal statements capture every claim of the manuscript is
//! a separate question kernel checking does not settle. The gym tracks the two layers
//! apart; this station keeps `formalized: false` because no Lean proof lives in *this*
//! repo (same policy as the schanuel station).
//!
//! # Experiments here (all deterministic, std-only)
//!
//! 1. Quality scan of all coprime triples a + b = c with c ≤ limit: top qualities,
//!    dyadic-interval sparsity (empirical shadow of Theorem D), empirical K_ε table.
//! 2. Sharpness families (constructed for this station, verified exactly):
//!    (1, 2^m−1, 2^m) rules out any exponent below 1; (1, 3^(2ʲ)−1, 3^(2ʲ)) has
//!    unbounded c/rad and rules out ε = 0. Sandwich: exponent 1 fails, 1−δ fails,
//!    1+ε is proved with an explicit K_ε.
//! 3. Theorem A's threshold in log space: the tower K_ε made concrete — explicit,
//!    yes; usable, no. The rad^(1+ε) branch and Theorem D carry the content.
//! 4. Consequences: the Frey/Fermat chain upgraded from "finitely many" to an
//!    explicit bound, and squarefree counting (Granville 1998).

use std::collections::BTreeMap;

pub const STATION: crate::StationMeta = crate::StationMeta {
    name: "abc_conjecture",
    version: "0.0.1",
    formalized: false,
    notes: "ABC conjecture claimed proved (OpenAI Math Family 383, Dec 2026): effective threshold c <= max{tow_6(10^15 N), rad(abc)^(1+eps)}; independent Lean rebuild by A. Sutherland (MIT) — 3 of 4 challenges pass all checks",
};

// ---------------------------------------------------------------------------
// Helpers
// ---------------------------------------------------------------------------

/// Smallest-prime-factor sieve: `spf[n]` is the smallest prime factor of n
/// (0 for n < 2). Linear-ish classic sieve, O(n log log n).
fn smallest_prime_factors(limit: usize) -> Vec<u32> {
    let mut spf = vec![0u32; limit + 1];
    for n in 2..=limit {
        if spf[n] == 0 {
            // n is prime: mark all multiples
            let mut m = n;
            while m <= limit {
                if spf[m] == 0 {
                    spf[m] = n as u32;
                }
                m += n;
            }
        }
    }
    spf
}

/// Radical table: `rad[n]` = product of the distinct primes dividing n.
/// Multiplicative recurrence through the SPF table: with p = spf[n], m = n/p,
/// rad[n] = rad[m] if p also divides m, else rad[m] * p.
fn radical_table(spf: &[u32], limit: usize) -> Vec<u64> {
    let mut rad = vec![1u64; limit + 1];
    for n in 2..=limit {
        let p = spf[n] as u64;
        let m = (n / p as usize) as usize;
        rad[n] = if m % (p as usize) == 0 { rad[m] } else { rad[m] * p };
    }
    rad
}

fn gcd_u64(a: u64, b: u64) -> u64 {
    let (mut a, mut b) = (a, b);
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

/// Complete primality by trial division to sqrt — exact for the sizes used here
/// (2^m − 1 with m ≤ 30 needs divisors up to ~2^15).
fn is_prime_u64(n: u64) -> bool {
    if n < 2 {
        return false;
    }
    if n % 2 == 0 {
        return n == 2;
    }
    let mut d = 3u64;
    while d * d <= n {
        if n % d == 0 {
            return false;
        }
        d += 2;
    }
    true
}

/// Modular exponentiation for the v₂ checks (values stay far below u64 overflow:
/// base and modulus are tiny by construction).
fn powmod_u64(mut base: u64, mut exp: u64, mut m: u64) -> u64 {
    if m == 1 {
        return 0;
    }
    let mut result = 1u64;
    base %= m;
    while exp > 0 {
        if exp & 1 == 1 {
            result = result * base % m;
        }
        base = base * base % m;
        exp >>= 1;
    }
    result
}

/// Exact radical of n by trial division (complete factorization for n up to a few
/// times 10^15; the loops are bounded by sqrt(n)). Used for the sharpness families,
/// where exactness matters more than speed.
fn radical_trial(mut n: u64) -> u64 {
    if n <= 1 {
        return 1;
    }
    let mut rad = 1u64;
    if n % 2 == 0 {
        rad = 2;
        while n % 2 == 0 {
            n /= 2;
        }
    }
    let mut d = 3u64;
    while d * d <= n {
        if n % d == 0 {
            rad *= d;
            while n % d == 0 {
                n /= d;
            }
        }
        d += 2;
    }
    if n > 1 {
        rad *= n;
    }
    rad
}

/// Scientific notation for display, e.g. 3.04e16 -> "3.04×10^16".
fn sci(x: f64) -> String {
    if x == 0.0 {
        return "0".to_string();
    }
    let exp = x.abs().log10().floor() as i32;
    let mant = x / 10f64.powi(exp);
    format!("{:.2}×10^{}", mant, exp)
}

// ---------------------------------------------------------------------------
// Experiment 1 — quality scan
// ---------------------------------------------------------------------------

/// One coprime triple a + b = c with its radical. Because a, b, c are pairwise
/// coprime (gcd(a,c) = gcd(a,b) = 1 when a + b = c), rad(abc) = rad(a)·rad(b)·rad(c).
#[derive(Clone, Copy, Debug)]
pub struct AbcTriple {
    pub a: u64,
    pub b: u64,
    pub c: u64,
    pub radical: u64,
}

impl AbcTriple {
    /// Quality q = log c / log rad(abc). The conjecture says limsup q ≤ 1;
    /// individual triples with q > 1 are finite exceptions, not counterexamples.
    pub fn quality(&self) -> f64 {
        (self.c as f64).ln() / (self.radical as f64).ln()
    }
}

/// Per-dyadic-interval statistics for the Theorem D shadow: bucket j holds all
/// triples with floor(log2 c) = j. `exceptional` counts triples with
/// rad(abc) ≤ c^(2/3), i.e. q ≥ 1.5 — the η = 1/3 level of Theorem D.
#[derive(Default, Clone, Copy, Debug)]
pub struct BucketStat {
    pub occupied: u64,
    pub high_quality: u64, // rad < c  (q > 1)
    pub exceptional: u64,  // q ≥ 1.5  (rad ≤ c^(2/3))
}

pub struct ScanReport {
    pub limit: u64,
    pub triples_scanned: u64,
    /// Triples with rad(abc) < c (q > 1), best first, capped at 8.
    pub top: Vec<AbcTriple>,
    pub count_q_gt_1: u64,
    pub buckets: BTreeMap<u32, BucketStat>,
    /// Empirical multiplier max c / rad(abc)^(1+ε) over the scan, for ε ∈ {0.5, 0.1, 0.01}.
    pub empirical_k: Vec<(f64, f64)>,
}

/// Scan every coprime triple a + b = c with c ≤ limit. Enumeration: for each c,
/// a runs over 1..=c/2 with gcd(a, c) = 1 (which forces gcd(a, b) = 1 and covers
/// each unordered pair exactly once). The radical table makes rad(abc) three
/// lookups; logs are computed only for the rare pairs with rad < c.
pub fn abc_quality_scan(limit: u64) -> ScanReport {
    let limit_us = limit as usize;
    let spf = smallest_prime_factors(limit_us);
    let rad_tab = radical_table(&spf, limit_us);

    let mut report = ScanReport {
        limit,
        triples_scanned: 0,
        top: Vec::new(),
        count_q_gt_1: 0,
        buckets: BTreeMap::new(),
        empirical_k: vec![(0.5, 0.0), (0.1, 0.0), (0.01, 0.0)],
    };

    const TOP_K: usize = 8;
    for c in 3..=limit {
        let half = c / 2;
        let rad_c = rad_tab[c as usize];
        let bucket = 31 - (c as u32).leading_zeros(); // floor(log2 c), c ≤ limit < 2³²
        let stat = report.buckets.entry(bucket).or_default();
        for a in 1..=half {
            if gcd_u64(a, c) != 1 {
                continue;
            }
            let b = c - a;
            let radical = rad_tab[a as usize] * rad_tab[b as usize] * rad_c;
            report.triples_scanned += 1;
            stat.occupied += 1;

            if radical >= c {
                continue; // q ≤ 1: no log needed, cannot be exceptional
            }
            // Here rad(abc) < c, i.e. q > 1 — the rare regime abc is about.
            report.count_q_gt_1 += 1;
            stat.high_quality += 1;

            let ln_c = (c as f64).ln();
            let ln_r = (radical as f64).ln();
            let q = ln_c / ln_r;
            if q >= 1.5 {
                stat.exceptional += 1;
            }

            // Empirical K_ε candidates: c / rad^(1+ε) = exp(ln_c − (1+ε)·ln_r).
            for (eps, slot) in [(0.5f64, 0usize), (0.1, 1), (0.01, 2)] {
                let val = ((ln_c - (1.0 + eps) * ln_r).exp()).max(0.0);
                if val > report.empirical_k[slot].1 {
                    report.empirical_k[slot].1 = val;
                }
            }

            // Insert into top-K (kept sorted by quality, descending).
            let t = AbcTriple { a, b, c, radical };
            if report.top.len() < TOP_K {
                report.top.push(t);
                report.top.sort_by(|x, y| y.quality().partial_cmp(&x.quality()).unwrap());
            } else if q > report.top[TOP_K - 1].quality() {
                report.top[TOP_K - 1] = t;
                report.top.sort_by(|x, y| y.quality().partial_cmp(&x.quality()).unwrap());
            }
        }
    }
    report
}

// ---------------------------------------------------------------------------
// Experiment 2 — sharpness families (constructed for this station)
// ---------------------------------------------------------------------------

pub struct MersenneRow {
    pub m: u32,
    pub b: u64,          // 2^m − 1
    pub b_prime: bool,   // exact: trial division to sqrt is complete here
    pub radical_abc: u64, // rad(1 · (2^m−1) · 2^m) = 2 · rad(2^m−1)
    pub quality: f64,
}

/// Family A: (1, 2^m − 1, 2^m). Always rad(abc) ≤ 2c (since rad(n) ≤ n), and the
/// family is unbounded — so any purported bound c ≤ K·rad(abc)^(1−δ) with δ > 0
/// would force m ≤ (log₂K + 1)/δ: bounded. Exponents below 1 are dead on arrival;
/// the "1+" in "1+ε" cannot be lowered.
pub fn mersenne_sharpness_family(m_max: u32) -> Vec<MersenneRow> {
    // m ≥ 2: m = 1 gives the degenerate triple (1, 1, 2) with a = b.
    (2..=m_max)
        .map(|m| {
            let b = (1u64 << m) - 1;
            let rad_b = radical_trial(b);
            MersenneRow {
                m,
                b,
                b_prime: is_prime_u64(b),
                radical_abc: 2 * rad_b,
                quality: (b as f64 + 1.0).ln() / ((2 * rad_b) as f64).ln(),
            }
        })
        .collect()
}

pub struct PowerOfThreeRow {
    pub j: u32,
    pub v2_verified: Option<u32>, // exact v₂(3^(2ʲ)−1) when computable by modpow
    pub ratio_exact: Option<f64>, // c / rad(abc), exact for 2ʲ ≤ 32 (u64 range)
    pub bound: f64,               // guaranteed lower bound 2^(j+1)/3
}

/// Family B: (1, 3^(2ʲ) − 1, 3^(2ʲ)). LTE gives v₂(3^(2ʲ)−1) = j + 2 exactly, so
/// with b = 2^(j+2)·s (s odd): rad(abc) = 6·rad(s) ≤ 6s = 3b/2^(j+1), hence
/// c/rad(abc) > 2^(j+1)/3 → ∞. No constant K survives c ≤ K·rad(abc): the ε = 0
/// version of abc is false, and some ε > 0 is genuinely needed.
pub fn power_of_three_family(j_max: u32, exact_upto: u32) -> Vec<PowerOfThreeRow> {
    (1..=j_max)
        .map(|j| {
            // Exact v₂ via r = 3^(2ʲ) mod 2^(j+3): then v₂(3^(2ʲ)−1) = v₂(r−1),
            // valid because r ≡ 1 (mod 8) and r − 1 < 2^(j+3).
            let modulus = 1u64 << (j + 3);
            let r = powmod_u64(3, 1u64 << j, modulus);
            let v2_verified = if r == 1 {
                None // would contradict LTE; never happens for j ≥ 1
            } else {
                Some((r - 1).trailing_zeros())
            };

            let mut ratio_exact = None;
            if j <= exact_upto {
                // Compute 3^(2ʲ) exactly (fits u64 for 2ʲ ≤ 32: 3^32 ≈ 1.85e15).
                let mut val = 1u64;
                for _ in 0..(1u32 << j) {
                    val = val.checked_mul(3).expect("3^(2ʲ) overflows u64");
                }
                let b = val - 1;
                let s = b >> (j + 2);
                let radical_abc = 6 * radical_trial(s); // rad(1 · b · 3^(2ʲ)) = 2·rad(s)·3
                ratio_exact = Some((val as f64) / (radical_abc as f64));
            }

            PowerOfThreeRow {
                j,
                v2_verified,
                ratio_exact,
                bound: (1u64 << (j + 1)) as f64 / 3.0,
            }
        })
        .collect()
}

// ---------------------------------------------------------------------------
// Experiment 3 — Theorem A's threshold in log space
// ---------------------------------------------------------------------------

pub struct ThresholdRow {
    pub eps: &'static str,
    pub n: u64,          // N = 1 + ⌈1/ε⌉ (exact integer arithmetic)
    pub x: u64,          // X = 10¹⁵ · N
    pub digits_tow1: String, // decimal digits of tow₁(X) = 2^X
}

/// The threshold K_ε = tow₆(10¹⁵·N) made concrete. f64 can hold log₁₀ of the
/// first exponential but nothing past it — which is exactly the point: the bound
/// is computable in principle (that is what "effective" means) and unreachable in
/// practice. The rad^(1+ε) branch, plus Theorem D's finiteness of exceptional
/// dyadic intervals, is where the mathematical content lives.
pub fn theorem_a_thresholds() -> Vec<ThresholdRow> {
    // ε given as exact fractions 1/2, 1/10, 1/100 so N = 1 + ⌈1/ε⌉ is integer-exact.
    let cases: [(&'static str, u64, u64); 3] = [("0.5", 3, 2), ("0.1", 11, 10), ("0.01", 101, 100)];
    cases
        .iter()
        .map(|(eps, n, _)| {
            let x = 10u64.pow(15) * n;
            // digits of 2^X ≈ X·log₁₀2 + 1 (f64 holds X·0.301 comfortably: X ≤ 1.01e17).
            let digits = (x as f64) * std::f64::consts::LOG10_2 + 1.0;
            ThresholdRow {
                eps,
                n: *n,
                x,
                digits_tow1: sci(digits),
            }
        })
        .collect()
}

// ---------------------------------------------------------------------------
// Experiment 4 — consequences
// ---------------------------------------------------------------------------

/// Squarefree counting up to `limit` (Granville 1998: classical abc makes such
/// counts effective; Theorem A's explicitness pushes constants from "effective in
/// principle" to computable). Returns (count, density, 6/π² expectation).
pub fn squarefree_count(limit: u64) -> (u64, f64, f64) {
    let n = limit as usize;
    let mut is_sqfree = vec![true; n + 1];
    let mut p = 2u64;
    while p * p <= limit {
        let sq = p * p;
        let mut m = sq;
        while (m as usize) <= n {
            is_sqfree[m as usize] = false;
            m += sq;
        }
        p += 1; // marking by composites' multiples is harmless (already marked)
    }
    let count = is_sqfree.iter().skip(1).filter(|&&x| x).count() as u64;
    let density = count as f64 / limit as f64;
    let expected = 6.0 / std::f64::consts::PI.powi(2);
    (count, density, expected)
}

// ---------------------------------------------------------------------------
// Station display
// ---------------------------------------------------------------------------

pub fn show_abc_conjecture_station() {
    println!("\n╔══════════════════════════════════════════════════════════╗");
    println!("║  ABC CONJECTURE — EFFECTIVE abc (2026)                    ║");
    println!("╚══════════════════════════════════════════════════════════╝\n");

    // === THE CONJECTURE ===
    println!("─── THE CONJECTURE (Masser–Oesterlé, 1985) ───────────────────────────────");
    println!();
    println!("For coprime positive integers a + b = c, how large can c be given only the");
    println!("primes dividing abc? Write rad(m) for the product of distinct primes of m.");
    println!("The conjecture: for every ε > 0 there is K_ε with");
    println!();
    println!("    c ≤ K_ε · rad(abc)^(1+ε)          (equivalently, limsup log c / log rad ≤ 1)");
    println!();
    println!("Origin: Szpiro's conjecture on elliptic curves via the Frey–Hellegouarch");
    println!("equation y² = x(x−a)(x+b), whose discriminant is 16(abc)² — at each odd");
    println!("prime dividing abc exactly two roots coalesce, so the conductor records");
    println!("each prime once however high its multiplicity in the discriminant. The");
    println!("polynomial model is Mason–Stothers: for f + g = h relatively prime in");
    println!("C[t], max(deg f, deg g, deg h) ≤ #{{roots of fgh}} − 1 — coefficient one.");
    println!();

    // === WHAT WAS KNOWN BEFORE ===
    println!("─── WHAT WAS KNOWN BEFORE DECEMBER 2026 ───────────────────────────────────");
    println!();
    println!("{:<44} {:<14} {}", "Bound / result", "Status", "Source");
    println!("{:<44} {:<14} {}", "--------------------------------------------", "--------------", "------");
    println!("{:<44} {:<14} {}", "log c ≪ rad(abc)^15 (effective)", "ineffective-era", "Stewart–Tijdeman");
    println!("{:<44} {:<14} {}", "log c ≪ r^(1/3) (log r)³", "proved 1991", "Stewart–Yu (linear forms in logs)");
    println!("{:<44} {:<14} {}", "abc ⇒ Mordell's conjecture", "proved 1991", "Elkies (via Belyi maps)");
    println!("{:<44} {:<14} {}", "abc allows counting squarefrees", "proved 1998", "Granville (coeff. 1: Elkies, Langevin)");
    println!("{:<44} {:<14} {}", "subexp. bound for a ≤ c^(1−η)", "proved 2024", "Pasten (Invent. Math. 236)");
    println!("{:<44} {:<14} {}", "log c ≪_ε rad(bc)^ε (omit primes of a)", "preprint", "Pasten–Sepúlveda-Manzo");
    println!("{:<44} {:<14} {}", "log c ≪_ε r^ε (general triples)", "preprint Nov 2026", "Zhang (Nov 20, 2026)");
    println!("{:<44} {:<14} {}", "log log c ≪ (log r)/(log log r)", "preprint Dec 2026", "Pasten (arXiv:2612.02284)");
    println!("{:<44} {:<14} {}", "IUT proof of abc", "DISPUTED", "Mochizuki; Scholze–Stix 2018");
    println!();
    println!("None of these reaches c ≤ K_ε·rad(abc)^(1+ε) with computable K_ε — the gap");
    println!("Theorem A closes. (Paper §1.4 credits Oesterlé's discussion with Masser to");
    println!("1985; the sharper conjecture asks limsup log c / log rad(abc) ≤ 1.)");
    println!();

    // === WHAT THE PREPRINT CLAIMS ===
    println!("─── WHAT THE PREPRINT CLAIMS (Dec 2026, Family 383) ───────────────────────");
    println!();
    println!("Theorem A   Effective abc: c ≤ max{{ tow₆(10¹⁵·N), rad(abc)^(1+ε) }},");
    println!("           N = 1 + ⌈1/ε⌉, tow₀(t)=t, tow_{{j+1}}(t)=2^tow_j(t). For rational");
    println!("           ε the least K_ε is computable.");
    println!("Theorem B   Moving binary forms: (r−2−η)·h(P) ≤ N_K⁽¹⁾(F,P) + C(1+h(F)+δ_K);");
    println!("           F = XY(X+Y) gives abc over every fixed number field.");
    println!("Theorem C   Uniform heights on marked curves: ((2g−2+#D)/N − η)·h(P) ≤ ... —");
    println!("           the Vojta/Faltings direction (g ≥ 2, D empty ⇒ height bounds).");
    println!("Theorem D   Exceptional ranges: at most exp(exp(exp(C/η))) dyadic intervals");
    println!("           [2ʲ, 2ʲ⁺¹) of log c / log 2 contain a triple with rad ≤ c^(1−η);");
    println!("           C = 10¹² works. Exceptional ⇔ contains c ≥ rad(abc)^(1+ε).");
    println!();
    println!("Context: Alpöge announced abc proofs over number fields using Claude on");
    println!("December 7, 2026; that archive's Lean files state results without proofs.");
    println!("This paper makes no priority claims and was conducted independently of it,");
    println!("and independent of Mochizuki's IUT. Proof strategy (§1.6): assume H − (1+ε)R");
    println!("unbounded (H = log c, R = log rad), build long lists of triples at widely");
    println!("separated heights, bound their length via integer matrices + p-adic");
    println!("approximation on the three-marked line.");
    println!();

    // === EXPERIMENT 1 ===
    println!("─── EXPERIMENT 1: QUALITY SCAN (all coprime triples, c ≤ 10,000) ─────────");
    println!();
    let scan = abc_quality_scan(10_000);
    println!(
        "Scanned {} coprime triples a + b = c with c ≤ {}.",
        scan.triples_scanned, scan.limit
    );
    println!(
        "Triples with rad(abc) < c (quality q > 1): {} — these are the finite",
        scan.count_q_gt_1
    );
    println!("exceptions the conjecture permits; its content is asymptotic (limsup q ≤ 1).");
    println!();
    println!("{:<3} {:>21} {:>12} {:>8}", "rk", "(a, b, c)", "rad(abc)", "q");
    println!("{:<3} {:>21} {:>12} {:>8}", "---", "---------------------", "------------", "--------");
    for (i, t) in scan.top.iter().enumerate() {
        println!(
            "{:<3} {:>21} {:>12} {:>8.4}",
            i + 1,
            format!("({}, {}, {})", t.a, t.b, t.c),
            t.radical,
            t.quality()
        );
    }
    println!();
    println!("The canonical example from every exposition — (1, 8, 9), rad = 6,");
    println!("q = log 9 / log 6 ≈ 1.226 — does not even make the top eight here.");
    println!("The extremal regime is power-rich triples: (1, 4374, 4375) with");
    println!("4375 = 5⁴·7, rad(abc) = 210, q ≈ 1.568. Theorem D counts how many");
    println!("dyadic intervals can hold such exceptions at any height — finitely");
    println!("many, explicitly bounded.");
    println!();

    // Theorem D shadow
    let occupied = scan.buckets.values().filter(|s| s.occupied > 0).count();
    let hq_buckets = scan.buckets.values().filter(|s| s.high_quality > 0).count();
    let exc_buckets = scan.buckets.values().filter(|s| s.exceptional > 0).count();
    println!("Theorem D shadow — dyadic intervals [2ʲ, 2ʲ⁺¹) of log₂ c:");
    println!(
        "  occupied intervals: {}   containing a q>1 triple: {}   containing an",
        occupied, hq_buckets
    );
    println!(
        "  exceptional (q ≥ 1.5, the η=1/3 level) triple: {}",
        exc_buckets
    );
    println!("  Theorem D bounds the number of exceptional intervals at every height by");
    println!("  exp(exp(exp(10¹²/η))) — finite and explicit; here it is {}.", exc_buckets);
    println!();

    // Empirical K_ε
    println!("Empirical multiplier K_ε = max c / rad(abc)^(1+ε) over the scan:");
    for (eps, k) in &scan.empirical_k {
        println!("  ε = {:<5} → K_ε ≈ {:.4}", eps, k);
    }
    println!("  Small bounded multipliers (here ≤ 20) are why number theorists expect abc");
    println!("  with far smaller K_ε than the paper's explicit tower — the theorem needs a");
    println!("  safety net that works for ALL triples, not just the best ones.");
    println!();

    // === EXPERIMENT 2 ===
    println!("─── EXPERIMENT 2: SHARPNESS FAMILIES (constructed here, verified exactly) ─");
    println!();
    println!("Family A: (1, 2^m − 1, 2^m). rad(abc) = 2·rad(2^m−1) ≤ 2c always.");
    println!("If c ≤ K·rad^(1−δ) held for every triple, this unbounded family would");
    println!("force m·δ ≤ log₂K + (1−δ): bounded. Contradiction — no exponent below 1");
    println!("works, so the \"1+\" in \"1+ε\" cannot be lowered. Verified for m ≤ 30:");
    println!();
    let fam_a = mersenne_sharpness_family(30);
    println!("{:<4} {:>12} {:>7} {:>12} {:>8} {}", "m", "b=2^m−1", "prime?", "rad(abc)", "q", "rad≤2c");
    println!("{:<4} {:>12} {:>7} {:>12} {:>8} {}", "---", "------------", "-------", "------------", "--------", "------");
    let mut fam_a_ok = true;
    for row in &fam_a {
        let c = (1u64 << row.m);
        let ok = row.radical_abc <= 2 * c;
        fam_a_ok &= ok;
        println!(
            "{:<4} {:>12} {:>7} {:>12} {:>8.4} {}",
            row.m,
            row.b,
            if row.b_prime { "yes" } else { "no" },
            row.radical_abc,
            row.quality,
            if ok { "✓" } else { "✗" }
        );
    }
    println!(
        "All {} rows satisfy rad(abc) ≤ 2c: {}. Mersenne-prime exponents give",
        fam_a.len(),
        if fam_a_ok { "verified" } else { "FAILURE" }
    );
    println!("q → 1 from below; squarefull 2^m−1 (e.g. m=6: 63 = 3²·7) push q just above 1.");
    println!();

    println!("Family B: (1, 3^(2ʲ) − 1, 3^(2ʲ)). LTE: v₂(3^(2ʲ)−1) = j+2 exactly, so with");
    println!("b = 2^(j+2)·s (s odd), rad(abc) = 6·rad(s) ≤ 6s = 3b/2^(j+1), hence");
    println!("c/rad(abc) > 2^(j+1)/3 → ∞. No K survives c ≤ K·rad(abc): ε = 0 is false.");
    println!("v₂ verified by modular exponentiation for j ≤ 16; exact ratios for j ≤ 5:");
    println!();
    let fam_b = power_of_three_family(16, 5);
    println!("{:<3} {:>14} {:>8} {:>12} {:>12}", "j", "v₂(3^(2ʲ)−1)", "= j+2?", "c/rad exact", "bound 2^(j+1)/3");
    println!("{:<3} {:>14} {:>8} {:>12} {:>12}", "---", "--------------", "-------", "------------", "------------");
    let mut fam_b_ok = true;
    for row in &fam_b {
        match row.v2_verified {
            Some(v) => {
                fam_b_ok &= v == row.j + 2;
                println!(
                    "{:<3} {:>14} {:>8} {:>12} {:>12.3}",
                    row.j,
                    v,
                    if v == row.j + 2 { "✓" } else { "✗" },
                    match row.ratio_exact {
                        Some(r) => format!("{:.3}", r),
                        None => "—".to_string(),
                    },
                    row.bound
                );
            }
            None => {
                fam_b_ok = false;
                println!("{:<3} {:>14} {:>8}", row.j, "CONTRADICTION", "✗");
            }
        }
    }
    // Exact integer cross-check of the paper-style bound for j ≤ 5: 3c ≥ 2^(j+1)·rad.
    let mut bound_ok = true;
    for row in fam_b.iter().filter(|r| r.j <= 5) {
        if let Some(ratio) = row.ratio_exact {
            // ratio = c/rad as f64; the exact check is ratio ≥ bound (tolerance for f64).
            bound_ok &= ratio + 1e-9 >= row.bound;
        }
    }
    println!(
        "v₂ = j+2 verified for all j ≤ 16: {}. Exact c/rad meets the bound",
        if fam_b_ok { "yes" } else { "NO" }
    );
    println!("2^(j+1)/3 at every j ≤ 5 (tight when s is squarefree): {}.", if bound_ok { "yes" } else { "NO" });
    println!();
    println!("Sandwich: exponent 1 fails (Family B), every exponent 1−δ fails (Family A),");
    println!("and 1+ε holds with an explicit computable K_ε (Theorem A). The ε > 0 is not");
    println!("ceremony — it is exactly the slack these two families consume.");
    println!();

    // === EXPERIMENT 3 ===
    println!("─── EXPERIMENT 3: THEOREM A'S THRESHOLD IN LOG SPACE ──────────────────────");
    println!();
    println!("K_ε = tow₆(10¹⁵·N), N = 1 + ⌈1/ε⌉. What does that number look like?");
    println!();
    println!("{:<6} {:>5} {:>12} {:>22}", "ε", "N", "X = 10¹⁵·N", "digits of tow₁(X)=2^X");
    println!("{:<6} {:>5} {:>12} {:>22}", "---", "-----", "------------", "----------------------");
    for row in theorem_a_thresholds() {
        println!(
            "{:<6} {:>5} {:>12} {:>22}",
            row.eps,
            row.n,
            sci(row.x as f64),
            row.digits_tow1
        );
    }
    println!();
    println!("The first exponential alone already has ~10^16 decimal digits; six");
    println!("exponentiations up, K_ε exceeds the atom count of the observable universe");
    println!("(~10⁸⁰) by a factor of 10^(3×10^16). \"Effective\" here means computable in");
    println!("principle — for rational ε even the least K_ε is computable — not usable in");
    println!("practice. The working content is the other branch: below the threshold");
    println!("c ≤ rad(abc)^(1+ε), and Theorem D's finiteness of exceptional dyadic");
    println!("intervals beyond it.");
    println!();

    // === EXPERIMENT 4 ===
    println!("─── EXPERIMENT 4: CONSEQUENCES ────────────────────────────────────────────");
    println!();
    println!("Fermat chain, upgraded. A hypothetical coprime solution aⁿ + bⁿ = cⁿ gives");
    println!("the abc triple (aⁿ, bⁿ, cⁿ) with rad(abc) ≤ abc < c³, so Theorem A yields");
    println!();
    println!("    cⁿ ≤ K_ε·c^(3(1+ε))   ⇒   c^(n−3−3ε) ≤ K_ε.");
    println!();
    println!("For n ≥ 4 and ε < 1/3 this bounds c explicitly: at n=4, ε=0.1,");
    println!("c ≤ K_ε^(1/0.7) ≈ K_ε^1.43 — a tower raised to a power, but a BOUND.");
    println!("Classical (non-effective) abc gives only \"finitely many solutions per n\";");
    println!("Theorem A upgrades Frey-style arguments to computable constants. Wiles");
    println!("(1995) supplied the missing piece for emptiness. At n=3 the exponent");
    println!("n−3−3ε is negative — this chain gives nothing, which is why Euler's n=3");
    println!("case and the full Frey-curve argument remain essential.");
    println!();
    let (sq_count, sq_density, sq_expected) = squarefree_count(1_000_000);
    println!(
        "Squarefree counting (Granville 1998): {} of 10⁶ are squarefree,",
        sq_count
    );
    println!(
        "density {:.6} vs 6/π² = {:.6} (error {:.2e}). Classical abc makes such counts",
        sq_density,
        sq_expected,
        (sq_density - sq_expected).abs()
    );
    println!("effective with power-saving error; an explicit K_ε pushes the constants");
    println!("from \"effective in principle\" to computable.");
    println!();

    // === VERIFICATION STATUS ===
    println!("─── VERIFICATION STATUS (external — Sutherland, MIT, Dec 12 2026) ─────────");
    println!();
    println!("Independent rebuild of the Family 383 Lean files: 1,189 modules /");
    println!("248,201 lines (Lean v4.34.1, Mathlib d13f23b7). Four comparator challenges:");
    println!();
    println!("{:<26} {:<44}", "Challenge", "Result");
    println!("{:<26} {:<44}", "-------------------------", "------------------------------------------");
    println!("{:<26} {:<44}", "ClassicalABC", "every check passes");
    println!("{:<26} {:<44}", "EffectiveABC", "every check passes");
    println!("{:<26} {:<44}", "SharpHigherABC", "every check passes");
    println!("{:<26} {:<44}", "MinimalFourTermException", "lake comparator: proof-term mismatch");
    println!();
    println!("The one failure is packaging, not mathematics: an auto-generated typeclass");
    println!("instance differs in size (7,881 vs 7,688 chars), the statements are identical,");
    println!("and the solution passes con-leche, con-ron, and all eight other kernels.");
    println!("All theorems depend only on propext, Classical.choice, Quot.sound — no");
    println!("sorry, no extra axioms. Sutherland's framing: \"machine-checked, not yet");
    println!("accepted\" — kernel checking does not settle whether the formal statements");
    println!("capture every claim of the manuscript. This station keeps formalized: false");
    println!("because no Lean proof lives in this repo (same policy as schanuel).");
    println!();

    // === TIMELINE ===
    println!("─── TIMELINE ──────────────────────────────────────────────────────────────");
    println!();
    println!("1985   Masser–Oesterlé ask the question (from Szpiro's conjecture)");
    println!("1986   Frey curve links abc to Fermat");
    println!("1991   Elkies: abc ⇒ Mordell;  Stewart–Yu: log c ≪ r^(1/3)(log r)³");
    println!("1998   Granville: abc allows counting squarefrees");
    println!("2018   Scholze–Stix \"Why abc is still a conjecture\" (IUT dispute)");
    println!("2024   Pasten: subexponential bound for a ≤ c^(1−η)");
    println!("Nov 2026  Zhang: log c ≪_ε r^ε for general triples");
    println!("Dec 7    Alpöge announces abc proofs using Claude (Lean: statements only)");
    println!("Dec 11   This preprint dated (OpenAI Math release, Family 383)");
    println!("Dec 12   Sutherland's independent rebuild: 3/4 challenges fully pass");
    println!();

    // === GYM CONNECTIONS ===
    println!("─── GYM CONNECTIONS ───────────────────────────────────────────────────────");
    println!();
    println!("Same December 2026 OpenAI release as the schanuel station (Family 382),");
    println!("the ω ≤ 9/4 matmul result (Family 107), and VP ≠ VNP (p_vs_np). Where");
    println!("schanuel is about transcendence of constants, abc is about the arithmetic");
    println!("of integers' prime supports — and both arrive with the same verification");
    println!("posture: machine-checked Lean, human acceptance pending.");
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn radical_table_matches_trial_division() {
        let limit = 300usize;
        let spf = smallest_prime_factors(limit);
        let rad_tab = radical_table(&spf, limit);
        for n in 1..=limit {
            assert_eq!(rad_tab[n], radical_trial(n as u64), "rad mismatch at {}", n);
        }
    }

    #[test]
    fn scan_finds_the_canonical_triple() {
        let report = abc_quality_scan(64);
        let found = report
            .top
            .iter()
            .any(|t| t.a == 1 && t.b == 8 && t.c == 9 && t.radical == 6);
        assert!(found, "(1, 8, 9) with rad 6 must appear in top qualities");
        let nine = report.top.iter().find(|t| t.c == 9).unwrap();
        let expected_q = (9f64).ln() / (6f64).ln();
        assert!((nine.quality() - expected_q).abs() < 1e-9);
    }

    #[test]
    fn scan_counts_are_consistent() {
        let report = abc_quality_scan(500);
        // Every top triple really has rad < c and q > 1.
        for t in &report.top {
            assert!(t.radical < t.c);
            assert!(t.quality() > 1.0);
            assert_eq!(gcd_u64(t.a, t.b), 1);
            assert_eq!(t.a + t.b, t.c);
        }
        assert!(report.count_q_gt_1 >= report.top.len() as u64);
        // Buckets only exist for occupied dyadic intervals.
        for (_, s) in &report.buckets {
            assert!(s.occupied > 0);
            assert!(s.exceptional <= s.high_quality);
            assert!(s.high_quality <= s.occupied);
        }
    }

    #[test]
    fn mersenne_family_bound_holds() {
        let rows = mersenne_sharpness_family(26);
        for row in &rows {
            let c = 1u64 << row.m;
            // rad(abc) = 2·rad(2^m−1) ≤ 2(2^m−1) < 2c — exact check.
            assert!(row.radical_abc <= 2 * c, "m={} violates rad ≤ 2c", row.m);
            // rad(n) ≤ n always, so rad(abc) = 2·rad(b) ≤ 2b < 2c.
            assert!(row.radical_abc <= 2 * row.b, "m={} radical exceeds b", row.m);
        }
        // Known Mersenne primes among m ≤ 26: 2, 3, 5, 7, 13, 17, 19, plus m=1? (2^1−1=1, not prime)
        let primes: Vec<u32> = rows.iter().filter(|r| r.b_prime).map(|r| r.m).collect();
        assert_eq!(primes, vec![2, 3, 5, 7, 13, 17, 19]);
    }

    #[test]
    fn power_of_three_v2_is_exact() {
        let rows = power_of_three_family(14, 0);
        for row in &rows {
            assert_eq!(row.v2_verified, Some(row.j + 2), "LTE fails at j={}", row.j);
        }
    }

    #[test]
    fn power_of_three_ratio_meets_bound() {
        let rows = power_of_three_family(5, 5);
        for row in &rows {
            let ratio = row.ratio_exact.expect("exact ratio for j ≤ 5");
            // c/rad ≥ 2^(j+1)/3 — the paper-style bound, verified exactly.
            assert!(ratio + 1e-9 >= row.bound, "j={} ratio {} < bound {}", row.j, ratio, row.bound);
        }
        // j=1 is (1, 8, 9): c/rad = 9/6 = 1.5, bound 4/3 ≈ 1.333.
        let j1 = rows.iter().find(|r| r.j == 1).unwrap();
        assert!((j1.ratio_exact.unwrap() - 1.5).abs() < 1e-9);
    }

    #[test]
    fn thresholds_are_integer_exact() {
        let rows = theorem_a_thresholds();
        // N = 1 + ⌈1/ε⌉ for ε = 1/2, 1/10, 1/100.
        let ns: Vec<u64> = rows.iter().map(|r| r.n).collect();
        assert_eq!(ns, vec![3, 11, 101]);
        for row in &rows {
            assert_eq!(row.x, 10u64.pow(15) * row.n);
            // digits of 2^X must be positive and finite.
            assert!(row.digits_tow1.contains('×'));
        }
    }

    #[test]
    fn squarefree_density_converges() {
        let (count, density, expected) = squarefree_count(100_000);
        assert!(count > 60_000 && count < 62_000, "count {} out of range", count);
        assert!((density - expected).abs() < 1e-3, "density {} vs {}", density, expected);
    }

    #[test]
    fn empirical_k_is_modest() {
        let report = abc_quality_scan(1_000);
        // For ε = 0.5 no triple in this range should need a multiplier above ~2.
        let (eps_half, k_half) = report.empirical_k[0];
        assert_eq!(eps_half, 0.5);
        assert!(k_half < 2.0, "empirical K_0.5 = {} unexpectedly large", k_half);
    }
}