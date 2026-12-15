//! # Integer Multiplication on Tapes — the logarithmic exponent
//!
//! Two OpenAI papers from late 2026 changed the tape-model landscape for
//! integer multiplication, and both landed weeks after this repo's
//! `matmul_exponent` station covered the matrix-multiply sibling result.
//! This station implements the measured ladder, the theoretical curves, and
//! — the question the station was built for — whether faster classical
//! multiplication changes Shor's calculus. It does not, measurably.
//!
//! ## The results (verified against primary sources, 2026-12-15)
//!
//! **Paper 01** — OpenAI, "Integer multiplication below n log n", Sept 23 2026
//! (`papers/int_mult_tapes/01-integer-multiplication-below-n-log-n.pdf`):
//! A fixed finite-alphabet multitape Turing machine multiplies exactly in
//! `TA(n) = O(n·(lg n)^(1−κ))` worst-case time, `κ = 2^−182`. This refutes
//! the Schönhage–Strassen conjecture that `n log n` was optimal for exact
//! multiplication machines in this model. The paper's own note: the constants
//! are "extremely large... intended to establish bit complexity upper bounds".
//! Built on Harvey–van der Hoeven's Gaussian resampling — whose `O(n log n)`
//! is **unit-cost RAM**, a different model from fixed-alphabet tapes.
//!
//! **Paper 02** — OpenAI, "The logarithmic exponent of integer multiplication
//! on tapes", Nov 24 2026 (`papers/int_mult_tapes/02-...pdf`):
//! - **Theorem 1.1**: a single deterministic multitape TM computes the full
//!   product of two n-bit integers in worst-case time `n(1+log n)^(1/2+o(1))`,
//!   visiting O(n) tape cells. Model: fixed program/alphabet/tapes across all
//!   lengths; one-dimensional tapes, one head per tape, heads move ≤ 1 cell
//!   per step; binary high-bit-first with delimiter; full 2n-bit product;
//!   log = base 2.
//! - **Theorem 1.2**: under variable-count Weak ETH — "for no fixed 0 < δ < 1
//!   can a deterministic algorithm decide 3-SAT on v variables in time
//!   2^O(v^(1−δ)) times a polynomial in the input length" (the paper's own
//!   example: a runtime of `2^O(v/log v)` is *consistent* with this) — every
//!   exact deterministic multitape multiplier requires ≥ c·n√(log n) steps on
//!   some pair of n-bit operands, for each n ≥ n₀.
//! - **Open**: "Whether O(n√log n) time is attainable remains open" — the gap
//!   is the o(1)/ε slack in Theorem 1.1's exponent, not a different bound.
//!   (pdftotext corrupts the √ away; verified against the LaTeX source.)
//! - Corollaries: division and integer square root get the same bounds (one
//!   division or three integer square roots recovers the product after
//!   padding); transposition gets the same upper bound and a conditional
//!   Ω(n√log n) on a 2^(−ρn) fraction of inputs, ρ < 1 − 1/√2.
//! - Upstream Lean development: openai/math repo, `lean/docs/109.md`.
//!   Companion paper: "The logarithmic exponent of finite Fourier transforms"
//!   (same day), which the upper bound's short transforms come from.
//!
//! ## Why this does not move Shor's calculus (Experiment 3 measures it)
//!
//! Shor's advantage is structural — period-finding via quantum Fourier
//! transform versus number-field arithmetic — and lives at the level of
//! complexity *classes* (polynomial vs subexponential). A polylog factor on
//! the classical side moves a ~10^25-operation gap by ~3×. GNFS does not even
//! run in the model these theorems constrain: its cost is dominated by
//! sieving and GF(2) linear algebra on word-RAM, not by big-integer
//! multiplication asymptotics. The `crypto_economics` station's gap structure
//! (poly vs L[1/3] vs exp) is untouched.

use std::collections::BTreeMap;

pub const STATION: crate::StationMeta = crate::StationMeta {
    name: "tape_multiplication",
    version: "0.0.1",
    formalized: false,
    notes: "OpenAI tape multiplication (Sept+Nov 2026): n(1+log n)^(1/2+o(1)) upper bound + conditional Omega(n sqrt log n) under variable-count Weak ETH; measured schoolbook/Karatsuba ladder; why polylog gains do not move the Shor/GNFS gap",
};

// ---------------------------------------------------------------------------
// Deterministic PRNG — reproducible op counts across runs and machines.
// ---------------------------------------------------------------------------

struct Splitmix64(u64);

impl Splitmix64 {
    fn new(seed: u64) -> Self {
        Self(seed)
    }

    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    /// n random limbs with the top bit of the top limb set, so every operand
    /// has full bit-length (no accidental shrinkage from leading zeros).
    fn random_limbs(&mut self, n: usize) -> Vec<u64> {
        let mut v: Vec<u64> = (0..n).map(|_| self.next_u64()).collect();
        if let Some(top) = v.last_mut() {
            *top |= 1 << 63;
        }
        v
    }

    fn random_u128(&mut self) -> u128 {
        ((self.next_u64() as u128) << 64) | self.next_u64() as u128
    }
}

// ---------------------------------------------------------------------------
// Bignum primitives — little-endian u64 limbs, u128 intermediates.
//
// Op-count semantics (used by Experiments 1 and its tests): one limb-level
// arithmetic step — a multiply-accumulate with carry chain, an add/sub limb
// step, or a shift-add limb step. A proxy for the tape model's head-movement
// accounting, NOT wall-clock FLOPs.
// ---------------------------------------------------------------------------

fn trim_limbs(v: &mut Vec<u64>) {
    while v.len() > 1 && *v.last().unwrap() == 0 {
        v.pop();
    }
}

fn add_limbs(a: &[u64], b: &[u64], ops: &mut u64) -> Vec<u64> {
    let n = a.len().max(b.len());
    let mut out = vec![0u64; n + 1];
    let mut carry = 0u64;
    for i in 0..n {
        *ops += 1;
        let x = a.get(i).copied().unwrap_or(0) as u128;
        let y = b.get(i).copied().unwrap_or(0) as u128;
        // x + y + carry < 2^65 — fits u128 with room.
        let s = x + y + carry as u128;
        out[i] = s as u64;
        carry = (s >> 64) as u64;
    }
    out[n] = carry;
    trim_limbs(&mut out);
    out
}

/// Precondition: `a >= b` as limb-encoded values (holds at every call site:
/// the Karatsuba middle term is mathematically a0·b1 + a1·b0 ≥ 0).
fn sub_limbs(a: &[u64], b: &[u64], ops: &mut u64) -> Vec<u64> {
    let mut out = vec![0u64; a.len()];
    let mut borrow = 0u64;
    for i in 0..a.len() {
        *ops += 1;
        let x = a[i] as u128;
        let y = b.get(i).copied().unwrap_or(0) as u128 + borrow as u128;
        if x >= y {
            out[i] = (x - y) as u64;
            borrow = 0;
        } else {
            // x + 2^64 − y < 2^65 — fits u128.
            out[i] = (x + (1u128 << 64) - y) as u64;
            borrow = 1;
        }
    }
    debug_assert_eq!(borrow, 0, "sub_limbs precondition violated: a < b");
    trim_limbs(&mut out);
    out
}

/// Classical schoolbook multiplication with a carry-chained inner loop.
///
/// Overflow proof for the u128 accumulator `cur`:
///   out[i+j] ≤ 2^64−1,  a[i]·b[j] ≤ (2^64−1)² = 2^128 − 2^65 + 1,
///   carry ≤ 2^64−1  ⟹  cur ≤ 2^128 − 1 — fits u128 exactly.
/// Induction: carry_out = cur >> 64 < 2^64, so the bound is self-maintaining.
fn schoolbook(a: &[u64], b: &[u64]) -> (Vec<u64>, u64) {
    let la = a.len();
    let lb = b.len();
    if la == 0 || lb == 0 {
        return (vec![0], 0);
    }
    let mut ops = 0u64;
    // +1 limb of headroom so the carry chain can never run off the end.
    let mut out = vec![0u64; la + lb + 1];
    for i in 0..la {
        let ai = a[i] as u128;
        let mut carry = 0u128;
        for j in 0..lb {
            ops += 1; // one limb multiply-accumulate (with carry chain)
            let cur = out[i + j] as u128 + ai * (b[j] as u128) + carry;
            out[i + j] = cur as u64;
            carry = cur >> 64;
        }
        let mut k = i + lb;
        while carry != 0 {
            ops += 1;
            let cur = out[k] as u128 + carry;
            out[k] = cur as u64;
            carry = cur >> 64;
            k += 1;
        }
    }
    trim_limbs(&mut out);
    (out, ops)
}

/// Karatsuba base case: at or below this many limbs, fall back to schoolbook.
const KARATSUBA_BASE_LIMBS: usize = 8;

/// Karatsuba divide-and-conquer: ab = z0 + (z0 + z2 + mid)·B^half ... recombined
/// as z0 + mid·B^half + z2·B^{2·half} with mid = (a0+a1)(b0+b1) − z0 − z2.
/// Three recursive halves instead of four; the adds/subs are O(n) per level,
/// giving T(n) = 3T(n/2) + O(n) = Θ(n^log2(3)) above the base case.
fn karatsuba(a: &[u64], b: &[u64], ops: &mut u64) -> Vec<u64> {
    let n = a.len().max(b.len());
    if n <= KARATSUBA_BASE_LIMBS {
        let (p, o) = schoolbook(a, b);
        *ops += o;
        return p;
    }
    let half = n.div_ceil(2);
    let a0: Vec<u64> = a.iter().take(half).copied().collect();
    let a1: Vec<u64> = a.iter().skip(half).copied().collect();
    let b0: Vec<u64> = b.iter().take(half).copied().collect();
    let b1: Vec<u64> = b.iter().skip(half).copied().collect();

    let sa = add_limbs(&a0, &a1, ops);
    let sb = add_limbs(&b0, &b1, ops);

    let z0 = karatsuba(&a0, &b0, ops);
    let z2 = karatsuba(&a1, &b1, ops);
    let zm = karatsuba(&sa, &sb, ops);

    // mid = zm − z0 − z2 = a0·b1 + a1·b0 ≥ 0 (precondition for sub_limbs holds:
    // zm ≥ z0 and zm − z0 ≥ z2 as values, and trimmed limbs are canonical).
    let t = sub_limbs(&zm, &z0, ops);
    let mid = sub_limbs(&t, &z2, ops);

    // result = z0 + mid·B^half + z2·B^{2·half}, B = 2^64.
    let mut out = vec![0u64; 2 * n + 2];
    add_shifted(&mut out, &z0, 0, ops);
    add_shifted(&mut out, &mid, half, ops);
    add_shifted(&mut out, &z2, 2 * half, ops);
    trim_limbs(&mut out);
    out
}

/// dst += src · B^shift, with carry chain. Resizes defensively (the math never
/// needs it at the call sites; the slack is insurance against off-by-ones).
fn add_shifted(dst: &mut Vec<u64>, src: &[u64], shift: usize, ops: &mut u64) {
    let need = shift + src.len() + 1;
    if dst.len() < need {
        dst.resize(need, 0);
    }
    let mut carry = 0u128;
    for i in 0..src.len() {
        *ops += 1;
        // dst + src + carry < 2^65 — fits u128.
        let cur = dst[shift + i] as u128 + src[i] as u128 + carry;
        dst[shift + i] = cur as u64;
        carry = cur >> 64;
    }
    let mut k = shift + src.len();
    while carry != 0 {
        *ops += 1;
        if k >= dst.len() {
            dst.resize(k + 1, 0);
        }
        let cur = dst[k] as u128 + carry;
        dst[k] = cur as u64;
        carry = cur >> 64;
        k += 1;
    }
}

// ---------------------------------------------------------------------------
// Experiment 1 — the measured ladder.
// ---------------------------------------------------------------------------

/// Deterministic measurement data: (limbs, schoolbook ops, karatsuba ops) for
/// each size in LADDER_SIZES. Shared by the experiment and the tests.
fn measured_ladder_data() -> Vec<(usize, u64, u64)> {
    let mut rng = Splitmix64::new(0x0A11_E7E5);
    LADDER_SIZES
        .iter()
        .map(|&limbs| {
            let a = rng.random_limbs(limbs);
            let b = rng.random_limbs(limbs);
            let (sb, ops_sb) = schoolbook(&a, &b);
            let mut ops_kar = 0;
            let kar = karatsuba(&a, &b, &mut ops_kar);
            debug_assert_eq!(sb, kar, "karatsuba disagrees with schoolbook");
            (limbs, ops_sb, ops_kar)
        })
        .collect()
}

const LADDER_SIZES: &[usize] = &[8, 16, 32, 64, 128];

fn fmt_exp(v: f64) -> String {
    if v.is_nan() {
        "—".to_string()
    } else {
        format!("{:.3}", v)
    }
}

fn exp_measured_ladder() {
    println!("\n--- EXPERIMENT 1: THE MEASURED LADDER (limb ops, deterministic) ---");
    println!("Op = limb-level arithmetic step (multiply-accumulate / add / shift-add).");
    println!("A proxy for the tape model's head-movement accounting — not wall-clock FLOPs.\n");
    println!(
        "{:>6} {:>7} {:>14} {:>14} {:>8} {:>9} {:>9}",
        "bits", "limbs", "schoolbook", "karatsuba", "K/S ratio", "α (SB)", "α (K)"
    );
    let data = measured_ladder_data();
    let mut prev: Option<(usize, f64, f64)> = None; // (limbs, log ops_sb, log ops_kar)
    for &(limbs, ops_sb, ops_kar) in &data {
        let (a_sb, a_kar) = match prev {
            Some((p_limbs, p_sb, p_kar)) => {
                let d = ((limbs as f64) / (p_limbs as f64)).ln();
                (
                    ((ops_sb as f64) / (p_sb as f64)).ln() / d,
                    ((ops_kar as f64) / (p_kar as f64)).ln() / d,
                )
            }
            None => (f64::NAN, f64::NAN),
        };
        prev = Some((limbs, ops_sb as f64, ops_kar as f64));
        println!(
            "{:>6} {:>7} {:>14} {:>14} {:>8.2} {:>9} {:>9}",
            limbs * 64,
            limbs,
            ops_sb,
            ops_kar,
            ops_kar as f64 / ops_sb as f64,
            fmt_exp(a_sb),
            fmt_exp(a_kar),
        );
    }
    println!("\nSchoolbook local exponent → 2 (quadratic). Karatsuba approaches log2(3) ≈ 1.585");
    println!(
        "only above the {}-limb base case; at or below it, both columns are schoolbook.",
        KARATSUBA_BASE_LIMBS
    );
    println!("Note the K/S ratio: in this limb-op accounting Karatsuba only pays off");
    println!("above ~100 limbs — its O(n) recombination adds are real head movement on");
    println!("a tape, and the tape model charges for every cell touched.");
}

// ---------------------------------------------------------------------------
// Experiment 2 — the theoretical ladder and the κ computation.
// ---------------------------------------------------------------------------

fn lg(n: f64) -> f64 {
    n.log2()
}

/// κ from paper 01's Theorem: time O(n·(lg n)^(1−κ)), κ = 2^−182 ≈ 1.65e−55.
/// Note: `1.0 - kappa() == 1.0` exactly in f64 — the improvement is below double
/// precision at every size a physical machine will reach. That is the point.
fn kappa() -> f64 {
    2f64.powi(-182)
}

fn curve_schoolbook(n: f64) -> f64 {
    n * n
}

fn curve_karatsuba(n: f64) -> f64 {
    n.powf(3.0f64.log2())
}

fn curve_ss(n: f64) -> f64 {
    n * lg(n) * lg(lg(n))
}

/// Harvey–van der Hoeven O(n log n) — unit-cost RAM model, NOT tapes.
fn curve_hvd_ram(n: f64) -> f64 {
    n * lg(n)
}

/// Paper 01 (September): n·(lg n)^(1−κ) on fixed-alphabet tapes.
fn curve_openai_sept(n: f64) -> f64 {
    n * lg(n).powf(1.0 - kappa())
}

/// Paper 02 (November): n·(1+log n)^(1/2+o(1)) on fixed-alphabet tapes.
fn curve_openai_nov(n: f64) -> f64 {
    n * (1.0 + lg(n)).sqrt()
}

fn exp_theoretical_ladder() {
    println!("\n--- EXPERIMENT 2: THE THEORETICAL LADDER AT n = 2^20 BITS ---");
    println!("Asymptotic shapes only — cross-model rows are NOT machine-speed claims.\n");
    let n = 2f64.powi(20);
    let rows: [(&str, &str, &str, f64); 6] = [
        ("schoolbook", "—", "any", curve_schoolbook(n)),
        ("Karatsuba", "1960", "any", curve_karatsuba(n)),
        ("Schönhage–Strassen", "1971", "FFT convolution", curve_ss(n)),
        (
            "Harvey–van der Hoeven",
            "2019",
            "unit-cost RAM",
            curve_hvd_ram(n),
        ),
        (
            "OpenAI September",
            "2026",
            "tapes (= n lg n in f64)",
            curve_openai_sept(n),
        ),
        (
            "OpenAI November",
            "2026",
            "fixed-alphabet tapes",
            curve_openai_nov(n),
        ),
    ];
    println!(
        "{:>22} {:>5} {:>24} {:>12}",
        "algorithm", "year", "model", "log10 ops"
    );
    for (name, year, model, val) in rows {
        println!(
            "{:>22} {:>5} {:>24} {:>12.2}",
            name,
            year,
            model,
            val.log10()
        );
    }

    println!("\nThe September gain over plain n·lg n is exactly (lg n)^−κ = exp(−κ·ln lg n):");
    for &bits in &[20usize, 1000] {
        let deficit = kappa() * (bits as f64).ln(); // κ·ln(lg n), lg n = bits
        println!(
            "  n = 2^{} bits:  ratio to n·lg n = 1 − {:.1e}   (one part in {:.0e})",
            bits,
            deficit,
            1.0 / deficit
        );
    }
    println!("In f64, 1.0 − κ == 1.0 exactly: the September improvement is below double");
    println!("precision at every size a physical machine will reach. Paper 01's own note:");
    println!(
        "constants are \"extremely large... intended to establish bit complexity upper bounds\"."
    );

    println!(
        "\nThe November bound is different in kind: (1+lg n)^½ ≈ √21 ≈ 4.6 at n = 2^20 bits —"
    );
    println!("a real factor, not a hair. It lands on the conditionally optimal exponent");
    println!("(Experiment 5), and the paper leaves one step open: whether the exact");
    println!("O(n√log n) — no ε slack — is attainable.");
}

// ---------------------------------------------------------------------------
// Experiment 3 — Shor's calculus.
// ---------------------------------------------------------------------------

/// L_N[α, c] in log space; same convention as the fixed `crypto_economics`
/// station: the input is ln N (the log of the modulus), not N itself.
/// Returns ln of the cost:  c · (ln N)^α · (ln ln N)^(1−α).
fn l_function_log(ln_x: f64, alpha: f64, c: f64) -> f64 {
    c * ln_x.powf(alpha) * ln_x.ln().powf(1.0 - alpha)
}

const GNFS_ALPHA: f64 = 1.0 / 3.0;
/// GNFS constant c = (64/9)^(1/3) ≈ 1.923.
fn gnfs_c() -> f64 {
    f64::cbrt(64.0 / 9.0)
}

/// Bisect for the GNFS exponent α whose L-cost equals `target_ln` at modulus log
/// `ln_x`. l_function_log is strictly increasing in α (d/dα of the exponent =
/// ln(ln N) − ln(ln ln N) > 0), so bisection is well-founded.
fn alpha_star_bisect(ln_x: f64, target_ln: f64) -> f64 {
    let mut lo = 0.0f64;
    let mut hi = GNFS_ALPHA;
    debug_assert!(l_function_log(ln_x, lo, gnfs_c()) < target_ln);
    debug_assert!(l_function_log(ln_x, hi, gnfs_c()) > target_ln);
    for _ in 0..200 {
        let mid = 0.5 * (lo + hi);
        if l_function_log(ln_x, mid, gnfs_c()) < target_ln {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    0.5 * (lo + hi)
}

fn exp_shor_calculus() {
    println!("\n--- EXPERIMENT 3: DOES THIS MOVE SHOR'S CALCULUS? ---");
    println!("Shor's advantage is structural — period-finding via quantum Fourier transform");
    println!("versus number-field arithmetic. This measures what the ENTIRE tape-multiplication");
    println!("program could do to the classical side of that gap at its best.\n");
    println!(
        "{:>6} {:>12} {:>14} {:>10} {:>16}",
        "bits", "GNFS log10", "quantum n³ log10", "gap 10^x", "gap after ×(lg n)^-½"
    );
    for &bits in &[2048usize, 4096] {
        let ln_x = (bits as f64) * 2.0_f64.ln();
        let gnfs_log10 = l_function_log(ln_x, GNFS_ALPHA, gnfs_c()) / 10.0_f64.ln();
        let q_log10 = 3.0 * (bits as f64).log10(); // illustrative Õ(n³) upper end
        let gap = gnfs_log10 - q_log10;
        // Best-case polylog gain from the whole tape program: classical cost ×
        // (lg n)^½ cheaper → the log10 gap shrinks by ½·log10(lg n).
        let shift = 0.5 * (bits as f64).log2().log10();
        println!(
            "{:>6} {:>12.1} {:>14.1} {:>10.1} {:>17}",
            bits,
            gnfs_log10,
            q_log10,
            gap,
            format!("{:.1} → {:.1}", gap, gap - shift),
        );
    }

    println!("\nSensitivity — which polynomial you pick for the quantum side moves the");
    println!("fixed-n gap a lot; the asymptotic classification does not:");
    let ln_x = 2048.0 * 2.0_f64.ln();
    let gnfs_log10 = l_function_log(ln_x, GNFS_ALPHA, gnfs_c()) / 10.0_f64.ln();
    for &k in &[2.0f64, 3.0, 10.0] {
        let q_log10 = k * (2048.0f64).log10();
        println!(
            "  quantum n^{:<2} at n=2048: log10 gap = {:>5.1}   (n^k ≪ L[1/3] asymptotically for any fixed k)",
            k as i32,
            gnfs_log10 - q_log10
        );
    }

    let alpha_star = alpha_star_bisect(ln_x, 3.0 * (2048.0f64).ln());
    println!("\nTo MATCH a cubic quantum circuit at n=2048, classical factoring would need");
    println!(
        "GNFS's exponent α to fall from 1/3 ≈ 0.333 to α* ≈ {:.3} — and the tape result",
        alpha_star
    );
    println!("moves α by exactly zero. It moves neither the exponent nor the model GNFS");
    println!("runs in: sieving and GF(2) linear algebra on word-RAM dominate its cost.");
    println!("\nANSWER: No. Faster classical multiplication does not change Shor's calculus.");
}

// ---------------------------------------------------------------------------
// Experiment 4 — the digit-sum trap (mod 9 is a checksum, not an oracle).
// ---------------------------------------------------------------------------

fn digit_sum_u128(mut n: u128) -> u128 {
    let mut s = 0u128;
    while n > 0 {
        s += n % 10;
        n /= 10;
    }
    s
}

/// Digital root: 1 + (n−1) mod 9 for n > 0; 0 for n = 0. Equals the fixed
/// point of iterated digit summation (the "cast out nines" checksum).
fn digital_root(n: u128) -> u128 {
    if n == 0 {
        0
    } else {
        1 + (n - 1) % 9
    }
}

fn sieve_primes(limit: u32) -> Vec<u32> {
    let mut sieve = vec![true; limit as usize + 1];
    sieve[0] = false;
    if sieve.len() > 1 {
        sieve[1] = false;
    }
    let mut i = 2usize;
    while i * i <= limit as usize {
        if sieve[i] {
            let mut j = i * i;
            while j <= limit as usize {
                sieve[j] = false;
                j += i;
            }
        }
        i += 1;
    }
    (2..=limit).filter(|&p| sieve[p as usize]).collect()
}

fn exp_digit_sum_trap() {
    println!("\n--- EXPERIMENT 4: THE DIGIT-SUM TRAP ---");
    println!("The shared-chat idea: \"take the sum of digits, subtract from self, square,");
    println!("multiply against the other number, take the square root\" — as a factoring");
    println!("route. What digit sums actually give you is a checksum. Here is the arithmetic.\n");

    // (1) The theorem itself, verified.
    let mut rng = Splitmix64::new(0x00D1_6157);
    let mut checked = 0u64;
    let mut ok = true;
    for n in 0..=20_000u128 {
        ok &= n % 9 == digit_sum_u128(n) % 9;
        checked += 1;
    }
    for _ in 0..1_000 {
        let r = rng.random_u128();
        ok &= r % 9 == digit_sum_u128(r) % 9;
        checked += 1;
    }
    for k in 0..30u32 {
        let p = 10u128.pow(k);
        ok &= p % 9 == digit_sum_u128(p) % 9;
        checked += 1;
    }
    println!(
        "Theorem n ≡ S(n) (mod 9), S = digit sum: verified on {} values, all pass: {}",
        checked, ok
    );
    println!("(Digital root dr(n) = 1 + (n−1) mod 9 is the same statement, closed form.)\n");

    // (2) Information content.
    let leaked = 9f64.log2();
    println!(
        "Information content: dr(N) ∈ {{1..9}} leaks at most log2(9) ≈ {:.2} bits about N mod 9.",
        leaked
    );
    println!("Factoring an RSA-2048 semiprime needs ~1024 bits (one prime factor determines");
    println!(
        "the other). dr covers {:.1}% of what's needed — and S(N) requires N's decimal",
        100.0 * leaked / 1024.0
    );
    println!("digits, i.e., the product itself. No step introduces information about the");
    println!("factors that N does not already carry.\n");

    // (3) Non-injectivity, exhaustive below 10^5.
    let primes = sieve_primes(100_000);
    let mut classes: BTreeMap<u128, Vec<(u32, u32, u128)>> = BTreeMap::new();
    for (i, &p) in primes.iter().enumerate() {
        if (p as u128) * (p as u128) >= 100_000 {
            break;
        }
        for &q in &primes[i + 1..] {
            let prod = (p as u128) * (q as u128);
            if prod >= 100_000 {
                break;
            }
            classes
                .entry(digital_root(prod))
                .or_default()
                .push((p, q, prod));
        }
    }
    let (dr_best, members) = classes.iter().max_by_key(|(_, v)| v.len()).unwrap();
    println!("Non-injectivity (exhaustive, semiprimes N = p·q < 10^5, p<q prime):");
    println!(
        "  digital root {} contains {} distinct factorizations — e.g.:",
        dr_best,
        members.len()
    );
    for (p, q, n) in members.iter().take(4) {
        println!(
            "    N = {:>6} = {:>3}·{:<3}   S(N) = {}",
            n,
            p,
            q,
            digit_sum_u128(*n)
        );
    }
    println!("  A checksum shared by distinct factorizations cannot identify the factors.\n");

    // (4) The chat procedure, read charitably on a concrete semiprime.
    let n: u128 = 23_707; // 151 · 157, both prime
    let s = digit_sum_u128(n);
    let d = digital_root(n);
    let diff = n - s;
    let sq = diff * diff;
    println!("The procedure on N = 23707 = 151·157 (both prime):");
    println!(
        "  S(N) = {} → dr = {};  N − S = {};  (N−S)² = {};",
        s, d, diff, sq
    );
    println!("Every value in that chain is a deterministic function of N or of N-derived");
    println!("values. None introduces information about (151, 157) that N does not already");
    println!("carry — and recovering (151, 157) from N IS the factoring problem. As a");
    println!("pre-filter, dr eliminates ≤ 8/9 of random candidates for divisibility by 3");
    println!("or 9: real, tiny, and silent about the other candidate factors.");
}

// ---------------------------------------------------------------------------
// Experiment 5 — the conditional floor and what it does not imply.
// ---------------------------------------------------------------------------

fn exp_weak_eth_floor() {
    println!("\n--- EXPERIMENT 5: THE CONDITIONAL FLOOR AND WHAT IT DOES NOT IMPLY ---");
    println!("Variable-count Weak ETH (verbatim, paper 02 intro.tex): \"for no fixed 0 < δ < 1");
    println!("can a deterministic algorithm decide 3-SAT on v variables in time 2^O(v^(1−δ))");
    println!("times a polynomial in the input length. (A runtime of 2^O(v/log v) is consistent");
    println!("with this hypothesis.)\"\n");
    println!("Theorem 1.2 (verbatim): \"Assume variable-count Weak ETH. Then for every");
    println!("deterministic multitape machine that performs exact multiplication, there exist");
    println!("constants c > 0 and n₀ such that for each n ≥ n₀, some pair of n-bit operands");
    println!("requires at least c·n√(log n) steps.\"\n");
    println!("Open (verbatim): \"Whether O(n√log n) time is attainable remains open.\"");
    println!("  [pdftotext corrupts the √ away — the PDF text layer reads 'O(n log n)'.");
    println!("   Verified against the LaTeX source; the gap is the o(1)/ε slack in");
    println!("   Theorem 1.1's exponent, not a different bound.]");

    println!("\nPer-bit cost of the November upper bound n·(1+lg n)^½ vs schoolbook:");
    println!(
        "{:>8} {:>6} {:>14} {:>14} {:>12}",
        "bits", "lg n", "Nov total log10", "SB total log10", "ratio 10^x"
    );
    for &bits in &[10u32, 15, 20, 25, 30, 35, 40] {
        let n = 2f64.powi(bits as i32);
        let nov_total = n * (1.0 + bits as f64).sqrt();
        let sb_total = n * n;
        println!(
            "{:>8} {:>6} {:>14.1} {:>14.1} {:>12.1}",
            format!("2^{}", bits),
            bits,
            nov_total.log10(),
            sb_total.log10(),
            (sb_total / nov_total).log10(),
        );
    }

    println!("\nWhat the chain implies:                     What it does NOT imply:");
    println!("⇒ division & integer sqrt: same bounds       ✘ factoring hardness — Theorem 1.2");
    println!("   (one division or three isqrts recovers      lower-bounds MULTIPLIERS, not");
    println!("    the product after padding)                 factoring; no reduction invoked");
    println!("⇒ transposition: conditional Ω(n√log n) on   ✘ anything about quantum circuits");
    println!("   a 2^(−ρn) fraction of inputs, ρ < 1−1/√2");
    println!("                                               ✘ unconditional results — Thm 1.2");
    println!("                                               is conditional on Weak ETH");
    println!("                                               ✘ RAM-model practice (GMP etc.) —");
    println!("                                               different model, huge constants");

    println!("\nTension with this repo's ETH station (eth.rs, Oct 2026 subexponential 3-SAT");
    println!("claims): Theorem 1.2 falls only if 3-SAT gets an algorithm of speed");
    println!("2^O(v^(1−δ)) for some FIXED δ > 0. The paper's own example: a runtime of");
    println!("2^O(v/log v) is CONSISTENT with variable-count Weak ETH — so even a verified");
    println!("subexponential refutation of full ETH at that speed would leave Theorem 1.2");
    println!("standing. Theorem 1.1 (the upper bound) is unconditional and survives either");
    println!("way. Status: unresolved; tracked in the eth station.");
}

// ---------------------------------------------------------------------------
// Station entry point.
// ---------------------------------------------------------------------------

pub fn show_tape_multiplication_station() {
    println!("=== TAPE MULTIPLICATION STATION (OpenAI, Sept + Nov 2026) ===");
    println!("The logarithmic exponent of integer multiplication — and what it does");
    println!("and does not imply for the calculus of quantum factoring.");
    println!("\nModel (paper 02, verified): fixed finite-alphabet multitape TM; one-dimensional");
    println!("tapes, one head per tape, heads move ≤ 1 cell/step; binary high-bit-first with");
    println!("delimiter; full 2n-bit product; log = base 2. Harvey–van der Hoeven's O(n log n)");
    println!("is UNIT-COST RAM — a different model; cross-model rows compare asymptotic");
    println!("shape, not machine speed.");

    exp_measured_ladder();
    exp_theoretical_ladder();
    exp_shor_calculus();
    exp_digit_sum_trap();
    exp_weak_eth_floor();

    println!("\n=== THE QUESTION THIS STATION WAS BUILT FOR ===");
    println!("\"Does faster classical multiplication change Shor's calculus?\"");
    println!("No — measurably (Experiment 3): the best-case polylog gain from the entire");
    println!("tape program moves a ~10^25-operation gap by a factor of ~3.3. The advantage is");
    println!("structural — period-finding versus number-field arithmetic — and polylog factors");
    println!("are noise against it. What the result DOES change: the tape-model landscape (the");
    println!("Schönhage–Strassen optimality conjecture is refuted; log exponent 1/2 is");
    println!("conditionally optimal), and one more data point in the crypto_economics gap");
    println!("narrative. The gap structure — poly vs L[1/3] vs exp — is untouched.");

    println!("\n=== REFERENCES ===");
    println!("papers/int_mult_tapes/01-integer-multiplication-below-n-log-n.pdf");
    println!("  OpenAI, \"Integer multiplication below n log n\", Sept 23 2026. Thm: TA(n) =");
    println!("  O(n(lg n)^(1−κ)), κ = 2^−182; refutes the S-S n log n optimality conjecture");
    println!("  for exact multiplication machines on fixed-alphabet tapes.");
    println!("papers/int_mult_tapes/02-logarithmic-exponent-integer-multiplication-on-tapes.pdf");
    println!("  OpenAI, \"The logarithmic exponent of integer multiplication on tapes\",");
    println!("  Nov 24 2026. Thm 1.1: n(1+log n)^(1/2+o(1)) worst case, O(n) cells visited.");
    println!("  Thm 1.2: Ω(n√log n) for every exact deterministic multiplier under");
    println!("  variable-count Weak ETH. Open: whether O(n√log n) is attainable (ε slack).");
    println!("  Upstream Lean development: openai/math repo, lean/docs/109.md.");
    println!("  Companion: \"The logarithmic exponent of finite Fourier transforms\" (same day),");
    println!("  source of the upper bound's short transforms.");
    println!("Verification note: pdftotext corrupts 'O(n√log n)' to 'O(n log n)' in paper 02's");
    println!("intro; all quotes above were checked against the LaTeX source (intro.tex).");
}

// ---------------------------------------------------------------------------
// Tests.
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn schoolbook_matches_u128_reference() {
        let mut rng = Splitmix64::new(0x5B00_B1E5);
        // Edge cases first.
        for &(a, b) in &[
            (0u64, 0u64),
            (1, 0),
            (0, u64::MAX),
            (u64::MAX, u64::MAX),
            (1 << 32, 1 << 32),
            (u64::MAX, 3),
        ] {
            let (p, _) = schoolbook(&[a], &[b]);
            let expected = (a as u128) * (b as u128);
            let mut got = 0u128;
            for (i, &limb) in p.iter().enumerate() {
                got |= (limb as u128) << (64 * i);
            }
            assert_eq!(got, expected, "schoolbook mismatch for {}×{}", a, b);
        }
        // Random single-limb pairs.
        for _ in 0..200 {
            let a = rng.next_u64();
            let b = rng.next_u64();
            let (p, _) = schoolbook(&[a], &[b]);
            let expected = (a as u128) * (b as u128);
            let mut got = 0u128;
            for (i, &limb) in p.iter().enumerate() {
                got |= (limb as u128) << (64 * i);
            }
            assert_eq!(got, expected);
        }
    }

    #[test]
    fn karatsuba_matches_schoolbook() {
        let mut rng = Splitmix64::new(0xCA4A_1500); // deterministic seed
        for limbs in [1usize, 2, 7, 8, 9, 16, 33, 64, 128] {
            let a = rng.random_limbs(limbs);
            let b = rng.random_limbs(limbs);
            let (sb, _) = schoolbook(&a, &b);
            let mut ops = 0;
            let kar = karatsuba(&a, &b, &mut ops);
            assert_eq!(sb, kar, "mismatch at {} limbs", limbs * 64);
        }
    }

    #[test]
    fn karatsuba_uses_fewer_ops_than_schoolbook() {
        let mut rng = Splitmix64::new(0x0B5C5);
        // In this limb-op accounting the crossover sits around ~100 limbs:
        // Karatsuba's O(n) recombination overhead (real head movement on a
        // tape) keeps it behind schoolbook until then. At 128 limbs it wins.
        let a = rng.random_limbs(128);
        let b = rng.random_limbs(128);
        let (_, ops_sb) = schoolbook(&a, &b);
        let mut ops_kar = 0;
        karatsuba(&a, &b, &mut ops_kar);
        assert!(
            ops_kar < ops_sb,
            "karatsuba {} ops should beat schoolbook {} ops at 128 limbs",
            ops_kar,
            ops_sb
        );
    }

    #[test]
    fn measured_exponents_in_expected_ranges() {
        let data = measured_ladder_data();
        // Schoolbook: local exponent between consecutive doublings ≈ 2.
        for w in data.windows(2) {
            let (l1, sb1, _) = w[0];
            let (l2, sb2, _) = w[1];
            let alpha = ((sb2 as f64) / (sb1 as f64)).ln() / ((l2 as f64) / (l1 as f64)).ln();
            assert!(
                (1.9..2.1).contains(&alpha),
                "schoolbook local exponent {} out of range at {}→{} limbs",
                alpha,
                l1,
                l2
            );
        }
        // Karatsuba: top-interval exponent should be pulled toward log2(3) ≈ 1.585,
        // loosely bounded (base-case effects make the small intervals noisy).
        let last = data.len() - 1;
        let alpha_kar = ((data[last].2 as f64) / (data[last - 1].2 as f64)).ln()
            / ((data[last].0 as f64) / (data[last - 1].0 as f64)).ln();
        assert!(
            (1.2..1.9).contains(&alpha_kar),
            "karatsuba top exponent {} out of range",
            alpha_kar
        );
    }

    #[test]
    fn digit_sum_congruence_mod_nine() {
        let mut rng = Splitmix64::new(0xD161_5);
        for n in 0..5_000u128 {
            assert_eq!(n % 9, digit_sum_u128(n) % 9, "congruence failed at {}", n);
        }
        for _ in 0..500 {
            let r = rng.random_u128();
            assert_eq!(r % 9, digit_sum_u128(r) % 9);
        }
        for k in 0..38u32 {
            let p = 10u128.pow(k);
            assert_eq!(p % 9, digit_sum_u128(p) % 9);
        }
    }

    #[test]
    fn digital_root_matches_iterated_digit_sum() {
        let mut rng = Splitmix64::new(0xD477);
        for _ in 0..500 {
            let r = rng.random_u128();
            let mut iterated = r;
            while iterated >= 10 {
                iterated = digit_sum_u128(iterated);
            }
            assert_eq!(digital_root(r), iterated, "dr mismatch at {}", r);
        }
        assert_eq!(digital_root(0), 0);
        assert_eq!(digital_root(9), 9);
        assert_eq!(digital_root(10), 1);
    }

    #[test]
    fn digital_root_non_injective_on_semiprimes() {
        let primes = sieve_primes(100_000);
        let mut classes: BTreeMap<u128, usize> = BTreeMap::new();
        for (i, &p) in primes.iter().enumerate() {
            if (p as u128) * (p as u128) >= 100_000 {
                break;
            }
            for &q in &primes[i + 1..] {
                let prod = (p as u128) * (q as u128);
                if prod >= 100_000 {
                    break;
                }
                *classes.entry(digital_root(prod)).or_default() += 1;
            }
        }
        let biggest = classes.values().max().copied().unwrap_or(0);
        assert!(
            biggest >= 100,
            "expected many semiprimes sharing a digital root, got max class {}",
            biggest
        );
    }

    #[test]
    fn polylog_gain_is_noise_against_gnfs_gap() {
        let bits = 2048.0;
        let ln_x = bits * 2.0_f64.ln();
        let gnfs_log10 = l_function_log(ln_x, GNFS_ALPHA, gnfs_c()) / 10.0_f64.ln();
        let q_log10 = 3.0 * bits.log10();
        let gap = gnfs_log10 - q_log10;
        // The gap is enormous...
        assert!(gap > 20.0, "expected gap > 10^20, got 10^{}", gap);
        // ...and the best-case polylog gain moves it by only √(lg n) ≈ 3.3×.
        let factor = (bits.log2()).sqrt();
        assert!(
            (3.0..4.0).contains(&factor),
            "√(lg 2048) = {} out of expected range",
            factor
        );
        let gap_after = gap - 0.5 * (bits.log2()).log10();
        assert!(gap_after > 19.0);
    }

    #[test]
    fn alpha_star_well_below_one_third() {
        let ln_x = 2048.0 * 2.0_f64.ln();
        let a_star = alpha_star_bisect(ln_x, 3.0 * (2048.0f64).ln());
        assert!(
            a_star > 0.05 && a_star < 0.15,
            "α* = {} out of range",
            a_star
        );
        // Sanity: at α*, the L-cost equals the quantum target.
        let cost = l_function_log(ln_x, a_star, gnfs_c());
        assert!((cost - 3.0 * (2048.0f64).ln()).abs() < 1e-6);
    }

    #[test]
    fn station_metadata() {
        assert_eq!(STATION.name, "tape_multiplication");
        assert_eq!(STATION.version, "0.0.1");
        assert!(!STATION.formalized);
    }
}
