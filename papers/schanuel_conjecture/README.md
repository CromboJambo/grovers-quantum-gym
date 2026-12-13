# Schanuel's Conjecture — OpenAI Math Release (Family 382, Dec 2026)

**What happened:** OpenAI's internal research model produced a claimed proof of
Schanuel's conjecture — the grand unifier of transcendental number theory. As
corollaries it derives: algebraic independence of e, π, log π, e^π, π^e; the
four exponentials conjecture (strong form); algebraic independence of π and
the real logarithms of all primes; and decidability of the first-order theory
of the real exponential field (Tarski's 1948 problem, via Macintyre–Wilkie).

**Date:** December 2026 (preprint directory edition: December 11, 2026)
**Provider:** OpenAI ("produced by an unnamed internal OpenAI model")
**Source repo:** <https://github.com/openai/math> (lean/, commit 0a7d702b; Lean v4.34.1, Mathlib d13f23b7)
**Preprint:** `preprints/Schanuels-conjecture-December-11-2026` — citation key `OAI:Schanuels-conjecture-December-11-2026`
**Companion preprint:** "Monodromy and algebraic relations among periods" (same release, reference [19])

## Files here

| File | Description |
|------|-------------|
| `paper.pdf` | The Schanuel preprint (517 KB), downloaded from the openai/math repo |
| `paper.txt` | Text extraction of the PDF (~1,091 lines) |
| `README.md` | This attribution note |

## Main results (from the paper's introduction)

- **Theorem 1.1 (Schanuel):** for any z ∈ ℂ^m, trdeg_ℚ ℚ(z₁,…,z_m, e^{z₁},…,e^{z_m}) ≥ rk_ℚ z.
- **Corollary 1.2:** e, π, log π, e^π, π^e are algebraically independent over ℚ.
- **Corollary 1.3:** rationally independent logarithms of nonzero algebraic numbers are algebraically independent; four exponentials conjecture + strong form; π and the real logs of all primes are jointly algebraically independent.
- **Corollary 1.4:** Th(ℝ, <, +, ·, exp) is decidable (via Macintyre–Wilkie + Berarducci–Gallinaro completeness).
- **Theorem 1.5:** differential-independence bound on the exponential graph — intermediate step implying Theorem 1.1.

**Proof strategy (paper's own framing):** write each z as ∫₁^{e^z} du/u along the path u = exp(s·z) and study how these period-like integrals vary under algebraic relations among the z and their exponentials. Machinery: "arithmetic tensor geometry, developed with AI" — 2-adic relative homology, Galois action on loop paths, monodromy groups, arithmetic upper bound for mean order of vanishing. The fixed-line test comes from the companion preprint.

## Independent verification (Andrew Sutherland, MIT)

<https://math.mit.edu/~drew/schanuel/> — page last updated 2026-12-12 22:01 UTC.
All nine challenges pass every check; run on a 192-core AWS machine (AMD EPYC 9R14), code-running steps sandboxed without network access, with Claude Code assistance.

| Challenge | Modules | Lines | Result |
|---|---|---|---|
| Schanuel | 5,984 | 1,409,397 | every check passes |
| SchanuelDiscrepancies | 5,984 | 1,409,472 | every check passes |
| AlgebraicIndependenceEPi | 804 | 224,362 | every check passes |
| AlgebraicIndependenceExpPi | 804 | 224,362 | every check passes |
| TranscendentalExpExp | 807 | 225,082 | every check passes |
| ExponentialPowers | 807 | 225,082 | every check passes |
| FourExponentials | 4,807 | 1,161,974 | every check passes |
| ComplexFourExponentials | 4,807 | 1,161,974 | every check passes |
| ComplexLogarithms | 857 | 241,185 | every check passes |

Kernels: con-leche `--compare`, con-ron `--compare`, nanoda bundled checker (run by Sutherland even though OpenAI's config set `enable_nanoda: false`), Lean default kernel v4.36.0 (~11 min), Lean paranoid kernel (~12.7 min), and the full lake comparator judge — "Your solution is okay!", exit 0, 32 min 48 s on the main challenge.

**The caveat that matters:** the checks verify the solution proves OpenAI's CHALLENGE STATEMENTS. Whether those statements capture every claim of the manuscript is a separate question, not settled by kernel checking. Kernel trust and statement fidelity are different layers — the gym tracks both apart.

## Provenance

OpenAI frames these manuscripts as "best understood as a form of raw research
data, rather than polished academic papers", with credit and precedence deferred
to the math community. The catalogue holds 748 manuscripts in 379 families
(~42% of top-line results formalized). The gym's station (`src/schanuel.rs`,
version 0.0.1 = simulation) keeps `formalized: false` because no Lean proof
lives in *this* repo — the verification is external and replayed by Sutherland.

## Gym connections

- **Riemann station:** Corollary 1.3 lifts multiplicative independence of the primes to transcendence level.
- **matmul_exponent / p_vs_np stations:** same December 2026 release family (VP ≠ VNP; ω ≤ 9/4 as Family 107; this is Family 382).
- **Gödel / Turing stations:** Corollary 1.4 moves the boundary of what computation can decide — Tarski's problem from 1948.