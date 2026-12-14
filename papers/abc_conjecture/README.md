# The ABC Conjecture — OpenAI Math Release, Family 383

**Source**: "The abc conjecture", OpenAI Math Release, preprint dated
December 11, 2026 (released December 12, 2026 among 12 manuscripts),
github.com/openai/math @ `0a7d702ba75db81ba09de7600adeefcd637588c1`,
`preprints/The-abc-conjecture-December-11-2026/paper.pdf`.

**Files**:
- `paper.pdf` — the preprint as published (1,020,947 bytes).
- `paper.txt` — text extracted with `pdftotext -layout` (4,560 lines).

## What it claims

For coprime positive integers a + b = c, with rad(m) the product of the
distinct primes dividing m:

- **Theorem A (Effective abc)**: for every real ε > 0, with N = 1 + ⌈1/ε⌉ and
  tow₀(t) = t, tow_{j+1}(t) = 2^tow_j(t):
  `c ≤ max{ tow₆(10¹⁵·N), rad(abc)^(1+ε) }`.
  In particular `c ≤ K_ε·rad(abc)^(1+ε)` with K_ε = tow₆(10¹⁵·N); for rational
  ε the least possible K_ε is computable.
- **Theorem B (Moving binary forms)**: a height inequality for points off the
  zero divisor of a squarefree binary form; for F = XY(X+Y) this gives abc over
  every fixed number field.
- **Theorem C (Uniform heights on marked curves)**: the Vojta/Faltings
  direction — g ≥ 2 with empty boundary yields height bounds.
- **Theorem D (Exceptional ranges)**: an effectively computable absolute
  constant C (C = 10¹² works) bounds the number of dyadic intervals
  [2ʲ, 2ʲ⁺¹) of log c / log 2 containing a triple with rad(abc) ≤ c^(1−η),
  by exp(exp(exp(C/η))).

Context given by the paper itself: Alpöge announced proofs of abc over number
fields using Claude on December 7, 2026 (that archive's Lean files state the
results *without proofs*); this work makes no priority claims and was conducted
independently of that announcement, and independent of Mochizuki's
inter-universal Teichmüller theory (whose abc corollary is disputed —
Scholze–Stix 2018).

## Verification status (external)

Andrew Sutherland (MIT) independently rebuilt the Family 383 Lean files on
December 12, 2026 (<https://math.mit.edu/~drew/abc/>): 1,189 modules /
248,201 lines of Lean (v4.34.1, Mathlib `d13f23b7`). Of the four comparator
challenges:

| Challenge | Result |
|---|---|
| ClassicalABC | every check passes |
| EffectiveABC | every check passes |
| SharpHigherABC | every check passes |
| MinimalFourTermException | fails only `lake comparator`'s proof-term identity check (an auto-generated typeclass instance differs in size, 7,881 vs 7,688 chars; statements identical; passes con-leche, con-ron, and all eight other kernels) |

All theorems depend only on propext, Classical.choice, Quot.sound — no sorry,
no extra axioms. Sutherland's framing: "machine-checked, not yet accepted" —
whether the formal statements capture every claim of the manuscript is a
question kernel checking does not settle.

## Gym policy

Not formalized in-repo. The station `abc_conjecture` keeps `formalized: false`,
version 0.0.1 (simulation), same policy as the schanuel station: the Lean
proofs live in the openai/math repository, not here, and this gym tracks
kernel trust and statement fidelity as separate layers.