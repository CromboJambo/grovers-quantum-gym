# Two Central Limit Theorems for the Riemann ζ Function

## Bibliographic details

- **Title:** Two Central Limit Theorems for the Riemann ζ Function
- **Author:** Xinhang Ji (verified from PDF page 1; paper dated December 8, 2026)
- **Source:** https://arxiv.org/abs/2612.11409 (v1 submitted Mon, 7 Dec 2026).
  math.NT.
- **Local files:** `paper.pdf` (original), `paper.txt` (`pdftotext -layout`
  extraction).

## Claim summary

Central limit theorems for two smoothed integrals of ζ on the critical line:

1. A smoothed integral of Hardy's Z-function.
2. A smoothed integral of Z(u)² − log(|u|/2π) − 2γ.

For each fixed real-valued Schwartz weight of integral one, the respective
smoothing lengths are T^{1/4}/L₁ and T^{1/2}/L₂, where L_j → ∞ and
log L_j = o(log T) as T → ∞. If the center of integration is chosen uniformly
from [T, 2T], each integral converges in distribution to a standard Gaussian
after normalization.

## Verification status

Abstract verified against arXiv on 2026-12-24; PDF vendored with extraction.
Full text not read in this pass (attachment sweep) — claim summary is
abstract-level.

## Scope caveats

- Asymptotic statement as T → ∞; no finite-height effectiveness claimed.
- "Center chosen uniformly from [T, 2T]" — the Gaussian limit holds for random
  centers, not pointwise at fixed t.
- These are Gaussian **fluctuations of smoothed integrals** of ζ. They are a
  different mathematical object from the GUE statistics of zeta-zero spacings
  (the station's CONNECTION TO PHYSICS section) and from the champion record
  values (`papers/riemann_zeta_champions/`). Three distinct Gaussian stories —
  do not conflate them.

## Why it is attached here

Distributional side of the zeta-statistics thread on this station: champions
(record values) + sixth moment (extremal moments, `papers/riemann_sixth_moment/`)
+ CLTs (Gaussian fluctuations). Together they sketch how ζ behaves statistically
on the critical line without invoking RH.