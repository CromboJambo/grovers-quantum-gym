# Restricted Primorial Criteria and Second-Order Extremal Values of the Euler Totient Function Equivalent to the Riemann Hypothesis

## Attribution note

- **Author**: Abdelhai Doukali (independent researcher — per PDF title page, Dec 2026)
- **Source**: arXiv:2612.05104 [math.NT], v1 3 Dec 2026, v2 12 Dec 2026 (16 pages; MSC 11N37, 11M26, 11N56)
- **URL**: https://arxiv.org/abs/2612.05104
- **Attached**: 2026-12-24 (backlog sweep — surfaced via web search, not the Discord scanner batch)

## Claim summary (abstract-level)

Generalizes Nicolas's first-order primorial criterion to integers avoiding a fixed finite
set of primes. With S_F = {n : p ∤ n for all p ∈ F} and e^{γ_F} = e^γ ∏_{p∈F}(1 − 1/p):

1. **Restricted first-order criterion**: for every fixed finite F, RH holds iff
   Q_j(F)/φ(Q_j(F)) > e^{γ_F} log log Q_j(F) for every j ≥ 1, where Q_j(F) is the product
   of the first j primes outside F. Proved via an exact finite-factor transfer identity
   relating the restricted discrepancy c_F(n) = (n/φ(n) − e^{γ_F} log log n)·√(log n) to
   Nicolas's unrestricted discrepancy, using Nicolas's second-order extremal theorem.
2. **Second-order extremal value**: limsup of c_F(n) as n → ∞ through S_F equals
   e^{γ_F}(4 + γ − log 4π) if RH holds, and +∞ otherwise. If RH fails, the restricted
   discrepancy is also unbounded below along restricted primorials formed from the
   smallest admissible primes.
3. **Quantitative consequence under RH**: an explicit, effectively computable threshold
   beyond which the restricted discrepancy is strictly smaller than its critical
   second-order constant.

## Verification status

- Bibliographic details and author verified from the PDF title page (2026-12-24).
- Claims above are abstract-level; full text not read in this pass. The transfer identity
  and use of Nicolas's second-order extremal theorem are as stated in the abstract.
- No Lean artifact claimed or inspected for this paper.

## Scope caveats

- The criterion inequality (item 1) is finitely checkable at small j — that demonstrates
  the mechanism, not the equivalence. The biconditional itself is not numerically testable;
  RH remains open.
- This station's zeta-statistics thread already carries three distinct "Gaussian stories"
  (GUE spacing — conjectural; champion record values; smoothed-integral CLTs). Doukali's
  contribution is a different axis entirely: totient discrepancy on restricted integers,
  in the Nicolas criterion family. Do not conflate with the Gaussian-fluctuation results.
- External artifact: this station's version and formalization flags are unchanged by it
  (per policy, external Lean artifacts do not earn formalization credit; none claimed here).
