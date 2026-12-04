# Kitaoka's Conjecture on Universal Quadratic Forms Is True

**Paper:** *Kitaoka's Conjecture on Universal Quadratic Forms Is True*
**Authors:** Vítězslav Kala, Scott Duke Kominers, Martí Oller, Pavlo Yatsyna
**Date:** November 27, 2026 (arXiv:2611.37744v1 [math.NT])
**Source:** <https://arxiv.org/abs/2611.37744>

Files here: `paper.pdf` (original preprint), `paper.txt` (`pdftotext -layout` extraction).

## What it claims

Proves that the only totally real number fields admitting a universal classical ternary quadratic form are ℚ(√2), ℚ(√3), and ℚ(√5) — settling Kitaoka's Conjecture from the early 1990s. This is the main open problem on universal quadratic forms over number fields for over 30 years.

A classical ternary quadratic form Q(x₁,x₂,x₃) = Σ aᵢⱼxᵢxⱼ with aᵢⱼ ∈ O_K is universal over K if it represents every totally positive element of O_K. The explicit classification of all such forms over these three fields was already known from Chan–Kim–Raghavan (1996); this paper proves no other fields admit them.

## Proof strategy

Unconditional proof via indecomposable elements (minimal trace elements in O_K⁺ \ F):

1. By Kramer–Krásenský [KKK], may assume 2 is ramified in K
2. Split on whether totally positive units U⁺ equal squares of units U²:
   - **Case U⁺ ≠ U²:** Universal form forces every indecomposable to be a square or half-square (x² or x²/2). Theorem 6.3 proves this property forces K = ℚ(√3).
   - **Case U⁺ = U²:** Use dyadic prime analysis + sum-of-two-squares structure for indecomposables. Proposition 5.4 proves this forces K = ℚ(√2).
3. The unramified-2 case was already handled: K = ℚ(√5) [KKK, Theorem 1.1]

## Verification status

- Preprint (arXiv, Nov 2026), not yet peer-reviewed
- Proof is unconditional (no GRH assumption)
- Competing conditional proof by Hotta assumes GRH for Dedekind zeta functions; this proof is "much shorter and unconditional" per the authors
- Key intermediate results stated as potentially independently interesting: Theorem 6.3, Corollary 5.5

## Caveats

- Not peer-reviewed
- Relies on prior work by Chan–Kim–Raghavan [CKR], Kramer–Krásenský [KKK], Králová [Kra] for partial cases
- Does not extend to nonclassical forms: Krásenský–Scharlau announced nonclassical universal ternary forms over quartic fields ℚ(√2, √5) and ℚ(ζ₂₀⁻¹ + ζ₂₀)

## References

- arXiv: <https://arxiv.org/abs/2611.37744>
- Chan–Kim–Raghavan (1996): Real quadratic field case [CKR, Theorem 1.1]
- Kramer–Krásenský [KKK]: Unramified-2 case + structural results
- Kitaoka's original conjecture (early 1990s)
