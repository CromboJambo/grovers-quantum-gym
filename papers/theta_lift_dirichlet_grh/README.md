# From Prime Sums to Gram Determinants — Theta-Lift Approach to Dirichlet GRH

**Paper:** *From Prime Sums to Gram Determinants: Worked Examples in a Theta-Lift Approach to Dirichlet GRH*
**Author:** Michel Planat (FEMTO-ST Institute, CNRS UMR 6174, Besançon, France)
**Date:** December 2, 2026 (arXiv:2612.05457v1 [math.NT], published Dec 3, 2026)
**Source:** <https://arxiv.org/abs/2612.05457>
**Pinned Lean source:** [lsernau/grh-lean](https://github.com/lsernau/grh-lean) @ `72fead102f663d5c7a407964a13dc0cf9d977207` ("Lean proof of GRH")

Files here: `paper.pdf` (original), `paper.txt` (`pdftotext -layout` extraction).

## What it is

A worked-examples exposition explaining the **theta-lift mechanism** behind the recent Lean formalization of RH/GRH by Alpöge (with Claude, announced 2026-11-20). NOT a new proof — an explanation that makes the algebraic bookkeeping accessible without requiring the full 300K-line Lean development.

The paper's method: **size-versus-divisibility**. Local divisibility forces prime sums; archimedean norms give competing size bounds; an arithmetic determinant estimate compares both using the same main term H, which cancels in the difference.

## Key retained results (proved here)

1. **Gain identity** (Proposition 1): `H − mTD + 2G = mAS₀ + Σ j(κ(τ))` — bookkeeping bridge between archimedean jet budget and finite prime-power gains. The factor ½ at the ramified prime is essential (omitting it doubles the ramified contribution).

2. **Rational normalization** (Proposition 2): Local corrections live on submodules of controlled index I. Key: `det Gram(M) = I² det Gram(L)` for sublattice of index I — clearing an index costs `2 log I`, not one dimension. Same correction matrix must work for ALL allowed twists simultaneously.

3. **Conditional determinant estimate** (Theorem 3): Under stated hypotheses (same family, same main height H, n ≥ DT/2, etc.), yields `mTD ≤ faL⁵`. No sign assumption on TD needed. This is the algebraic engine that cancels the common main term between upper and lower bounds.

## The conditional structure (Theorem H)

Dirichlet GRH follows from 5 inputs:
- **(H1)** Simultaneous data at every large cutoff, uniform in characters
- **(H2)** Upper construction: short integral forms with bound (4)
- **(H3)** Lower comparison: same family satisfies determinant hypotheses
- **(H4)** Two-cutoff analytic conversion with error `|R_{d,q}(x₁)| + L|R_{d,1}(x₁)| ≤ C x^{-1/2+6ε}`
- **(H5)** Fixed-twist pole exclusion

The paper proves the algebraic reductions but **retains** the actual theta construction, determinant lower bounds, and analytic criteria as attributed inputs from the source development. Adriazola's reconstruction tracks "seventeen remaining hypothesis groups."

## Worked examples

- **Conductor 3**: Even character, two residue classes {1,2} mod 3, ramified prime 3
- **Conductor 4** (Appendix A): Modulo four, even character, explicit Gram matrix computation
- **Conductor 5** (Appendix B): Modulus five, even character, four residue classes
- **Conductor 8** (Appendix C): Primitive quadratic characters modulo eight

Each example includes exact-arithmetic checkers (Python/JS) that verify the finite computations without requiring Lean.

## Five explicit obstructions (Proposition S)

1. Prime-power counts ≠ derivative budgets
2. Different primes have different roles (split, inert, ramified)
3. Residue restrictions are not uniform across characters
4. Local thresholds depend on place, not just size
5. The main height H is shared but the gains G are prime-specific

## Relationship to Alpöge's proof

This paper sits in the ecosystem of:
- **Alpöge's original** (Nov 20, 2026): RH + Dirichlet GRH via iterated theta lifts between totally definite unitary groups. 17.4M lines Lean across 14 tar.gz parts. Verified by Lean kernel + nanoda + con-leche + leanchecker.
- **lsernau/grh-lean** (the "shortened" version): A readable, reorganized Lean proof at exactly the revision this paper pins (`72fead10`). 1292 stars in ~2 weeks. Two editions: `grh/` (~300K lines, readable) and `grh-compact/` (~76K lines). Key files:
  - `grh/src/New/UpperBound/Size/ArchimedeanSize.lean`
  - `grh/src/New/Reduction/ShortAndEnough.lean`
  - `grh/src/New/Reduction/MainInequality.lean`
  - `grh/src/New/Reduction/OneSidedBound.lean`
- **Adriazola's reconstruction** (Hexagon 2612.04738, Dec 2026): 117pp detailed reconstruction of "The Alpöge–Claude Argument" with 17 remaining hypothesis groups tracked.
- **Rubinstein's outline** (v1.5.7, Oct 2026): 30pp mechanism-level explanation including Frobenius partners, ramp cost, Gaussian norm, CM period, determinant lower bound.

The "ramp" concept from Rubinstein: the gain left after paying the cheaper of two coupling costs — a resource accounting abstraction for constrained systems.

## Source tracking (set up Dec 4, 2026)

| Source | Location | Status |
|--------|----------|--------|
| This paper (PDF) | `papers/theta_lift_dirichlet_grh/paper.pdf` | Tracked in repo |
| Text extraction | `papers/theta_lift_dirichlet_grh/paper.txt` | Tracked in repo |
| Pinned Lean source | [lsernau/grh-lean](https://github.com/lsernau/grh-lean) @ `72fead10` | Git remote `grh-lean`, tag `grh-lean/pinned-72fead10` |
| Original Alpöge proof | [leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis) | See `papers/riemann_hypothesis/` |
| Adriazola reconstruction | arXiv:2612.04738 (Hexagon) | Remote reference |
| Rubinstein outline | v1.5.7 (Oct 2026) | Remote reference |

To view the pinned Lean source without cloning:
```bash
git show grh-lean/pinned-72fead10:grh/src/New/Reduction/MainInequality.lean
git ls-tree -r --name-only grh-lean/pinned-72fead10 | grep '\.lean$'
```

To check for updates to the GRH Lean repo:
```bash
git fetch grh-lean
git log grh-lean/pinned-72fead10..grh-lean/main --oneline
```

## References

- Planat, M. *From Prime Sums to Gram Determinants*. arXiv:2612.05457 [math.NT], Dec 2026
- Adriazola, A. *Reconstruction of The Alpöge–Claude Argument for the Riemann Hypothesis*. Hexagon 2612.04738, Dec 2026
- Rubinstein, M. *Outline of the shortened proof of the Riemann hypothesis* (v1.5.7), Oct 2026
- Eto, K. *Introduction to The Shortened Lean Proof of the Riemann Hypothesis*. Hexagon 2612.00107, Dec 2026
- Alpöge, L. *The Riemann Hypothesis* (remark). Nov 20, 2026. <https://alpo.ge/remark.pdf>
