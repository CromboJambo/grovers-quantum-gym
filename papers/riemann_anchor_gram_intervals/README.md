# Statistics of Riemann Zeta Zeros on Special Anchor Gram Intervals

**Paper:** *Statistics of Riemann Zeta Zeros on Special Anchor Gram Intervals*
**Author:** Kirill V. Kapitonets (Bauman MSTU, Graduate 1990; MCC EuroChem, Moscow)
**Date:** December 2, 2026 (arXiv:2612.01871v1 [math.NT])
**Source:** <https://arxiv.org/abs/2612.01871>
**Companion paper:** Kapitonets (2026), *On the Zeros of the Riemann Zeta Function on Special Anchor Gram Intervals* (preprint)

Files here: `paper.pdf` (original preprint), `paper.txt` (`pdftotext -layout` extraction).

## What it claims

Empirical and asymptotic statistics of nontrivial zeta zeros relative to anchor points \(\bar{t}_k\) defined by \(\theta(\bar{t}_k) = (k - 3/2)\pi\) (half-integer values of the Riemann-Siegel theta function, shifted from classical Gram points). Over 2.1 million zeros in 42 segments of 50,000 each, analyzes four-symbol symbolic dynamics (states A₁-A₄) for pairs of consecutive normalized deviations \((X_k, Y_k)\).

Key results:
- **Geometric symmetry**: π₂ = π₃ follows from reflection symmetry of ordinate deviations around the anchor point
- **Combinatorial symmetry**: π₁ = π₄ follows from strict alternation in regular chains A₄(A₃*)A₁(A₂*)A₄
- **Sign correlation to variance**: r = 3.21σ² - 0.176 (R² = 0.96), linking adjacent-deviation sign correlation to local variance
- **Asymptotic growth law**: mean length of special anchor Gram intervals \(\ell \sim \sqrt{\frac{1}{2}\log\log N}\)
- **Logarithmic frequency trends**: π₁(t) = 0.22916 - 0.00184 ln t, π₂(t) = 0.27106 + 0.00181 ln t
- **Fundamental indistinguishability**: power-law and logarithmic variance trends are indistinguishable on finite observation ranges (both in class R₀ of slowly varying functions)

Uses Korolev's limit theorems [Korolev(2012)] on zero deviation distributions and Selberg's variance asymptotics [Selberg(1946)].

## Verification status

- Empirical: 2.1M zeros from Odlyzko's data, 42 segments, surrogate controls (random sign permutations), bootstrap CIs
- Theoretical: grounded in Korolev(2012) and Selberg(1946) limit theorems
- Not peer-reviewed (preprint, arXiv Dec 2026)

## Caveats

- Empirical results on finite sample (N ≤ 2.1M zeros); asymptotic claims require much larger N to distinguish from competing models
- The linear law r = 3.21σ² - 0.176 is an empirical fit, not a proven theorem
- Power-law vs logarithmic variance trend remains unresolved on observable scales — the paper explicitly demonstrates this indistinguishability rather than resolving it
- Relies on Korolev's formulation which itself has caveats about Gram's law violations at large heights

## References

- arXiv: <https://arxiv.org/abs/2612.01871>
- Korolev, M. A. *On Gram's law in the theory of the Riemann zeta-function*. Izvestiya: Mathematics, 76:2 (2012), 275-309
- Selberg, A. *Contributions to the theory of the Riemann zeta-function*. Arch. Math. Naturvid., 48:5 (1946), 89-155
- Odlyzko, A. M. *On the distribution of spacings between zeros of the zeta function*. Math. Comp., 48:177 (1987), 273-308
