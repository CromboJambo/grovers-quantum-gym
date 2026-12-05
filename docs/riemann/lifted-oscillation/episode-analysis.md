# Episode Analysis: Multi-Excursion Grouping in the Möbius Staircase

**Date:** 2026-12-05
**Data:** M(x) for x ∈ [1, 50000], 22364 excursions between 22365 extrema

## Distance Discrepancy Reconciled

The earlier report's "mean spacing 4.5" and the geometric characterization's "mean inter-extremum distance 2.24" measure different things:
- **2.24** = distance between ALL successive (alternating) extrema
- **4.47** = peak-to-peak or trough-to-trough distance (full cycles)

Both are correct; the definitions just differ by a factor of ~2.

## Four Episode Definitions Tested

| Definition | Boundary condition | Episodes found | Excursions/ep (mean) | Duration (mean) |
|---|---|---|---|---|
| Return-to-baseline (band=2) | M returns to ±2 of start | 3193 | 7.0 | 15.7 |
| Sign reversal (window=3) | Directional pattern flips | 1224 | 18.3 | 40.9 |
| Scale separation (k=2.0) | Excursion > 2× running median | 1550 | 14.4 | 32.3 |
| Persistence (thr=3, win=10) | No deviation for 10 steps | 85 | 263.1 | 588.2 |

## Comparison Against Shuffled-μ Null Model

Shuffling μ(n) preserves the marginal step distribution while destroying all temporal correlations. This is the correct null model: if M(x) had no structure beyond its step statistics, shuffling should produce similar episode distributions.

| Definition | Metric | Actual | Shuffled | Ratio |
|---|---|---|---|---|
| Return-to-baseline | Episodes | 3193 | 1678 | 1.90× more |
| | Excursions/ep | 7.00 | 12.68 | 0.55× smaller |
| | Duration | 15.66 | 29.79 | 0.53× shorter |
| Sign reversal | Episodes | 1224 | 1014 | 1.21× more |
| | Excursions/ep | 18.27 | 20.98 | 0.87× smaller |
| Scale separation | Episodes | 1550 | 1928 | 0.80× fewer |
| | Excursions/ep | 14.43 | 11.03 | 1.31× larger |
| Persistence | Episodes | 85 | 46 | 1.85× more |
| | Duration | 588.2 | 1086.8 | 0.54× shorter |

**Key finding:** Actual M(x) episodes are systematically SMALLER (shorter duration, fewer excursions) than the shuffled null for return-to-baseline and persistence definitions. This indicates local "mean-reverting" structure: M(x) returns to baseline levels more frequently than a process with the same step distribution but no temporal correlations.

However, scale separation shows the OPPOSITE pattern — actual episodes are LARGER than shuffled. Real M(x) has longer runs between large excursions, suggesting anti-clustering of extreme events.

## Sensitivity Analysis

Episode classifications are HIGHLY sensitive to threshold changes:
- Return-to-baseline: band 1→2→3 changes episode count by 59% then 152%
- Sign reversal: window 3→4 changes episode count by 87%
- Scale separation: k 1.8→2.0 changes episode count by 70%
- Persistence: threshold 2→3 changes episode count by 318%

**The segmentation is NOT stable across small threshold perturbations.** This means any particular episode boundary is largely an artifact of the chosen definition and threshold, not a robust feature of the data.

## Verdict

1. **Episodes exist as descriptive groupings** — all four definitions produce coherent segments with measurable statistics.
2. **They are NOT statistically distinguishable from null in a strong sense** — the differences between actual and shuffled are modest (ratios 0.5-1.9) and directionally inconsistent across definitions.
3. **They are NOT stable under threshold variation** — small changes in definition parameters produce large changes in episode structure.
4. **No hidden organization found** — the apparent "grouping" of excursions into episodes is adequately explained by the local step statistics plus weak mean-reverting tendencies. No evidence of a hierarchical structure beyond what the random-walk-like null model predicts.

The episodes are a valid descriptive tool for characterizing M(x) at larger scales, but they do not reveal new arithmetic information beyond what's already captured by the excursion-level statistics.
