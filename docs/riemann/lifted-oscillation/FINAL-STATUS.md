# Lifted Oscillation Model — Final Status

**Status:** Investigation closed (2026-12-05)

## What was tested

A geometric hypothesis: that the Möbius staircase M(x) might conceal arithmetic structure in a higher-dimensional representation — loops, hidden oscillations, or episode hierarchies not visible in the 1D projection.

The investigation proceeded through five stages:
1. **Reconstruction** — verified existing model at N=100k (M=-48, Q=60794, E=1.29)
2. **Loop parameterization** — defined two deterministic lifts (phase spiral A, elliptical chain B); both preserve endpoints and carry no information beyond M(x)
3. **Falsification** — loop orientation correlates with E at ρ=-0.042 vs M's ρ=+0.355; loops are valid geometry but not independent information carriers
4. **Geometric characterization** — 22,365 extrema in [1,50k]; local statistics (width mean 2.24, |Amp| mean 1.36) constant across x-ranges while M(x) span grows ~√x; predictive power tests not significant
5. **Episode analysis** — four segmentation definitions tested against shuffled-μ null model; groupings exist but are threshold-sensitive and not distinguishable from null in a strong sense

## Supported

- Geometric representation of M(x) excursions as loops/episodes is valid as descriptive notation
- Excursion-level statistics (widths, amplitudes, areas) are well-characterized and stationary locally
- The √w scaling of multiscale amplitudes is consistent with random-walk-like behavior

## Not supported

- Independent hidden oscillations beyond the M(x) projection
- Robust episode hierarchy (segmentations are highly threshold-sensitive: 59-318% variation for small parameter changes)
- Predictive arithmetic information from geometric features (χ² tests not significant)
- Loop orientation as an independent signal (ρ=-0.042 vs M's ρ=+0.355)

## Unresolved → Resolved

**Weak mean-reverting tendency:** Tested against dependence-preserving null models:
- Block-shuffle (size=10): Z = 0.85 (not significant)
- Block-shuffle (size=50): Z = 0.54 (not significant)  
- Local permutation (max displacement=5): Z = -0.90 (not significant, opposite direction)

The earlier "faster return to baseline" finding was an artifact of the shuffled-μ null destroying all local structure. With short-range correlations preserved, actual M(x) is statistically indistinguishable from null. **Closed.**

## Conclusion

No evidence that the proposed geometry reveals arithmetic structure beyond the observed Möbius trajectory. The representation changed; the information did not. All open threads resolved: the weak mean-reverting tendency does not survive dependence-preserving null models.

## Rule for future investigations

A new representation earns its place when it exposes an invariant, relationship, or prediction that wasn't accessible in the old one. Negative results here are a properly investigated hypothesis, not a failed drawing.

## Artifacts retained

- `results.md` — full investigation report with corrections
- `episode-analysis.md` — episode segmentation and null model comparison
- `viz-staircase-loops.png` — staircase with loop illustrations
- `viz-analysis.png` — 4-panel analysis (orientation test, asymmetry)
- `viz-geometry-characterization.png` — 6-panel geometric characterization
- `viz-zeros-and-steps.png` — M(x) + Z(t) zeros + explicit formula connection
- `viz-zeros-detail.png` — closeup of first 4 zeta zeros

All code in Python (analysis) and Rust (`src/riemann/mobius_oscillation.rs`, `src/riemann/zeta_riemann_siegel.rs`).
