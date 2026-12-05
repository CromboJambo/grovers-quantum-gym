# Lifted Oscillation Model — Investigation Results

Date: 2026-12-05 (updated with geometric characterization)
Status: Hypothesis investigated. Hidden-variable interpretation falsified;
geometric representation preserved as descriptive tool.

## Deliverable 1: Current Model Reconstruction

The existing model computes three sequences from the Möbius function μ(n):

```
M(x) = Σ_{n≤x} μ(n)                    — cumulative Möbius sum (staircase)
Q(x) = Σ_{n≤x} μ²(n)                   — square-free count
E(x) = Q(x) - x/ζ(2),  ζ(2) = π²/6     — square-free residual
```

At N=100,000 (verified 2026-12-05):
- M(100000) = -48, max|M(x)| = 132, |M(N)|/√N = 0.152
- Q(100000) = 60794 (expected 60792.7, ratio 1.000021)
- E(100000) = 1.29

Multiscale analysis shows M(x) amplitudes scale as √w across window sizes
(w=16 to w=8192). **Note**: this is local window fluctuation scaling, not
the global bound M(x) = O(x^{1/2+ε}) relevant to RH. The former concerns
fluctuations within windows of size w; the latter is a uniform bound over
all sufficiently large x. They are related but distinct statements.

## Deliverable 2: Geometric Visualization

Three visualizations produced (PNG, in this directory):

- `viz-staircase-loops.png` — staircase M(x) with elliptical loop segments
  between extrema, plus E(x) comparison
- `viz-analysis.png` — 4-panel analysis from initial investigation
- `viz-geometry-characterization.png` — 6-panel geometric characterization
  (new): distance distributions, amplitude distributions, stationarity
  check, M(x) span growth, ascending/descending comparison, predictive test

## Deliverable 3: Two Mathematical Parameterizations

### Parameterization A: Phase-Accumulating Spiral

```
Γ_A(t) = (x(t), y(t), θ(t))
  x(t) = t
  y(t) = M(t) + A·sin(θ(t))
  θ(t) = θ(t-1) + Δθ(t)

Δθ(t) = { +δ   if μ(t) = -1
           0    if μ(t) = 0
          -δ   if μ(t) = +1 }
```

The projection π(Γ_A) = (x, M(x)) recovers the exact staircase. The hidden
variable θ(t) is a phase that accumulates based on the sign of μ(n). Total
winding W(T) = Σ_{t≤T} sign(μ(t))·δ is proportional to M(T) — so this
parameterization adds no new information, only a geometric reinterpretation.

### Parameterization B: Elliptical Segment Chain

```
Γ_B(t) = (x(t), y(t), z(t))
  Between successive extrema x_k and x_{k+1} of M(x):
    τ ∈ [0,1], t = x_k + τ(x_{k+1}-x_k)
    y(τ) = y_mid + a_k·cos(πτ)
    z(τ) = b_k·sin(πτ)

  where:
    y_mid = (M(x_k) + M(x_{k+1}))/2
    a_k   = |M(x_{k+1}) - M(x_k)| / 2
    b_k   = R·√(x_{k+1} - x_k)
```

The projection π(Γ_B) = (x, y(t)) gives a smooth interpolation between
extrema (the envelope), not the exact staircase. The z-coordinate represents
loop "depth." Each loop encloses area ∝ |ΔM|·√Δx.

**Invariant**: Endpoint values M(x_k) are preserved for all k.

## Deliverable 4: What Each Preserves and Adds

| Property | Param A (Spiral) | Param B (Elliptical) |
|----------|------------------|---------------------|
| Exact M(x) values | ✅ Yes (projection) | ❌ No (envelope only) |
| Extrema positions | ✅ Yes | ✅ Yes |
| Continuous trajectory | ✅ Yes | ✅ Yes |
| Hidden variable | θ(t): phase angle | z(t): loop depth |
| New information? | ❌ W(T) ∝ M(T) | ❌ See below |
| Loop area meaning | N/A (no loops in projection) | ∝ \|ΔM\|·√Δx per segment |

**Key finding**: Neither parameterization adds information beyond what's
already encoded in M(x). The hidden variables are deterministic functions
of the observable data. Adding a dimension to a representation does not
necessarily add a dimension to the underlying information.

## Deliverable 5: Falsification Experiment (Initial)

### Question
Do the hidden loops carry arithmetic information NOT present in the 2D
projection M(x)?

### Results

**Test 1 (Random trajectories)**: The enormous Z-score (6685) was a
parameterization bias — real b_k = √Δx always, random b_k < √Δx. Not an
arithmetic discovery. Correctly rejected.

**Test 2 (Orientation correlation)**:
- Correlation(loop orientation, E(x)): ρ = **-0.042**
- Correlation(M(x), E(x)): ρ = **+0.355** (positive, not negative)
- The hidden orientation carries essentially NO information about E beyond
  what M already provides.

**Correction**: The initial report incorrectly characterized the M-E
relationship as "anti-correlation." The overall correlation is positive
(ρ = +0.355). The conditional slopes from peaks (-0.307) and troughs (+0.308)
change sign due to the conditional distribution of ΔM (predominantly negative
after peaks, positive after troughs), but this does not imply overall
anti-correlation.

### Verdict

The loops are a valid *geometric representation* of the staircase but carry
no independent arithmetic information. The hidden variables are fully
determined by M(x).

---

## Follow-Up: Geometric Characterization of Observable Oscillations

Per feedback: investigate the geometry as a descriptive mathematical object,
not as a carrier of hidden information.

### 1. Inter-Extremum Distances

In [1, 50000]: 22,365 extrema (11,188 peaks, 11,177 troughs).

| Statistic | Value |
|-----------|-------|
| Mean distance | 2.24 |
| Median | 2 |
| Std | 1.11 |
| Range | 1–9 |
| P5/P25/P75/P95 | 1 / 1 / 3 / 4 |

Distribution is heavily concentrated at small values: 66% of distances are
1 or 2. The maximum distance of 9 occurs once. This reflects the fact that
M(x) changes by at most 1 per step, creating rapid oscillation.

### 2. Excursion Amplitudes and Widths

| Statistic | Value |
|-----------|-------|
| Signed amplitude mean | +0.001 (essentially zero) |
| \|Amplitude\| mean | 1.36 |
| \|Amplitude\| median | 1 |
| \|Amplitude\| max | 3 |

Amplitude distribution: ±1 dominates (71% of excursions), ±2 next (22%),
±3 rare (7%). This is expected since M(x) steps by at most 1.

### 3. Signed and Absolute Area

- Signed area mean: -0.079, std: 28.6 (heavy tails from long-range excursions)
- Positive fraction: 41%
- Absolute area (total variation) mean: 2.36, median: 2, max: 4

The signed area has heavy tails because it measures cumulative deviation
from the starting level over the excursion — a few excursions span large
M(x) ranges even when short in x.

### 4. Curvature Proxy

Using second difference d²M/dx² at excursion midpoints:
- Mean: -0.006 (essentially zero)
- Std: 1.28
- Zero fraction: 25%

The curvature proxy is noisy and doesn't reveal clear structure — consistent
with M(x) being a discrete random-walk-like process rather than a smooth
curve with meaningful curvature.

### 5. Ascending vs Descending Excursions

| Property | Ascending (n=11,188) | Descending (n=11,176) |
|----------|---------------------|----------------------|
| Mean width | 2.238 | 2.233 |
| Median width | 2 | 2 |
| Mean \|Amp\| | 1.360 | 1.359 |
| Median \|Amp\| | 1 | 1 |
| Mean signed area | +1.159 | -1.319 |

**No significant asymmetry** in width or amplitude between ascending and
descending excursions. The signed area difference (+1.16 vs -1.32) is
expected by construction (area relative to starting level).

### 6. Scaling Across x-Ranges

| Range | Excursions | Mean width | Mean \|Amp\| | M(x) span |
|-------|-----------|------------|---------------|-----------|
| [100, 1000] | 408 | 2.194 | 1.333 | 19 |
| [1000, 5000] | 1,782 | 2.243 | 1.365 | 48 |
| [5000, 15000] | 4,455 | 2.244 | 1.364 | 85 |
| [15000, 30000] | 6,746 | 2.223 | 1.352 | 123 |
| [30000, 50000] | 8,927 | 2.240 | 1.362 | 184 |

**Local oscillation statistics are stationary** across x-ranges (mean width
constant at ~2.24, mean \|amplitude\| constant at ~1.36), while the M(x)
span grows approximately as √x. This is consistent with random-walk-like
behavior: local step properties are scale-invariant, but the overall range
expands with √x.

### 7. Predictive Power Test (Holdout)

Split: train on [1, 40000], test on [40000, 50000].

- Mean width: train=2.240, test=2.220
- Width distribution χ² test: χ²=5.99, df=8 → **NOT significant** (p > 0.05)
- \|Amplitude\| distribution χ² test: χ²=2.05, df=2 → **NOT significant**

The excursion statistics from the training range do NOT provide predictive
power about the holdout range beyond what stationarity already implies.
The geometry is descriptive, not predictive.

## Summary and Corrections

### What was corrected:
1. **M-E correlation**: ρ(M,E) = +0.355 (positive), not anti-correlation.
   The conditional sign flip between peaks and troughs reflects the
   conditional distribution of increments, not a global anti-correlation.
2. **√w scaling**: Local window fluctuation scaling is distinct from the
   global RH-relevant bound M(x) = O(x^{1/2+ε}). The former is observed;
   the latter remains unproven.
3. **Loop area Z-score**: Parameterization bias, not arithmetic discovery.
   The quantity \|ΔM\|·√Δx is a descriptive statistic (area proxy), not
   "oscillation energy" without further physical/mathematical interpretation.

### What survives from the original intuition:
The geometry is useful as a **descriptive representation**. It makes certain
properties easier to investigate and reason about:
- Local oscillation structure (extrema, excursions)
- Stationarity of local statistics across x-ranges
- The separation between local step properties (scale-invariant) and global
  range growth (~√x)

The continuous trajectory representation may make it easier to classify
oscillations into meaningful units — e.g., grouping consecutive excursions
into "episodes" based on amplitude or duration thresholds. This is an open
question worth pursuing.

### Final verdict:
The lifted oscillation hypothesis (hidden dimension carrying independent
arithmetic information) is **falsified**. The geometric representation is
**valid and useful as a descriptive tool**, but it does not reveal new
arithmetic structure beyond what's computable from M(x) alone.
