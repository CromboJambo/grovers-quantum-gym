# Lifted Oscillation Model — Investigation Results

Date: 2026-12-05
Status: Hypothesis investigated, partially supported as geometry, falsified as information carrier.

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
(w=16 to w=8192), consistent with random-walk-like behavior. Extrema are
dense: ~22,365 in [100, 100000] with mean spacing 4.5.

## Deliverable 2: Geometric Visualization

Two visualizations produced (PNG):

**`/tmp/lifted_oscillation_viz.png`** — Three panels:
1. The staircase M(x) over [5000, 8000] with ramps drawn between extrema
2. The square-free residual E(x) over the same range
3. Hypothetical lifted trajectory showing loops connecting staircase steps

**`/tmp/lifted_oscillation_analysis.png`** — Four panels:
1. M(x) with elliptical loop segments between consecutive extrema (zoomed [10000, 15000])
2. Distribution of loop areas (∝ |ΔM|·√Δx) vs segment length — log scale
3. **Asymmetry plot**: ΔM vs ΔE over segments, split by starting extremum type
   - From peaks: slope = -0.307 (when M drops from peak, E tends to rise)
   - From troughs: slope = +0.308 (when M rises from trough, E tends to rise too)
4. Loop orientation signal vs E(x): orientation correlates at ρ = -0.042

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
| New information? | ❌ W(T) ∝ M(T) | ❌ See falsification below |
| Loop area meaning | N/A (no loops in projection) | ∝ |ΔM|·√Δx per segment |

**Key finding**: Neither parameterization adds information beyond what's
already encoded in M(x). The hidden variables are deterministic functions
of the observable data.

## Deliverable 5: Falsification Experiment

### Question
Do the hidden loops carry arithmetic information NOT present in the 2D
projection M(x)?

### Method
1. **Random trajectory test**: Generate 1000 random elliptical trajectories
   connecting the same extrema with random loop radii b_k ~ Uniform(0, √Δx).
   Compare loop area distributions to the "real" trajectory.
   
2. **Orientation correlation test**: Compute a loop orientation signal
   (+1 ascending segments, -1 descending) and correlate with E(x).

### Results

**Test 1 (Random trajectories)**:
- Real loop areas: mean = 0.831
- Random loop area means: mean = 0.416 ± 0.002
- Z-score: 6685.7 (extremely significant)
- **BUT**: This is a bias in the parameterization (real b_k = √Δx always,
  random b_k < √Δx). Not a meaningful signal.

**Test 2 (Orientation correlation)**:
- Correlation(loop orientation, E(x)): ρ = **-0.042**
- Correlation(M(x), E(x)): ρ = **+0.355**
- The hidden orientation carries essentially NO information about E beyond
  what M already provides.

**Test 3 (Asymmetry detection)**:
- Corr(ΔM, ΔE) from peaks: -0.307
- Corr(ΔM, ΔE) from troughs: +0.308
- The sign flip is expected from the conditional distribution of ΔM
  (predominantly negative after peaks, positive after troughs). This is
  a consequence of M-E anti-correlation, not evidence for hidden structure.

### Verdict

**The lifted oscillation hypothesis is falsified as an information carrier.**

The loops are a valid *geometric representation* of the staircase — they
provide a continuous interpolation between discrete steps and make the
oscillatory structure visually apparent. However:

1. The hidden phase/depth variables are deterministic functions of M(x).
2. They do not correlate with E(x) or any other arithmetic quantity more
   strongly than M(x) itself does.
3. The apparent asymmetry (peaks vs troughs) is explained by the known
   M-E anti-correlation and the conditional distribution of increments.

**What survives**: The geometric picture is useful for *visualization* and
for thinking about the staircase as a trajectory with local structure
(segments between extrema, loop areas as a measure of oscillation energy).
The quantity |ΔM|·√Δx per segment is a reasonable proxy for "oscillation
energy" in that region.

**What does not survive**: The idea that there is a hidden dimension θ or z
that carries arithmetic information invisible in the 2D projection. Any
such information would have to be computable from M(x) alone, since both
parameterizations are deterministic functions of the observable data.

### Connection to Riemann Hypothesis

The doc correctly warns against reinterpreting Re(s)=1/2 as a "half-turn."
The lifted model does not provide a geometric derivation of RH. The √x
scaling of M(x) amplitudes (observed in multiscale analysis) is consistent
with RH's prediction M(x) = O(x^{1/2+ε}), but this scaling is visible in
the 2D projection already — no lifting required.

## Summary

The lifted oscillation model is a useful *visualization tool* and a valid
*geometric reinterpretation* of the Möbius staircase. It does not reveal
new arithmetic structure or provide a path to proving RH. The loops are
real as geometry (segments between extrema with measurable areas), but they
are not "hidden" in any informational sense — they are fully determined by
the observable M(x).

The most interesting quantitative finding is the per-segment oscillation
energy |ΔM|·√Δx, which could be useful for characterizing local arithmetic
behavior without invoking hidden dimensions.
