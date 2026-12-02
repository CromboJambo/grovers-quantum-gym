# Asymmetric Accumulation \& Oscillatory Compression

## Experimental Specification — Rust Discovery / Lean Verification

### 1\. Research objective

Investigate whether the apparent oscillatory structure in the distribution of nontrivial Riemann zeta zeros can be better understood through a model of asymmetric accumulation, redistribution, and progressive compression.

The central speculative proposition:

**An underlying progressive quantity accumulates additively, while its available geometric separation is redistributed and compressed through an asymmetric oscillatory process.**



The apparent oscillation may therefore reflect the geometry of accommodation rather than simple positive/negative displacement around a fixed center.

This is a hypothesis, not an established property of the zeta zeros.

The goal is to discover whether this model explains measurable features better than conventional smooth-density and spacing models.

---

### 2\. Conceptual hypotheses

Investigate these independently. Do not assume they are all true or that they describe one mechanism.

**H1 — Additive progression**

The underlying progression is monotonic:

P(n+1) = P(n) + δ(n)

where δ(n) \> 0.

Oscillation does not reverse accumulated progression.

**H2 — Asymmetric redistribution**

Available space is divided into two components:

G(n) = G\_left(n) + G\_right(n)

The two components need not be equal.

Investigate whether their changes are correlated but asymmetric.

**H3 — Center/boundary ambiguity**

A central oscillation point may be mistaken for a boundary when observed from an alternate direction.

Distinguish:

- Actual geometric boundaries.
- Internal oscillation points.
- Apparent boundaries produced by observation.

**H4 — Progressive compression**

Previously established gaps may experience cumulative compression in a transformed representation as progression continues.

Determine whether this is:

- Actual movement of boundaries.
- Coordinate-dependent compression.
- Normalization-induced compression.
- A statistical artifact.

Important: actual Riemann zero ordinates are fixed. A historical raw gap between two zeros cannot physically shrink merely because additional zeros are subsequently considered. Any apparent historical compression must be demonstrated as a change of representation or a different mathematical quantity.

**H5 — Half-cycle accumulation**

A rotating or rolling process may accumulate an increment preferentially during one portion of its cycle.

Investigate whether an asymmetric accumulation function can generate the observed distribution without requiring symmetric oscillation.

**H6 — Expansion enables compression**

Expansion and compression may be coupled processes.

Newly accumulated space may subsequently be redistributed or compressed.

Investigate whether the resulting system exhibits:

- Monotonic cumulative progression.
- Bounded oscillatory displacement.
- Increasing density.
- Decreasing characteristic spacing.

---

### 3\. Rust implementation: experimental engine

Build an isolated experimental module.

Suggested organization:

- `progression.rs`
- `asymmetry.rs`
- `compression.rs`
- `perspective.rs`
- `rolling.rs`
- `zero_data.rs`
- `experiments.rs`

Keep the existing Riemann calculations separate from speculative mechanics.

#### Experiment A: Baseline zero geometry

Use high-precision, independently sourced nontrivial zero ordinates.

Calculate:

- Consecutive zero spacing.
- Local mean spacing.
- Left and right neighboring gaps.
- Centered local spacing.
- Normalized spacing.
- Cumulative zero count.

Define:

d\_n = γ\_(n+1) - γ\_n

The leading smooth-density prediction is:

ρ(T) = ln(T/2π) / 2π

And the corresponding mean spacing:

μ(T) = 2π / ln(T/2π)

Calculate unfolded spacing:

s\_n = d\_n / μ((γ\_n + γ\_(n+1))/2)

This is the baseline against which all new models must compete.

#### Experiment B: Center versus boundary

For each zero, construct a three-point neighborhood:

(γ\_(n-1), γ\_n, γ\_(n+1))

Calculate:

G\_left = γ\_n - γ\_(n-1)

G\_right = γ\_(n+1) - γ\_n

Define asymmetry:

A\_n = (G\_right - G\_left) / (G\_right + G\_left)

Properties:

- A\_n is bounded between -1 and 1.
- A\_n = 0 indicates equal neighboring gaps.
- Sign indicates which side has greater spacing.
- Magnitude measures local asymmetry.

Investigate whether apparent center/boundary transitions correspond to identifiable changes in A\_n.

Do not interpret A\_n as proof of a physical oscillation.

#### Experiment C: Directional perspective

Construct two coordinate representations of the same underlying data.

Left-facing representation:

- Observe progression from lower to higher ordinates.

Right-facing representation:

- Observe the same neighborhood from higher to lower ordinates.

Test whether the apparent center and boundary classifications change.

Required checks:

- Which quantities remain invariant?
- Which quantities change sign?
- Which quantities change magnitude?
- Does reversing observation twice recover the original representation?
- Is there a directional asymmetry that survives reversal?

Do not equate coordinate reversal with physical inversion.

#### Experiment D: Historical gap compression

Treat each original gap as a cohort.

For every gap, retain:

- Original index.
- Original width.
- Original midpoint.
- Current transformed width.
- Age in subsequent progression steps.

Test candidate compression laws:

1. Reciprocal:
   G(k,n) = G(k,k) / (1 + λ(n-k))
2. Exponential:
   G(k,n) = G(k,k) exp(-λ(n-k))
3. Logarithmic:
   G(k,n) = G(k,k) / (1 + λ ln(1+n-k))
4. Power law:
   G(k,n) = G(k,k) / (1+n-k)^α

These are candidate mathematical models, not assumptions about actual zero spacing.

Compare:

- Raw historical gaps.
- Locally normalized historical gaps.
- Gaps under evolving coordinate transformations.

A model that only compresses after normalization must be identified as such.

#### Experiment E: Rolling accumulation

Implement a discrete rolling model.

State:

- P: cumulative progression.
- R: effective radius.
- θ: phase.
- G\_left: available left space.
- G\_right: available right space.

Test:

P\_(n+1) = P\_n + δ\_n

R\_(n+1) = R\_n + a(θ\_n, R\_n)

where a is a nonnegative accumulation function.

Start with a half-cycle accumulation function:

a(θ,R) = q(R) when θ is in the accumulation half-cycle, otherwise zero.

Compare against:

- Uniform accumulation.
- Symmetric accumulation.
- Half-cycle accumulation.
- Phase-shifted accumulation.

Investigate whether the changing radius creates nonlinear growth in circumference:

C = 2πR

Determine whether this produces an observable asymmetry or whether the effect disappears under a simpler coordinate transformation.

#### Experiment F: Expansion and compression coupling

Implement:

G\_(n+1) = G\_n + E\_n - C\_n

where:

- E\_n is newly accommodated space.
- C\_n is compression.

Test:

- Constant expansion.
- Constant compression.
- Expansion dependent on radius.
- Compression dependent on accumulated progression.
- Compression dependent on gap age.

Track cumulative expansion and compression separately.

Never allow a reduction in observed gap to silently subtract from cumulative progression.

#### Experiment G: Nearest overlap and nearest gap

Investigate whether apparent overlap events are actually consequences of opposing gap measurements.

Record:

- Nearest left-side gap.
- Nearest right-side gap.
- Their relative offsets.
- Apparent intersections.
- Actual intersections under the defined geometry.

Test whether the nearest overlap and nearest gap have a stable relationship as the scale increases.

Do not assume a universal constant exists.

---

### 4\. Model comparison

Compare the speculative model against conventional alternatives.

Required baselines:

1. Smooth Riemann zero density.
2. Standard unfolded nearest-neighbor spacing.
3. GUE/Wigner-Dyson spacing statistics.
4. Simple reciprocal contraction.
5. Exponential contraction.
6. Power-law contraction.
7. Asymmetric accumulation model.

Use:

- In-sample fitting.
- Out-of-sample prediction.
- Residual analysis.
- Parameter sensitivity.
- Multiple disjoint ordinate ranges.

A model must outperform simpler explanations to justify additional complexity.

Avoid fitting the same data used to discover a relationship and then presenting that fit as independent confirmation.

---

### 5\. Lean 4: formal verification

Lean is not responsible for discovering the mechanism.

Its job is to establish what follows mathematically once a model is defined.

Create a separate formalization.

Suggested modules:

- `Progression.lean`
- `Intervals.lean`
- `Asymmetry.lean`
- `Perspective.lean`
- `Compression.lean`
- `Accumulation.lean`
- `Invariants.lean`

#### Theorem group A: Additive progression

Given:

δ(n) \> 0

Prove:

P(n+1) \> P(n)

And by induction:

m \< n → P(m) \< P(n)

#### Theorem group B: Redistribution

Given:

G(n) = L(n) + R(n)

Prove the conditions under which redistribution preserves total available space.

Distinguish conservation from expansion.

#### Theorem group C: Directional equivalence

Define left and right observation transformations.

Investigate:

- Involutive transformations.
- Invariant quantities.
- Coordinate equivalence.
- Conditions for recovering the original representation.

Do not assume every directional transformation is an involution.

#### Theorem group D: Compression

Given a positive gap and a positive compression factor:

G\_(n+1) = q(n)G\_n

where 0 \< q(n) \< 1.

Prove:

- Positivity.
- Monotonic decrease.
- Conditions for convergence to zero.
- Conditions for nonzero limiting separation.

#### Theorem group E: Coupled expansion and compression

Given:

G\_(n+1) = G\_n + E\_n - C\_n

Prove conditions under which:

- Cumulative progression remains increasing.
- Available separation decreases.
- Available separation remains positive.
- The system converges or diverges.

#### Theorem group F: Historical invariance

Formalize the fact that fixed original coordinates retain their original separation.

If a transformed representation exhibits compression, explicitly identify the transformation responsible.

This prevents confusing an invariant mathematical quantity with a changing observation.

---

### 6\. Data integrity and reproducibility

Every experiment must record:

- Input zero dataset and source.
- Precision.
- Ordinate range.
- Model version.
- Parameters.
- Random seed, if applicable.
- Results.
- Failed experiments.
- Residuals.
- Reproduction command.

Use deterministic Rust tests wherever possible.

Use property-based testing for general recurrence behavior.

Lean proofs must not depend on numerical observations or unverified external assumptions.

No theorem should be presented as proving the Riemann Hypothesis unless it actually establishes the required statement about all nontrivial zeros.

---

### 7\. Deliverables

Rust:

- Reproducible experiment runner.
- Baseline measurements.
- Competing model implementations.
- Parameter comparison.
- CSV output.
- Regression tests.

Lean:

- Formal definitions.
- Proven invariants.
- Proven monotonicity properties.
- Proven convergence results under explicit assumptions.
- Documented unproven conjectures.

Research report:

- Which hypotheses survived testing?
- Which were contradicted?
- Which effects were artifacts of normalization?
- Which effects were already explained by standard zero statistics?
- Does asymmetric accumulation provide any predictive advantage?

### 8\. Acceptance criteria

Do not declare the theory supported merely because a graph resembles the proposed mechanism.

At least one novel, quantitative, out-of-sample prediction must distinguish the model from existing baselines.

A negative result is valuable.

The objective is not to prove the analogy correct. It is to discover whether the analogy exposes a mathematical structure that conventional representations overlook.

---

## Research principle

**Progression, accommodation, and observation must remain separate quantities.**

Do not normalize them into one variable prematurely.

The central question:

Can an additive, monotonically progressive process generate an apparently oscillatory, asymmetrically compressed observable structure through changing geometric accommodation?

That is the experiment.