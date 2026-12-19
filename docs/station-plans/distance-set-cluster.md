# Station Plan: Euclidean Distance Sets Cluster

Status: **shipped** as `distance_sets` (Dec 2026 — station ef9c69b; bumped to 0.1.0 with the DistanceSetCertificates formalization, f6e8f00) · sources vendored in `papers/euclidean_distance_sets/` · see Build outcome below
Families: OAI 073 (Falconer), 166 (higher-dim Erdős distinct distances — unformalized), 167 (planar pinned +
unit distances)

## Arc fit

Direct continuation of the distance-geometry thread (MDS / MagnitudeGeometry): what do finite distance sets
determine, and how few distances can n points force? The cluster spans measure-theoretic (Falconer),
extremal-combinatorial (Erdős), and pinned/unit-distance regimes — the finite-point-set end of it is exactly
gym-shaped (integer squared distances are decidable exact arithmetic).

## Source material

See `papers/euclidean_distance_sets/README.md` for the paper table, Lean scope quotes, and caveats.
Lean entry points: `lean/docs/{073,167}.md` → upstream `lean/ComparatorChallenges/{PinnedDistances,PlanarUnitDistances}.lean`.

## Proposed station design

Working name: `distance_sets`.

### Executable checkpoints (exact arithmetic, Rust)

1. **Grid extremality.** Integer grids ℤᵈ and sub-grids: |Δ(P)| via squared-distance multisets in pure integer
   arithmetic; verify the n^(2/d) scaling of paper 02's theorem against grid constructions at small n
   ("matches the integer-grid order" is directly checkable).
2. **Pinned-distance fibers (family 167).** Rational-coordinate planar sets: histogram distances from each pin
   (compare squared distances exactly as integers); measure fiber rarity — fraction of pins determining fewer
   than n^(1−ε) distinct distances should vanish empirically; mirrors the Lean scope's fiber-rarity form.
3. **Unit-distance counting.** Planar configurations (lattice subsets, random rational sets): count exact
   unit-distance pairs (squared distance = 1 — fully decidable); check the power-saving behavior ≤ C·n^β with
   β < 4/3 at moderate n; compare against known constructions during build (do not assert specifics now).
4. **Falconer threshold (honest simulation).** Cantor-type dusts of varying box dimension in ℝ²: δ-net distance
   coverage on grids; locate the dim > d/2 = 1 separation empirically at finite resolution. Label clearly as
   heuristic — the analytic content is not exact-checkpointable; this experiment visualizes the threshold, it
   does not verify the theorem.

### Experiments (simulation-level)

- Random rational point sets in ℝᵈ: |Δ(P)| distributions vs n^(2/d) across d = 2..5.
- Optional extension (not vendored): finite Euclidean Ramsey configuration search — enumerate small
  configurations + colorings, detect monochromatic congruent copies; exact combinatorics that fits the gym
  shape and connects to the Sep 23 classification paper's tensor criterion.

### External formalization engagement

Engage comparators for 073 and 167 (both papers of 167 have named comparator files). Paper 02 (family 166)
has **no external formalization** as of Dec 15 — its constant c_d stays paper-claimed; the grid experiments
provide independent finite evidence, not verification. Say so explicitly in station output.

## Version path (per refined policy)

- Start **0.0.x**, `formalized: false`.
- Earn **0.1.0** only with audited in-repo Lean for the station's own claims — candidate library
  `DistanceSetCertificates`: decidable lemmas about distance multisets of explicit grid configurations
  (finite, exact). Theta-lift precedent applies.

## Verification tasks before build

1. Resolve the `lean/docs/167.md` ambiguity: "The separate unit-distance power-saving theorem is not
   included" appears immediately before a paragraph describing the unit-distance formalization — read the
   full scope doc + both comparator files; likely a formulation-scope nuance (paper's O(n^(4/3−δ)) vs Lean's
   C·n^β form).
2. Confirm 073's linked statements (all-dimensional + planar case) against the comparator table.
3. pdftotext math-mangle check on Δ(P) notation and exponent claims before quoting.
4. Re-check family 166 for a Lean link at station-build time (repo coverage grows; Dec 15 state had none).

## Effort & ordering

Medium: cleanest finite experiments of the three clusters (integer squared distances everywhere), but the
Falconer core resists exact checkpointing and family 166 carries the highest verification burden. Recommended
build order: **third** — after `lattice_energies` and `projection_convex`. Cheapest to start if the user
prefers quick wins: checkpoints 1–3 are self-contained integer arithmetic.
---

## Scope remap (Dec 2026, pre-build — supersedes the proposed design above)

All four pre-build verification tasks resolved against upstream `build/` LaTeX
sources and current repo state (`d8a83e95f`, unchanged since Dec 15):

1. **167.md ambiguity resolved** — paragraph-boundary artifact, not a conflict:
   the pinned-scope paragraph ends "The separate unit-distance power-saving
   theorem is not included" (i.e., excluded from the *pinned* formalization);
   the next paragraph describes the separate `PlanarUnitDistances.lean`
   formalization in C·n^β form with 1 ≤ β < 4/3 — equivalent to the paper's
   O(n^(4/3−δ)) (the paper itself states the equivalence). Both comparator
   files exist: `PinnedDistances.lean`, `PlanarUnitDistances.lean`.
2. **073 confirmed** — scope doc links both `PlanarFalconer.lean` and
   `FalconerAllDimensions.lean`; statement verified verbatim: every integer
   d ≥ 2, compact E ⊂ ℝᵈ with Hausdorff dimension > d/2 ⇒ distance set has
   positive Lebesgue measure.
3. **Theorem statements verified from LaTeX** (not pdftotext):
   - Paper 02 thm:main: for every integer d ≥ 3, ∃c_d > 0 s.t. every finite
     P ⊂ ℝᵈ of n ≥ 2 distinct points has |Δ(P)| ≥ c_d·n^(2/d). The paper also
     explains why the constant factor matters (an n^(2/d−o(1)) estimate does
     not imply it) — narrative material for the station.
   - Paper 03: k_P(x,y) = |{z ∈ P∖{x} : ‖z−x‖₂ = ‖y−x‖₂}| (counts y itself,
     per-pin, not pooled); D_x(P) = {‖y−x‖₂ : y ∈ P∖{x}}; thm:main: F_n(s) → 0
     for every fixed s > 0, uniform over configurations, no explicit rate;
     cor:pins: fraction of pins with |D_x(P)| < n^(1−ε) tends to 0. The paper
     notes an exceptional set is necessary (circle + center: the center sees
     one nonzero distance) — checkpointable exactly via lattice circles.
   - Paper 04 thm:main: ∃ absolute 0 < C < ∞ and 1 ≤ β < 4/3 with u(n) ≤ C·n^β
     for every n ≥ 0, u(n) = max unit-distance unordered pairs over n-point
     planar sets. Matches the scope doc exactly.
4. **Family 166 still has no Lean link** at current upstream state — paper 02's
   constant c_d stays paper-claimed; grid experiments are independent finite
   evidence, not verification. Say so in station output.

### Remapped station design (working name `distance_sets`, 0.0.1, formalized: false)

**Section 1 — Grid extremality (paper 02 / family 166).** Exact |Δ(P_k)| for
P_k = {0..k−1}^d, d = 2,3,4, via integer squared-distance multisets; grid
families make n^(2/d) = k² integral so the ratio |Δ|/n^(2/d) is exact.
Classical certification of the counting machinery: Lagrange four-square
(d = 4 context) and Legendre three-square theorem (d = 3 context), labeled
classical (not from vendored papers). d = 2 reports the slower n/sqrt(log n)-type
ratio decay as labeled empirical evidence for the planar conjecture context.
Random-set contrast at matched n (grids are far from generic — that is why they
are extremal). No external formalization exists for family 166: stated plainly.

**Section 2 — Pinned-distance fibers (paper 03 / family 167).** Exact fiber
sizes k_P(x,y) and |D_x(P)| per pin on structured sets; D₄ orbit-consistency
check on square grids (symmetry group preserves fibers — exhaustive for all
pin orbits, a structural self-check of the fiber machinery); the paper's
circle+center exception realized exactly via lattice points on x²+y² = r²
(r = 5, 25, 65 — Gaussian-integer factorization; point counts verified against
r₂(r²) by Jacobi, bridging to Section 3); finite-n fiber-rarity histograms at
exact integer thresholds (floor n^s via integer roots), labeled empirical
against the limit claim F_n(s) → 0.

**Section 3 — Unit distances and two squares (paper 04 / family 167).** Exact
unit-distance pair counts on integer lattices (formula 2m(m−1) verified against
brute force); counting machinery certified by two classical identities, both
verified exactly: Jacobi two-square theorem r₂(s) = 4(d₁(s) − d₃(s)) for all
s ≤ S, and the Gauss circle partial-sum identity Σ_{s≤N} r₂(s) = #{(a,b) ∈ ℤ² :
a²+b² ≤ N}. Lattice sparsity note: ~2n unit pairs ≪ n^(4/3−δ); the paper's δ
is not extractable from finite data — labeled.

**Section 4 — Falconer attribution (paper 01 / family 073).** Simulation DROPPED:
Hausdorff dimension > d/2 ⇒ positive Lebesgue measure of Δ(E) is a limit
concept with no honest finite proxy (even rational Cantor nets give exact
squared distances whose *measure* says nothing about the continuum dust). A
δ-net float experiment would be theater without certificate content; every
other section produces exact checks. Replaced by: verbatim theorem statement
(verified above), lean/docs/073.md scope quote, comparator links, and a precise
"why no finite certificate exists" note. Cross-reference: `multidimensional_scaling`
station (MDS thread) + wiki Formalization-MagnitudeGeometry page.

**Dropped:** optional finite Euclidean Ramsey extension (not vendored material).

**Exact-arithmetic helpers:** copy the regression-tested core pattern from
`src/projection_convex/exact.rs` (ipow with the skip-final-square fix; both
pinned bugs must not regress), plus new integer-only helpers (isqrt, divisor
counts d₁/d₃). No Rat needed beyond ratio display — all core claims are integer.

**Version path:** 0.0.1, `formalized: false`. Future 0.1.0: audited in-repo
Lean library `DistanceSetCertificates` (decidable distance-multiset lemmas for
explicit configurations), theta-lift precedent.

## Build outcome (Dec 2026, commit ef9c69b)

Shipped as ONE station `distance_sets` at 0.0.1 `formalized: false`, per the
remap above. Decisions the remap left open, resolved at build time:

- **Falconer**: attributed (station section 4), statement quoted verbatim from
  lean/docs/073.md; no simulation, reason stated in-station. Confirmed correct
  call — every other section produces exact checks.
- **Grid table ranges**: d=2 k=8..24 (planar context), d=3 k=6..12, d=4 k=5..9
  (theorem range); ratios exact integers over k² since n^(2/d) = k².
- **D₄ orbit check** added beyond the remap sketch: exhaustive fiber-multiset
  consistency over all pin orbits, k=4..10 — group theory certifies the fiber
  code itself (orbit counts match known D₄ structure: k=4 → 3, k=5 → 6).
- **Circle+center** realized via Gaussian integers at r ∈ {5, 25, 65}; point
  counts certified by Jacobi r₂(r²) = 4(d₁−d₃) (12/20/36 points).
- **Three bring-up bugs fixed and pinned**: isqrt doubling-seed stall below
  sqrt for n > 2^124 (bit-length seed now); negative box positions in
  difference-vector counts when |v_y| > bound; unit-square fiber test
  expectation ([1,2], implementation was right).
- 22 tests; suite 523 passed / 0 failed.

**Version path held**: 0.0.1. The 0.1.0 gate is the audited in-repo library
`DistanceSetCertificates` (decidable distance-multiset lemmas for explicit
configurations + D₄ fiber-invariance theorem), theta-lift precedent — Jacobi /
Lagrange / Legendre stay attributed classical inputs unless a Mathlib check at
formalization time says otherwise.
