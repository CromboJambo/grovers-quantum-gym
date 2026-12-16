# Station Plan: Euclidean Distance Sets Cluster

Status: **draft** (Dec 2026) · sources vendored in `papers/euclidean_distance_sets/` · no station code yet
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