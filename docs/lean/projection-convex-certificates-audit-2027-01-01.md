# ProjectionConvexCertificates audit — 2027-01-01 (increment 1: Hanner recursion core)

## Scope

Wave-2 campaign first increment for the projection-convex cluster
(`docs/station-plans/projection-convex-cluster.md`, survey pick in
`docs/station-plans/formalization-survey-wave2-2027-01.md`). Library:
`lean/ProjectionConvexCertificates.lean` (new lean_lib), mirroring the family-087
checkpoints in `src/projection_convex/mahler.rs`.

Increment 1 formalizes the **Hanner recursion core** — paper 01's two body operations
(⊕∞ Cartesian product, ⊕₁ convex-hull join) over the interval [−1,1], with the three
closure identities:

| Theorem | Statement | Station checkpoint mirrored |
|---|---|---|
| `product_eq_four_pow_div_factorial` | ∀ t, P(t) = 4^dim(t)/dim(t)! exactly | `mahler.rs::hanner_sweep` — >100 trees dim ≤ 5, exact rational check |
| `volume_mul_polar_volume_eq_product` | ∀ t, \|t\| · \|t°\| = P(t) | sweep's third check (volume × polar-volume consistency) |
| `product_polarTree_eq` | ∀ t, P(t°) = 4^dim(t)/dim(t)! | corollary of Theorem 1 + `dim_polarTree` |

Supporting: `Hanner` inductive type, `dim`/`volume`/`product`/`polarTree` recursions
(clause-for-clause mirrors of `mahler.rs`, paper 01 eq:sum-volumes / eq:sum-products /
eq:sum-polars), `dim_polarTree`, and the division-free binomial engine
`choose_mul_cast` (mathlib's `Nat.choose_mul_factorial_mul_factorial`, cross-multiplied
form — matching the station's exact-integer idiom).

**Strengthening note**: Theorem 1 is proved by structural induction over ALL Hanner
trees; the Rust checkpoint enumerates only dim ≤ 5. The Lean result strictly subsumes
the enumeration (a strengthening, not a weakening); the enumeration remains as the
executable checkpoint.

## Evidence

- Probe: `lean/probe-pc-certificates.lean` — elaborated green (0 errors / 0 warnings,
  ~1.5s) before splicing; kept as the checkpoint artifact.
- Forced recompile: `touch ProjectionConvexCertificates.lean && lake build
  ProjectionConvexCertificates` → exit 0. Code-level linter warnings: **0**. The only
  log lines are the package-level module-system advisory ("imports ... from package
  `mathlib`, which is designed for use with the module system") — environmental noise
  every non-module mathlib importer in this repo emits at olean-write time (PvsNP's
  build emits 143 identical advisories); see the module-keyword finding below.
- Axiom receipts (build log + import check): all three theorems depend on
  `[propext, Classical.choice, Quot.sound]` only — no `sorryAx`.
- **Olean import smoke check** (per-increment acceptance gate): a fresh file with
  `import ProjectionConvexCertificates` + `#check` of all three theorems and
  `Hanner.rec` resolves against the compiled olean; `#print axioms` through the import
  is clean.

## Finding: the `module` keyword breaks legacy olean export

The import smoke check initially failed — declarations unknown after import, despite
green in-file receipts. Root cause isolated by minimal experiment (ModuleProbeA/B):

- Lean 4.37 mathlib is built with the new **module system**; non-module files that
  import it get the advisory above suggesting `module` at file start.
- A file starting with `module` compiles into an olean whose declarations are **not
  exported** to the legacy `import` mechanism (direct compile: "incompatible header";
  lake build: readable-but-empty olean — ThreeObserversCertificates.olean is 2.3 KB
  with zero declaration-name atoms).
- In-file `#print axioms` receipts (the house verification idiom) elaborate against
  the source environment and therefore **cannot catch this** — only an import smoke
  check can.

This file was fixed before landing (targeted imports: `Mathlib.Data.Nat.Factorial.Basic`
+ `Mathlib.Algebra.Field.Basic` + `Mathlib.Tactic`; no `module`). The same latent defect
affects 12 other repo files that start with `module` (ThreeObserversCertificates,
ThetaLiftMechanism, NumberTheoryRSA, RiemannHypothesis, ConcreteGroups,
DistanceSetCertificates, LatticeEnergyCertificates, TensorRankCertificates, TM, TU,
VPvsVNP, ScratchRT) — their declarations are currently un-importable. Repo-wide fix
tracked as a separate commit (remove `module`, rebuild, per-library import check).

## Fidelity notes

- The station computes over normalized i128 num/den pairs; this library works over ℚ.
  Normalization preserves values, so the identities agree; the recursions mirror
  `mahler.rs` clause-for-clause (including the β = k!·l!/(k+l)! join factor and the
  operation-swapped polar recursion).
- Rational identities are proved with `div_eq_div_iff`/`eq_div_iff` cross-multiplication
  + `field_simp` + `ring` chains — never kernel `decide` on ℚ division (per the
  lean-port-recipe rule: no decidability claims over matrices/rationals beyond exact
  numeric identities).
- The induction step's regrouping uses explicit `have hreg : ... := by ring` steps so
  the IH patterns (`a.volume * a.polarTree.volume`) stay syntactically adjacent — the
  idiom that survived three probe iterations.

## Deferred increments (recorded for inc 2–4)

1. **Simplex Santaló instances** (n = 2..5: product at centroid = (n+1)^(n+1)/(n!)²,
   `mahler.rs::simplex_santalo`) — needs the polar-vertex verification chain (Cramer
   candidates + feasibility), hand-verified for n=2 this session (det 27, product
   (1/2)·(27/2) = 27/4 ✓).
2. **Projection-body certificates** (`projection_bodies.rs`): simplex facet Gram
   identity d∈2..6, R_d(T_d) = (d+1)·d^d/d!, R_n(Q_n) = 2ⁿ, ΠT₂ hexagon area = 3, and
   the Brannen counterexample ratio 5588869/5505024 > 1.
3. **Cone-lift structural checks** (cluster plan checkpoint family 3).
4. **Family-enumeration mirror + anchor polar-vertex mirrors** (square↔diamond product
   8; cube↔octahedron product 64/3; octagon strict product 28/3 > 8).

## Version note

Station `projection_convex` stays at **0.0.1**: the station's claims span all three
checkpoint families (Mahler/Hanner, projection bodies, cone lifts); increment 1 covers
only the Hanner core. Version bump waits until the family is fully formalized (or an
explicit partial-claim scoping decision is recorded).
