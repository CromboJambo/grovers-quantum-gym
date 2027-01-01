# ProjectionConvexCertificates audit — 2027-01-01 (increments 1–5: Hanner recursion core, simplex Santaló instances, projection-body certificates, cone-lift structural core + sample-based certificates)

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

## Increment 2 — simplex Santaló instances (n = 2..5)

Mirrors `mahler.rs::simplex_santalo` (paper 02): the standard simplex
Δ_n = conv(0, e₁..e_n) at its centroid c = 𝟙/(n+1), shifted body Δ' = Δ − c with
vertices vᵢ = uᵢ/(n+1), integral normals u₀ = −𝟙 and uᵢ = (n+1)eᵢ − 𝟙. The polar
Δ'° = {x : ⟨uᵢ,x⟩ ≤ n+1} gets its vertices from drop-one-constraint exact Cramer
solves; the station checks every candidate feasible against the dropped constraint
and |Δ'|·|Δ'°| = (n+1)^(n+1)/(n!)² for n = 2..5 by exact rational arithmetic.

| Theorem | Statement | Station checkpoint mirrored |
|---|---|---|
| `santalo_feasibility_identity` | generic: Σuᵢ = 0 + all active constraints at equality ⟹ dropped constraint = −n(n+1) | the Σuᵢ = 0 feasibility argument in the station's docstring |
| `santalo_cert_n2`..`n5` | per-n bundles: Σuᵢ = 0, all active constraints = n+1, feasibility, \|edge det\| = (n+1)^(n+1) — kernel `decide` over ℤ | Cramer candidate verification + edge determinant |
| `santalo_product_n2`..`n5` | (1/n!)·(\|det\|/n!) = (n+1)^(n+1)/(n!)² for n = 2..5 | `SimplexCheck::product_at_centroid == bound` |

Data provenance: exact values generated by a Python mirror of the station's algorithm
(integral Bareiss determinants + Cramer solves over ℚ), cross-checked against the
station's own bound formula — all four products match (27/4, 64/9, 3125/576, 81/25);
candidates have the clean closed form y⁽⁰⁾ = (n+1)·𝟙, y⁽ᵏ⁺¹⁾ = −(n+1)e_k, feasibility
value uniformly −n(n+1), edge determinants ±(n+1)^(n+1). The closed forms are encoded
as `santaloU`/`santaloY`/`santaloEdges` (no hardcoded data dumps); per-n obligations
close by kernel computation (`decide`, with `maxRecDepth 4000` for n ≥ 3 — the Fin
quantifier reduction depth scales with n).

**Scope honesty**: the certificate covers the station's arithmetic chain (candidate
solutions, feasibility, determinants, volume product). The structural claim that the
candidate polytope IS the polar (no other vertices) is the station's Σuᵢ = 0 argument —
certified here in generic form by `santalo_feasibility_identity`; full polytope duality
(mathlib convex-geometry machinery) remains a future strengthening, matching the
station's own comment ("if the polar is a simplex on these n+1 vertices").

### Increment 2 pitfalls (pinned-mathlib API drift + kernel limits)

- Module paths drifted: determinants live in `Mathlib.LinearAlgebra.Matrix.Determinant.Basic`
  (not `...Determinant`); big-operator sums in `Mathlib.Algebra.BigOperators.Group.Finset.Sigma`
  (`BigOperators.Basic` no longer exists; `Finset.sum_comm` is the to_additive of
  `prod_comm` declared there).
- `Finset.not_mem_erase` does not exist — it is camelCase `Finset.notMem_erase`
  (Data/Finset/Erase.lean); likewise `Finset.ne_of_mem_erase` for membership → ≠.
- `Finset.card_univ` bridges `Finset.card univ` ↔ `Fintype.card` before `Fintype.card_fin`.
- The `∑ x in s, f x` binder notation did not elaborate from these imports — explicit
  `Finset.sum s (fun x => ...)` is the robust form.
- `rw [← Finset.insert_erase ...]` rewrites EVERY `univ` occurrence including inside
  `erase` on the goal's other side — use a term-mode `congrArg` equality instead of
  rewriting into a hypothesis chain.
- Kernel `decide` on nested Fin quantifiers hits default recursion depth for n ≥ 3;
  `set_option maxRecDepth 4000 in` per theorem is the fix (n=2 closes at default).

## Increment 3 — projection-body certificates (paper 05)

Mirrors `projection_bodies.rs`: facet Gram identities for T_d, the simplex/cube
projection ratios, the independent dim-2 hexagon anchor, and the Brannen
counterexample chain.

| Theorem | Statement | Station checkpoint mirrored |
|---|---|---|
| `facet_cert_d2`..`d6` | every facet of T_d: det(G_F) = \|â_F\|² (exact ℤ) + Minkowski closure Σâ_F = 0 | `verify_simplex_facets` / test `simplex_facet_gram_identity_d2_to_d6` |
| `ratio_d2`..`d6` | R_d(T_d) = \|ΠT_d\|/\|T_d\|^(d−1) = c_d = (d+1)·d^d/d! | `simplex_ratio` / test `simplex_projection_ratio_matches_cd` |
| `cube_ratio_n2`..`n5` | R_n(Q_n) = (2·2^(n−1))^n/(2ⁿ)^(n−1) = 2ⁿ | `cube_projection` / test `cube_projection_ratio_is_two_pow_n` |
| `hexagon_anchor` | ΠT₂: six distinct nonzero subset sums of (−e₁, −e₂, 𝟙), shoelace = 6, area = 3 | `anchor_projection_simplex_2d` / test `triangle_area_anchor_d2` |
| `brannen_chain` | C(20,10)·(10!)² = 20!; 2²⁰·10²⁰ = 20²⁰; 121·C(20,10) = 22355476; 21·2²⁰ = 22020096; reduced-form equality 22355476·5505024 = 5588869·22020096; 5588869 > 5505024 | `counterexample_ratio` / test `brannen_counterexample_chain` |

**Division of labor with the Rust checkpoint**: `projection_bodies.rs` executably
checks the full vertex→Gram→determinant chain including facet construction (its CI
tests are the executable checkpoint); the Lean certificates kernel-certify the
arithmetic identities. Facet Gram literals were generated by a Python mirror of
`simplex_facets` + `gram_det` and cross-verified against the station's construction
before hardcoding — all 25 facets across d = 2..6 satisfy det(G) = |â|², with the
structure visible in the data: coordinate facets Gram = I (det 1 = |−eᵢ|²), slanted
facet Gram = I+J (det d = |𝟙|²). The vertex→Gram step is mirror-trusted in Lean
(same trust structure as the station's own test, which trusts its `gram_det` code);
the identities themselves are kernel-checked.

**Scope notes**:
- The extrusion identity feeding |ΠT_d| = (d+1)/((d−1)!)^d for d ≥ 3 is an attributed
  input of the station (its comment says so); dim 2 is independently anchored by the
  hexagon computation. `ratio_d*` certifies the station's assembly step given that input.
- Brannen fractions: the paper quotes 22355476/22020096; the station's normalized form
  is 5588869/5505024 (÷4). Both certified — numerator/denominator links plus the
  cross-multiplied reduced-form equality over ℕ (never `decide` on ℚ division).
- `brannen_chain` needs only `[propext]` — pure ℕ computation, no choice/quotients.

### Increment 3 pitfalls

- Numeric literal followed by `.factorial` (`2.factorial`) is a parse error ("unexpected
  identifier after decimal point") — write `Nat.factorial 2` or `(2).factorial`.
- `decide` on a conjunction whose components mix ℤ and ℚ facts fails at the ℚ component
  (ℚ division opaque to decide, house rule) — split: `decide` for ℤ/Matrix parts,
  `norm_num` for the ℚ part.
- `!![...]` matrix notation needs `import Mathlib.Data.Fin.VecNotation`; `Matrix.det`
  on it decides fine up to Fin 5 with `maxRecDepth 4000`.

## Increment 4 — cone-lift structural core (family 095, papers 06/08)

Mirrors the certifiable core of `cone_lifts.rs`: the Choi–Lam triple identity in
GENERIC form (strengthening: one polynomial identity subsumes the station's 73 sample
points — 3 coordinate + 8 sign vectors + 64 LCG points — at once), the paper's proof
landmarks, and dimension/degree bookkeeping.

| Theorem | Statement | Station checkpoint mirrored |
|---|---|---|
| `choi_lam_triple` | b(z,y) = z^TQ(y)z = y^TM(z)y for ALL integer components (one degree-4 polynomial identity, `ring`) | `choi_lam_check` triple links (73 points) — subsumed generically |
| `choi_lam_landmarks` | b(eᵢ,eᵢ) = 1 on coordinate vectors; b(σ,σ) = 0 on all eight sign vectors | `choi_lam_check` landmarks |
| `cone_bookkeeping` | dim 𝒱 = 10+10+3 = 23; deg p = 4·5 = 20; deg q = 20−4 = 16 | `bookkeeping_check` |

**Division of labor with the Rust checkpoint**: the sample-based cone-lift checks —
Φ three-way agreement (block rule = Kronecker sum = C-form), factorization
p = (det X)·q including singular X, Schur cross-check over ℚ, slice identity
q(X,Z,0) = (det X)³·det Z, evenness in y, homogeneity at t = 2 — remain Rust
executable checkpoints. Lean certification of those would need a reducing
integer-determinant engine (Bareiss over ℤ up to 16×16, since mathlib's permutation-sum
`Matrix.det` cannot decide at that size) plus an LCG mirror; recorded as future
strengthening. The landmark expressions were generated from `b_form`'s exact loop
structure with components substituted (no hand transcription).

**Attributed external results** (per the station's own header — not formalization
targets): p homogeneous of degree 20 in 23 variables, hyperbolic w.r.t. e = (I₄,I₄,0),
the no-finite-SDP-representation-in-original-coordinates theorem, and the exact lift
with auxiliary variables.

### Increment 4 pitfalls

- A trailing `--` comment on the last line of a generated conjunction swallows a
  same-line `:= by proof` — always put the tactic block on its own line when generating.
- An 11-conjunct `decide` over nested integer-literal products hits default recursion
  depth — `set_option maxRecDepth 4000 in` per theorem (same family as the Fin-quantifier
  cases). Receipts after the bump: landmarks + bookkeeping need NO axioms at all;
  `choi_lam_triple` needs only `[propext]`.

## Increment 5 — cone-lift sample-based certificates (family 095, papers 06/08)

Completes the deferred cone-lift family: Φ three-way agreement + symmetry, factorization
p = (det X)·q including singular X, slice identity q(X,Z,0) = (det X)³·det Z, evenness in
y, homogeneity at t = 2, the Schur cross-check over ℚ, and endpoint values — over the
station's full 31-sample set (7 fixed landmarks + 24 LCG sweep points, seed 0x5EEDC0DE).

**Schur-cleared route (the engine-free certification of q)**: instead of porting a 16×16
Bareiss engine, q is certified through the integer matrix
N = dx·Z − C(Q(y)⊗I₄)(I₃⊗adj X)Cᵀ — well-defined for ALL X including singular ones.
Block-associativity gives C(Q⊗adj X) = C(Q⊗I₄)(I₃⊗adj X), hence det(N) = p exactly; the
Schur complement of the 16×16 block matrix then yields q·dx = det(N). The bundles
kernel-recompute det(X), det(Z), det(M_p), det(N) as 4×4 determinants (mathlib, Fin 4);
the station's own 16×16 q values enter as literals.

| Theorem group | Claim | Kernel content |
|---|---|---|
| `phi_three_way_cert_1..4` | Φ_y(X) block = Kronecker sum = C(Q⊗T)Cᵀ + symmetry, 31 samples | matrix equalities over ℤ literals |
| `factorization_cert_1..4` | p = (det X)·q incl. singular X | det(X), det(M_p), det(N) recomputed; q·dx = det(N) |
| `slice_cert_1..4` | q(X,Z,0) = (det X)³·det Z | det(X), det(Z) recomputed |
| `evenness_cert_1..4` | p(X,Z,−y) = p, q(X,Z,−y) = q | det(M_p(−y)) recomputed |
| `homogeneity_cert_1..4` | p(2X,2Z,2y) = 2²⁰p, q(2X,2Z,2y) = 2¹⁶q | det(M_p scaled) recomputed |
| `schur_cert_1..3` | p = (det X)⁴·det(Z − Φ_y(X⁻¹)), cleared to ℤ | pure integer arithmetic — `[propext]` only |
| `endpoint_cert` | p(e) = q(e) = 1 at e = (I₄,I₄,0) | det(M_p) recomputed |

**Cross-verification**: all sample data came from a Python mirror of the station's exact
construction (LCG, Bareiss, adjugate, Φ forms, poly_p/poly_q) and was diffed
value-for-value against a temporary dump of the actual Rust station — zero mismatches
across all 31 samples (X, Z, y, dx, p, q, det N) before any literal was hardcoded. The
dump test was reverted; `git status` clean apart from the Lean/doc changes. Division of
labor: matrix assembly is mirror-trusted (inc-3 precedent); every determinant and
arithmetic identity is kernel-checked.

### Increment 5 pitfalls

- **A single `decide` over a conjunction past ~40 leaves fails Decidable-instance
  synthesis** on Lean 4.37 ("failed to synthesize Decidable" pointing at the whole
  goal; not recursion depth — maxRecDepth 40000 does not help, and any 5-sample subset
  passes while 6 fails). Fix: `by repeat' (first | apply And.intro | decide)` — split
  the conjunction first, decide each leaf individually. Robust at any chunk size;
  ~220 Fin-4 determinants across 24 theorems check in ~6s.
- The Schur cross-check stays in cleared-denominator form (p·s_den = dx⁴·s_num over ℤ),
  never kernel `decide` on ℚ division — same idiom as incs 1–3.

## Increment 6 — deferred tail closed (2027-01-01)

All three deferred items landed in `lean/ProjectionConvexCertificates.lean`
(Theorems 22–28; library now 1414 lines with 70 axiom receipts):

1. **Anchor polar-vertex mirrors** — square↔diamond (6 normal pairs, 2 singular,
   vertices {±e₁,±e₂}) and cube↔octahedron (56 triples over the 8 corner half-spaces,
   24 singular, 24 feasible, vertices {±eᵢ}); octagon strict witness 14·(2/3) = 28/3 > 8;
   join anchor I⊕₁(I⊕₁I) vertex set {±eᵢ} + volume 4/3 (cross-checks the octahedron
   decomp and inc-1's recursion); octahedron volume by eight |det| = 1 tetrahedra,
   8/6 = 4/3. **Typo corrected**: this section previously said "cube↔octahedron product
   64/3" — the station's `anchor_cube_octahedron` expects `Rat::new(64, factorial 3)`
   = 64/6 = **32/3** = 4³/3! (mahler.rs:341), which is what the certificate proves.
2. **Petty-bound comparisons** — n=4: π⁴ cancels exactly → 1024/81; n=5: carried by
   mathlib's 20-digit bounds (`Real.pi_gt_d20`/`pi_lt_d20`, note the upper bound ends
   …847) — strictly stronger than the station's attributed π < 355/113 route, which is
   now subsumed.
3. **Product-identity multiset check** — T₂×T₂ generator multiset + closure + ratio
   36 = c₂².

**Encoding decisions recorded**: feasibility for sign-vector normals uses the L1
characterization (max over ± signs of ⟨s,y⟩ = ‖y‖₁ ≤ d), cross-checked against direct
half-space enumeration before any literal was hardcoded (zero mismatches: square 6
pairs/2 singular, cube 56/24/24); octagon normals are NOT sign vectors, so its bundle
uses direct 8-normal sign-aware integer comparisons, and infeasible pairs carry their
kernel-checked strict violation as the exclusion certificate. Cramer numerators enter
as ℤ `decide` bundles (square 6 leaves, cube 56, octagon 28 — under the ~40-leaf
Decidable-synthesis limit per theorem); ℚ identities separated into norm_num leaves.
Python mirror of `exact.rs` + `mahler.rs` + `projection_bodies.rs` verified every
literal; one mirror divergence caught and fixed (station's angular sort is stable
without a magnitude tiebreak). Receipts: standard trio only, zero sorry/native_decide;
import gate green.

## Version note

**Version bumped 0.0.1 → 0.1.0, `formalized: true`** with increment 4: all three
checkpoint families (Mahler/Hanner incl. simplex Santaló, projection bodies, cone
lifts) now have kernel-certified structural/arithmetic cores in
`lean/ProjectionConvexCertificates.lean` — 31 declarations, zero sorry/native_decide,
receipts from no-axioms to the standard `[propext, Classical.choice, Quot.sound]` set.
Scope exclusions recorded above (big theorems attributed external) follow the
theta-lift/three-observers precedent: formalize the mechanism checkpoints, attribute
the inputs.

**Increment 5 addendum**: the sample-based cone-lift family — previously excluded as
needing a 16×16 Bareiss engine port — is now kernel-certified via the Schur-cleared
route (above); no version change (station stays 0.1.0, `formalized: true`). Library now
56 declarations + 31 Φ-form defs, zero sorry/native_decide.

**Increment 6 addendum**: the deferred tail (anchors, polar mirrors, Petty comparisons,
product identity) is closed — see above. No version change (station stays 0.1.0,
`formalized: true`). Library now 70 axiom receipts, zero sorry/native_decide.
