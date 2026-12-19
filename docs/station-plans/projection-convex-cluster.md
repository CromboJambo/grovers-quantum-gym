# Station Plan: Projection & Convex Geometry Cluster

Status: **shipped** as `projection_convex` 0.0.1 (Dec 2026, commit fb2daa0) · sources vendored in `papers/projection_convex_geometry/` · see Build outcome below
Families: OAI 087 (Mahler), 088 (Petty/projection bodies), 095 (hyperbolicity cones / Lax disproofs)

## Arc fit

The gym arc runs local metric estimation → distance geometry → projection/Gram algebra. This cluster is the
projection-geometry thread made concrete: volume products and projection bodies are Gram-determinant-style
exact quantities, and family 095's lift-and-project narrative (no finite SDP lift in original coordinates →
exact lift with auxiliary variables) is a direct sequel to the existing VP≠VNP engagement — complexity of
representing cones by projections of spectrahedra.

## Source material

See `papers/projection_convex_geometry/README.md` for the paper table, Lean scope quotes, and caveats.
Lean entry points: `lean/docs/{087,088,095}.md` (scope + comparator tables) → upstream
`lean/ComparatorChallenges/*.lean` and `lean/OAI/`.

## Proposed station design

Working name: `projection_convex` (single station with two checkpoint families; split into
`volume_products` + `cone_lifts` if build scope explodes — decide at implementation time).

### Executable checkpoints (exact arithmetic, Rust)

1. **Volume products of explicit polytopes.** Implement Hanner-body construction exactly as the Lean scope
   describes ("built from intervals using Cartesian products and convex-hull joins") plus simplices; compute
   |K|·|K°| in exact rational arithmetic for n ≤ 5; verify the bounds 4ⁿ/n! (symmetric) and
   (n+1)ⁿ⁺¹/(n!)² (general) and the equality characterization on these finite objects. This mirrors the
   formalized equality cases with independent finite computation.
2. **Projection-body volumes.** For rational polytopes in n = 4, 5: compute |ΠK| exactly (facet normals from
   the normal fan; projection-body volume is a mixed-volume quantity — exact for rational inputs), compare
   |ΠK|/|K|ⁿ⁻¹ against the Petty bound κₙ₋₁ⁿκₙ²⁻ⁿ, and reproduce the Δ₁₀×Δ₁₀ vs Δ₂₀ counterexample
   (exact rationals get large but stay decidable; fall back to high-precision floats with explicit error
   bounds, labeled as such).
3. **Cone-lift structural checks.** For the nonspectrahedral-cone polynomial: finite linear algebra over ℚ on
   candidate pencils (size/signature obstruction tests); parse paper 08's lift description from upstream
   `build/` sources and structurally verify the size claims (100×100 pencil, 307 auxiliary variables) to the
   extent the paper exposes them. Full hyperbolicity verification of a degree-16/20 polynomial in 23 variables
   is research-hard — scope to certificate-condition checks first, not root counting.

### Experiments (simulation-level, honestly labeled)

- Random convex-body samples (rational polytopes): distribution of |ΠK|/|K|ⁿ⁻¹ vs the Petty bound; equality
  approached only near ellipsoids.
- Hanner vs simplex vs cube volume products across n — visualize the equality-case landscape.

### External formalization engagement

Schanuel/Ring-LWE pattern: engage, don't replicate. Fetch comparator statements for 087/088/095; mirror the
Hanner equality-construction recipe in Rust tests; cite `lean/docs/*.md` scope quotes as verification status.
The big theorems stay attributed external results — the station's own claims are the finite checkpoint checks.

## Version path (per refined policy)

- Start **0.0.x**, `formalized: false`: exact checkpoints + experiments, no in-repo Lean.
- Earn **0.1.0** only with audited in-repo Lean for the station's *own* claims — candidate library
  `ProjectionConvexCertificates`: volume-product identities and equality-case checks for explicit small
  polytopes (finite, decidable, exact). Theta-lift precedent: formalize the mechanism checkpoint, attribute
  the inputs.

## Verification tasks before build

1. **Degree discrepancy**: paper 06 abstract says degree 16 in 23 variables; `lean/docs/095.md` says degree 20.
   Resolve against upstream `build/` LaTeX sources (and check whether the October papers restate it).
2. Read full `lean/docs/087.md`: is the symplectic-width statement (paper 03) formalized?
3. Confirm the Petty inequality form in `lean/docs/088.md` matches paper 04's statement exactly.
4. pdftotext math-mangle check on any quoted inequality before it appears in station output or wiki text.

## Effort & ordering

Medium-large: richest Lean engagement surface of the three clusters (3 families), but heavier mathematics
(convex bodies, matrix pencils). Recommended build order: **second** — after `lattice_energies` (strongest
certificate fit, consolidates vendored Kitaoka/theta-lift material) and before `distance_sets` (whose Falconer
core resists exact checkpointing). User may reorder to prioritize the projection-thread narrative.
---

## Build outcome (Dec 2026)

**Decision: shipped as ONE station (`projection_convex`), not split.** The three
families share a single exact-arithmetic core (`src/projection_convex/exact.rs`:
normalized `Rat` over i128 with checked ops, fraction-free Bareiss determinants,
integer Cramer solves, angular sort + shoelace/polygon areas, adjugate, Kronecker
products) and total ~3.4k lines across four modules (`mahler.rs`,
`projection_bodies.rs`, `cone_lifts.rs`, plus the shell). Scope never exploded —
no split rationale materialized.

Shipped 0.0.1, `formalized: false` (external Lean scope cited per family, not
replicated; 0.1.0 path = audited in-repo Lean for the station's own finite claims,
theta-lift precedent). Suite: 501 passed / 0 failed (19 new tests).

Pre-build verification tasks resolved against upstream build/ LaTeX sources:
(a) degree-16-vs-20 "discrepancy" is not a conflict — q = p/det X, p = (det X)·q
verified exactly, same cone K; (b) paper 03's symplectic-width statement IS in
formalization scope (lean/docs/087.md, SymmetricPolar.lean: Gromov width 4 +
ball embeddability); (c) Petty form matches paper 04 thm:main exactly across
paper, scope doc, and station display; (d) all quoted inequalities taken from
LaTeX source, never pdftotext.

Two arithmetic bugs found during bring-up and pinned by regression tests:
`det_bareiss` loop bound (trailing pivot swap overwrote the determinant) and
`ipow` final-square overflow.
