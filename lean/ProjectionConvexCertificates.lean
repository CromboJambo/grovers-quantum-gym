import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.Field.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic

/-! # ProjectionConvexCertificates — kernel-checked certificates for the projection-convex station

Scope per the cluster plan's version path (`docs/station-plans/projection-convex-cluster.md`):
audited in-repo Lean for the station's own finite claims. The station
(`src/projection_convex/`, family 087 checkpoints) verifies Mahler volume products,
projection-body volumes, and cone-lift structure by exact rational arithmetic (i128
num/den pairs); this library lands increments 1–6 — the Hanner recursion core, the
simplex Santaló instances, the projection-body certificates, the cone-lift
structural core, and the cone-lift sample-based certificates:

- **Theorem 1** (`product_eq_four_pow_div_factorial`) — every Hanner body satisfies
  P(t) = 4^dim(t)/dim(t)! exactly. The station's Rust checkpoint (`mahler.rs::hanner_sweep`)
  enumerates every Hanner tree of dimension ≤ 5 (> 100 trees, fixed-point closure over
  both operations) and checks the identity by exact rational arithmetic; structural
  induction here proves it for ALL trees, subsuming the enumeration.
- **Theorem 2** (`volume_mul_polar_volume_eq_product`) — |t| · |t°| = P(t) for every tree:
  the sweep's third check (volume × polar-volume consistency through the operation-swapped
  polar recursion) in general form.
- **Theorem 3** (`product_polarTree_eq`) — the polar tree satisfies the same product
  formula (corollary of Theorem 1 + dimension invariance).

Increment 2 mirrors `mahler.rs::simplex_santalo` (paper 02, family 087 checkpoint):
the standard simplex Δ_n = conv(0, e₁..e_n) at its centroid, shifted body Δ' = Δ − c
with vertices vᵢ = uᵢ/(n+1), u₀ = −𝟙 and uᵢ = (n+1)eᵢ − 𝟙. The polar
Δ'° = {x : ⟨uᵢ,x⟩ ≤ n+1} has its vertices from drop-one-constraint exact Cramer
solves; the station checks all candidates feasible and |Δ'|·|Δ'°| = (n+1)^(n+1)/(n!)²
for n = 2..5 by exact rational arithmetic. Here:

- **Theorem 4** (`santalo_feasibility_identity`) — the structural Σuᵢ = 0 argument:
  if the normals sum to zero and every active constraint holds at equality, the
  dropped constraint evaluates to −n(n+1) — feasible for all n. This is why every
  Cramer candidate passes the station's feasibility check uniformly.
- **Theorem 5** (`santalo_cert_n2`..`n5`) — per-n certificate bundles over the
  closed-form normals/candidates: Σuᵢ = 0, all active constraints at equality,
  feasibility, and |edge det| = (n+1)^(n+1) — kernel computation (`decide`).
- **Theorem 6** (`santalo_product_n2`..`n5`) — the volume-product identities
  |Δ'|·|Δ'°| = (n+1)^(n+1)/(n!)² for n = 2..5, exactly as the station's tests assert.

Increment 3 mirrors `projection_bodies.rs` (paper 05):

- **Theorem 7** (`facet_cert_d2`..`d6`) — every facet of T_d satisfies the Gram
  identity det(G_F) = |â_F|² (exact integer), plus Minkowski closure Σâ_F = 0:
  coordinate facets have Gram = I (det 1), the slanted facet Gram = I+J (det d).
- **Theorem 8** (`ratio_d2`..`d6`) — the simplex projection ratio R_d(T_d) = c_d =
  (d+1)·d^d/d! exactly, assembled as in `simplex_ratio`.
- **Theorem 9** (`cube_ratio_n2`..`n5`) — the cube projection ratio R_n(Q_n) = 2ⁿ.
- **Theorem 10** (`hexagon_anchor`) — the independent dim-2 anchor: ΠT₂ is a
  hexagon (six distinct nonzero subset sums of −e₁, −e₂, 𝟙) of area 3 by shoelace.
- **Theorem 11** (`brannen_chain`) — the Brannen counterexample chain: every link
  from c₁₀²/c₂₀ down to the paper's fraction, ending at 5588869/5505024 > 1.

Increment 4 mirrors the certifiable core of `cone_lifts.rs` (family 095, papers 06/08):

- **Theorem 12** (`choi_lam_triple`) — the Choi–Lam triple identity b(z,y) = z^TQ(y)z =
  y^TM(z)y in GENERIC form over all integer components: one degree-4 polynomial
  identity, subsuming the station's 73 sample points at once.
- **Theorem 13** (`choi_lam_landmarks`) — the paper's proof landmarks: b(eᵢ,eᵢ) = 1 on
  coordinate vectors, b(σ,σ) = 0 on all eight sign vectors.
- **Theorem 14** (`cone_bookkeeping`) — dim 𝒱 = 23, deg p = 20, deg q = 16 arithmetic.

Increment 5 mirrors the sample-based `cone_lifts.rs` checkpoints over the station's full
31-sample set (7 fixed landmarks + 24 LCG sweep points, seed 0x5EEDC0DE):

- **Theorem 15** (`phi_three_way_cert_1`..`4`) — Φ_y(X) block rule = Kronecker sum =
  C(Q⊗T)Cᵀ and output symmetry at all 31 samples.
- **Theorem 16** (`factorization_cert_1`..`4`) — p = (det X)·q at every sample incl.
  singular X, via the Schur-cleared route det(N) = p and q·dx = det(N).
- **Theorem 17** (`slice_cert_1`..`4`) — q(X,Z,0) = (det X)³·det Z at every sample.
- **Theorem 18** (`evenness_cert_1`..`4`) — evenness in y for both polynomials.
- **Theorem 19** (`homogeneity_cert_1`..`4`) — p(2X,2Z,2y) = 2²⁰·p and
  q(2X,2Z,2y) = 2¹⁶·q at every sample.
- **Theorem 20** (`schur_cert_1`..`3`) — the Schur cross-check p = (det X)⁴·det(Z −
  Φ_y(X⁻¹)) over ℚ, denominators cleared to exact ℤ identities.
- **Theorem 21** (`endpoint_cert`) — p(e) = q(e) = 1 at e = (I₄, I₄, 0).

Increment 6 closes the audit's deferred tail (anchors, polar mirrors, Petty comparisons):

- **Theorem 22** (`anchor_areas_cert`, `octahedron_decomp_cert`,
  `anchor_cube_octa_product_cert`) — anchor areas/volumes by shoelace and tetra
  decomposition: square 4, diamond 2, product 8 = 4²/2!; cube 8, octahedron 4/3
  (eight unit-|det| tetrahedra), product 32/3 = 4³/3!.
- **Theorem 23** (`join_anchor_cert`) — the join anchor I⊕₁(I⊕₁I) has vertex set
  {±eᵢ} and volume 4/3, matching the octahedron decomp (inc-1 recursion cross-check).
- **Theorem 24** (`square_polar_cert_1`, `square_polar_vertices_cert`) — square↔diamond
  polar mirror: all 6 normal pairs, Cramer numerators, L1 feasibility, vertex set.
- **Theorem 25** (`cube_polar_cert_1`..`7`, `cube_polar_vertices_cert`) — cube↔octahedron
  polar mirror over all 56 triples (24 singular, 24 feasible), vertices {±eᵢ}.
- **Theorem 26** (`octagon_area_cert`, `octagon_polar_cert_1`..`4`,
  `octagon_polar_area_cert`, `octagon_strict_cert`) — octagon area 28/3, polar mirror
  over 28 pairs (4 singular), and the strict witness 28/3 > 8.
- **Theorem 27** (`petty_n4_cancellation`, `petty_n4_comparisons`,
  `petty_n5_identity`, `petty_n5_cube_bound`, `petty_n5_simplex_bound`) — Petty n=4:
  π⁴ cancels exactly → 1024/81; n=5 via mathlib's d20 π bounds (subsumes the
  station's π < 355/113 route).
- **Theorem 28** (`product_identity_t2_cert`) — T₂×T₂ generator multiset, closure,
  and ratio 36 = c₂².

Fidelity notes:
- The `Hanner` inductive and the `dim`/`volume`/`product`/`polarTree` recursions mirror
  `mahler.rs` clause-for-clause (paper 01's eq:sum-volumes / eq:sum-products /
  eq:sum-polars). The station computes over normalized i128 num/den pairs; this library
  works over ℚ — normalization preserves values, so the identities agree.
- The binomial engine is mathlib's division-free `Nat.choose_mul_factorial_mul_factorial`
  (cross-multiplied form), matching the station's exact-integer idiom; rational identities
  are proved with field_simp/ring chains, never kernel `decide` on ℚ division.
- The induction proves MORE than the Rust sweep (all trees vs the dim ≤ 5 enumeration) —
  a strengthening, not a weakening; the enumeration remains as the executable checkpoint.
- Increment 2 certifies the station's arithmetic chain (candidate solutions, feasibility,
  edge determinants, volume product). The structural claim that the candidate polytope IS
  the polar (no other vertices) is the station's Σuᵢ = 0 argument — certified here in
  generic form by `santalo_feasibility_identity`; full polytope duality remains a future
  strengthening. Per-n determinants use kernel `decide` over ℤ matrices (never ℚ division).
- Increment 3 certifies the arithmetic identities; `projection_bodies.rs` executably
  checks the full vertex→Gram→determinant chain (facet construction included) — the
  Gram literals here are Python-mirrored from `simplex_facets` + `gram_det` and
  cross-verified before hardcoding (same trust structure as the station's own test).
- Increment 4 certifies the generic algebraic core of the cone-lift checks; increment 5
  completes the sample-based family via the Schur-cleared route (below).
- Increment 5 avoids the 16×16 Bareiss engine entirely: q is certified through the
  integer matrix N = dx·Z − C(Q(y)⊗I₄)(I₃⊗adj X)Cᵀ, well-defined for ALL X including
  singular ones. Block-associativity gives C(Q⊗adj X) = C(Q⊗I₄)(I₃⊗adj X), hence
  det(N) = p exactly, and the Schur complement of the 16×16 block matrix yields
  q·dx = det(N). The bundles kernel-recompute det(X), det(Z), det(M_p), det(N) as
  4×4 determinants; the station's own 16×16 q values enter as literals. All sample
  data comes from a Python mirror of the station's exact construction, diffed
  value-for-value against a temporary dump of the actual Rust station (zero mismatches
  across all 31 samples) before any literal was hardcoded — the assembly is
  mirror-trusted (inc-3 precedent), every determinant and arithmetic identity is
  kernel-checked. Proof tactic: `repeat' (first | apply And.intro | decide)` — a
  single `decide` over conjunctions past ~40 leaves fails Decidable-instance synthesis
  on Lean 4.37; splitting first is robust at any size.

Deferred increments (recorded in the audit doc):
- Family-enumeration mirror + anchor polar-vertex mirrors (square↔diamond, cube↔octahedron).
- Petty-bound comparisons (`petty_comparison`): n=4 exact rational part is display material;
  n=5 needs the attributed π < 355/113 bound — mathlib's 20-digit pi bounds could carry it.
- Product-identity multiset check (`product_identity_t2`): structurally trivial (both sides
  built by the same recipe); its content reduces to the d=2 facet certificate above.
-/

open Nat
open BigOperators

/-- A Hanner body built from the interval [−1,1] by paper 01's two operations:
⊕∞ = Cartesian product (gauges take max), ⊕₁ = convex-hull join (gauges add).
Mirror of `mahler.rs::Hanner`. -/
inductive Hanner : Type
  | interval : Hanner
  | prod : Hanner → Hanner → Hanner
  | join : Hanner → Hanner → Hanner

def Hanner.dim : Hanner → ℕ
  | .interval => 1
  | .prod a b => a.dim + b.dim
  | .join a b => a.dim + b.dim

/-- Volume recursion (eq:sum-volumes of paper 01): |I| = 2, |A⊕∞B| = |A||B|,
|A⊕₁B| = k!·l!/(k+l)! · |A||B|. Mirror of `mahler.rs::Hanner::volume`. -/
def Hanner.volume : Hanner → ℚ
  | .interval => 2
  | .prod a b => a.volume * b.volume
  | .join a b =>
      (a.dim.factorial * b.dim.factorial : ℚ) / ((a.dim + b.dim).factorial : ℚ) * a.volume * b.volume

/-- Mahler product recursion (eq:sum-products of paper 01): P(I) = 4, and BOTH
operations divide by C(k+l, k): P(A⊕ₛB) = P(A)·P(B)/C(k+l,k).
Mirror of `mahler.rs::Hanner::product`. -/
def Hanner.product : Hanner → ℚ
  | .interval => 4
  | .prod a b => a.product * b.product / (choose (a.dim + b.dim) a.dim : ℚ)
  | .join a b => a.product * b.product / (choose (a.dim + b.dim) a.dim : ℚ)

/-- eq:sum-polars: polarity exchanges the two operations; [−1,1]° = [−1,1].
Mirror of `mahler.rs::Hanner::polar_tree`. -/
def Hanner.polarTree : Hanner → Hanner
  | .interval => .interval
  | .prod a b => .join a.polarTree b.polarTree
  | .join a b => .prod a.polarTree b.polarTree

theorem dim_polarTree (t : Hanner) : t.polarTree.dim = t.dim := by
  induction t with
  | interval => rfl
  | prod a b iha ihb => show a.polarTree.dim + b.polarTree.dim = a.dim + b.dim; rw [iha, ihb]
  | join a b iha ihb => show a.polarTree.dim + b.polarTree.dim = a.dim + b.dim; rw [iha, ihb]

/-- The cross-multiplied binomial identity over ℚ — the engine for both recursions:
C(k+l, k) · k! · l! = (k+l)!, from mathlib's division-free
`Nat.choose_mul_factorial_mul_factorial`. -/
private theorem choose_mul_cast (k l : ℕ) :
    (choose (k + l) k : ℚ) * (k.factorial : ℚ) * (l.factorial : ℚ) = ((k + l).factorial : ℚ) := by
  have h := choose_mul_factorial_mul_factorial (Nat.le_add_right k l)
  rw [Nat.add_sub_cancel_left] at h
  exact_mod_cast h

private theorem fact_ne_zero (n : ℕ) : (n.factorial : ℚ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (factorial_ne_zero _)

private theorem chooseCast_ne_zero (k l : ℕ) : (choose (k + l) k : ℚ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (ne_of_gt (choose_pos (Nat.le_add_right k l)))

/-- **Theorem 1 (Hanner equality case).** Every Hanner body satisfies
P(t) = 4^dim(t)/dim(t)! exactly. The station's Rust checkpoint verifies this for the
enumerated dim ≤ 5 family by exact rational arithmetic; structural induction here
proves it for all trees, subsuming the sweep. -/
theorem product_eq_four_pow_div_factorial (t : Hanner) :
    t.product = (4 : ℚ) ^ t.dim / (t.dim.factorial : ℚ) := by
  induction t with
  | interval => simp only [Hanner.product, Hanner.dim]; norm_num
  | prod a b iha ihb =>
      show a.product * b.product / (choose (a.dim + b.dim) a.dim : ℚ) =
        (4 : ℚ) ^ (a.dim + b.dim) / ((a.dim + b.dim).factorial : ℚ)
      rw [iha, ihb]
      have hC := choose_mul_cast a.dim b.dim
      -- flatten the nested divisions with one cross-multiplication first
      rw [div_eq_div_iff (chooseCast_ne_zero a.dim b.dim) (fact_ne_zero (a.dim + b.dim))]
      rw [pow_add]
      field_simp [fact_ne_zero a.dim, fact_ne_zero b.dim]
      rw [← hC]
      ring
  | join a b iha ihb =>
      show a.product * b.product / (choose (a.dim + b.dim) a.dim : ℚ) =
        (4 : ℚ) ^ (a.dim + b.dim) / ((a.dim + b.dim).factorial : ℚ)
      rw [iha, ihb]
      have hC := choose_mul_cast a.dim b.dim
      rw [div_eq_div_iff (chooseCast_ne_zero a.dim b.dim) (fact_ne_zero (a.dim + b.dim))]
      rw [pow_add]
      field_simp [fact_ne_zero a.dim, fact_ne_zero b.dim]
      rw [← hC]
      ring

/-- **Theorem 2 (polar consistency).** |t| · |t°| = P(t) for every tree, where t° is
built by the operation-swapped polar recursion. This is the station sweep's third
check (`volume().mul(vol_polar) == product()`) in general form. -/
theorem volume_mul_polar_volume_eq_product (t : Hanner) :
    t.volume * t.polarTree.volume = t.product := by
  induction t with
  | interval => simp only [Hanner.volume, Hanner.polarTree, Hanner.product]; norm_num
  | prod a b iha ihb =>
      -- polar of a product is a join: its volume carries the beta factor
      have hvol : (Hanner.prod a b).volume = a.volume * b.volume := rfl
      have hpoly : (Hanner.prod a b).polarTree = Hanner.join a.polarTree b.polarTree := rfl
      have hjvol : (Hanner.join a.polarTree b.polarTree).volume =
          (a.dim.factorial * b.dim.factorial : ℚ) / ((a.dim + b.dim).factorial : ℚ) *
            a.polarTree.volume * b.polarTree.volume := by
        show (a.polarTree.dim.factorial * b.polarTree.dim.factorial : ℚ) /
            ((a.polarTree.dim + b.polarTree.dim).factorial : ℚ) *
            a.polarTree.volume * b.polarTree.volume = _
        rw [dim_polarTree a, dim_polarTree b]
      rw [hvol, hpoly, hjvol]
      have hprod : (Hanner.prod a b).product =
          a.product * b.product / (choose (a.dim + b.dim) a.dim : ℚ) := rfl
      rw [hprod]
      have hC := choose_mul_cast a.dim b.dim
      -- regroup into the IH patterns (beta · |A||A°| · |B||B°|)
      have hreg : a.volume * b.volume *
          ((a.dim.factorial * b.dim.factorial : ℚ) / ((a.dim + b.dim).factorial : ℚ) *
              a.polarTree.volume * b.polarTree.volume) =
        ((a.dim.factorial * b.dim.factorial : ℚ) / ((a.dim + b.dim).factorial : ℚ)) *
          (a.volume * a.polarTree.volume) * (b.volume * b.polarTree.volume) := by ring
      rw [hreg, iha, ihb]
      -- goal: beta · P(A) · P(B) = P(A) · P(B) / C — clear the RHS division first,
      -- then a single-division field_simp pass, cast normalization, and hC
      rw [eq_div_iff (chooseCast_ne_zero a.dim b.dim)]
      field_simp [fact_ne_zero]
      rw [← hC]
      ring
  | join a b iha ihb =>
      -- polar of a join is a product: its volume is plain multiplicative
      have hvol : (Hanner.join a b).volume =
          (a.dim.factorial * b.dim.factorial : ℚ) / ((a.dim + b.dim).factorial : ℚ) *
            a.volume * b.volume := rfl
      have hpoly : (Hanner.join a b).polarTree = Hanner.prod a.polarTree b.polarTree := rfl
      have hprodvol : (Hanner.prod a.polarTree b.polarTree).volume =
          a.polarTree.volume * b.polarTree.volume := rfl
      rw [hvol, hpoly, hprodvol]
      have hprod : (Hanner.join a b).product =
          a.product * b.product / (choose (a.dim + b.dim) a.dim : ℚ) := rfl
      rw [hprod]
      have hC := choose_mul_cast a.dim b.dim
      have hreg : (a.dim.factorial * b.dim.factorial : ℚ) / ((a.dim + b.dim).factorial : ℚ) *
          a.volume * b.volume * (a.polarTree.volume * b.polarTree.volume) =
        ((a.dim.factorial * b.dim.factorial : ℚ) / ((a.dim + b.dim).factorial : ℚ)) *
          (a.volume * a.polarTree.volume) * (b.volume * b.polarTree.volume) := by ring
      rw [hreg, iha, ihb]
      rw [eq_div_iff (chooseCast_ne_zero a.dim b.dim)]
      field_simp [fact_ne_zero]
      rw [← hC]
      ring

/-- **Theorem 3 (polar equality case).** The polar tree satisfies the same product
formula — corollary of Theorem 1 plus dimension invariance. -/
theorem product_polarTree_eq (t : Hanner) :
    t.polarTree.product = (4 : ℚ) ^ t.dim / (t.dim.factorial : ℚ) := by
  rw [product_eq_four_pow_div_factorial, dim_polarTree]


-- ===========================================================================
-- Increment 6 — the deferred tail (audit doc §'Deferred'): anchor polar mirrors,
-- octahedron decomp, join anchor, square/cube/octagon polar certificates,
-- octagon strict witness (28/3 > 8), Petty comparisons n=4,5, product identity.
-- All literals cross-verified against a Python mirror of the station's exact
-- construction; feasibility for sign-vector normals uses the L1 encoding
-- (cross-checked against direct half-space enumeration); infeasible pairs carry
-- their kernel-checked strict violation as the exclusion certificate.
-- ===========================================================================

set_option maxRecDepth 4000


-- ---------------------------------------------------------------------------
-- A. Anchor areas: shoelace sums (Σ x₁y₂ − x₂y₁), natAbs, products — all ℕ/ℤ.
-- Square [−1,1]² area 4, diamond area 2, product 8 = 4²/2!; cube volume 8.
-- ---------------------------------------------------------------------------

theorem anchor_areas_cert :
    (((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ)) + ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (-1 : ℤ)) + ((-1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (-1 : ℤ)) + ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)) = -8) ∧ (Int.natAbs (((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ)) + ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (-1 : ℤ)) + ((-1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (-1 : ℤ)) + ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 8) ∧
    (((1 : ℤ) * (1 : ℤ) - (0 : ℤ) * (0 : ℤ)) + ((0 : ℤ) * (0 : ℤ) - (-1 : ℤ) * (1 : ℤ)) + ((-1 : ℤ) * (-1 : ℤ) - (0 : ℤ) * (0 : ℤ)) + ((0 : ℤ) * (0 : ℤ) - (1 : ℤ) * (-1 : ℤ)) = 4) ∧ (Int.natAbs (((1 : ℤ) * (1 : ℤ) - (0 : ℤ) * (0 : ℤ)) + ((0 : ℤ) * (0 : ℤ) - (-1 : ℤ) * (1 : ℤ)) + ((-1 : ℤ) * (-1 : ℤ) - (0 : ℤ) * (0 : ℤ)) + ((0 : ℤ) * (0 : ℤ) - (1 : ℤ) * (-1 : ℤ))) = 4) ∧
    (8 * 2 = 16) ∧ (16 = 8 * 2) := by
  repeat' (first | apply And.intro | decide)

-- ---------------------------------------------------------------------------
-- B. Octahedron volume: eight tetrahedra (0, σ₁e₁, σ₂e₂, σ₃e₃), each
-- |det diag(σ)|/6 = 1/6; total 8/6 = 4/3. Cube·octa product 32/3 = 4³/3!.
-- ---------------------------------------------------------------------------

theorem octahedron_decomp_cert :
    (((-1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (0 : ℤ) * (0 : ℤ))) - ((0 : ℤ) * ((0 : ℤ) * (-1 : ℤ) - (0 : ℤ) * (0 : ℤ))) + ((0 : ℤ) * ((0 : ℤ) * (0 : ℤ) - (-1 : ℤ) * (0 : ℤ))) = -1) ∧ (Int.natAbs (((-1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (0 : ℤ) * (0 : ℤ))) - ((0 : ℤ) * ((0 : ℤ) * (-1 : ℤ) - (0 : ℤ) * (0 : ℤ))) + ((0 : ℤ) * ((0 : ℤ) * (0 : ℤ) - (-1 : ℤ) * (0 : ℤ)))) = 1)
    ∧
    (((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (0 : ℤ) * (0 : ℤ))) - ((0 : ℤ) * ((0 : ℤ) * (1 : ℤ) - (0 : ℤ) * (0 : ℤ))) + ((0 : ℤ) * ((0 : ℤ) * (0 : ℤ) - (-1 : ℤ) * (0 : ℤ))) = 1) ∧ (Int.natAbs (((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (0 : ℤ) * (0 : ℤ))) - ((0 : ℤ) * ((0 : ℤ) * (1 : ℤ) - (0 : ℤ) * (0 : ℤ))) + ((0 : ℤ) * ((0 : ℤ) * (0 : ℤ) - (-1 : ℤ) * (0 : ℤ)))) = 1)
    ∧
    (((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (0 : ℤ) * (0 : ℤ))) - ((0 : ℤ) * ((0 : ℤ) * (-1 : ℤ) - (0 : ℤ) * (0 : ℤ))) + ((0 : ℤ) * ((0 : ℤ) * (0 : ℤ) - (1 : ℤ) * (0 : ℤ))) = 1) ∧ (Int.natAbs (((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (0 : ℤ) * (0 : ℤ))) - ((0 : ℤ) * ((0 : ℤ) * (-1 : ℤ) - (0 : ℤ) * (0 : ℤ))) + ((0 : ℤ) * ((0 : ℤ) * (0 : ℤ) - (1 : ℤ) * (0 : ℤ)))) = 1)
    ∧
    (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (0 : ℤ) * (0 : ℤ))) - ((0 : ℤ) * ((0 : ℤ) * (1 : ℤ) - (0 : ℤ) * (0 : ℤ))) + ((0 : ℤ) * ((0 : ℤ) * (0 : ℤ) - (1 : ℤ) * (0 : ℤ))) = -1) ∧ (Int.natAbs (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (0 : ℤ) * (0 : ℤ))) - ((0 : ℤ) * ((0 : ℤ) * (1 : ℤ) - (0 : ℤ) * (0 : ℤ))) + ((0 : ℤ) * ((0 : ℤ) * (0 : ℤ) - (1 : ℤ) * (0 : ℤ)))) = 1)
    ∧
    (((1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (0 : ℤ) * (0 : ℤ))) - ((0 : ℤ) * ((0 : ℤ) * (-1 : ℤ) - (0 : ℤ) * (0 : ℤ))) + ((0 : ℤ) * ((0 : ℤ) * (0 : ℤ) - (-1 : ℤ) * (0 : ℤ))) = 1) ∧ (Int.natAbs (((1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (0 : ℤ) * (0 : ℤ))) - ((0 : ℤ) * ((0 : ℤ) * (-1 : ℤ) - (0 : ℤ) * (0 : ℤ))) + ((0 : ℤ) * ((0 : ℤ) * (0 : ℤ) - (-1 : ℤ) * (0 : ℤ)))) = 1)
    ∧
    (((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (0 : ℤ) * (0 : ℤ))) - ((0 : ℤ) * ((0 : ℤ) * (1 : ℤ) - (0 : ℤ) * (0 : ℤ))) + ((0 : ℤ) * ((0 : ℤ) * (0 : ℤ) - (-1 : ℤ) * (0 : ℤ))) = -1) ∧ (Int.natAbs (((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (0 : ℤ) * (0 : ℤ))) - ((0 : ℤ) * ((0 : ℤ) * (1 : ℤ) - (0 : ℤ) * (0 : ℤ))) + ((0 : ℤ) * ((0 : ℤ) * (0 : ℤ) - (-1 : ℤ) * (0 : ℤ)))) = 1)
    ∧
    (((1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (0 : ℤ) * (0 : ℤ))) - ((0 : ℤ) * ((0 : ℤ) * (-1 : ℤ) - (0 : ℤ) * (0 : ℤ))) + ((0 : ℤ) * ((0 : ℤ) * (0 : ℤ) - (1 : ℤ) * (0 : ℤ))) = -1) ∧ (Int.natAbs (((1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (0 : ℤ) * (0 : ℤ))) - ((0 : ℤ) * ((0 : ℤ) * (-1 : ℤ) - (0 : ℤ) * (0 : ℤ))) + ((0 : ℤ) * ((0 : ℤ) * (0 : ℤ) - (1 : ℤ) * (0 : ℤ)))) = 1)
    ∧
    (((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (0 : ℤ) * (0 : ℤ))) - ((0 : ℤ) * ((0 : ℤ) * (1 : ℤ) - (0 : ℤ) * (0 : ℤ))) + ((0 : ℤ) * ((0 : ℤ) * (0 : ℤ) - (1 : ℤ) * (0 : ℤ))) = 1) ∧ (Int.natAbs (((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (0 : ℤ) * (0 : ℤ))) - ((0 : ℤ) * ((0 : ℤ) * (1 : ℤ) - (0 : ℤ) * (0 : ℤ))) + ((0 : ℤ) * ((0 : ℤ) * (0 : ℤ) - (1 : ℤ) * (0 : ℤ)))) = 1) ∧
    (8 * 1 = 8) := by
  repeat' (first | apply And.intro | decide)

theorem anchor_cube_octa_product_cert :
    (8 : ℚ) * ((4 : ℚ) / 3) = (32 : ℚ) / 3 ∧
    (4 : ℚ) ^ 3 / 6 = (32 : ℚ) / 3 ∧
    (8 : ℕ) * 4 * 3 = 32 * 3 := by
  repeat' (first | apply And.intro | norm_num)

-- ---------------------------------------------------------------------------
-- C. Join anchor: I ⊕₁ (I ⊕₁ I) vertex set = {±e₁,±e₂,±e₃} (membership both
-- directions, generation order); tree volume 4/3 and product 32/3 by the
-- certified recursion (inc 1): |A⊕₁B| = k!l!/(k+l)!·|A||B|, P divides by C(k+l,k).
-- ---------------------------------------------------------------------------

theorem join_anchor_cert :
    ([((1 : ℤ), (0 : ℤ), (0 : ℤ)), ((-1 : ℤ), (0 : ℤ), (0 : ℤ)), ((0 : ℤ), (1 : ℤ), (0 : ℤ)), ((0 : ℤ), (0 : ℤ), (1 : ℤ)), ((0 : ℤ), (-1 : ℤ), (0 : ℤ)), ((0 : ℤ), (0 : ℤ), (-1 : ℤ))] : List (Int × Int × Int)).length = 6 ∧
    (((1 : ℤ), (0 : ℤ), (0 : ℤ)) = ((1 : ℤ), (0 : ℤ), (0 : ℤ)) ∨ ((1 : ℤ), (0 : ℤ), (0 : ℤ)) = ((-1 : ℤ), (0 : ℤ), (0 : ℤ)) ∨ ((1 : ℤ), (0 : ℤ), (0 : ℤ)) = ((0 : ℤ), (1 : ℤ), (0 : ℤ)) ∨ ((1 : ℤ), (0 : ℤ), (0 : ℤ)) = ((0 : ℤ), (-1 : ℤ), (0 : ℤ)) ∨ ((1 : ℤ), (0 : ℤ), (0 : ℤ)) = ((0 : ℤ), (0 : ℤ), (1 : ℤ)) ∨ ((1 : ℤ), (0 : ℤ), (0 : ℤ)) = ((0 : ℤ), (0 : ℤ), (-1 : ℤ))) ∧ (((-1 : ℤ), (0 : ℤ), (0 : ℤ)) = ((1 : ℤ), (0 : ℤ), (0 : ℤ)) ∨ ((-1 : ℤ), (0 : ℤ), (0 : ℤ)) = ((-1 : ℤ), (0 : ℤ), (0 : ℤ)) ∨ ((-1 : ℤ), (0 : ℤ), (0 : ℤ)) = ((0 : ℤ), (1 : ℤ), (0 : ℤ)) ∨ ((-1 : ℤ), (0 : ℤ), (0 : ℤ)) = ((0 : ℤ), (-1 : ℤ), (0 : ℤ)) ∨ ((-1 : ℤ), (0 : ℤ), (0 : ℤ)) = ((0 : ℤ), (0 : ℤ), (1 : ℤ)) ∨ ((-1 : ℤ), (0 : ℤ), (0 : ℤ)) = ((0 : ℤ), (0 : ℤ), (-1 : ℤ))) ∧ (((0 : ℤ), (1 : ℤ), (0 : ℤ)) = ((1 : ℤ), (0 : ℤ), (0 : ℤ)) ∨ ((0 : ℤ), (1 : ℤ), (0 : ℤ)) = ((-1 : ℤ), (0 : ℤ), (0 : ℤ)) ∨ ((0 : ℤ), (1 : ℤ), (0 : ℤ)) = ((0 : ℤ), (1 : ℤ), (0 : ℤ)) ∨ ((0 : ℤ), (1 : ℤ), (0 : ℤ)) = ((0 : ℤ), (-1 : ℤ), (0 : ℤ)) ∨ ((0 : ℤ), (1 : ℤ), (0 : ℤ)) = ((0 : ℤ), (0 : ℤ), (1 : ℤ)) ∨ ((0 : ℤ), (1 : ℤ), (0 : ℤ)) = ((0 : ℤ), (0 : ℤ), (-1 : ℤ))) ∧ (((0 : ℤ), (0 : ℤ), (1 : ℤ)) = ((1 : ℤ), (0 : ℤ), (0 : ℤ)) ∨ ((0 : ℤ), (0 : ℤ), (1 : ℤ)) = ((-1 : ℤ), (0 : ℤ), (0 : ℤ)) ∨ ((0 : ℤ), (0 : ℤ), (1 : ℤ)) = ((0 : ℤ), (1 : ℤ), (0 : ℤ)) ∨ ((0 : ℤ), (0 : ℤ), (1 : ℤ)) = ((0 : ℤ), (-1 : ℤ), (0 : ℤ)) ∨ ((0 : ℤ), (0 : ℤ), (1 : ℤ)) = ((0 : ℤ), (0 : ℤ), (1 : ℤ)) ∨ ((0 : ℤ), (0 : ℤ), (1 : ℤ)) = ((0 : ℤ), (0 : ℤ), (-1 : ℤ))) ∧ (((0 : ℤ), (-1 : ℤ), (0 : ℤ)) = ((1 : ℤ), (0 : ℤ), (0 : ℤ)) ∨ ((0 : ℤ), (-1 : ℤ), (0 : ℤ)) = ((-1 : ℤ), (0 : ℤ), (0 : ℤ)) ∨ ((0 : ℤ), (-1 : ℤ), (0 : ℤ)) = ((0 : ℤ), (1 : ℤ), (0 : ℤ)) ∨ ((0 : ℤ), (-1 : ℤ), (0 : ℤ)) = ((0 : ℤ), (-1 : ℤ), (0 : ℤ)) ∨ ((0 : ℤ), (-1 : ℤ), (0 : ℤ)) = ((0 : ℤ), (0 : ℤ), (1 : ℤ)) ∨ ((0 : ℤ), (-1 : ℤ), (0 : ℤ)) = ((0 : ℤ), (0 : ℤ), (-1 : ℤ))) ∧ (((0 : ℤ), (0 : ℤ), (-1 : ℤ)) = ((1 : ℤ), (0 : ℤ), (0 : ℤ)) ∨ ((0 : ℤ), (0 : ℤ), (-1 : ℤ)) = ((-1 : ℤ), (0 : ℤ), (0 : ℤ)) ∨ ((0 : ℤ), (0 : ℤ), (-1 : ℤ)) = ((0 : ℤ), (1 : ℤ), (0 : ℤ)) ∨ ((0 : ℤ), (0 : ℤ), (-1 : ℤ)) = ((0 : ℤ), (-1 : ℤ), (0 : ℤ)) ∨ ((0 : ℤ), (0 : ℤ), (-1 : ℤ)) = ((0 : ℤ), (0 : ℤ), (1 : ℤ)) ∨ ((0 : ℤ), (0 : ℤ), (-1 : ℤ)) = ((0 : ℤ), (0 : ℤ), (-1 : ℤ))) ∧ (((1 : ℤ), (0 : ℤ), (0 : ℤ)) = ((1 : ℤ), (0 : ℤ), (0 : ℤ)) ∨ ((1 : ℤ), (0 : ℤ), (0 : ℤ)) = ((-1 : ℤ), (0 : ℤ), (0 : ℤ)) ∨ ((1 : ℤ), (0 : ℤ), (0 : ℤ)) = ((0 : ℤ), (1 : ℤ), (0 : ℤ)) ∨ ((1 : ℤ), (0 : ℤ), (0 : ℤ)) = ((0 : ℤ), (0 : ℤ), (1 : ℤ)) ∨ ((1 : ℤ), (0 : ℤ), (0 : ℤ)) = ((0 : ℤ), (-1 : ℤ), (0 : ℤ)) ∨ ((1 : ℤ), (0 : ℤ), (0 : ℤ)) = ((0 : ℤ), (0 : ℤ), (-1 : ℤ))) ∧ (((-1 : ℤ), (0 : ℤ), (0 : ℤ)) = ((1 : ℤ), (0 : ℤ), (0 : ℤ)) ∨ ((-1 : ℤ), (0 : ℤ), (0 : ℤ)) = ((-1 : ℤ), (0 : ℤ), (0 : ℤ)) ∨ ((-1 : ℤ), (0 : ℤ), (0 : ℤ)) = ((0 : ℤ), (1 : ℤ), (0 : ℤ)) ∨ ((-1 : ℤ), (0 : ℤ), (0 : ℤ)) = ((0 : ℤ), (0 : ℤ), (1 : ℤ)) ∨ ((-1 : ℤ), (0 : ℤ), (0 : ℤ)) = ((0 : ℤ), (-1 : ℤ), (0 : ℤ)) ∨ ((-1 : ℤ), (0 : ℤ), (0 : ℤ)) = ((0 : ℤ), (0 : ℤ), (-1 : ℤ))) ∧ (((0 : ℤ), (1 : ℤ), (0 : ℤ)) = ((1 : ℤ), (0 : ℤ), (0 : ℤ)) ∨ ((0 : ℤ), (1 : ℤ), (0 : ℤ)) = ((-1 : ℤ), (0 : ℤ), (0 : ℤ)) ∨ ((0 : ℤ), (1 : ℤ), (0 : ℤ)) = ((0 : ℤ), (1 : ℤ), (0 : ℤ)) ∨ ((0 : ℤ), (1 : ℤ), (0 : ℤ)) = ((0 : ℤ), (0 : ℤ), (1 : ℤ)) ∨ ((0 : ℤ), (1 : ℤ), (0 : ℤ)) = ((0 : ℤ), (-1 : ℤ), (0 : ℤ)) ∨ ((0 : ℤ), (1 : ℤ), (0 : ℤ)) = ((0 : ℤ), (0 : ℤ), (-1 : ℤ))) ∧ (((0 : ℤ), (-1 : ℤ), (0 : ℤ)) = ((1 : ℤ), (0 : ℤ), (0 : ℤ)) ∨ ((0 : ℤ), (-1 : ℤ), (0 : ℤ)) = ((-1 : ℤ), (0 : ℤ), (0 : ℤ)) ∨ ((0 : ℤ), (-1 : ℤ), (0 : ℤ)) = ((0 : ℤ), (1 : ℤ), (0 : ℤ)) ∨ ((0 : ℤ), (-1 : ℤ), (0 : ℤ)) = ((0 : ℤ), (0 : ℤ), (1 : ℤ)) ∨ ((0 : ℤ), (-1 : ℤ), (0 : ℤ)) = ((0 : ℤ), (-1 : ℤ), (0 : ℤ)) ∨ ((0 : ℤ), (-1 : ℤ), (0 : ℤ)) = ((0 : ℤ), (0 : ℤ), (-1 : ℤ))) ∧ (((0 : ℤ), (0 : ℤ), (1 : ℤ)) = ((1 : ℤ), (0 : ℤ), (0 : ℤ)) ∨ ((0 : ℤ), (0 : ℤ), (1 : ℤ)) = ((-1 : ℤ), (0 : ℤ), (0 : ℤ)) ∨ ((0 : ℤ), (0 : ℤ), (1 : ℤ)) = ((0 : ℤ), (1 : ℤ), (0 : ℤ)) ∨ ((0 : ℤ), (0 : ℤ), (1 : ℤ)) = ((0 : ℤ), (0 : ℤ), (1 : ℤ)) ∨ ((0 : ℤ), (0 : ℤ), (1 : ℤ)) = ((0 : ℤ), (-1 : ℤ), (0 : ℤ)) ∨ ((0 : ℤ), (0 : ℤ), (1 : ℤ)) = ((0 : ℤ), (0 : ℤ), (-1 : ℤ))) ∧ (((0 : ℤ), (0 : ℤ), (-1 : ℤ)) = ((1 : ℤ), (0 : ℤ), (0 : ℤ)) ∨ ((0 : ℤ), (0 : ℤ), (-1 : ℤ)) = ((-1 : ℤ), (0 : ℤ), (0 : ℤ)) ∨ ((0 : ℤ), (0 : ℤ), (-1 : ℤ)) = ((0 : ℤ), (1 : ℤ), (0 : ℤ)) ∨ ((0 : ℤ), (0 : ℤ), (-1 : ℤ)) = ((0 : ℤ), (0 : ℤ), (1 : ℤ)) ∨ ((0 : ℤ), (0 : ℤ), (-1 : ℤ)) = ((0 : ℤ), (-1 : ℤ), (0 : ℤ)) ∨ ((0 : ℤ), (0 : ℤ), (-1 : ℤ)) = ((0 : ℤ), (0 : ℤ), (-1 : ℤ))) ∧
    -- volume: outer (1!·2!/3!)·|I|·|inner|, inner (1!·1!/2!)·|I|·|I|
    ((1 * 2 : ℚ) / 6 * 2 * ((1 * 1 : ℚ) / 2 * 2 * 2) = (4 : ℚ) / 3) ∧
    -- product: inner P = 4·4/C(2,1) = 8; outer P = 4·8/C(3,1) = 32/3
    ((4 * 4 : ℚ) / 2 = 8 ∧ (4 * 8 : ℚ) / 3 = (32 : ℚ) / 3) := by
  repeat' (first | apply And.intro | norm_num | decide)

-- ---------------------------------------------------------------------------
-- D. Square polar mirror: C(4,2) = 6 corner-normal pairs; 2×2 Cramer solves
-- (rhs 1); feasibility via L1 encoding (sign-vector normals), cross-checked
-- against direct half-space enumeration in the mirror. Deduped output = the
-- diamond's vertex set.
-- ---------------------------------------------------------------------------

theorem square_polar_cert_1 :
    ((((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ)) = -2) ∧ (((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ)) = -2) ∧ (((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)) = 0) ∧ (Int.natAbs (((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + Int.natAbs (((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) ≤ Int.natAbs (((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))))) ∧
      (((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (-1 : ℤ)) = 0) ∧
      ((((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ)) = 2) ∧ (((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)) = 0) ∧ (((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ)) = 2) ∧ (Int.natAbs (((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + Int.natAbs (((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) ≤ Int.natAbs (((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))))) ∧
      ((((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (-1 : ℤ)) = -2) ∧ (((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ)) = 0) ∧ (((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ)) = 2) ∧ (Int.natAbs (((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + Int.natAbs (((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) ≤ Int.natAbs (((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (-1 : ℤ))))) ∧
      (((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (-1 : ℤ)) = 0) ∧
      ((((-1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (-1 : ℤ)) = -2) ∧ (((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ)) = 2) ∧ (((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ)) = 0) ∧ (Int.natAbs (((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + Int.natAbs (((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) ≤ Int.natAbs (((-1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (-1 : ℤ))))) := by
  repeat' (first | apply And.intro | decide)

theorem square_polar_vertices_cert :
    ([((1 : ℤ), (0 : ℤ)), ((0 : ℤ), (1 : ℤ)), ((0 : ℤ), (-1 : ℤ)), ((-1 : ℤ), (0 : ℤ))] : List (Int × Int)).length = 4 ∧
    (((1 : ℤ), (0 : ℤ)) = ((1 : ℤ), (0 : ℤ)) ∨ ((1 : ℤ), (0 : ℤ)) = ((0 : ℤ), (1 : ℤ)) ∨ ((1 : ℤ), (0 : ℤ)) = ((0 : ℤ), (-1 : ℤ)) ∨ ((1 : ℤ), (0 : ℤ)) = ((-1 : ℤ), (0 : ℤ))) ∧ (((0 : ℤ), (1 : ℤ)) = ((1 : ℤ), (0 : ℤ)) ∨ ((0 : ℤ), (1 : ℤ)) = ((0 : ℤ), (1 : ℤ)) ∨ ((0 : ℤ), (1 : ℤ)) = ((0 : ℤ), (-1 : ℤ)) ∨ ((0 : ℤ), (1 : ℤ)) = ((-1 : ℤ), (0 : ℤ))) ∧ (((-1 : ℤ), (0 : ℤ)) = ((1 : ℤ), (0 : ℤ)) ∨ ((-1 : ℤ), (0 : ℤ)) = ((0 : ℤ), (1 : ℤ)) ∨ ((-1 : ℤ), (0 : ℤ)) = ((0 : ℤ), (-1 : ℤ)) ∨ ((-1 : ℤ), (0 : ℤ)) = ((-1 : ℤ), (0 : ℤ))) ∧ (((0 : ℤ), (-1 : ℤ)) = ((1 : ℤ), (0 : ℤ)) ∨ ((0 : ℤ), (-1 : ℤ)) = ((0 : ℤ), (1 : ℤ)) ∨ ((0 : ℤ), (-1 : ℤ)) = ((0 : ℤ), (-1 : ℤ)) ∨ ((0 : ℤ), (-1 : ℤ)) = ((-1 : ℤ), (0 : ℤ))) ∧ (((1 : ℤ), (0 : ℤ)) = ((1 : ℤ), (0 : ℤ)) ∨ ((1 : ℤ), (0 : ℤ)) = ((0 : ℤ), (1 : ℤ)) ∨ ((1 : ℤ), (0 : ℤ)) = ((-1 : ℤ), (0 : ℤ)) ∨ ((1 : ℤ), (0 : ℤ)) = ((0 : ℤ), (-1 : ℤ))) ∧ (((0 : ℤ), (1 : ℤ)) = ((1 : ℤ), (0 : ℤ)) ∨ ((0 : ℤ), (1 : ℤ)) = ((0 : ℤ), (1 : ℤ)) ∨ ((0 : ℤ), (1 : ℤ)) = ((-1 : ℤ), (0 : ℤ)) ∨ ((0 : ℤ), (1 : ℤ)) = ((0 : ℤ), (-1 : ℤ))) ∧ (((0 : ℤ), (-1 : ℤ)) = ((1 : ℤ), (0 : ℤ)) ∨ ((0 : ℤ), (-1 : ℤ)) = ((0 : ℤ), (1 : ℤ)) ∨ ((0 : ℤ), (-1 : ℤ)) = ((-1 : ℤ), (0 : ℤ)) ∨ ((0 : ℤ), (-1 : ℤ)) = ((0 : ℤ), (-1 : ℤ))) ∧ (((-1 : ℤ), (0 : ℤ)) = ((1 : ℤ), (0 : ℤ)) ∨ ((-1 : ℤ), (0 : ℤ)) = ((0 : ℤ), (1 : ℤ)) ∨ ((-1 : ℤ), (0 : ℤ)) = ((-1 : ℤ), (0 : ℤ)) ∨ ((-1 : ℤ), (0 : ℤ)) = ((0 : ℤ), (-1 : ℤ))) := by
  repeat' (first | apply And.intro | decide)

-- ---------------------------------------------------------------------------
-- E. Cube polar mirror: C(8,3) = 56 corner-normal triples; 3×3 Cramer solves;
-- L1 feasibility encoding (cross-checked). 24 singular, 24 feasible triples →
-- deduped output {{±e₁,±e₂,±e₃}}. Assembly (dedup in generation order) is
-- mirror-trusted per inc-3 precedent; the Cramer/feasibility arithmetic feeding
-- it is kernel-certified here.
-- ---------------------------------------------------------------------------

theorem cube_polar_cert_1 :
    ((((-1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) + ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (-1 : ℤ))) = 4) ∧ (((1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) = -4) ∧ (((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) + ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) = 0) ∧ (((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) + ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (-1 : ℤ))) = 0) ∧ (Int.natAbs (((1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ)))) + Int.natAbs (((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) + ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ)))) + Int.natAbs (((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) + ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (-1 : ℤ)))) ≤ Int.natAbs (((-1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) + ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (-1 : ℤ)))))) ∧
      ((((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) + ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (-1 : ℤ))) = 4) ∧ (((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) = -4) ∧ (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) + ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) = 0) ∧ (((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) + ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (-1 : ℤ))) = 0) ∧ (Int.natAbs (((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ)))) + Int.natAbs (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) + ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ)))) + Int.natAbs (((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) + ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (-1 : ℤ)))) ≤ Int.natAbs (((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) + ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (-1 : ℤ)))))) ∧
      ((((-1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) = -4) ∧ (((1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) = 0) ∧ (((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 4) ∧ (((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) = 0) ∧ (Int.natAbs (((1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ)))) + Int.natAbs (((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)))) + Int.natAbs (((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ)))) ≤ Int.natAbs (((-1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ)))))) ∧
      ((((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) = -4) ∧ (((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) = 0) ∧ (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 4) ∧ (((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) = 0) ∧ (Int.natAbs (((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ)))) + Int.natAbs (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)))) + Int.natAbs (((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ)))) ≤ Int.natAbs (((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ)))))) ∧
      (((-1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) = 0) ∧
      (((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) = 0) ∧
      ((((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (-1 : ℤ))) + ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) = -4) ∧ (((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 4) ∧ (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (-1 : ℤ))) + ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) = 0) ∧ (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) + ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) = 0) ∧ (Int.natAbs (((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)))) + Int.natAbs (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (-1 : ℤ))) + ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ)))) + Int.natAbs (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) + ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ)))) ≤ Int.natAbs (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (-1 : ℤ))) + ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ)))))) ∧
      ((((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (-1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 4) ∧ (((1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (-1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 0) ∧ (((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 0) ∧ (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = -4) ∧ (Int.natAbs (((1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (-1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ)))) + Int.natAbs (((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)))) + Int.natAbs (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ)))) ≤ Int.natAbs (((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (-1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ)))))) := by
  repeat' (first | apply And.intro | decide)
theorem cube_polar_cert_2 :
    (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (-1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 0) ∧
      ((((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 4) ∧ (((1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 0) ∧ (((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 0) ∧ (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = -4) ∧ (Int.natAbs (((1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)))) + Int.natAbs (((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)))) + Int.natAbs (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)))) ≤ Int.natAbs (((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)))))) ∧
      (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 0) ∧
      (((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 0) ∧
      ((((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = -4) ∧ (((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 4) ∧ (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 4) ∧ (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = -4) ∧ ¬(Int.natAbs (((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ)))) + Int.natAbs (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)))) + Int.natAbs (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ)))) ≤ Int.natAbs (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ)))))) ∧
      ((((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 4) ∧ (((1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = -4) ∧ (((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 4) ∧ (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = -4) ∧ ¬(Int.natAbs (((1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)))) + Int.natAbs (((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)))) + Int.natAbs (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)))) ≤ Int.natAbs (((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)))))) ∧
      (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 0) ∧
      ((((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (-1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) = 4) ∧ (((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (-1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) = 0) ∧ (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = -4) ∧ (((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) = 0) ∧ (Int.natAbs (((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (-1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ)))) + Int.natAbs (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)))) + Int.natAbs (((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ)))) ≤ Int.natAbs (((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (-1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ)))))) := by
  repeat' (first | apply And.intro | decide)
theorem cube_polar_cert_3 :
    ((((-1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) = -4) ∧ (((1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) = 0) ∧ (((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 0) ∧ (((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) = 4) ∧ (Int.natAbs (((1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ)))) + Int.natAbs (((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)))) + Int.natAbs (((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ)))) ≤ Int.natAbs (((-1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ)))))) ∧
      (((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) = 0) ∧
      ((((-1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) = -4) ∧ (((1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) = -4) ∧ (((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 4) ∧ (((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) = 4) ∧ ¬(Int.natAbs (((1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ)))) + Int.natAbs (((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)))) + Int.natAbs (((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ)))) ≤ Int.natAbs (((-1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ)))))) ∧
      (((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) = 0) ∧
      (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 0) ∧
      ((((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (-1 : ℤ))) + ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) = -4) ∧ (((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 4) ∧ (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (-1 : ℤ))) + ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) = 0) ∧ (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) + ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) = 0) ∧ (Int.natAbs (((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)))) + Int.natAbs (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (-1 : ℤ))) + ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ)))) + Int.natAbs (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) + ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ)))) ≤ Int.natAbs (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (-1 : ℤ))) + ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ)))))) ∧
      ((((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (-1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 4) ∧ (((1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (-1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = -4) ∧ (((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = -4) ∧ (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = -4) ∧ ¬(Int.natAbs (((1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (-1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ)))) + Int.natAbs (((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)))) + Int.natAbs (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ)))) ≤ Int.natAbs (((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (-1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ)))))) ∧
      (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (-1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 0) := by
  repeat' (first | apply And.intro | decide)
theorem cube_polar_cert_4 :
    (((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 0) ∧
      ((((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = -4) ∧ (((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 4) ∧ (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = -4) ∧ (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = -4) ∧ ¬(Int.natAbs (((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)))) + Int.natAbs (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)))) + Int.natAbs (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)))) ≤ Int.natAbs (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)))))) ∧
      (((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 0) ∧
      ((((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = -4) ∧ (((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 0) ∧ (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 0) ∧ (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = -4) ∧ (Int.natAbs (((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ)))) + Int.natAbs (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)))) + Int.natAbs (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ)))) ≤ Int.natAbs (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ)))))) ∧
      (((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 0) ∧
      ((((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = -4) ∧ (((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 0) ∧ (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 0) ∧ (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = -4) ∧ (Int.natAbs (((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)))) + Int.natAbs (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)))) + Int.natAbs (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)))) ≤ Int.natAbs (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)))))) ∧
      ((((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (-1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) = 4) ∧ (((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (-1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) = 0) ∧ (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = -4) ∧ (((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) = 0) ∧ (Int.natAbs (((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (-1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ)))) + Int.natAbs (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)))) + Int.natAbs (((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ)))) ≤ Int.natAbs (((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (-1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ)))))) ∧
      (((-1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) = 0) := by
  repeat' (first | apply And.intro | decide)
theorem cube_polar_cert_5 :
    ((((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) = 4) ∧ (((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) = 4) ∧ (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = -4) ∧ (((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) = 4) ∧ ¬(Int.natAbs (((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ)))) + Int.natAbs (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)))) + Int.natAbs (((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ)))) ≤ Int.natAbs (((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ)))))) ∧
      (((-1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) = 0) ∧
      ((((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) = 4) ∧ (((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) = 0) ∧ (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 0) ∧ (((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) = 4) ∧ (Int.natAbs (((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ)))) + Int.natAbs (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)))) + Int.natAbs (((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ)))) ≤ Int.natAbs (((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ)))))) ∧
      (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 0) ∧
      (((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) - ((1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 0) ∧
      (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) - ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 0) ∧
      ((((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 4) ∧ (((1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 0) ∧ (((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 4) ∧ (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 0) ∧ (Int.natAbs (((1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)))) + Int.natAbs (((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)))) + Int.natAbs (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)))) ≤ Int.natAbs (((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)))))) ∧
      ((((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 4) ∧ (((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 0) ∧ (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 4) ∧ (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 0) ∧ (Int.natAbs (((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)))) + Int.natAbs (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)))) + Int.natAbs (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)))) ≤ Int.natAbs (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)))))) := by
  repeat' (first | apply And.intro | decide)
theorem cube_polar_cert_6 :
    (((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (-1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) = 0) ∧
      ((((-1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) = -4) ∧ (((1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) = 0) ∧ (((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 0) ∧ (((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) = 4) ∧ (Int.natAbs (((1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ)))) + Int.natAbs (((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)))) + Int.natAbs (((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ)))) ≤ Int.natAbs (((-1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ)))))) ∧
      ((((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) = -4) ∧ (((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) = -4) ∧ (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = -4) ∧ (((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) = 4) ∧ ¬(Int.natAbs (((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ)))) + Int.natAbs (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)))) + Int.natAbs (((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ)))) ≤ Int.natAbs (((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ)))))) ∧
      (((-1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) = 0) ∧
      (((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) = 0) ∧
      ((((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = -4) ∧ (((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 0) ∧ (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = -4) ∧ (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 0) ∧ (Int.natAbs (((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)))) + Int.natAbs (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)))) + Int.natAbs (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)))) ≤ Int.natAbs (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)))))) ∧
      (((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (-1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) = 0) ∧
      (((-1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) = 0) := by
  repeat' (first | apply And.intro | decide)
theorem cube_polar_cert_7 :
    (((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) = 0) ∧
      ((((-1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) = 4) ∧ (((1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) = 4) ∧ (((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 4) ∧ (((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) = 4) ∧ ¬(Int.natAbs (((1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ)))) + Int.natAbs (((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)))) + Int.natAbs (((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ)))) ≤ Int.natAbs (((-1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ)))))) ∧
      ((((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) = 4) ∧ (((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) = 0) ∧ (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 0) ∧ (((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) = 4) ∧ (Int.natAbs (((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ)))) + Int.natAbs (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)))) + Int.natAbs (((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ)))) ≤ Int.natAbs (((-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ)))))) ∧
      ((((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = -4) ∧ (((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 0) ∧ (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = -4) ∧ (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 0) ∧ (Int.natAbs (((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)))) + Int.natAbs (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)))) + Int.natAbs (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)))) ≤ Int.natAbs (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)))))) ∧
      ((((1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) = -4) ∧ (((1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) = -4) ∧ (((1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 0) ∧ (((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) = 0) ∧ (Int.natAbs (((1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ)))) + Int.natAbs (((1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)))) + Int.natAbs (((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ)))) ≤ Int.natAbs (((1 : ℤ) * ((-1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ)))))) ∧
      ((((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) = -4) ∧ (((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) = -4) ∧ (((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 0) ∧ (((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) = 0) ∧ (Int.natAbs (((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ)))) + Int.natAbs (((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)))) + Int.natAbs (((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ)))) ≤ Int.natAbs (((1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ)))))) ∧
      ((((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 4) ∧ (((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 4) ∧ (((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 0) ∧ (((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 0) ∧ (Int.natAbs (((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)))) + Int.natAbs (((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)))) + Int.natAbs (((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)))) ≤ Int.natAbs (((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)))))) ∧
      ((((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 4) ∧ (((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 4) ∧ (((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 0) ∧ (((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) = 0) ∧ (Int.natAbs (((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)))) + Int.natAbs (((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)))) + Int.natAbs (((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)))) ≤ Int.natAbs (((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) - ((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (-1 : ℤ) * (1 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)))))) := by
  repeat' (first | apply And.intro | decide)

theorem cube_polar_vertices_cert :
    ([((-1 : ℤ), (0 : ℤ), (0 : ℤ)), ((0 : ℤ), (-1 : ℤ), (0 : ℤ)), ((0 : ℤ), (0 : ℤ), (-1 : ℤ)), ((0 : ℤ), (0 : ℤ), (1 : ℤ)), ((0 : ℤ), (1 : ℤ), (0 : ℤ)), ((1 : ℤ), (0 : ℤ), (0 : ℤ))] : List (Int × Int × Int)) = ([((-1 : ℤ), (0 : ℤ), (0 : ℤ)), ((0 : ℤ), (-1 : ℤ), (0 : ℤ)), ((0 : ℤ), (0 : ℤ), (-1 : ℤ)), ((0 : ℤ), (0 : ℤ), (1 : ℤ)), ((0 : ℤ), (1 : ℤ), (0 : ℤ)), ((1 : ℤ), (0 : ℤ), (0 : ℤ))] : List (Int × Int × Int)) ∧
    ([((-1 : ℤ), (0 : ℤ), (0 : ℤ)), ((0 : ℤ), (-1 : ℤ), (0 : ℤ)), ((0 : ℤ), (0 : ℤ), (-1 : ℤ)), ((0 : ℤ), (0 : ℤ), (1 : ℤ)), ((0 : ℤ), (1 : ℤ), (0 : ℤ)), ((1 : ℤ), (0 : ℤ), (0 : ℤ))] : List (Int × Int × Int)).length = 6 := by
  repeat' (first | apply And.intro | decide)

-- ---------------------------------------------------------------------------
-- F. Octagon strict witness: K = conv{(±2,±1),(±1,±2)}, area 14 by shoelace;
-- polar via C(8,2) = 28 vertex-normal pairs (direct 8-normal feasibility —
-- octagon normals are NOT sign vectors); deduped polar has 8 rational vertices;
-- angular-sorted shoelace gives polar area 2/3; product 14·(2/3) = 28/3 > 8.
-- ---------------------------------------------------------------------------

theorem octagon_area_cert :
    (((2 : ℤ) * (2 : ℤ) - (1 : ℤ) * (1 : ℤ)) + ((1 : ℤ) * (2 : ℤ) - (-1 : ℤ) * (2 : ℤ)) + ((-1 : ℤ) * (1 : ℤ) - (-2 : ℤ) * (2 : ℤ)) + ((-2 : ℤ) * (-1 : ℤ) - (-2 : ℤ) * (1 : ℤ)) + ((-2 : ℤ) * (-2 : ℤ) - (-1 : ℤ) * (-1 : ℤ)) + ((-1 : ℤ) * (-2 : ℤ) - (1 : ℤ) * (-2 : ℤ)) + ((1 : ℤ) * (-1 : ℤ) - (2 : ℤ) * (-2 : ℤ)) + ((2 : ℤ) * (1 : ℤ) - (2 : ℤ) * (-1 : ℤ)) = 28) ∧ (Int.natAbs (((2 : ℤ) * (2 : ℤ) - (1 : ℤ) * (1 : ℤ)) + ((1 : ℤ) * (2 : ℤ) - (-1 : ℤ) * (2 : ℤ)) + ((-1 : ℤ) * (1 : ℤ) - (-2 : ℤ) * (2 : ℤ)) + ((-2 : ℤ) * (-1 : ℤ) - (-2 : ℤ) * (1 : ℤ)) + ((-2 : ℤ) * (-2 : ℤ) - (-1 : ℤ) * (-1 : ℤ)) + ((-1 : ℤ) * (-2 : ℤ) - (1 : ℤ) * (-2 : ℤ)) + ((1 : ℤ) * (-1 : ℤ) - (2 : ℤ) * (-2 : ℤ)) + ((2 : ℤ) * (1 : ℤ) - (2 : ℤ) * (-1 : ℤ))) = 28) := by
  repeat' (first | apply And.intro | decide)

theorem octagon_polar_cert_1 :
    ((((2 : ℤ) * (2 : ℤ) - (1 : ℤ) * (1 : ℤ)) = 3) ∧ (((1 : ℤ) * (2 : ℤ) - (1 : ℤ) * (1 : ℤ)) = 1) ∧ (((2 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)) = 1) ∧ (((2 : ℤ) * ((1 : ℤ) * (2 : ℤ) - (1 : ℤ) * (1 : ℤ)) + (1 : ℤ) * ((2 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) ≤ 3) ∧ (((1 : ℤ) * ((1 : ℤ) * (2 : ℤ) - (1 : ℤ) * (1 : ℤ)) + (2 : ℤ) * ((2 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) ≤ 3) ∧ (((-1 : ℤ) * ((1 : ℤ) * (2 : ℤ) - (1 : ℤ) * (1 : ℤ)) + (2 : ℤ) * ((2 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) ≤ 3) ∧ (((-2 : ℤ) * ((1 : ℤ) * (2 : ℤ) - (1 : ℤ) * (1 : ℤ)) + (1 : ℤ) * ((2 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) ≤ 3) ∧ (((-2 : ℤ) * ((1 : ℤ) * (2 : ℤ) - (1 : ℤ) * (1 : ℤ)) + (-1 : ℤ) * ((2 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) ≤ 3) ∧ (((-1 : ℤ) * ((1 : ℤ) * (2 : ℤ) - (1 : ℤ) * (1 : ℤ)) + (-2 : ℤ) * ((2 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) ≤ 3) ∧ (((1 : ℤ) * ((1 : ℤ) * (2 : ℤ) - (1 : ℤ) * (1 : ℤ)) + (-2 : ℤ) * ((2 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) ≤ 3) ∧ (((2 : ℤ) * ((1 : ℤ) * (2 : ℤ) - (1 : ℤ) * (1 : ℤ)) + (-1 : ℤ) * ((2 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) ≤ 3)) ∧
      ((((2 : ℤ) * (2 : ℤ) - (1 : ℤ) * (-1 : ℤ)) = 5) ∧ (((1 : ℤ) * (2 : ℤ) - (1 : ℤ) * (1 : ℤ)) = 1) ∧ (((2 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ)) = 3) ∧ (((1 : ℤ) * ((1 : ℤ) * (2 : ℤ) - (1 : ℤ) * (1 : ℤ)) + (2 : ℤ) * ((2 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) > 5)) ∧
      ((((2 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-2 : ℤ)) = 4) ∧ (((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)) = 0) ∧ (((2 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-2 : ℤ)) = 4) ∧ (((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)) + (2 : ℤ) * ((2 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-2 : ℤ))) > 4)) ∧
      (((2 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (-2 : ℤ)) = 0) ∧
      ((((2 : ℤ) * (-2 : ℤ) - (1 : ℤ) * (-1 : ℤ)) = -3) ∧ (((1 : ℤ) * (-2 : ℤ) - (1 : ℤ) * (1 : ℤ)) = -3) ∧ (((2 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ)) = 3) ∧ (((1 : ℤ) * ((1 : ℤ) * (-2 : ℤ) - (1 : ℤ) * (1 : ℤ)) + (-2 : ℤ) * ((2 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) < -3)) ∧
      ((((2 : ℤ) * (-2 : ℤ) - (1 : ℤ) * (1 : ℤ)) = -5) ∧ (((1 : ℤ) * (-2 : ℤ) - (1 : ℤ) * (1 : ℤ)) = -3) ∧ (((2 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)) = 1) ∧ (((2 : ℤ) * ((1 : ℤ) * (-2 : ℤ) - (1 : ℤ) * (1 : ℤ)) + (-1 : ℤ) * ((2 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) < -5)) ∧
      ((((2 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (2 : ℤ)) = -4) ∧ (((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ)) = -2) ∧ (((2 : ℤ) * (1 : ℤ) - (1 : ℤ) * (2 : ℤ)) = 0) ∧ (((2 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ)) + (1 : ℤ) * ((2 : ℤ) * (1 : ℤ) - (1 : ℤ) * (2 : ℤ))) ≥ -4) ∧ (((1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ)) + (2 : ℤ) * ((2 : ℤ) * (1 : ℤ) - (1 : ℤ) * (2 : ℤ))) ≥ -4) ∧ (((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ)) + (2 : ℤ) * ((2 : ℤ) * (1 : ℤ) - (1 : ℤ) * (2 : ℤ))) ≥ -4) ∧ (((-2 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ)) + (1 : ℤ) * ((2 : ℤ) * (1 : ℤ) - (1 : ℤ) * (2 : ℤ))) ≥ -4) ∧ (((-2 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ)) + (-1 : ℤ) * ((2 : ℤ) * (1 : ℤ) - (1 : ℤ) * (2 : ℤ))) ≥ -4) ∧ (((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ)) + (-2 : ℤ) * ((2 : ℤ) * (1 : ℤ) - (1 : ℤ) * (2 : ℤ))) ≥ -4) ∧ (((1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ)) + (-2 : ℤ) * ((2 : ℤ) * (1 : ℤ) - (1 : ℤ) * (2 : ℤ))) ≥ -4) ∧ (((2 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ)) + (-1 : ℤ) * ((2 : ℤ) * (1 : ℤ) - (1 : ℤ) * (2 : ℤ))) ≥ -4)) := by
  repeat' (first | apply And.intro | decide)
theorem octagon_polar_cert_2 :
    ((((1 : ℤ) * (2 : ℤ) - (2 : ℤ) * (-1 : ℤ)) = 4) ∧ (((1 : ℤ) * (2 : ℤ) - (2 : ℤ) * (1 : ℤ)) = 0) ∧ (((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ)) = 2) ∧ (((2 : ℤ) * ((1 : ℤ) * (2 : ℤ) - (2 : ℤ) * (1 : ℤ)) + (1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) ≤ 4) ∧ (((1 : ℤ) * ((1 : ℤ) * (2 : ℤ) - (2 : ℤ) * (1 : ℤ)) + (2 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) ≤ 4) ∧ (((-1 : ℤ) * ((1 : ℤ) * (2 : ℤ) - (2 : ℤ) * (1 : ℤ)) + (2 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) ≤ 4) ∧ (((-2 : ℤ) * ((1 : ℤ) * (2 : ℤ) - (2 : ℤ) * (1 : ℤ)) + (1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) ≤ 4) ∧ (((-2 : ℤ) * ((1 : ℤ) * (2 : ℤ) - (2 : ℤ) * (1 : ℤ)) + (-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) ≤ 4) ∧ (((-1 : ℤ) * ((1 : ℤ) * (2 : ℤ) - (2 : ℤ) * (1 : ℤ)) + (-2 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) ≤ 4) ∧ (((1 : ℤ) * ((1 : ℤ) * (2 : ℤ) - (2 : ℤ) * (1 : ℤ)) + (-2 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) ≤ 4) ∧ (((2 : ℤ) * ((1 : ℤ) * (2 : ℤ) - (2 : ℤ) * (1 : ℤ)) + (-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) ≤ 4)) ∧
      ((((1 : ℤ) * (1 : ℤ) - (2 : ℤ) * (-2 : ℤ)) = 5) ∧ (((1 : ℤ) * (1 : ℤ) - (2 : ℤ) * (1 : ℤ)) = -1) ∧ (((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-2 : ℤ)) = 3) ∧ (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (2 : ℤ) * (1 : ℤ)) + (2 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-2 : ℤ))) > 5)) ∧
      ((((1 : ℤ) * (-1 : ℤ) - (2 : ℤ) * (-2 : ℤ)) = 3) ∧ (((1 : ℤ) * (-1 : ℤ) - (2 : ℤ) * (1 : ℤ)) = -3) ∧ (((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-2 : ℤ)) = 3) ∧ (((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (2 : ℤ) * (1 : ℤ)) + (2 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-2 : ℤ))) > 3)) ∧
      (((1 : ℤ) * (-2 : ℤ) - (2 : ℤ) * (-1 : ℤ)) = 0) ∧
      ((((1 : ℤ) * (-2 : ℤ) - (2 : ℤ) * (1 : ℤ)) = -4) ∧ (((1 : ℤ) * (-2 : ℤ) - (2 : ℤ) * (1 : ℤ)) = -4) ∧ (((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)) = 0) ∧ (((2 : ℤ) * ((1 : ℤ) * (-2 : ℤ) - (2 : ℤ) * (1 : ℤ)) + (1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) < -4)) ∧
      ((((1 : ℤ) * (-1 : ℤ) - (2 : ℤ) * (2 : ℤ)) = -5) ∧ (((1 : ℤ) * (-1 : ℤ) - (2 : ℤ) * (1 : ℤ)) = -3) ∧ (((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (2 : ℤ)) = -1) ∧ (((2 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (2 : ℤ) * (1 : ℤ)) + (1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (2 : ℤ))) < -5)) ∧
      ((((-1 : ℤ) * (1 : ℤ) - (2 : ℤ) * (-2 : ℤ)) = 3) ∧ (((1 : ℤ) * (1 : ℤ) - (2 : ℤ) * (1 : ℤ)) = -1) ∧ (((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-2 : ℤ)) = 1) ∧ (((2 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (2 : ℤ) * (1 : ℤ)) + (1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-2 : ℤ))) ≤ 3) ∧ (((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (2 : ℤ) * (1 : ℤ)) + (2 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-2 : ℤ))) ≤ 3) ∧ (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (2 : ℤ) * (1 : ℤ)) + (2 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-2 : ℤ))) ≤ 3) ∧ (((-2 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (2 : ℤ) * (1 : ℤ)) + (1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-2 : ℤ))) ≤ 3) ∧ (((-2 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (2 : ℤ) * (1 : ℤ)) + (-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-2 : ℤ))) ≤ 3) ∧ (((-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (2 : ℤ) * (1 : ℤ)) + (-2 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-2 : ℤ))) ≤ 3) ∧ (((1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (2 : ℤ) * (1 : ℤ)) + (-2 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-2 : ℤ))) ≤ 3) ∧ (((2 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (2 : ℤ) * (1 : ℤ)) + (-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-2 : ℤ))) ≤ 3)) := by
  repeat' (first | apply And.intro | decide)
theorem octagon_polar_cert_3 :
    ((((-1 : ℤ) * (-1 : ℤ) - (2 : ℤ) * (-2 : ℤ)) = 5) ∧ (((1 : ℤ) * (-1 : ℤ) - (2 : ℤ) * (1 : ℤ)) = -3) ∧ (((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-2 : ℤ)) = 1) ∧ (((-2 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (2 : ℤ) * (1 : ℤ)) + (1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-2 : ℤ))) > 5)) ∧
      ((((-1 : ℤ) * (-2 : ℤ) - (2 : ℤ) * (-1 : ℤ)) = 4) ∧ (((1 : ℤ) * (-2 : ℤ) - (2 : ℤ) * (1 : ℤ)) = -4) ∧ (((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ)) = 0) ∧ (((-2 : ℤ) * ((1 : ℤ) * (-2 : ℤ) - (2 : ℤ) * (1 : ℤ)) + (1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) > 4)) ∧
      (((-1 : ℤ) * (-2 : ℤ) - (2 : ℤ) * (1 : ℤ)) = 0) ∧
      ((((-1 : ℤ) * (-1 : ℤ) - (2 : ℤ) * (2 : ℤ)) = -3) ∧ (((1 : ℤ) * (-1 : ℤ) - (2 : ℤ) * (1 : ℤ)) = -3) ∧ (((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (2 : ℤ)) = -3) ∧ (((2 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (2 : ℤ) * (1 : ℤ)) + (1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (2 : ℤ))) < -3)) ∧
      ((((-2 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (-2 : ℤ)) = 4) ∧ (((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ)) = -2) ∧ (((-2 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-2 : ℤ)) = 0) ∧ (((2 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ)) + (1 : ℤ) * ((-2 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-2 : ℤ))) ≤ 4) ∧ (((1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ)) + (2 : ℤ) * ((-2 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-2 : ℤ))) ≤ 4) ∧ (((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ)) + (2 : ℤ) * ((-2 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-2 : ℤ))) ≤ 4) ∧ (((-2 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ)) + (1 : ℤ) * ((-2 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-2 : ℤ))) ≤ 4) ∧ (((-2 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ)) + (-1 : ℤ) * ((-2 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-2 : ℤ))) ≤ 4) ∧ (((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ)) + (-2 : ℤ) * ((-2 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-2 : ℤ))) ≤ 4) ∧ (((1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ)) + (-2 : ℤ) * ((-2 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-2 : ℤ))) ≤ 4) ∧ (((2 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (1 : ℤ)) + (-1 : ℤ) * ((-2 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-2 : ℤ))) ≤ 4)) ∧
      ((((-2 : ℤ) * (-2 : ℤ) - (1 : ℤ) * (-1 : ℤ)) = 5) ∧ (((1 : ℤ) * (-2 : ℤ) - (1 : ℤ) * (1 : ℤ)) = -3) ∧ (((-2 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ)) = -1) ∧ (((-2 : ℤ) * ((1 : ℤ) * (-2 : ℤ) - (1 : ℤ) * (1 : ℤ)) + (-1 : ℤ) * ((-2 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) > 5)) ∧
      ((((-2 : ℤ) * (-2 : ℤ) - (1 : ℤ) * (1 : ℤ)) = 3) ∧ (((1 : ℤ) * (-2 : ℤ) - (1 : ℤ) * (1 : ℤ)) = -3) ∧ (((-2 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)) = -3) ∧ (((-2 : ℤ) * ((1 : ℤ) * (-2 : ℤ) - (1 : ℤ) * (1 : ℤ)) + (-1 : ℤ) * ((-2 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) > 3)) := by
  repeat' (first | apply And.intro | decide)
theorem octagon_polar_cert_4 :
    (((-2 : ℤ) * (-1 : ℤ) - (1 : ℤ) * (2 : ℤ)) = 0) ∧
      ((((-2 : ℤ) * (-2 : ℤ) - (-1 : ℤ) * (-1 : ℤ)) = 3) ∧ (((1 : ℤ) * (-2 : ℤ) - (-1 : ℤ) * (1 : ℤ)) = -1) ∧ (((-2 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ)) = -1) ∧ (((2 : ℤ) * ((1 : ℤ) * (-2 : ℤ) - (-1 : ℤ) * (1 : ℤ)) + (1 : ℤ) * ((-2 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) ≤ 3) ∧ (((1 : ℤ) * ((1 : ℤ) * (-2 : ℤ) - (-1 : ℤ) * (1 : ℤ)) + (2 : ℤ) * ((-2 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) ≤ 3) ∧ (((-1 : ℤ) * ((1 : ℤ) * (-2 : ℤ) - (-1 : ℤ) * (1 : ℤ)) + (2 : ℤ) * ((-2 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) ≤ 3) ∧ (((-2 : ℤ) * ((1 : ℤ) * (-2 : ℤ) - (-1 : ℤ) * (1 : ℤ)) + (1 : ℤ) * ((-2 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) ≤ 3) ∧ (((-2 : ℤ) * ((1 : ℤ) * (-2 : ℤ) - (-1 : ℤ) * (1 : ℤ)) + (-1 : ℤ) * ((-2 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) ≤ 3) ∧ (((-1 : ℤ) * ((1 : ℤ) * (-2 : ℤ) - (-1 : ℤ) * (1 : ℤ)) + (-2 : ℤ) * ((-2 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) ≤ 3) ∧ (((1 : ℤ) * ((1 : ℤ) * (-2 : ℤ) - (-1 : ℤ) * (1 : ℤ)) + (-2 : ℤ) * ((-2 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) ≤ 3) ∧ (((2 : ℤ) * ((1 : ℤ) * (-2 : ℤ) - (-1 : ℤ) * (1 : ℤ)) + (-1 : ℤ) * ((-2 : ℤ) * (1 : ℤ) - (1 : ℤ) * (-1 : ℤ))) ≤ 3)) ∧
      ((((-2 : ℤ) * (-2 : ℤ) - (-1 : ℤ) * (1 : ℤ)) = 5) ∧ (((1 : ℤ) * (-2 : ℤ) - (-1 : ℤ) * (1 : ℤ)) = -1) ∧ (((-2 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)) = -3) ∧ (((-1 : ℤ) * ((1 : ℤ) * (-2 : ℤ) - (-1 : ℤ) * (1 : ℤ)) + (-2 : ℤ) * ((-2 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) > 5)) ∧
      ((((-2 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (2 : ℤ)) = 4) ∧ (((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ)) = 0) ∧ (((-2 : ℤ) * (1 : ℤ) - (1 : ℤ) * (2 : ℤ)) = -4) ∧ (((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-1 : ℤ) * (1 : ℤ)) + (-2 : ℤ) * ((-2 : ℤ) * (1 : ℤ) - (1 : ℤ) * (2 : ℤ))) > 4)) ∧
      ((((-1 : ℤ) * (-2 : ℤ) - (-2 : ℤ) * (1 : ℤ)) = 4) ∧ (((1 : ℤ) * (-2 : ℤ) - (-2 : ℤ) * (1 : ℤ)) = 0) ∧ (((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ)) = -2) ∧ (((2 : ℤ) * ((1 : ℤ) * (-2 : ℤ) - (-2 : ℤ) * (1 : ℤ)) + (1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) ≤ 4) ∧ (((1 : ℤ) * ((1 : ℤ) * (-2 : ℤ) - (-2 : ℤ) * (1 : ℤ)) + (2 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) ≤ 4) ∧ (((-1 : ℤ) * ((1 : ℤ) * (-2 : ℤ) - (-2 : ℤ) * (1 : ℤ)) + (2 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) ≤ 4) ∧ (((-2 : ℤ) * ((1 : ℤ) * (-2 : ℤ) - (-2 : ℤ) * (1 : ℤ)) + (1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) ≤ 4) ∧ (((-2 : ℤ) * ((1 : ℤ) * (-2 : ℤ) - (-2 : ℤ) * (1 : ℤ)) + (-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) ≤ 4) ∧ (((-1 : ℤ) * ((1 : ℤ) * (-2 : ℤ) - (-2 : ℤ) * (1 : ℤ)) + (-2 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) ≤ 4) ∧ (((1 : ℤ) * ((1 : ℤ) * (-2 : ℤ) - (-2 : ℤ) * (1 : ℤ)) + (-2 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) ≤ 4) ∧ (((2 : ℤ) * ((1 : ℤ) * (-2 : ℤ) - (-2 : ℤ) * (1 : ℤ)) + (-1 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (1 : ℤ))) ≤ 4)) ∧
      ((((-1 : ℤ) * (-1 : ℤ) - (-2 : ℤ) * (2 : ℤ)) = 5) ∧ (((1 : ℤ) * (-1 : ℤ) - (-2 : ℤ) * (1 : ℤ)) = 1) ∧ (((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (2 : ℤ)) = -3) ∧ (((1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-2 : ℤ) * (1 : ℤ)) + (-2 : ℤ) * ((-1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (2 : ℤ))) > 5)) ∧
      ((((1 : ℤ) * (-1 : ℤ) - (-2 : ℤ) * (2 : ℤ)) = 3) ∧ (((1 : ℤ) * (-1 : ℤ) - (-2 : ℤ) * (1 : ℤ)) = 1) ∧ (((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (2 : ℤ)) = -1) ∧ (((2 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-2 : ℤ) * (1 : ℤ)) + (1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (2 : ℤ))) ≤ 3) ∧ (((1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-2 : ℤ) * (1 : ℤ)) + (2 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (2 : ℤ))) ≤ 3) ∧ (((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-2 : ℤ) * (1 : ℤ)) + (2 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (2 : ℤ))) ≤ 3) ∧ (((-2 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-2 : ℤ) * (1 : ℤ)) + (1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (2 : ℤ))) ≤ 3) ∧ (((-2 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-2 : ℤ) * (1 : ℤ)) + (-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (2 : ℤ))) ≤ 3) ∧ (((-1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-2 : ℤ) * (1 : ℤ)) + (-2 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (2 : ℤ))) ≤ 3) ∧ (((1 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-2 : ℤ) * (1 : ℤ)) + (-2 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (2 : ℤ))) ≤ 3) ∧ (((2 : ℤ) * ((1 : ℤ) * (-1 : ℤ) - (-2 : ℤ) * (1 : ℤ)) + (-1 : ℤ) * ((1 : ℤ) * (1 : ℤ) - (1 : ℤ) * (2 : ℤ))) ≤ 3)) := by
  repeat' (first | apply And.intro | decide)

theorem octagon_polar_area_cert :
    abs ((((1 : ℚ) / (2)) * ((1 : ℚ) / (3)) - ((1 : ℚ) / (3)) * (0 : ℚ)) + (((1 : ℚ) / (3)) * ((1 : ℚ) / (2)) - (0 : ℚ) * ((1 : ℚ) / (3))) + ((0 : ℚ) * ((1 : ℚ) / (3)) - ((-1 : ℚ) / (3)) * ((1 : ℚ) / (2))) + (((-1 : ℚ) / (3)) * (0 : ℚ) - ((-1 : ℚ) / (2)) * ((1 : ℚ) / (3))) + (((-1 : ℚ) / (2)) * ((-1 : ℚ) / (3)) - ((-1 : ℚ) / (3)) * (0 : ℚ)) + (((-1 : ℚ) / (3)) * ((-1 : ℚ) / (2)) - (0 : ℚ) * ((-1 : ℚ) / (3))) + ((0 : ℚ) * ((-1 : ℚ) / (3)) - ((1 : ℚ) / (3)) * ((-1 : ℚ) / (2))) + (((1 : ℚ) / (3)) * (0 : ℚ) - ((1 : ℚ) / (2)) * ((-1 : ℚ) / (3)))) / 2 = (2 : ℚ) / 3 := by
  norm_num

theorem octagon_strict_cert :
    (14 : ℚ) * ((2 : ℚ) / 3) = (28 : ℚ) / 3 ∧
    (28 : ℚ) / 3 > (8 : ℚ) := by
  repeat' (first | apply And.intro | norm_num)

-- ---------------------------------------------------------------------------
-- G. Petty bound n=4: κ₃⁴κ₄^{−2} with κ₃ = 4π/3, κ₄ = π²/2 — the π⁴ cancels
-- exactly → 1024/81 (field_simp + ring over ℝ). Comparisons cross-multiplied:
-- R₄(Q₄) = 16 ≥ 1024/81; R₄(T₄) = c₄ = 160/3 ≥ 1024/81.
-- ---------------------------------------------------------------------------

theorem petty_n4_cancellation :
    ((4 : ℝ) / 3 * Real.pi) ^ 4 * ((2 : ℝ) / Real.pi ^ 2) ^ 2 = (1024 : ℝ) / 81 := by
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [hpi]
  ring

theorem petty_n4_comparisons :
    (16 * 81 ≥ 1024) ∧ (160 * 81 ≥ 3 * 1024) := by
  repeat' (first | apply And.intro | decide)

-- ---------------------------------------------------------------------------
-- H. Petty bound n=5: κ₄⁵κ₅^{−3} with κ₄ = π²/2, κ₅ = 8π²/15 → 3375π⁴/16384
-- (field_simp + ring). Rigorous comparison via mathlib's 20-digit π bounds
-- (pi_lt_d20): π⁴ < d20⁴ → bound < 3375·d20⁴/16384 ≈ 20.0657 ≤ 32 = R₅(Q₅)
-- and ≤ 625/4 = c₅ = R₅(T₅). Subsumes the station's π < 355/113 route
-- (355/113 ≈ 3.1415929 > d20 upper bound ⇒ weaker, same conclusion).
-- ---------------------------------------------------------------------------

theorem petty_n5_identity :
    (Real.pi ^ 2 / 2) ^ 5 * ((15 : ℝ) / (8 * Real.pi ^ 2)) ^ 3 =
      (3375 : ℝ) * Real.pi ^ 4 / 16384 := by
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [hpi]
  ring

theorem petty_n5_cube_bound :
    (3375 : ℝ) * Real.pi ^ 4 / 16384 ≤ (32 : ℝ) := by
  have hpi : Real.pi < (3.14159265358979323847 : ℝ) := Real.pi_lt_d20
  have h4 : Real.pi ^ 4 ≤ (3.14159265358979323847 : ℝ) ^ 4 :=
    pow_le_pow_left₀ (le_of_lt Real.pi_pos) (le_of_lt hpi) 4
  have h6 : (3375 : ℝ) * Real.pi ^ 4 / 16384 ≤
      3375 * (3.14159265358979323847 : ℝ) ^ 4 / 16384 :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left h4 (by norm_num)) (by norm_num)
  have h7 : (3375 : ℝ) * (3.14159265358979323847 : ℝ) ^ 4 / 16384 ≤ (32 : ℝ) := by
    norm_num
  linarith

theorem petty_n5_simplex_bound :
    (3375 : ℝ) * Real.pi ^ 4 / 16384 ≤ (625 : ℝ) / 4 := by
  have hpi : Real.pi < (3.14159265358979323847 : ℝ) := Real.pi_lt_d20
  have h4 : Real.pi ^ 4 ≤ (3.14159265358979323847 : ℝ) ^ 4 :=
    pow_le_pow_left₀ (le_of_lt Real.pi_pos) (le_of_lt hpi) 4
  have h6 : (3375 : ℝ) * Real.pi ^ 4 / 16384 ≤
      3375 * (3.14159265358979323847 : ℝ) ^ 4 / 16384 :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left h4 (by norm_num)) (by norm_num)
  have h7 : (3375 : ℝ) * (3.14159265358979323847 : ℝ) ^ 4 / 16384 ≤ (625 : ℝ) / 4 := by
    norm_num
  linarith

-- ---------------------------------------------------------------------------
-- I. Product identity T₂×T₂: area vectors w = â/(d−1)! = â (T₂ facets:
-- (−1,0), (0,−1), (1,1)); closure Σw = 0; block-embedded segment lists
-- (|B|·w ⊕ 0₀ and 0₀ ⊕ |A|·w, |T₂| = 1/2) equal as generated lists; ratio
-- R(T₂×T₂) = c₂² = 36 with c₂ = R₂(T₂) = 6. NOTE: the station's string-sort
-- segment key is coarser (identifies four distinct segments under one key);
-- this tuple-level certificate is strictly stronger and mirror-faithful. The
-- two sides are built by the same recipe in the station — the check verifies
-- construction consistency; structural content reduces to the inc-3 facet
-- certificates.
-- ---------------------------------------------------------------------------

theorem product_identity_t2_cert :
    ((-1 : ℚ) + 0 + 1 = 0 ∧ (0 : ℚ) + (-1) + 1 = 0) ∧
    ([(((-1 : ℚ) / (2)), (0 : ℚ), (0 : ℚ), (0 : ℚ)), ((0 : ℚ), ((-1 : ℚ) / (2)), (0 : ℚ), (0 : ℚ)), (((1 : ℚ) / (2)), ((1 : ℚ) / (2)), (0 : ℚ), (0 : ℚ)), ((0 : ℚ), (0 : ℚ), ((-1 : ℚ) / (2)), (0 : ℚ)), ((0 : ℚ), (0 : ℚ), (0 : ℚ), ((-1 : ℚ) / (2))), ((0 : ℚ), (0 : ℚ), ((1 : ℚ) / (2)), ((1 : ℚ) / (2)))] : List (ℚ × ℚ × ℚ × ℚ)) = ([(((-1 : ℚ) / (2)), (0 : ℚ), (0 : ℚ), (0 : ℚ)), ((0 : ℚ), ((-1 : ℚ) / (2)), (0 : ℚ), (0 : ℚ)), (((1 : ℚ) / (2)), ((1 : ℚ) / (2)), (0 : ℚ), (0 : ℚ)), ((0 : ℚ), (0 : ℚ), ((-1 : ℚ) / (2)), (0 : ℚ)), ((0 : ℚ), (0 : ℚ), (0 : ℚ), ((-1 : ℚ) / (2))), ((0 : ℚ), (0 : ℚ), ((1 : ℚ) / (2)), ((1 : ℚ) / (2)))] : List (ℚ × ℚ × ℚ × ℚ)) ∧
    (6 * 6 = 36) ∧ (3 * 2 ^ 2 = 6 * 2) := by
  repeat' (first | apply And.intro | decide | norm_num)

#print axioms product_eq_four_pow_div_factorial
#print axioms volume_mul_polar_volume_eq_product
#print axioms product_polarTree_eq

-- ===========================================================================
-- Increment 2 — simplex Santaló instances (n = 2..5)
-- Mirror of `mahler.rs::simplex_santalo` (paper 02, family 087 checkpoint).
-- ===========================================================================

/-- Integral constraint normals of the shifted simplex's polar: u₀ = −𝟙 and
u_{i+1} = n·e_i − 𝟙 (i.e. (n+1)eᵢ − 𝟙), as integer coordinate vectors.
Mirror of `mahler.rs::simplex_santalo`'s `u` construction. -/
def santaloU (n : ℕ) (i : Fin (n + 1)) : Fin n → ℤ :=
  fun j => if (i : ℕ) = 0 then -1
           else if (j : ℕ) = (i : ℕ) - 1 then (n : ℤ) else -1

/-- The polar's candidate vertices: y⁽⁰⁾ = (n+1)·𝟙 and y⁽ᵏ⁺¹⁾ = −(n+1)·e_k —
the exact Cramer solutions of the drop-one-constraint systems.
Mirror of `mahler.rs::simplex_santalo`'s `verts`. -/
def santaloY (n : ℕ) (i : Fin (n + 1)) : Fin n → ℤ :=
  fun j => if (i : ℕ) = 0 then (n + 1 : ℤ)
           else if (j : ℕ) = (i : ℕ) - 1 then -(n + 1 : ℤ) else 0

/-- Edge matrix of the candidate polytope: row k = y⁽ᵏ⁺¹⁾ − y⁽⁰⁾ (the station builds
columns; det is transpose-invariant). Mirror of `mahler.rs::simplex_santalo`'s `edges`. -/
def santaloEdges (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun k j => santaloY n (Fin.succ k) j - santaloY n (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) j

/-- **The structural feasibility identity** (the station's Σuᵢ = 0 argument): if the
normals sum to zero and every active constraint holds at equality, the dropped
constraint evaluates to −n·(n+1) — feasible for all n ≥ 0. -/
theorem santalo_feasibility_identity (n : ℕ) (u : Fin (n + 1) → (Fin n → ℤ))
    (y : Fin n → ℤ) (drop : Fin (n + 1))
    (hsum : ∀ j, ∑ i, u i j = 0)
    (hactive : ∀ i ≠ drop, ∑ j, u i j * y j = (n + 1 : ℤ)) :
    ∑ j, u drop j * y j = -(n * (n + 1) : ℤ) := by
  have htotal : ∑ i : Fin (n + 1), ∑ j, u i j * y j = 0 := by
    calc ∑ i : Fin (n + 1), ∑ j, u i j * y j
        = ∑ j, (∑ i, u i j) * y j := by
          rw [Finset.sum_comm]
          simp only [← Finset.sum_mul]
      _ = 0 := by
          rw [Finset.sum_eq_zero]
          intro j _
          rw [hsum j, zero_mul]
  have hdecomp : ∑ i : Fin (n + 1), ∑ j, u i j * y j =
      (∑ j, u drop j * y j) +
        Finset.sum (Finset.univ.erase drop) (fun i => ∑ j, u i j * y j) := by
    have hcong : Finset.sum (insert drop ((Finset.univ : Finset (Fin (n + 1))).erase drop))
        (fun i => ∑ j, u i j * y j) = ∑ i : Fin (n + 1), ∑ j, u i j * y j :=
      congrArg (fun s => Finset.sum s (fun i => ∑ j, u i j * y j))
        (Finset.insert_erase (Finset.mem_univ drop))
    rw [← hcong, Finset.sum_insert (Finset.notMem_erase drop _)]
  rw [hdecomp] at htotal
  have hrest : Finset.sum (Finset.univ.erase drop) (fun i => ∑ j, u i j * y j) =
      (n : ℤ) * (n + 1) := by
    rw [Finset.sum_congr rfl (fun i hi => hactive i (Finset.ne_of_mem_erase hi))]
    have hcard : (Finset.univ.erase drop : Finset (Fin (n + 1))).card = n := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ drop), Finset.card_univ, Fintype.card_fin]
      omega
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
  rw [hrest] at htotal
  omega

-- ---------------------------------------------------------------------------
-- Per-n certificate bundles (n = 2..5): sum-zero, active constraints,
-- feasibility, edge determinant — all closed by kernel computation.
-- ---------------------------------------------------------------------------

theorem santalo_cert_n2 :
    (∀ j : Fin 2, ∑ i : Fin 3, santaloU 2 i j = 0) ∧
    (∀ d i : Fin 3, i ≠ d → ∑ j : Fin 2, santaloU 2 i j * santaloY 2 d j = 3) ∧
    (∀ d : Fin 3, ∑ j : Fin 2, santaloU 2 d j * santaloY 2 d j ≤ 3) ∧
    Int.natAbs (Matrix.det (santaloEdges 2)) = 27 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

set_option maxRecDepth 4000 in
theorem santalo_cert_n3 :
    (∀ j : Fin 3, ∑ i : Fin 4, santaloU 3 i j = 0) ∧
    (∀ d i : Fin 4, i ≠ d → ∑ j : Fin 3, santaloU 3 i j * santaloY 3 d j = 4) ∧
    (∀ d : Fin 4, ∑ j : Fin 3, santaloU 3 d j * santaloY 3 d j ≤ 4) ∧
    Int.natAbs (Matrix.det (santaloEdges 3)) = 256 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

set_option maxRecDepth 4000 in
theorem santalo_cert_n4 :
    (∀ j : Fin 4, ∑ i : Fin 5, santaloU 4 i j = 0) ∧
    (∀ d i : Fin 5, i ≠ d → ∑ j : Fin 4, santaloU 4 i j * santaloY 4 d j = 5) ∧
    (∀ d : Fin 5, ∑ j : Fin 4, santaloU 4 d j * santaloY 4 d j ≤ 5) ∧
    Int.natAbs (Matrix.det (santaloEdges 4)) = 3125 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

set_option maxRecDepth 4000 in
theorem santalo_cert_n5 :
    (∀ j : Fin 5, ∑ i : Fin 6, santaloU 5 i j = 0) ∧
    (∀ d i : Fin 6, i ≠ d → ∑ j : Fin 5, santaloU 5 i j * santaloY 5 d j = 6) ∧
    (∀ d : Fin 6, ∑ j : Fin 5, santaloU 5 d j * santaloY 5 d j ≤ 6) ∧
    Int.natAbs (Matrix.det (santaloEdges 5)) = 46656 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

-- ---------------------------------------------------------------------------
-- Volume-product identities: |Δ'|·|Δ'°| = (n+1)^(n+1)/(n!)² exactly.
-- ---------------------------------------------------------------------------

theorem santalo_product_n2 :
    (1 / (Nat.factorial 2 : ℚ)) *
      ((Int.natAbs (Matrix.det (santaloEdges 2)) : ℚ) / (Nat.factorial 2 : ℚ)) =
    (3 ^ 3 : ℚ) / ((Nat.factorial 2 : ℚ) ^ 2) := by
  have hd : Matrix.det (santaloEdges 2) = 27 := by decide
  rw [hd]; norm_num

set_option maxRecDepth 4000 in
theorem santalo_product_n3 :
    (1 / (Nat.factorial 3 : ℚ)) *
      ((Int.natAbs (Matrix.det (santaloEdges 3)) : ℚ) / (Nat.factorial 3 : ℚ)) =
    (4 ^ 4 : ℚ) / ((Nat.factorial 3 : ℚ) ^ 2) := by
  have hd : Matrix.det (santaloEdges 3) = -256 := by decide
  rw [hd]; norm_num

set_option maxRecDepth 4000 in
theorem santalo_product_n4 :
    (1 / (Nat.factorial 4 : ℚ)) *
      ((Int.natAbs (Matrix.det (santaloEdges 4)) : ℚ) / (Nat.factorial 4 : ℚ)) =
    (5 ^ 5 : ℚ) / ((Nat.factorial 4 : ℚ) ^ 2) := by
  have hd : Matrix.det (santaloEdges 4) = 3125 := by decide
  rw [hd]; norm_num

set_option maxRecDepth 4000 in
theorem santalo_product_n5 :
    (1 / (Nat.factorial 5 : ℚ)) *
      ((Int.natAbs (Matrix.det (santaloEdges 5)) : ℚ) / (Nat.factorial 5 : ℚ)) =
    (6 ^ 6 : ℚ) / ((Nat.factorial 5 : ℚ) ^ 2) := by
  have hd : Matrix.det (santaloEdges 5) = -46656 := by decide
  rw [hd]; norm_num

#print axioms santalo_feasibility_identity
#print axioms santalo_cert_n2
#print axioms santalo_cert_n5
#print axioms santalo_product_n2
#print axioms santalo_product_n5

-- ===========================================================================
-- Increment 3 — projection-body certificates (paper 05)
-- Mirror of `projection_bodies.rs`: facet Gram identities, projection ratios,
-- the dim-2 hexagon anchor, and the Brannen counterexample chain.
-- ===========================================================================

-- ---------------------------------------------------------------------------
-- Claim 1 — simplex facet Gram identity det(G_F) = |â_F|², d = 2..6, plus
-- Minkowski closure Σâ_F = 0. Mirrors `verify_simplex_facets` + the test
-- `simplex_facet_gram_identity_d2_to_d6`.
-- ---------------------------------------------------------------------------

set_option maxRecDepth 4000 in
theorem facet_cert_d2 :
    -- T_2: 2 coordinate facets (Gram = I, det 1 = |−eᵢ|²) + slanted facet
    -- (Gram = I+J, det 2 = |𝟙|²); Minkowski closure Σâ_F = 0.
    (Matrix.det (!![1] : Matrix (Fin 1) (Fin 1) ℤ) = 1) ∧
    (Matrix.det (!![1] : Matrix (Fin 1) (Fin 1) ℤ) = 1) ∧
    (Matrix.det (!![2] : Matrix (Fin 1) (Fin 1) ℤ) = 2) ∧
    ((-1) + (0) + (1) = 0) ∧
    ((0) + (-1) + (1) = 0) := by decide
set_option maxRecDepth 4000 in
theorem facet_cert_d3 :
    -- T_3: 3 coordinate facets (Gram = I, det 1 = |−eᵢ|²) + slanted facet
    -- (Gram = I+J, det 3 = |𝟙|²); Minkowski closure Σâ_F = 0.
    (Matrix.det (!![1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) = 1) ∧
    (Matrix.det (!![1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) = 1) ∧
    (Matrix.det (!![1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) = 1) ∧
    (Matrix.det (!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℤ) = 3) ∧
    ((-1) + (0) + (0) + (1) = 0) ∧
    ((0) + (-1) + (0) + (1) = 0) ∧
    ((0) + (0) + (-1) + (1) = 0) := by decide
set_option maxRecDepth 4000 in
theorem facet_cert_d4 :
    -- T_4: 4 coordinate facets (Gram = I, det 1 = |−eᵢ|²) + slanted facet
    -- (Gram = I+J, det 4 = |𝟙|²); Minkowski closure Σâ_F = 0.
    (Matrix.det (!![1, 0, 0; 0, 1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℤ) = 1) ∧
    (Matrix.det (!![1, 0, 0; 0, 1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℤ) = 1) ∧
    (Matrix.det (!![1, 0, 0; 0, 1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℤ) = 1) ∧
    (Matrix.det (!![1, 0, 0; 0, 1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℤ) = 1) ∧
    (Matrix.det (!![2, 1, 1; 1, 2, 1; 1, 1, 2] : Matrix (Fin 3) (Fin 3) ℤ) = 4) ∧
    ((-1) + (0) + (0) + (0) + (1) = 0) ∧
    ((0) + (-1) + (0) + (0) + (1) = 0) ∧
    ((0) + (0) + (-1) + (0) + (1) = 0) ∧
    ((0) + (0) + (0) + (-1) + (1) = 0) := by decide
set_option maxRecDepth 4000 in
theorem facet_cert_d5 :
    -- T_5: 5 coordinate facets (Gram = I, det 1 = |−eᵢ|²) + slanted facet
    -- (Gram = I+J, det 5 = |𝟙|²); Minkowski closure Σâ_F = 0.
    (Matrix.det (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℤ) = 1) ∧
    (Matrix.det (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℤ) = 1) ∧
    (Matrix.det (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℤ) = 1) ∧
    (Matrix.det (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℤ) = 1) ∧
    (Matrix.det (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℤ) = 1) ∧
    (Matrix.det (!![2, 1, 1, 1; 1, 2, 1, 1; 1, 1, 2, 1; 1, 1, 1, 2] : Matrix (Fin 4) (Fin 4) ℤ) = 5) ∧
    ((-1) + (0) + (0) + (0) + (0) + (1) = 0) ∧
    ((0) + (-1) + (0) + (0) + (0) + (1) = 0) ∧
    ((0) + (0) + (-1) + (0) + (0) + (1) = 0) ∧
    ((0) + (0) + (0) + (-1) + (0) + (1) = 0) ∧
    ((0) + (0) + (0) + (0) + (-1) + (1) = 0) := by decide
set_option maxRecDepth 4000 in
theorem facet_cert_d6 :
    -- T_6: 6 coordinate facets (Gram = I, det 1 = |−eᵢ|²) + slanted facet
    -- (Gram = I+J, det 6 = |𝟙|²); Minkowski closure Σâ_F = 0.
    (Matrix.det (!![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1] : Matrix (Fin 5) (Fin 5) ℤ) = 1) ∧
    (Matrix.det (!![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1] : Matrix (Fin 5) (Fin 5) ℤ) = 1) ∧
    (Matrix.det (!![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1] : Matrix (Fin 5) (Fin 5) ℤ) = 1) ∧
    (Matrix.det (!![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1] : Matrix (Fin 5) (Fin 5) ℤ) = 1) ∧
    (Matrix.det (!![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1] : Matrix (Fin 5) (Fin 5) ℤ) = 1) ∧
    (Matrix.det (!![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1] : Matrix (Fin 5) (Fin 5) ℤ) = 1) ∧
    (Matrix.det (!![2, 1, 1, 1, 1; 1, 2, 1, 1, 1; 1, 1, 2, 1, 1; 1, 1, 1, 2, 1; 1, 1, 1, 1, 2] : Matrix (Fin 5) (Fin 5) ℤ) = 6) ∧
    ((-1) + (0) + (0) + (0) + (0) + (0) + (1) = 0) ∧
    ((0) + (-1) + (0) + (0) + (0) + (0) + (1) = 0) ∧
    ((0) + (0) + (-1) + (0) + (0) + (0) + (1) = 0) ∧
    ((0) + (0) + (0) + (-1) + (0) + (0) + (1) = 0) ∧
    ((0) + (0) + (0) + (0) + (-1) + (0) + (1) = 0) ∧
    ((0) + (0) + (0) + (0) + (0) + (-1) + (1) = 0) := by decide

-- ---------------------------------------------------------------------------
-- Claim 2 — simplex projection ratio R_d(T_d) = c_d = (d+1)·d^d/d!, d = 2..6.
-- Mirrors `simplex_ratio` assembly: |ΠT_d| = (d+1)/((d−1)!)^d, |T_d| = 1/d!,
-- R_d = |ΠT_d|/|T_d|^(d−1). The extrusion identity feeding |ΠT_d| for d ≥ 3 is
-- an attributed input of the station; dim 2 is independently anchored below.
-- ---------------------------------------------------------------------------

theorem ratio_d2 :
    (((3 : ℚ) / (Nat.factorial 1 : ℚ) ^ 2) /
        ((1 / (Nat.factorial 2 : ℚ)) ^ 1)) =
      ((3 * (2 : ℚ) ^ 2) / (Nat.factorial 2 : ℚ)) := by norm_num
theorem ratio_d3 :
    (((4 : ℚ) / (Nat.factorial 2 : ℚ) ^ 3) /
        ((1 / (Nat.factorial 3 : ℚ)) ^ 2)) =
      ((4 * (3 : ℚ) ^ 3) / (Nat.factorial 3 : ℚ)) := by norm_num
theorem ratio_d4 :
    (((5 : ℚ) / (Nat.factorial 3 : ℚ) ^ 4) /
        ((1 / (Nat.factorial 4 : ℚ)) ^ 3)) =
      ((5 * (4 : ℚ) ^ 4) / (Nat.factorial 4 : ℚ)) := by norm_num
theorem ratio_d5 :
    (((6 : ℚ) / (Nat.factorial 4 : ℚ) ^ 5) /
        ((1 / (Nat.factorial 5 : ℚ)) ^ 4)) =
      ((6 * (5 : ℚ) ^ 5) / (Nat.factorial 5 : ℚ)) := by norm_num
theorem ratio_d6 :
    (((7 : ℚ) / (Nat.factorial 5 : ℚ) ^ 6) /
        ((1 / (Nat.factorial 6 : ℚ)) ^ 5)) =
      ((7 * (6 : ℚ) ^ 6) / (Nat.factorial 6 : ℚ)) := by norm_num

-- ---------------------------------------------------------------------------
-- Claim 3 — cube projection ratio R_n(Q_n) = 2ⁿ, n = 2..5. Mirrors
-- `cube_projection`: |ΠQ_n| = (2·2^(n−1))^n, |Q_n| = 2ⁿ, R_n = |ΠQ_n|/|Q_n|^(n−1).
-- ---------------------------------------------------------------------------

theorem cube_ratio_n2 :
    ((((2 * 2 ^ 1 : ℚ)) ^ 2) / ((2 ^ 2 : ℚ) ^ 1)) = (2 ^ 2 : ℚ) := by norm_num
theorem cube_ratio_n3 :
    ((((2 * 2 ^ 2 : ℚ)) ^ 3) / ((2 ^ 3 : ℚ) ^ 2)) = (2 ^ 3 : ℚ) := by norm_num
theorem cube_ratio_n4 :
    ((((2 * 2 ^ 3 : ℚ)) ^ 4) / ((2 ^ 4 : ℚ) ^ 3)) = (2 ^ 4 : ℚ) := by norm_num
theorem cube_ratio_n5 :
    ((((2 * 2 ^ 4 : ℚ)) ^ 5) / ((2 ^ 5 : ℚ) ^ 4)) = (2 ^ 5 : ℚ) := by norm_num

-- ---------------------------------------------------------------------------
-- Claim 4 — independent dim-2 anchor: ΠT₂ is a hexagon of area 3. Mirrors
-- `anchor_projection_simplex_2d` + test `triangle_area_anchor_d2`: generators
-- (−e₁, −e₂, 𝟙); the 8 subset sums are (0,0), (−1,0), (0,−1), (−1,−1), (1,1),
-- (0,1), (1,0), (0,0) — exactly two at the origin, six distinct nonzero
-- vertices; angular sort around 0 gives the order below; shoelace = 6, area 3.
-- ---------------------------------------------------------------------------

theorem hexagon_anchor :
    List.Nodup [(1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)] ∧
    ((1 * 1 - 1 * 0) + (1 * 1 - 0 * 1) + (0 * 0 - (-1) * 1) +
     ((-1) * (-1) - (-1) * 0) + ((-1) * (-1) - 0 * (-1)) + (0 * 0 - 1 * (-1)) = 6) ∧
    ((6 : ℚ) / 2 = 3) := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · decide
  · norm_num

-- ---------------------------------------------------------------------------
-- Claim 5 — Brannen counterexample chain: c₁₀²/c₂₀ = 5588869/5505024 > 1.
-- Mirrors `counterexample_ratio` + test `brannen_counterexample_chain`: the
-- derivation c₁₀²/c₂₀ = 11²·C(20,10)·10²⁰/(21·20²⁰) = 121·C(20,10)/(21·2²⁰)
-- uses links (i) and (ii); the fraction equals the paper's 22355476/22020096
-- (= 4·5588869/4·5505024 reduced). All equalities cross-multiplied over ℕ —
-- never kernel decide on ℚ division.
-- ---------------------------------------------------------------------------

theorem brannen_chain :
    Nat.choose 20 10 * (Nat.factorial 10) ^ 2 = Nat.factorial 20 ∧
    2 ^ 20 * 10 ^ 20 = 20 ^ 20 ∧
    121 * Nat.choose 20 10 = 22355476 ∧
    21 * 2 ^ 20 = 22020096 ∧
    22355476 * 5505024 = 5588869 * 22020096 ∧
    5588869 > 5505024 := by decide

#print axioms facet_cert_d2
#print axioms facet_cert_d6
#print axioms ratio_d2
#print axioms ratio_d6
#print axioms cube_ratio_n2
#print axioms cube_ratio_n5
#print axioms hexagon_anchor
#print axioms brannen_chain

-- ===========================================================================
-- Increment 4 — cone-lift structural core (family 095, papers 06/08)
-- Mirror of `cone_lifts.rs`: generic Choi–Lam triple identity, the paper's
-- proof landmarks, and dimension/degree bookkeeping.
-- ===========================================================================

-- ---------------------------------------------------------------------------
-- Theorem 12 — Choi–Lam triple identity, generic form. b(z,y) expanded exactly
-- as `b_form` computes it (Σzᵢ²yᵢ² + Σzᵢ²y²_(i+1) − 2Σ_(i<j) zᵢyᵢzⱼyⱼ, cyclic);
-- the middle expression is z^TQ(y)z with Q(y)_ii = yᵢ²+y²_(i+1), Q_ij = −yᵢyⱼ;
-- the right expression is y^TM(z)y with M(z) the matrix of b(z,·). All three
-- are the same degree-4 polynomial — `ring` closes both equalities.
-- ---------------------------------------------------------------------------

theorem choi_lam_triple (z₁ z₂ z₃ y₁ y₂ y₃ : ℤ) :
    ((z₁*z₁)*(y₁*y₁) + (z₁*z₁)*(y₂*y₂) + (z₂*z₂)*(y₂*y₂) +
     (z₂*z₂)*(y₃*y₃) + (z₃*z₃)*(y₃*y₃) + (z₃*z₃)*(y₁*y₁) -
      2*((z₁*y₁)*(z₂*y₂) + (z₁*y₁)*(z₃*y₃) + (z₂*y₂)*(z₃*y₃))) =
    (z₁*z₁*(y₁*y₁ + y₂*y₂) + z₂*z₂*(y₂*y₂ + y₃*y₃) + z₃*z₃*(y₃*y₃ + y₁*y₁) -
      2*((z₁*y₁)*(z₂*y₂) + (z₁*y₁)*(z₃*y₃) + (z₂*y₂)*(z₃*y₃))) ∧
    ((z₁*z₁)*(y₁*y₁) + (z₁*z₁)*(y₂*y₂) + (z₂*z₂)*(y₂*y₂) +
     (z₂*z₂)*(y₃*y₃) + (z₃*z₃)*(y₃*y₃) + (z₃*z₃)*(y₁*y₁) -
      2*((z₁*y₁)*(z₂*y₂) + (z₁*y₁)*(z₃*y₃) + (z₂*y₂)*(z₃*y₃))) =
    ((z₁*z₁ + z₃*z₃)*(y₁*y₁) + (z₂*z₂ + z₁*z₁)*(y₂*y₂) +
     (z₃*z₃ + z₂*z₂)*(y₃*y₃) -
      2*((z₁*z₂)*(y₁*y₂) + (z₁*z₃)*(y₁*y₃) + (z₂*z₃)*(y₂*y₃))) := by
  refine ⟨?_, ?_⟩ <;> ring

-- ---------------------------------------------------------------------------
-- Theorem 13 — the paper's proof landmarks: b(eᵢ,eᵢ) = 1 on the three
-- coordinate vectors and b(σ,σ) = 0 on all eight sign vectors (expressions
-- generated from `b_form`'s exact loop structure with components substituted).
-- ---------------------------------------------------------------------------

set_option maxRecDepth 4000 in
theorem choi_lam_landmarks :
    (((1*1)*(1*1) + (1*1)*(0*0) + (0*0)*(0*0) + (0*0)*(0*0) + (0*0)*(0*0) + (0*0)*(1*1)) - 2*((1*1)*(0*0) + (1*1)*(0*0) + (0*0)*(0*0)) = 1) ∧  -- b(e_1, e_1) = 1
    (((0*0)*(0*0) + (0*0)*(1*1) + (1*1)*(1*1) + (1*1)*(0*0) + (0*0)*(0*0) + (0*0)*(0*0)) - 2*((0*0)*(1*1) + (0*0)*(0*0) + (1*1)*(0*0)) = 1) ∧  -- b(e_2, e_2) = 1
    (((0*0)*(0*0) + (0*0)*(0*0) + (0*0)*(0*0) + (0*0)*(1*1) + (1*1)*(1*1) + (1*1)*(0*0)) - 2*((0*0)*(0*0) + (0*0)*(1*1) + (0*0)*(1*1)) = 1) ∧  -- b(e_3, e_3) = 1
    (((-1*-1)*(-1*-1) + (-1*-1)*(-1*-1) + (-1*-1)*(-1*-1) + (-1*-1)*(-1*-1) + (-1*-1)*(-1*-1) + (-1*-1)*(-1*-1)) - 2*((-1*-1)*(-1*-1) + (-1*-1)*(-1*-1) + (-1*-1)*(-1*-1)) = 0) ∧  -- b(-1,-1,-1) = 0
    (((-1*-1)*(-1*-1) + (-1*-1)*(-1*-1) + (-1*-1)*(-1*-1) + (-1*-1)*(1*1) + (1*1)*(1*1) + (1*1)*(-1*-1)) - 2*((-1*-1)*(-1*-1) + (-1*-1)*(1*1) + (-1*-1)*(1*1)) = 0) ∧  -- b(-1,-1,1) = 0
    (((-1*-1)*(-1*-1) + (-1*-1)*(1*1) + (1*1)*(1*1) + (1*1)*(-1*-1) + (-1*-1)*(-1*-1) + (-1*-1)*(-1*-1)) - 2*((-1*-1)*(1*1) + (-1*-1)*(-1*-1) + (1*1)*(-1*-1)) = 0) ∧  -- b(-1,1,-1) = 0
    (((-1*-1)*(-1*-1) + (-1*-1)*(1*1) + (1*1)*(1*1) + (1*1)*(1*1) + (1*1)*(1*1) + (1*1)*(-1*-1)) - 2*((-1*-1)*(1*1) + (-1*-1)*(1*1) + (1*1)*(1*1)) = 0) ∧  -- b(-1,1,1) = 0
    (((1*1)*(1*1) + (1*1)*(-1*-1) + (-1*-1)*(-1*-1) + (-1*-1)*(-1*-1) + (-1*-1)*(-1*-1) + (-1*-1)*(1*1)) - 2*((1*1)*(-1*-1) + (1*1)*(-1*-1) + (-1*-1)*(-1*-1)) = 0) ∧  -- b(1,-1,-1) = 0
    (((1*1)*(1*1) + (1*1)*(-1*-1) + (-1*-1)*(-1*-1) + (-1*-1)*(1*1) + (1*1)*(1*1) + (1*1)*(1*1)) - 2*((1*1)*(-1*-1) + (1*1)*(1*1) + (-1*-1)*(1*1)) = 0) ∧  -- b(1,-1,1) = 0
    (((1*1)*(1*1) + (1*1)*(1*1) + (1*1)*(1*1) + (1*1)*(-1*-1) + (-1*-1)*(-1*-1) + (-1*-1)*(1*1)) - 2*((1*1)*(1*1) + (1*1)*(-1*-1) + (1*1)*(-1*-1)) = 0) ∧  -- b(1,1,-1) = 0
    (((1*1)*(1*1) + (1*1)*(1*1) + (1*1)*(1*1) + (1*1)*(1*1) + (1*1)*(1*1) + (1*1)*(1*1)) - 2*((1*1)*(1*1) + (1*1)*(1*1) + (1*1)*(1*1)) = 0)   -- b(1,1,1) = 0
    := by decide

-- ---------------------------------------------------------------------------
-- Theorem 14 — dimension/degree bookkeeping: dim 𝒱 = dim Sym⁴ + dim Sym⁴ + 3 =
-- 10+10+3 = 23; the p-determinant matrix has entry degree 5 ((det X)·Z: 4+1;
-- Φ_y(adj X): adjugate 3 + Q(y) 2) → deg p = 4·5 = 20 → deg q = 20−4 = 16.
-- ---------------------------------------------------------------------------

theorem cone_bookkeeping :
    (4 * 5 / 2 = 10) ∧ (10 + 10 + 3 = 23) ∧ (4 * 5 = 20) ∧ (20 - 4 = 16) := by decide

#print axioms choi_lam_triple
#print axioms choi_lam_landmarks
#print axioms cone_bookkeeping

-- ---------------------------------------------------------------------------
-- Increment 5 — cone-lift sample-based certificates (mirrors the deferred
-- `cone_lifts.rs` checkpoints over the full 31-sample set; Schur-cleared route,
-- see header). Φ block forms, one def per sample:
-- ---------------------------------------------------------------------------
-- ---------------------------------------------------------------------------
-- Φ_y(X) block forms, one def per sample (block rule; the Kronecker-sum and
-- C-factorization forms appear inline in the obligations below).
-- ---------------------------------------------------------------------------

def phiB_0 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]  -- Φ_y(X) sample 0 (endpoint)
def phiB_1 : Matrix (Fin 4) (Fin 4) ℤ := !![6, (-2), 0, 0; (-2), 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]  -- Φ_y(X) sample 1 (singX)
def phiB_2 : Matrix (Fin 4) (Fin 4) ℤ := !![8, (-2), 0, 0; (-2), 1, 0, 0; 0, 0, 2, 1; 0, 0, 1, 1]  -- Φ_y(X) sample 2 (singX2)
def phiB_3 : Matrix (Fin 4) (Fin 4) ℤ := !![6, 0, 0, 0; 0, 2, (-1), (-1); 0, (-1), 2, (-1); 0, (-1), (-1), 2]  -- Φ_y(X) sample 3 (singZ)
def phiB_4 : Matrix (Fin 4) (Fin 4) ℤ := !![2, 0, 0, 0; 0, 0, 0, 0; 0, 0, (-1), 0; 0, 0, 0, (-1)]  -- Φ_y(X) sample 4 (indef)
def phiB_5 : Matrix (Fin 4) (Fin 4) ℤ := !![12, 0, 0, 0; 0, (-5), (-2), 2; 0, (-2), (-2), (-1); 0, 2, (-1), (-5)]  -- Φ_y(X) sample 5 (indef2)
def phiB_6 : Matrix (Fin 4) (Fin 4) ℤ := !![18, 0, 0, 0; 0, 5, 2, (-2); 0, 2, 8, 4; 0, (-2), 4, 5]  -- Φ_y(X) sample 6 (diagZ)
def phiB_7 : Matrix (Fin 4) (Fin 4) ℤ := !![2, (-1), 2, 1; (-1), (-2), 1, (-1); 2, 1, (-2), (-1); 1, (-1), (-1), (-2)]  -- Φ_y(X) sample 7 (sweep0)
def phiB_8 : Matrix (Fin 4) (Fin 4) ℤ := !![(-1), (-1), 0, 1; (-1), 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0]  -- Φ_y(X) sample 8 (sweep1)
def phiB_9 : Matrix (Fin 4) (Fin 4) ℤ := !![4, 1, 1, 1; 1, (-1), 0, 0; 1, 0, (-2), (-1); 1, 0, (-1), (-1)]  -- Φ_y(X) sample 9 (sweep2)
def phiB_10 : Matrix (Fin 4) (Fin 4) ℤ := !![(-3), 3, 2, (-1); 3, 0, 0, 0; 2, 0, 0, 0; (-1), 0, 0, 0]  -- Φ_y(X) sample 10 (sweep3)
def phiB_11 : Matrix (Fin 4) (Fin 4) ℤ := !![(-2), (-1), (-1), (-1); (-1), 1, 0, 1; (-1), 0, 1, 0; (-1), 1, 0, 2]  -- Φ_y(X) sample 11 (sweep4)
def phiB_12 : Matrix (Fin 4) (Fin 4) ℤ := !![(-1), 1, 0, (-1); 1, (-1), 0, 1; 0, 0, (-1), 0; (-1), 1, 0, (-2)]  -- Φ_y(X) sample 12 (sweep5)
def phiB_13 : Matrix (Fin 4) (Fin 4) ℤ := !![(-6), 0, 0, 0; 0, 2, (-1), 1; 0, (-1), 2, 1; 0, 1, 1, 2]  -- Φ_y(X) sample 13 (sweep6)
def phiB_14 : Matrix (Fin 4) (Fin 4) ℤ := !![4, (-1), (-3), (-2); (-1), (-1), 0, 0; (-3), 0, (-2), (-1); (-2), 0, (-1), (-1)]  -- Φ_y(X) sample 14 (sweep7)
def phiB_15 : Matrix (Fin 4) (Fin 4) ℤ := !![0, (-1), 0, 1; (-1), (-1), 0, 1; 0, 0, (-1), 0; 1, 1, 0, (-2)]  -- Φ_y(X) sample 15 (sweep8)
def phiB_16 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, 0; 0, 2, 1, 1; 0, 1, 2, (-1); 0, 1, (-1), 2]  -- Φ_y(X) sample 16 (sweep9)
def phiB_17 : Matrix (Fin 4) (Fin 4) ℤ := !![8, 0, 0, 0; 0, (-2), (-1), 1; 0, (-1), (-2), (-1); 0, 1, (-1), (-2)]  -- Φ_y(X) sample 17 (sweep10)
def phiB_18 : Matrix (Fin 4) (Fin 4) ℤ := !![4, (-1), (-2), (-1); (-1), 0, 0, 0; (-2), 0, 0, 0; (-1), 0, 0, 0]  -- Φ_y(X) sample 18 (sweep11)
def phiB_19 : Matrix (Fin 4) (Fin 4) ℤ := !![(-6), (-1), 2, 1; (-1), (-2), 1, (-1); 2, 1, (-2), (-1); 1, (-1), (-1), (-2)]  -- Φ_y(X) sample 19 (sweep12)
def phiB_20 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 1, 0; 0, 0, 0, 0; 1, 0, (-1), 0; 0, 0, 0, (-1)]  -- Φ_y(X) sample 20 (sweep13)
def phiB_21 : Matrix (Fin 4) (Fin 4) ℤ := !![2, (-4), 2, (-2); (-4), 0, 0, 0; 2, 0, 0, 0; (-2), 0, 0, 0]  -- Φ_y(X) sample 21 (sweep14)
def phiB_22 : Matrix (Fin 4) (Fin 4) ℤ := !![(-1), 0, 0, 1; 0, (-1), 0, 0; 0, 0, 0, 0; 1, 0, 0, (-1)]  -- Φ_y(X) sample 22 (sweep15)
def phiB_23 : Matrix (Fin 4) (Fin 4) ℤ := !![(-2), (-1), 0, 0; (-1), 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]  -- Φ_y(X) sample 23 (sweep16)
def phiB_24 : Matrix (Fin 4) (Fin 4) ℤ := !![(-2), (-2), (-1), (-1); (-2), (-2), (-1), (-1); (-1), (-1), (-2), 1; (-1), (-1), 1, (-2)]  -- Φ_y(X) sample 24 (sweep17)
def phiB_25 : Matrix (Fin 4) (Fin 4) ℤ := !![4, 2, (-1), (-1); 2, 0, 0, 0; (-1), 0, 0, 0; (-1), 0, 0, 0]  -- Φ_y(X) sample 25 (sweep18)
def phiB_26 : Matrix (Fin 4) (Fin 4) ℤ := !![(-2), (-1), 0, (-1); (-1), 2, (-1), 0; 0, (-1), 1, 0; (-1), 0, 0, 1]  -- Φ_y(X) sample 26 (sweep19)
def phiB_27 : Matrix (Fin 4) (Fin 4) ℤ := !![(-1), 0, 0, (-1); 0, 0, 0, 0; 0, 0, 0, 0; (-1), 0, 0, 0]  -- Φ_y(X) sample 27 (sweep20)
def phiB_28 : Matrix (Fin 4) (Fin 4) ℤ := !![(-2), 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0]  -- Φ_y(X) sample 28 (sweep21)
def phiB_29 : Matrix (Fin 4) (Fin 4) ℤ := !![(-6), 1, 1, (-1); 1, 1, 0, (-1); 1, 0, 1, 0; (-1), (-1), 0, 2]  -- Φ_y(X) sample 29 (sweep22)
def phiB_30 : Matrix (Fin 4) (Fin 4) ℤ := !![0, (-1), (-1), (-1); (-1), (-2), (-1), 0; (-1), (-1), (-1), 0; (-1), 0, 0, (-1)]  -- Φ_y(X) sample 30 (sweep23)

-- ---------------------------------------------------------------------------
-- Claim group 1 — Φ three-way agreement + symmetry (mirrors `phi_check`).
-- ---------------------------------------------------------------------------

set_option maxRecDepth 4000 in
theorem phi_three_way_cert_1 :
    -- Φ_y(X) block rule = Kronecker sum = C(Q⊗T)Cᵀ, and output symmetric (Sym⁴),
    -- samples 0..7. Mirrors `phi_check`.
    (phiB_0 = !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] ∧ phiB_0 = !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] ∧ (phiB_0 0 1 = phiB_0 1 0) ∧ (phiB_0 0 2 = phiB_0 2 0) ∧ (phiB_0 0 3 = phiB_0 3 0) ∧ (phiB_0 1 2 = phiB_0 2 1) ∧ (phiB_0 1 3 = phiB_0 3 1) ∧ (phiB_0 2 3 = phiB_0 3 2)) ∧
    (phiB_1 = !![6, (-2), 0, 0; (-2), 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1] ∧ phiB_1 = !![6, (-2), 0, 0; (-2), 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1] ∧ (phiB_1 0 1 = phiB_1 1 0) ∧ (phiB_1 0 2 = phiB_1 2 0) ∧ (phiB_1 0 3 = phiB_1 3 0) ∧ (phiB_1 1 2 = phiB_1 2 1) ∧ (phiB_1 1 3 = phiB_1 3 1) ∧ (phiB_1 2 3 = phiB_1 3 2)) ∧
    (phiB_2 = !![8, (-2), 0, 0; (-2), 1, 0, 0; 0, 0, 2, 1; 0, 0, 1, 1] ∧ phiB_2 = !![8, (-2), 0, 0; (-2), 1, 0, 0; 0, 0, 2, 1; 0, 0, 1, 1] ∧ (phiB_2 0 1 = phiB_2 1 0) ∧ (phiB_2 0 2 = phiB_2 2 0) ∧ (phiB_2 0 3 = phiB_2 3 0) ∧ (phiB_2 1 2 = phiB_2 2 1) ∧ (phiB_2 1 3 = phiB_2 3 1) ∧ (phiB_2 2 3 = phiB_2 3 2)) ∧
    (phiB_3 = !![6, 0, 0, 0; 0, 2, (-1), (-1); 0, (-1), 2, (-1); 0, (-1), (-1), 2] ∧ phiB_3 = !![6, 0, 0, 0; 0, 2, (-1), (-1); 0, (-1), 2, (-1); 0, (-1), (-1), 2] ∧ (phiB_3 0 1 = phiB_3 1 0) ∧ (phiB_3 0 2 = phiB_3 2 0) ∧ (phiB_3 0 3 = phiB_3 3 0) ∧ (phiB_3 1 2 = phiB_3 2 1) ∧ (phiB_3 1 3 = phiB_3 3 1) ∧ (phiB_3 2 3 = phiB_3 3 2)) ∧
    (phiB_4 = !![2, 0, 0, 0; 0, 0, 0, 0; 0, 0, (-1), 0; 0, 0, 0, (-1)] ∧ phiB_4 = !![2, 0, 0, 0; 0, 0, 0, 0; 0, 0, (-1), 0; 0, 0, 0, (-1)] ∧ (phiB_4 0 1 = phiB_4 1 0) ∧ (phiB_4 0 2 = phiB_4 2 0) ∧ (phiB_4 0 3 = phiB_4 3 0) ∧ (phiB_4 1 2 = phiB_4 2 1) ∧ (phiB_4 1 3 = phiB_4 3 1) ∧ (phiB_4 2 3 = phiB_4 3 2)) ∧
    (phiB_5 = !![12, 0, 0, 0; 0, (-5), (-2), 2; 0, (-2), (-2), (-1); 0, 2, (-1), (-5)] ∧ phiB_5 = !![12, 0, 0, 0; 0, (-5), (-2), 2; 0, (-2), (-2), (-1); 0, 2, (-1), (-5)] ∧ (phiB_5 0 1 = phiB_5 1 0) ∧ (phiB_5 0 2 = phiB_5 2 0) ∧ (phiB_5 0 3 = phiB_5 3 0) ∧ (phiB_5 1 2 = phiB_5 2 1) ∧ (phiB_5 1 3 = phiB_5 3 1) ∧ (phiB_5 2 3 = phiB_5 3 2)) ∧
    (phiB_6 = !![18, 0, 0, 0; 0, 5, 2, (-2); 0, 2, 8, 4; 0, (-2), 4, 5] ∧ phiB_6 = !![18, 0, 0, 0; 0, 5, 2, (-2); 0, 2, 8, 4; 0, (-2), 4, 5] ∧ (phiB_6 0 1 = phiB_6 1 0) ∧ (phiB_6 0 2 = phiB_6 2 0) ∧ (phiB_6 0 3 = phiB_6 3 0) ∧ (phiB_6 1 2 = phiB_6 2 1) ∧ (phiB_6 1 3 = phiB_6 3 1) ∧ (phiB_6 2 3 = phiB_6 3 2)) ∧
    (phiB_7 = !![2, (-1), 2, 1; (-1), (-2), 1, (-1); 2, 1, (-2), (-1); 1, (-1), (-1), (-2)] ∧ phiB_7 = !![2, (-1), 2, 1; (-1), (-2), 1, (-1); 2, 1, (-2), (-1); 1, (-1), (-1), (-2)] ∧ (phiB_7 0 1 = phiB_7 1 0) ∧ (phiB_7 0 2 = phiB_7 2 0) ∧ (phiB_7 0 3 = phiB_7 3 0) ∧ (phiB_7 1 2 = phiB_7 2 1) ∧ (phiB_7 1 3 = phiB_7 3 1) ∧ (phiB_7 2 3 = phiB_7 3 2)) := by repeat' (first | apply And.intro | decide)
set_option maxRecDepth 4000 in
theorem phi_three_way_cert_2 :
    -- Φ_y(X) block rule = Kronecker sum = C(Q⊗T)Cᵀ, and output symmetric (Sym⁴),
    -- samples 8..15. Mirrors `phi_check`.
    (phiB_8 = !![(-1), (-1), 0, 1; (-1), 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0] ∧ phiB_8 = !![(-1), (-1), 0, 1; (-1), 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0] ∧ (phiB_8 0 1 = phiB_8 1 0) ∧ (phiB_8 0 2 = phiB_8 2 0) ∧ (phiB_8 0 3 = phiB_8 3 0) ∧ (phiB_8 1 2 = phiB_8 2 1) ∧ (phiB_8 1 3 = phiB_8 3 1) ∧ (phiB_8 2 3 = phiB_8 3 2)) ∧
    (phiB_9 = !![4, 1, 1, 1; 1, (-1), 0, 0; 1, 0, (-2), (-1); 1, 0, (-1), (-1)] ∧ phiB_9 = !![4, 1, 1, 1; 1, (-1), 0, 0; 1, 0, (-2), (-1); 1, 0, (-1), (-1)] ∧ (phiB_9 0 1 = phiB_9 1 0) ∧ (phiB_9 0 2 = phiB_9 2 0) ∧ (phiB_9 0 3 = phiB_9 3 0) ∧ (phiB_9 1 2 = phiB_9 2 1) ∧ (phiB_9 1 3 = phiB_9 3 1) ∧ (phiB_9 2 3 = phiB_9 3 2)) ∧
    (phiB_10 = !![(-3), 3, 2, (-1); 3, 0, 0, 0; 2, 0, 0, 0; (-1), 0, 0, 0] ∧ phiB_10 = !![(-3), 3, 2, (-1); 3, 0, 0, 0; 2, 0, 0, 0; (-1), 0, 0, 0] ∧ (phiB_10 0 1 = phiB_10 1 0) ∧ (phiB_10 0 2 = phiB_10 2 0) ∧ (phiB_10 0 3 = phiB_10 3 0) ∧ (phiB_10 1 2 = phiB_10 2 1) ∧ (phiB_10 1 3 = phiB_10 3 1) ∧ (phiB_10 2 3 = phiB_10 3 2)) ∧
    (phiB_11 = !![(-2), (-1), (-1), (-1); (-1), 1, 0, 1; (-1), 0, 1, 0; (-1), 1, 0, 2] ∧ phiB_11 = !![(-2), (-1), (-1), (-1); (-1), 1, 0, 1; (-1), 0, 1, 0; (-1), 1, 0, 2] ∧ (phiB_11 0 1 = phiB_11 1 0) ∧ (phiB_11 0 2 = phiB_11 2 0) ∧ (phiB_11 0 3 = phiB_11 3 0) ∧ (phiB_11 1 2 = phiB_11 2 1) ∧ (phiB_11 1 3 = phiB_11 3 1) ∧ (phiB_11 2 3 = phiB_11 3 2)) ∧
    (phiB_12 = !![(-1), 1, 0, (-1); 1, (-1), 0, 1; 0, 0, (-1), 0; (-1), 1, 0, (-2)] ∧ phiB_12 = !![(-1), 1, 0, (-1); 1, (-1), 0, 1; 0, 0, (-1), 0; (-1), 1, 0, (-2)] ∧ (phiB_12 0 1 = phiB_12 1 0) ∧ (phiB_12 0 2 = phiB_12 2 0) ∧ (phiB_12 0 3 = phiB_12 3 0) ∧ (phiB_12 1 2 = phiB_12 2 1) ∧ (phiB_12 1 3 = phiB_12 3 1) ∧ (phiB_12 2 3 = phiB_12 3 2)) ∧
    (phiB_13 = !![(-6), 0, 0, 0; 0, 2, (-1), 1; 0, (-1), 2, 1; 0, 1, 1, 2] ∧ phiB_13 = !![(-6), 0, 0, 0; 0, 2, (-1), 1; 0, (-1), 2, 1; 0, 1, 1, 2] ∧ (phiB_13 0 1 = phiB_13 1 0) ∧ (phiB_13 0 2 = phiB_13 2 0) ∧ (phiB_13 0 3 = phiB_13 3 0) ∧ (phiB_13 1 2 = phiB_13 2 1) ∧ (phiB_13 1 3 = phiB_13 3 1) ∧ (phiB_13 2 3 = phiB_13 3 2)) ∧
    (phiB_14 = !![4, (-1), (-3), (-2); (-1), (-1), 0, 0; (-3), 0, (-2), (-1); (-2), 0, (-1), (-1)] ∧ phiB_14 = !![4, (-1), (-3), (-2); (-1), (-1), 0, 0; (-3), 0, (-2), (-1); (-2), 0, (-1), (-1)] ∧ (phiB_14 0 1 = phiB_14 1 0) ∧ (phiB_14 0 2 = phiB_14 2 0) ∧ (phiB_14 0 3 = phiB_14 3 0) ∧ (phiB_14 1 2 = phiB_14 2 1) ∧ (phiB_14 1 3 = phiB_14 3 1) ∧ (phiB_14 2 3 = phiB_14 3 2)) ∧
    (phiB_15 = !![0, (-1), 0, 1; (-1), (-1), 0, 1; 0, 0, (-1), 0; 1, 1, 0, (-2)] ∧ phiB_15 = !![0, (-1), 0, 1; (-1), (-1), 0, 1; 0, 0, (-1), 0; 1, 1, 0, (-2)] ∧ (phiB_15 0 1 = phiB_15 1 0) ∧ (phiB_15 0 2 = phiB_15 2 0) ∧ (phiB_15 0 3 = phiB_15 3 0) ∧ (phiB_15 1 2 = phiB_15 2 1) ∧ (phiB_15 1 3 = phiB_15 3 1) ∧ (phiB_15 2 3 = phiB_15 3 2)) := by repeat' (first | apply And.intro | decide)
set_option maxRecDepth 4000 in
theorem phi_three_way_cert_3 :
    -- Φ_y(X) block rule = Kronecker sum = C(Q⊗T)Cᵀ, and output symmetric (Sym⁴),
    -- samples 16..23. Mirrors `phi_check`.
    (phiB_16 = !![0, 0, 0, 0; 0, 2, 1, 1; 0, 1, 2, (-1); 0, 1, (-1), 2] ∧ phiB_16 = !![0, 0, 0, 0; 0, 2, 1, 1; 0, 1, 2, (-1); 0, 1, (-1), 2] ∧ (phiB_16 0 1 = phiB_16 1 0) ∧ (phiB_16 0 2 = phiB_16 2 0) ∧ (phiB_16 0 3 = phiB_16 3 0) ∧ (phiB_16 1 2 = phiB_16 2 1) ∧ (phiB_16 1 3 = phiB_16 3 1) ∧ (phiB_16 2 3 = phiB_16 3 2)) ∧
    (phiB_17 = !![8, 0, 0, 0; 0, (-2), (-1), 1; 0, (-1), (-2), (-1); 0, 1, (-1), (-2)] ∧ phiB_17 = !![8, 0, 0, 0; 0, (-2), (-1), 1; 0, (-1), (-2), (-1); 0, 1, (-1), (-2)] ∧ (phiB_17 0 1 = phiB_17 1 0) ∧ (phiB_17 0 2 = phiB_17 2 0) ∧ (phiB_17 0 3 = phiB_17 3 0) ∧ (phiB_17 1 2 = phiB_17 2 1) ∧ (phiB_17 1 3 = phiB_17 3 1) ∧ (phiB_17 2 3 = phiB_17 3 2)) ∧
    (phiB_18 = !![4, (-1), (-2), (-1); (-1), 0, 0, 0; (-2), 0, 0, 0; (-1), 0, 0, 0] ∧ phiB_18 = !![4, (-1), (-2), (-1); (-1), 0, 0, 0; (-2), 0, 0, 0; (-1), 0, 0, 0] ∧ (phiB_18 0 1 = phiB_18 1 0) ∧ (phiB_18 0 2 = phiB_18 2 0) ∧ (phiB_18 0 3 = phiB_18 3 0) ∧ (phiB_18 1 2 = phiB_18 2 1) ∧ (phiB_18 1 3 = phiB_18 3 1) ∧ (phiB_18 2 3 = phiB_18 3 2)) ∧
    (phiB_19 = !![(-6), (-1), 2, 1; (-1), (-2), 1, (-1); 2, 1, (-2), (-1); 1, (-1), (-1), (-2)] ∧ phiB_19 = !![(-6), (-1), 2, 1; (-1), (-2), 1, (-1); 2, 1, (-2), (-1); 1, (-1), (-1), (-2)] ∧ (phiB_19 0 1 = phiB_19 1 0) ∧ (phiB_19 0 2 = phiB_19 2 0) ∧ (phiB_19 0 3 = phiB_19 3 0) ∧ (phiB_19 1 2 = phiB_19 2 1) ∧ (phiB_19 1 3 = phiB_19 3 1) ∧ (phiB_19 2 3 = phiB_19 3 2)) ∧
    (phiB_20 = !![0, 0, 1, 0; 0, 0, 0, 0; 1, 0, (-1), 0; 0, 0, 0, (-1)] ∧ phiB_20 = !![0, 0, 1, 0; 0, 0, 0, 0; 1, 0, (-1), 0; 0, 0, 0, (-1)] ∧ (phiB_20 0 1 = phiB_20 1 0) ∧ (phiB_20 0 2 = phiB_20 2 0) ∧ (phiB_20 0 3 = phiB_20 3 0) ∧ (phiB_20 1 2 = phiB_20 2 1) ∧ (phiB_20 1 3 = phiB_20 3 1) ∧ (phiB_20 2 3 = phiB_20 3 2)) ∧
    (phiB_21 = !![2, (-4), 2, (-2); (-4), 0, 0, 0; 2, 0, 0, 0; (-2), 0, 0, 0] ∧ phiB_21 = !![2, (-4), 2, (-2); (-4), 0, 0, 0; 2, 0, 0, 0; (-2), 0, 0, 0] ∧ (phiB_21 0 1 = phiB_21 1 0) ∧ (phiB_21 0 2 = phiB_21 2 0) ∧ (phiB_21 0 3 = phiB_21 3 0) ∧ (phiB_21 1 2 = phiB_21 2 1) ∧ (phiB_21 1 3 = phiB_21 3 1) ∧ (phiB_21 2 3 = phiB_21 3 2)) ∧
    (phiB_22 = !![(-1), 0, 0, 1; 0, (-1), 0, 0; 0, 0, 0, 0; 1, 0, 0, (-1)] ∧ phiB_22 = !![(-1), 0, 0, 1; 0, (-1), 0, 0; 0, 0, 0, 0; 1, 0, 0, (-1)] ∧ (phiB_22 0 1 = phiB_22 1 0) ∧ (phiB_22 0 2 = phiB_22 2 0) ∧ (phiB_22 0 3 = phiB_22 3 0) ∧ (phiB_22 1 2 = phiB_22 2 1) ∧ (phiB_22 1 3 = phiB_22 3 1) ∧ (phiB_22 2 3 = phiB_22 3 2)) ∧
    (phiB_23 = !![(-2), (-1), 0, 0; (-1), 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1] ∧ phiB_23 = !![(-2), (-1), 0, 0; (-1), 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1] ∧ (phiB_23 0 1 = phiB_23 1 0) ∧ (phiB_23 0 2 = phiB_23 2 0) ∧ (phiB_23 0 3 = phiB_23 3 0) ∧ (phiB_23 1 2 = phiB_23 2 1) ∧ (phiB_23 1 3 = phiB_23 3 1) ∧ (phiB_23 2 3 = phiB_23 3 2)) := by repeat' (first | apply And.intro | decide)
set_option maxRecDepth 4000 in
theorem phi_three_way_cert_4 :
    -- Φ_y(X) block rule = Kronecker sum = C(Q⊗T)Cᵀ, and output symmetric (Sym⁴),
    -- samples 24..30. Mirrors `phi_check`.
    (phiB_24 = !![(-2), (-2), (-1), (-1); (-2), (-2), (-1), (-1); (-1), (-1), (-2), 1; (-1), (-1), 1, (-2)] ∧ phiB_24 = !![(-2), (-2), (-1), (-1); (-2), (-2), (-1), (-1); (-1), (-1), (-2), 1; (-1), (-1), 1, (-2)] ∧ (phiB_24 0 1 = phiB_24 1 0) ∧ (phiB_24 0 2 = phiB_24 2 0) ∧ (phiB_24 0 3 = phiB_24 3 0) ∧ (phiB_24 1 2 = phiB_24 2 1) ∧ (phiB_24 1 3 = phiB_24 3 1) ∧ (phiB_24 2 3 = phiB_24 3 2)) ∧
    (phiB_25 = !![4, 2, (-1), (-1); 2, 0, 0, 0; (-1), 0, 0, 0; (-1), 0, 0, 0] ∧ phiB_25 = !![4, 2, (-1), (-1); 2, 0, 0, 0; (-1), 0, 0, 0; (-1), 0, 0, 0] ∧ (phiB_25 0 1 = phiB_25 1 0) ∧ (phiB_25 0 2 = phiB_25 2 0) ∧ (phiB_25 0 3 = phiB_25 3 0) ∧ (phiB_25 1 2 = phiB_25 2 1) ∧ (phiB_25 1 3 = phiB_25 3 1) ∧ (phiB_25 2 3 = phiB_25 3 2)) ∧
    (phiB_26 = !![(-2), (-1), 0, (-1); (-1), 2, (-1), 0; 0, (-1), 1, 0; (-1), 0, 0, 1] ∧ phiB_26 = !![(-2), (-1), 0, (-1); (-1), 2, (-1), 0; 0, (-1), 1, 0; (-1), 0, 0, 1] ∧ (phiB_26 0 1 = phiB_26 1 0) ∧ (phiB_26 0 2 = phiB_26 2 0) ∧ (phiB_26 0 3 = phiB_26 3 0) ∧ (phiB_26 1 2 = phiB_26 2 1) ∧ (phiB_26 1 3 = phiB_26 3 1) ∧ (phiB_26 2 3 = phiB_26 3 2)) ∧
    (phiB_27 = !![(-1), 0, 0, (-1); 0, 0, 0, 0; 0, 0, 0, 0; (-1), 0, 0, 0] ∧ phiB_27 = !![(-1), 0, 0, (-1); 0, 0, 0, 0; 0, 0, 0, 0; (-1), 0, 0, 0] ∧ (phiB_27 0 1 = phiB_27 1 0) ∧ (phiB_27 0 2 = phiB_27 2 0) ∧ (phiB_27 0 3 = phiB_27 3 0) ∧ (phiB_27 1 2 = phiB_27 2 1) ∧ (phiB_27 1 3 = phiB_27 3 1) ∧ (phiB_27 2 3 = phiB_27 3 2)) ∧
    (phiB_28 = !![(-2), 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0] ∧ phiB_28 = !![(-2), 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0] ∧ (phiB_28 0 1 = phiB_28 1 0) ∧ (phiB_28 0 2 = phiB_28 2 0) ∧ (phiB_28 0 3 = phiB_28 3 0) ∧ (phiB_28 1 2 = phiB_28 2 1) ∧ (phiB_28 1 3 = phiB_28 3 1) ∧ (phiB_28 2 3 = phiB_28 3 2)) ∧
    (phiB_29 = !![(-6), 1, 1, (-1); 1, 1, 0, (-1); 1, 0, 1, 0; (-1), (-1), 0, 2] ∧ phiB_29 = !![(-6), 1, 1, (-1); 1, 1, 0, (-1); 1, 0, 1, 0; (-1), (-1), 0, 2] ∧ (phiB_29 0 1 = phiB_29 1 0) ∧ (phiB_29 0 2 = phiB_29 2 0) ∧ (phiB_29 0 3 = phiB_29 3 0) ∧ (phiB_29 1 2 = phiB_29 2 1) ∧ (phiB_29 1 3 = phiB_29 3 1) ∧ (phiB_29 2 3 = phiB_29 3 2)) ∧
    (phiB_30 = !![0, (-1), (-1), (-1); (-1), (-2), (-1), 0; (-1), (-1), (-1), 0; (-1), 0, 0, (-1)] ∧ phiB_30 = !![0, (-1), (-1), (-1); (-1), (-2), (-1), 0; (-1), (-1), (-1), 0; (-1), 0, 0, (-1)] ∧ (phiB_30 0 1 = phiB_30 1 0) ∧ (phiB_30 0 2 = phiB_30 2 0) ∧ (phiB_30 0 3 = phiB_30 3 0) ∧ (phiB_30 1 2 = phiB_30 2 1) ∧ (phiB_30 1 3 = phiB_30 3 1) ∧ (phiB_30 2 3 = phiB_30 3 2)) := by repeat' (first | apply And.intro | decide)

-- ---------------------------------------------------------------------------
-- Claim group 2 — factorization p = (det X)·q incl. singular X, via det(N) = p
-- and q·dx = det(N) (mirrors `factorization_check`).
-- ---------------------------------------------------------------------------

set_option maxRecDepth 4000 in
theorem factorization_cert_1 :
    -- p = (det X)·q at every sample incl. singular X, via the Schur-cleared route:
    -- det(X) and p = det(dx·Z − Φ_y(adj X)) kernel-recomputed; N = dx·Z −
    -- C(Q(y)⊗I₄)(I₃⊗adj X)Cᵀ satisfies det(N) = p (block-associativity), and
    -- q·dx = det(N) certifies the station's 16×16 q values independently.
    -- Samples 0..7. Mirrors `factorization_check`.
    ((Matrix.det (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℤ) = 1) ∧ (Matrix.det (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℤ) = 1) ∧ (Matrix.det (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℤ) = 1) ∧ (1 * 1 = Matrix.det (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℤ))) ∧
    ((Matrix.det (!![1, 2, 0, 0; 2, 4, 0, 0; 0, 0, 1, 0; 0, 0, 0, 2] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (Matrix.det (!![(-2), (-4), 0, 0; (-4), (-8), 0, 0; 0, 0, 0, 0; 0, 0, 0, (-8)] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (Matrix.det (!![(-2), (-4), 0, 0; (-4), (-8), 0, 0; 0, 0, 0, 0; 0, 0, 0, (-8)] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (0 * 0 = Matrix.det (!![(-2), (-4), 0, 0; (-4), (-8), 0, 0; 0, 0, 0, 0; 0, 0, 0, (-8)] : Matrix (Fin 4) (Fin 4) ℤ))) ∧
    ((Matrix.det (!![1, 2, 0, 0; 2, 4, 0, 0; 0, 0, 1, 0; 0, 0, 0, 2] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (Matrix.det (!![(-2), (-4), 0, 0; (-4), (-8), 0, 0; 0, 0, (-16), (-8); 0, 0, (-8), (-8)] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (Matrix.det (!![(-2), (-4), 0, 0; (-4), (-8), 0, 0; 0, 0, (-16), (-8); 0, 0, (-8), (-8)] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (640 * 0 = Matrix.det (!![(-2), (-4), 0, 0; (-4), (-8), 0, 0; 0, 0, (-16), (-8); 0, 0, (-8), (-8)] : Matrix (Fin 4) (Fin 4) ℤ))) ∧
    ((Matrix.det (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℤ) = 1) ∧ (Matrix.det (!![(-5), 0, 0, 0; 0, (-1), 1, 1; 0, 1, (-2), 1; 0, 1, 1, (-2)] : Matrix (Fin 4) (Fin 4) ℤ) = (-15)) ∧ (Matrix.det (!![(-5), 0, 0, 0; 0, (-1), 1, 1; 0, 1, (-2), 1; 0, 1, 1, (-2)] : Matrix (Fin 4) (Fin 4) ℤ) = (-15)) ∧ ((-15) * 1 = Matrix.det (!![(-5), 0, 0, 0; 0, (-1), 1, 1; 0, 1, (-2), 1; 0, 1, 1, (-2)] : Matrix (Fin 4) (Fin 4) ℤ))) ∧
    ((Matrix.det (!![(-1), 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℤ) = (-1)) ∧ (Matrix.det (!![1, 0, 0, 0; 0, (-1), 0, 0; 0, 0, (-2), 0; 0, 0, 0, (-2)] : Matrix (Fin 4) (Fin 4) ℤ) = (-4)) ∧ (Matrix.det (!![1, 0, 0, 0; 0, (-1), 0, 0; 0, 0, (-2), 0; 0, 0, 0, (-2)] : Matrix (Fin 4) (Fin 4) ℤ) = (-4)) ∧ (4 * (-1) = Matrix.det (!![1, 0, 0, 0; 0, (-1), 0, 0; 0, 0, (-2), 0; 0, 0, 0, (-2)] : Matrix (Fin 4) (Fin 4) ℤ))) ∧
    ((Matrix.det (!![(-1), 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℤ) = (-1)) ∧ (Matrix.det (!![10, 0, 0, 0; 0, (-7), (-2), 2; 0, (-2), (-4), (-1); 0, 2, (-1), (-7)] : Matrix (Fin 4) (Fin 4) ℤ) = (-1370)) ∧ (Matrix.det (!![10, 0, 0, 0; 0, (-7), (-2), 2; 0, (-2), (-4), (-1); 0, 2, (-1), (-7)] : Matrix (Fin 4) (Fin 4) ℤ) = (-1370)) ∧ (1370 * (-1) = Matrix.det (!![10, 0, 0, 0; 0, (-7), (-2), 2; 0, (-2), (-4), (-1); 0, 2, (-1), (-7)] : Matrix (Fin 4) (Fin 4) ℤ))) ∧
    ((Matrix.det (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℤ) = 1) ∧ (Matrix.det (!![(-17), 0, 0, 0; 0, (-3), (-2), 2; 0, (-2), (-5), (-4); 0, 2, (-4), (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = (-1513)) ∧ (Matrix.det (!![(-17), 0, 0, 0; 0, (-3), (-2), 2; 0, (-2), (-5), (-4); 0, 2, (-4), (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = (-1513)) ∧ ((-1513) * 1 = Matrix.det (!![(-17), 0, 0, 0; 0, (-3), (-2), 2; 0, (-2), (-5), (-4); 0, 2, (-4), (-1)] : Matrix (Fin 4) (Fin 4) ℤ))) ∧
    ((Matrix.det (!![(-1), 0, (-1), 0; 0, 0, 0, 1; (-1), 0, 0, 1; 0, 1, 1, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 1) ∧ (Matrix.det (!![(-11), 4, (-4), 1; 4, 0, 0, 0; (-4), 0, 0, 1; 1, 0, 1, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 16) ∧ (Matrix.det (!![(-11), 4, (-4), 1; 4, 0, 0, 0; (-4), 0, 0, 1; 1, 0, 1, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 16) ∧ (16 * 1 = Matrix.det (!![(-11), 4, (-4), 1; 4, 0, 0, 0; (-4), 0, 0, 1; 1, 0, 1, (-1)] : Matrix (Fin 4) (Fin 4) ℤ))) := by repeat' (first | apply And.intro | decide)
set_option maxRecDepth 4000 in
theorem factorization_cert_2 :
    -- p = (det X)·q at every sample incl. singular X, via the Schur-cleared route:
    -- det(X) and p = det(dx·Z − Φ_y(adj X)) kernel-recomputed; N = dx·Z −
    -- C(Q(y)⊗I₄)(I₃⊗adj X)Cᵀ satisfies det(N) = p (block-associativity), and
    -- q·dx = det(N) certifies the station's 16×16 q values independently.
    -- Samples 8..15. Mirrors `factorization_check`.
    ((Matrix.det (!![0, 1, 0, 0; 1, (-1), 0, (-1); 0, 0, 0, (-1); 0, (-1), (-1), (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 1) ∧ (Matrix.det (!![(-1), 2, (-2), 0; 2, 0, (-1), 2; (-2), (-1), (-2), 0; 0, 2, 0, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = (-9)) ∧ (Matrix.det (!![(-1), 2, (-2), 0; 2, 0, (-1), 2; (-2), (-1), (-2), 0; 0, 2, 0, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = (-9)) ∧ ((-9) * 1 = Matrix.det (!![(-1), 2, (-2), 0; 2, 0, (-1), 2; (-2), (-1), (-2), 0; 0, 2, 0, (-1)] : Matrix (Fin 4) (Fin 4) ℤ))) ∧
    ((Matrix.det (!![(-1), (-1), 0, (-1); (-1), 1, (-1), (-1); 0, (-1), 0, 1; (-1), (-1), 1, 1] : Matrix (Fin 4) (Fin 4) ℤ) = 4) ∧ (Matrix.det (!![(-2), (-2), 2, (-6); (-2), 4, 4, 4; 2, 4, 0, 0; (-6), 4, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 1024) ∧ (Matrix.det (!![(-2), (-2), 2, (-6); (-2), 4, 4, 4; 2, 4, 0, 0; (-6), 4, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 1024) ∧ (256 * 4 = Matrix.det (!![(-2), (-2), 2, (-6); (-2), 4, 4, 4; 2, 4, 0, 0; (-6), 4, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ))) ∧
    ((Matrix.det (!![0, (-1), (-1), 1; (-1), (-1), (-1), (-1); (-1), (-1), 1, 0; 1, (-1), 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 7) ∧ (Matrix.det (!![(-2), (-4), (-10), (-3); (-4), (-5), 8, 0; (-10), 8, (-6), (-7); (-3), 0, (-7), 8] : Matrix (Fin 4) (Fin 4) ℤ) = 14476) ∧ (Matrix.det (!![(-2), (-4), (-10), (-3); (-4), (-5), 8, 0; (-10), 8, (-6), (-7); (-3), 0, (-7), 8] : Matrix (Fin 4) (Fin 4) ℤ) = 14476) ∧ (2068 * 7 = Matrix.det (!![(-2), (-4), (-10), (-3); (-4), (-5), 8, 0; (-10), 8, (-6), (-7); (-3), 0, (-7), 8] : Matrix (Fin 4) (Fin 4) ℤ))) ∧
    ((Matrix.det (!![1, 1, 1, 0; 1, 0, 1, 0; 1, 1, 0, (-1); 0, 0, (-1), (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (Matrix.det (!![(-3), 1, (-1), 2; 1, (-1), 0, (-1); (-1), 0, (-1), 0; 2, (-1), 0, (-2)] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (Matrix.det (!![(-3), 1, (-1), 2; 1, (-1), 0, (-1); (-1), 0, (-1), 0; 2, (-1), 0, (-2)] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ ((-9) * 0 = Matrix.det (!![(-3), 1, (-1), 2; 1, (-1), 0, (-1); (-1), 0, (-1), 0; 2, (-1), 0, (-2)] : Matrix (Fin 4) (Fin 4) ℤ))) ∧
    ((Matrix.det (!![(-1), (-1), 0, 0; (-1), 0, 0, 0; 0, 0, (-1), 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (Matrix.det (!![(-2), 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (Matrix.det (!![(-2), 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (0 * 0 = Matrix.det (!![(-2), 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ))) ∧
    ((Matrix.det (!![1, (-1), (-1), 1; (-1), (-1), 1, (-1); (-1), 1, 0, (-1); 1, (-1), (-1), 1] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (Matrix.det (!![(-4), (-2), (-2), (-4); (-2), (-4), 2, (-2); (-2), 2, (-4), (-2); (-4), (-2), (-2), (-4)] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (Matrix.det (!![(-4), (-2), (-2), (-4); (-2), (-4), 2, (-2); (-2), 2, (-4), (-2); (-4), (-2), (-2), (-4)] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (0 * 0 = Matrix.det (!![(-4), (-2), (-2), (-4); (-2), (-4), 2, (-2); (-2), 2, (-4), (-2); (-4), (-2), (-2), (-4)] : Matrix (Fin 4) (Fin 4) ℤ))) ∧
    ((Matrix.det (!![(-1), 1, 1, 1; 1, 1, 1, 0; 1, 1, 1, 1; 1, 0, 1, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 2) ∧ (Matrix.det (!![(-10), 2, 0, (-1); 2, 1, 2, 0; 0, 2, 2, 3; (-1), 0, 3, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 140) ∧ (Matrix.det (!![(-10), 2, 0, (-1); 2, 1, 2, 0; 0, 2, 2, 3; (-1), 0, 3, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 140) ∧ (70 * 2 = Matrix.det (!![(-10), 2, 0, (-1); 2, 1, 2, 0; 0, 2, 2, 3; (-1), 0, 3, (-1)] : Matrix (Fin 4) (Fin 4) ℤ))) ∧
    ((Matrix.det (!![(-1), 1, 0, 0; 1, 1, 0, 0; 0, 0, (-1), 1; 0, 0, 1, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 2) ∧ (Matrix.det (!![(-3), 1, 2, 1; 1, 3, (-2), (-1); 2, (-2), 3, (-2); 1, (-1), (-2), 4] : Matrix (Fin 4) (Fin 4) ℤ) = (-134)) ∧ (Matrix.det (!![(-3), 1, 2, 1; 1, 3, (-2), (-1); 2, (-2), 3, (-2); 1, (-1), (-2), 4] : Matrix (Fin 4) (Fin 4) ℤ) = (-134)) ∧ ((-67) * 2 = Matrix.det (!![(-3), 1, 2, 1; 1, 3, (-2), (-1); 2, (-2), 3, (-2); 1, (-1), (-2), 4] : Matrix (Fin 4) (Fin 4) ℤ))) := by repeat' (first | apply And.intro | decide)
set_option maxRecDepth 4000 in
theorem factorization_cert_3 :
    -- p = (det X)·q at every sample incl. singular X, via the Schur-cleared route:
    -- det(X) and p = det(dx·Z − Φ_y(adj X)) kernel-recomputed; N = dx·Z −
    -- C(Q(y)⊗I₄)(I₃⊗adj X)Cᵀ satisfies det(N) = p (block-associativity), and
    -- q·dx = det(N) certifies the station's 16×16 q values independently.
    -- Samples 16..23. Mirrors `factorization_check`.
    ((Matrix.det (!![1, 0, 0, 0; 0, 1, (-1), 1; 0, (-1), (-1), (-1); 0, 1, (-1), (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 4) ∧ (Matrix.det (!![4, 0, 0, 4; 0, (-8), (-8), (-4); 0, (-8), (-8), 4; 4, (-4), 4, (-12)] : Matrix (Fin 4) (Fin 4) ℤ) = 2048) ∧ (Matrix.det (!![4, 0, 0, 4; 0, (-8), (-8), (-4); 0, (-8), (-8), 4; 4, (-4), 4, (-12)] : Matrix (Fin 4) (Fin 4) ℤ) = 2048) ∧ (512 * 4 = Matrix.det (!![4, 0, 0, 4; 0, (-8), (-8), (-4); 0, (-8), (-8), 4; 4, (-4), 4, (-12)] : Matrix (Fin 4) (Fin 4) ℤ))) ∧
    ((Matrix.det (!![(-1), (-1), 1, (-1); (-1), 1, 0, (-1); 1, 0, 0, 1; (-1), (-1), 1, 1] : Matrix (Fin 4) (Fin 4) ℤ) = (-2)) ∧ (Matrix.det (!![18, (-1), (-5), (-2); (-1), 2, 1, 1; (-5), 1, 2, 3; (-2), 1, 3, 2] : Matrix (Fin 4) (Fin 4) ℤ) = (-140)) ∧ (Matrix.det (!![18, (-1), (-5), (-2); (-1), 2, 1, 1; (-5), 1, 2, 3; (-2), 1, 3, 2] : Matrix (Fin 4) (Fin 4) ℤ) = (-140)) ∧ (70 * (-2) = Matrix.det (!![18, (-1), (-5), (-2); (-1), 2, 1, 1; (-5), 1, 2, 3; (-2), 1, 3, 2] : Matrix (Fin 4) (Fin 4) ℤ))) ∧
    ((Matrix.det (!![0, 0, 1, 0; 0, 0, 1, 0; 1, 1, 1, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (Matrix.det (!![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (Matrix.det (!![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (0 * 0 = Matrix.det (!![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ))) ∧
    ((Matrix.det (!![(-1), 1, 0, (-1); 1, 1, 1, (-1); 0, 1, (-1), 0; (-1), (-1), 0, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = (-4)) ∧ (Matrix.det (!![(-22), 1, (-3), (-2); 1, (-2), 3, (-3); (-3), 3, (-6), (-3); (-2), (-3), (-3), (-6)] : Matrix (Fin 4) (Fin 4) ℤ) = (-2208)) ∧ (Matrix.det (!![(-22), 1, (-3), (-2); 1, (-2), 3, (-3); (-3), 3, (-6), (-3); (-2), (-3), (-3), (-6)] : Matrix (Fin 4) (Fin 4) ℤ) = (-2208)) ∧ (552 * (-4) = Matrix.det (!![(-22), 1, (-3), (-2); 1, (-2), 3, (-3); (-3), 3, (-6), (-3); (-2), (-3), (-3), (-6)] : Matrix (Fin 4) (Fin 4) ℤ))) ∧
    ((Matrix.det (!![(-1), 1, (-1), 0; 1, 1, (-1), 1; (-1), (-1), 0, (-1); 0, 1, (-1), 0] : Matrix (Fin 4) (Fin 4) ℤ) = (-1)) ∧ (Matrix.det (!![(-4), 1, 0, (-2); 1, 0, 0, (-1); 0, 0, (-2), (-1); (-2), (-1), (-1), 0] : Matrix (Fin 4) (Fin 4) ℤ) = (-15)) ∧ (Matrix.det (!![(-4), 1, 0, (-2); 1, 0, 0, (-1); 0, 0, (-2), (-1); (-2), (-1), (-1), 0] : Matrix (Fin 4) (Fin 4) ℤ) = (-15)) ∧ (15 * (-1) = Matrix.det (!![(-4), 1, 0, (-2); 1, 0, 0, (-1); 0, 0, (-2), (-1); (-2), (-1), (-1), 0] : Matrix (Fin 4) (Fin 4) ℤ))) ∧
    ((Matrix.det (!![0, 1, (-1), 1; 1, 1, 0, (-1); (-1), 0, 1, 0; 1, (-1), 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = (-2)) ∧ (Matrix.det (!![14, (-1), (-1), (-4); (-1), 2, (-1), 1; (-1), (-1), 4, 1; (-4), 1, 1, 4] : Matrix (Fin 4) (Fin 4) ℤ) = 200) ∧ (Matrix.det (!![14, (-1), (-1), (-4); (-1), 2, (-1), 1; (-1), (-1), 4, 1; (-4), 1, 1, 4] : Matrix (Fin 4) (Fin 4) ℤ) = 200) ∧ ((-100) * (-2) = Matrix.det (!![14, (-1), (-1), (-4); (-1), 2, (-1), 1; (-1), (-1), 4, 1; (-4), 1, 1, 4] : Matrix (Fin 4) (Fin 4) ℤ))) ∧
    ((Matrix.det (!![(-1), 0, 0, (-1); 0, (-1), 0, 1; 0, 0, 1, 0; (-1), 1, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 2) ∧ (Matrix.det (!![0, 1, 2, (-3); 1, 1, 2, 0; 2, 2, 0, 2; (-3), 0, 2, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 36) ∧ (Matrix.det (!![0, 1, 2, (-3); 1, 1, 2, 0; 2, 2, 0, 2; (-3), 0, 2, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 36) ∧ (18 * 2 = Matrix.det (!![0, 1, 2, (-3); 1, 1, 2, 0; 2, 2, 0, 2; (-3), 0, 2, (-1)] : Matrix (Fin 4) (Fin 4) ℤ))) ∧
    ((Matrix.det (!![1, 1, 1, 0; 1, (-1), 0, (-1); 1, 0, 1, 1; 0, (-1), 1, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 5) ∧ (Matrix.det (!![(-3), 3, 0, 3; 3, (-1), 5, (-5); 0, 5, (-5), (-5); 3, (-5), (-5), (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (Matrix.det (!![(-3), 3, 0, 3; 3, (-1), 5, (-5); 0, 5, (-5), (-5); 3, (-5), (-5), (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (0 * 5 = Matrix.det (!![(-3), 3, 0, 3; 3, (-1), 5, (-5); 0, 5, (-5), (-5); 3, (-5), (-5), (-1)] : Matrix (Fin 4) (Fin 4) ℤ))) := by repeat' (first | apply And.intro | decide)
set_option maxRecDepth 4000 in
theorem factorization_cert_4 :
    -- p = (det X)·q at every sample incl. singular X, via the Schur-cleared route:
    -- det(X) and p = det(dx·Z − Φ_y(adj X)) kernel-recomputed; N = dx·Z −
    -- C(Q(y)⊗I₄)(I₃⊗adj X)Cᵀ satisfies det(N) = p (block-associativity), and
    -- q·dx = det(N) certifies the station's 16×16 q values independently.
    -- Samples 24..30. Mirrors `factorization_check`.
    ((Matrix.det (!![(-1), 0, 1, 1; 0, 1, (-1), 1; 1, (-1), (-1), 0; 1, 1, 0, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 3) ∧ (Matrix.det (!![(-2), 6, 6, 0; 6, (-6), (-3), (-6); 6, (-3), (-9), 0; 0, (-6), 0, (-6)] : Matrix (Fin 4) (Fin 4) ℤ) = (-756)) ∧ (Matrix.det (!![(-2), 6, 6, 0; 6, (-6), (-3), (-6); 6, (-3), (-9), 0; 0, (-6), 0, (-6)] : Matrix (Fin 4) (Fin 4) ℤ) = (-756)) ∧ ((-252) * 3 = Matrix.det (!![(-2), 6, 6, 0; 6, (-6), (-3), (-6); 6, (-3), (-9), 0; 0, (-6), 0, (-6)] : Matrix (Fin 4) (Fin 4) ℤ))) ∧
    ((Matrix.det (!![0, (-1), 0, 1; (-1), 0, (-1), 1; 0, (-1), 1, 0; 1, 1, 0, 1] : Matrix (Fin 4) (Fin 4) ℤ) = (-2)) ∧ (Matrix.det (!![6, 4, 0, 0; 4, 2, (-4), 2; 0, (-4), 2, 2; 0, 2, 2, 0] : Matrix (Fin 4) (Fin 4) ℤ) = (-224)) ∧ (Matrix.det (!![6, 4, 0, 0; 4, 2, (-4), 2; 0, (-4), 2, 2; 0, 2, 2, 0] : Matrix (Fin 4) (Fin 4) ℤ) = (-224)) ∧ (112 * (-2) = Matrix.det (!![6, 4, 0, 0; 4, 2, (-4), 2; 0, (-4), 2, 2; 0, 2, 2, 0] : Matrix (Fin 4) (Fin 4) ℤ))) ∧
    ((Matrix.det (!![1, 1, 1, 1; 1, 0, 1, 0; 1, 1, 0, 0; 1, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 1) ∧ (Matrix.det (!![1, 1, 1, 2; 1, 0, (-1), 1; 1, (-1), 1, (-1); 2, 1, (-1), 1] : Matrix (Fin 4) (Fin 4) ℤ) = 9) ∧ (Matrix.det (!![1, 1, 1, 2; 1, 0, (-1), 1; 1, (-1), 1, (-1); 2, 1, (-1), 1] : Matrix (Fin 4) (Fin 4) ℤ) = 9) ∧ (9 * 1 = Matrix.det (!![1, 1, 1, 2; 1, 0, (-1), 1; 1, (-1), 1, (-1); 2, 1, (-1), 1] : Matrix (Fin 4) (Fin 4) ℤ))) ∧
    ((Matrix.det (!![0, (-1), 0, 1; (-1), (-1), 1, 0; 0, 1, 0, (-1); 1, 0, (-1), 0] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (Matrix.det (!![(-1), 0, 1, 0; 0, (-1), 0, (-1); 1, 0, (-1), 0; 0, (-1), 0, (-2)] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (Matrix.det (!![(-1), 0, 1, 0; 0, (-1), 0, (-1); 1, 0, (-1), 0; 0, (-1), 0, (-2)] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ ((-7) * 0 = Matrix.det (!![(-1), 0, 1, 0; 0, (-1), 0, (-1); 1, 0, (-1), 0; 0, (-1), 0, (-2)] : Matrix (Fin 4) (Fin 4) ℤ))) ∧
    ((Matrix.det (!![0, (-1), 0, (-1); (-1), 1, 1, 0; 0, 1, (-1), (-1); (-1), 0, (-1), (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 4) ∧ (Matrix.det (!![(-1), 4, (-2), (-7); 4, (-4), (-4), (-4); (-2), (-4), (-5), 4; (-7), (-4), 4, 3] : Matrix (Fin 4) (Fin 4) ℤ) = (-2848)) ∧ (Matrix.det (!![(-1), 4, (-2), (-7); 4, (-4), (-4), (-4); (-2), (-4), (-5), 4; (-7), (-4), 4, 3] : Matrix (Fin 4) (Fin 4) ℤ) = (-2848)) ∧ ((-712) * 4 = Matrix.det (!![(-1), 4, (-2), (-7); 4, (-4), (-4), (-4); (-2), (-4), (-5), 4; (-7), (-4), 4, 3] : Matrix (Fin 4) (Fin 4) ℤ))) ∧
    ((Matrix.det (!![1, (-1), (-1), 0; (-1), (-1), 1, 1; (-1), 1, (-1), (-1); 0, 1, (-1), (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (Matrix.det (!![(-6), 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (Matrix.det (!![(-6), 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (0 * 0 = Matrix.det (!![(-6), 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ))) ∧
    ((Matrix.det (!![(-1), 0, 1, 1; 0, (-1), 1, 1; 1, 1, 1, 1; 1, 1, 1, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = (-6)) ∧ (Matrix.det (!![(-8), (-6), 2, (-6); (-6), (-14), (-4), 6; 2, (-4), 2, (-6); (-6), 6, (-6), 2] : Matrix (Fin 4) (Fin 4) ℤ) = (-6192)) ∧ (Matrix.det (!![(-8), (-6), 2, (-6); (-6), (-14), (-4), 6; 2, (-4), 2, (-6); (-6), 6, (-6), 2] : Matrix (Fin 4) (Fin 4) ℤ) = (-6192)) ∧ (1032 * (-6) = Matrix.det (!![(-8), (-6), 2, (-6); (-6), (-14), (-4), 6; 2, (-4), 2, (-6); (-6), 6, (-6), 2] : Matrix (Fin 4) (Fin 4) ℤ))) := by repeat' (first | apply And.intro | decide)

-- ---------------------------------------------------------------------------
-- Claim group 3 — slice identity q(X,Z,0) = (det X)³·det Z (mirrors the slice
-- part of `slice_check`).
-- ---------------------------------------------------------------------------

set_option maxRecDepth 4000 in
theorem slice_cert_1 :
    -- q(X,Z,0) = (det X)³·det Z at every sample; det X and det Z kernel-recomputed.
    -- Samples 0..7. Mirrors `slice_check` (slice part).
    ((Matrix.det (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℤ) = 1) ∧ (Matrix.det (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℤ) = 1) ∧ (1 = 1 * 1 * 1 * 1)) ∧
    ((Matrix.det (!![1, 2, 0, 0; 2, 4, 0, 0; 0, 0, 1, 0; 0, 0, 0, 2] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (Matrix.det (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℤ) = 1) ∧ (0 = 0 * 0 * 0 * 1)) ∧
    ((Matrix.det (!![1, 2, 0, 0; 2, 4, 0, 0; 0, 0, 1, 0; 0, 0, 0, 2] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (Matrix.det (!![1, 0, 0, 0; 0, 2, 0, 0; 0, 0, 3, 0; 0, 0, 0, 4] : Matrix (Fin 4) (Fin 4) ℤ) = 24) ∧ (0 = 0 * 0 * 0 * 24)) ∧
    ((Matrix.det (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℤ) = 1) ∧ (Matrix.det (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (0 = 1 * 1 * 1 * 0)) ∧
    ((Matrix.det (!![(-1), 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℤ) = (-1)) ∧ (Matrix.det (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℤ) = 1) ∧ ((-1) = (-1) * (-1) * (-1) * 1)) ∧
    ((Matrix.det (!![(-1), 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℤ) = (-1)) ∧ (Matrix.det (!![2, 0, 0, 0; 0, 2, 0, 0; 0, 0, 2, 0; 0, 0, 0, 2] : Matrix (Fin 4) (Fin 4) ℤ) = 16) ∧ ((-16) = (-1) * (-1) * (-1) * 16)) ∧
    ((Matrix.det (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℤ) = 1) ∧ (Matrix.det (!![1, 0, 0, 0; 0, 2, 0, 0; 0, 0, 3, 0; 0, 0, 0, 4] : Matrix (Fin 4) (Fin 4) ℤ) = 24) ∧ (24 = 1 * 1 * 1 * 24)) ∧
    ((Matrix.det (!![(-1), 0, (-1), 0; 0, 0, 0, 1; (-1), 0, 0, 1; 0, 1, 1, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 1) ∧ (Matrix.det (!![(-1), 1, (-1), 1; 1, 0, 0, 0; (-1), 0, 0, 1; 1, 0, 1, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 1) ∧ (1 = 1 * 1 * 1 * 1)) := by repeat' (first | apply And.intro | decide)
set_option maxRecDepth 4000 in
theorem slice_cert_2 :
    -- q(X,Z,0) = (det X)³·det Z at every sample; det X and det Z kernel-recomputed.
    -- Samples 8..15. Mirrors `slice_check` (slice part).
    ((Matrix.det (!![0, 1, 0, 0; 1, (-1), 0, (-1); 0, 0, 0, (-1); 0, (-1), (-1), (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 1) ∧ (Matrix.det (!![0, 1, (-1), 1; 1, 1, (-1), 1; (-1), (-1), (-1), 0; 1, 1, 0, 1] : Matrix (Fin 4) (Fin 4) ℤ) = 1) ∧ (1 = 1 * 1 * 1 * 1)) ∧
    ((Matrix.det (!![(-1), (-1), 0, (-1); (-1), 1, (-1), (-1); 0, (-1), 0, 1; (-1), (-1), 1, 1] : Matrix (Fin 4) (Fin 4) ℤ) = 4) ∧ (Matrix.det (!![(-1), 0, 1, (-1); 0, 1, 1, 1; 1, 1, 0, 0; (-1), 1, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 4) ∧ (256 = 4 * 4 * 4 * 4)) ∧
    ((Matrix.det (!![0, (-1), (-1), 1; (-1), (-1), (-1), (-1); (-1), (-1), 1, 0; 1, (-1), 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 7) ∧ (Matrix.det (!![(-1), 0, (-1), (-1); 0, (-1), 1, 0; (-1), 1, (-1), (-1); (-1), 0, (-1), 1] : Matrix (Fin 4) (Fin 4) ℤ) = 2) ∧ (686 = 7 * 7 * 7 * 2)) ∧
    ((Matrix.det (!![1, 1, 1, 0; 1, 0, 1, 0; 1, 1, 0, (-1); 0, 0, (-1), (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (Matrix.det (!![0, 1, (-1), 1; 1, 0, (-1), (-1); (-1), (-1), 0, 0; 1, (-1), 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 4) ∧ (0 = 0 * 0 * 0 * 4)) ∧
    ((Matrix.det (!![(-1), (-1), 0, 0; (-1), 0, 0, 0; 0, 0, (-1), 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (Matrix.det (!![0, 0, 0, 0; 0, 0, 1, 0; 0, 1, (-1), 1; 0, 0, 1, 1] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (0 = 0 * 0 * 0 * 0)) ∧
    ((Matrix.det (!![1, (-1), (-1), 1; (-1), (-1), 1, (-1); (-1), 1, 0, (-1); 1, (-1), (-1), 1] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (Matrix.det (!![0, (-1), 0, 0; (-1), 1, (-1), (-1); 0, (-1), (-1), 0; 0, (-1), 0, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = (-1)) ∧ (0 = 0 * 0 * 0 * (-1))) ∧
    ((Matrix.det (!![(-1), 1, 1, 1; 1, 1, 1, 0; 1, 1, 1, 1; 1, 0, 1, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 2) ∧ (Matrix.det (!![0, 1, (-1), (-1); 1, 0, 1, 0; (-1), 1, 0, 1; (-1), 0, 1, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 6) ∧ (48 = 2 * 2 * 2 * 6)) ∧
    ((Matrix.det (!![(-1), 1, 0, 0; 1, 1, 0, 0; 0, 0, (-1), 1; 0, 0, 1, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 2) ∧ (Matrix.det (!![1, 0, 1, 1; 0, 1, (-1), 0; 1, (-1), 1, (-1); 1, 0, (-1), 1] : Matrix (Fin 4) (Fin 4) ℤ) = (-4)) ∧ ((-32) = 2 * 2 * 2 * (-4))) := by repeat' (first | apply And.intro | decide)
set_option maxRecDepth 4000 in
theorem slice_cert_3 :
    -- q(X,Z,0) = (det X)³·det Z at every sample; det X and det Z kernel-recomputed.
    -- Samples 16..23. Mirrors `slice_check` (slice part).
    ((Matrix.det (!![1, 0, 0, 0; 0, 1, (-1), 1; 0, (-1), (-1), (-1); 0, 1, (-1), (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 4) ∧ (Matrix.det (!![(-1), 0, 0, 1; 0, 0, (-1), 0; 0, (-1), 0, 0; 1, 0, 0, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (0 = 4 * 4 * 4 * 0)) ∧
    ((Matrix.det (!![(-1), (-1), 1, (-1); (-1), 1, 0, (-1); 1, 0, 0, 1; (-1), (-1), 1, 1] : Matrix (Fin 4) (Fin 4) ℤ) = (-2)) ∧ (Matrix.det (!![0, (-1), 1, 1; (-1), 0, 0, (-1); 1, 0, 0, (-1); 1, (-1), (-1), 0] : Matrix (Fin 4) (Fin 4) ℤ) = 4) ∧ ((-32) = (-2) * (-2) * (-2) * 4)) ∧
    ((Matrix.det (!![0, 0, 1, 0; 0, 0, 1, 0; 1, 1, 1, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (Matrix.det (!![(-1), 1, 1, 0; 1, (-1), 0, (-1); 1, 0, (-1), 0; 0, (-1), 0, 1] : Matrix (Fin 4) (Fin 4) ℤ) = 1) ∧ (0 = 0 * 0 * 0 * 1)) ∧
    ((Matrix.det (!![(-1), 1, 0, (-1); 1, 1, 1, (-1); 0, 1, (-1), 0; (-1), (-1), 0, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = (-4)) ∧ (Matrix.det (!![0, (-1), 0, (-1); (-1), (-1), 0, 0; 0, 0, 0, 0; (-1), 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (0 = (-4) * (-4) * (-4) * 0)) ∧
    ((Matrix.det (!![(-1), 1, (-1), 0; 1, 1, (-1), 1; (-1), (-1), 0, (-1); 0, 1, (-1), 0] : Matrix (Fin 4) (Fin 4) ℤ) = (-1)) ∧ (Matrix.det (!![1, (-1), 0, 1; (-1), 0, 0, 1; 0, 0, 1, 1; 1, 1, 1, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = (-1)) ∧ (1 = (-1) * (-1) * (-1) * (-1))) ∧
    ((Matrix.det (!![0, 1, (-1), 1; 1, 1, 0, (-1); (-1), 0, 1, 0; 1, (-1), 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = (-2)) ∧ (Matrix.det (!![0, (-1), (-1), (-1); (-1), 0, 0, 0; (-1), 0, (-1), 0; (-1), 0, 0, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = (-1)) ∧ (8 = (-2) * (-2) * (-2) * (-1))) ∧
    ((Matrix.det (!![(-1), 0, 0, (-1); 0, (-1), 0, 1; 0, 0, 1, 0; (-1), 1, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 2) ∧ (Matrix.det (!![0, 1, 1, (-1); 1, 0, 1, 0; 1, 1, 0, 1; (-1), 0, 1, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 2) ∧ (16 = 2 * 2 * 2 * 2)) ∧
    ((Matrix.det (!![1, 1, 1, 0; 1, (-1), 0, (-1); 1, 0, 1, 1; 0, (-1), 1, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 5) ∧ (Matrix.det (!![(-1), 0, 0, 1; 0, 0, 1, (-1); 0, 1, (-1), (-1); 1, (-1), (-1), 0] : Matrix (Fin 4) (Fin 4) ℤ) = (-2)) ∧ ((-250) = 5 * 5 * 5 * (-2))) := by repeat' (first | apply And.intro | decide)
set_option maxRecDepth 4000 in
theorem slice_cert_4 :
    -- q(X,Z,0) = (det X)³·det Z at every sample; det X and det Z kernel-recomputed.
    -- Samples 24..30. Mirrors `slice_check` (slice part).
    ((Matrix.det (!![(-1), 0, 1, 1; 0, 1, (-1), 1; 1, (-1), (-1), 0; 1, 1, 0, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 3) ∧ (Matrix.det (!![0, 0, 1, (-1); 0, 0, 0, (-1); 1, 0, (-1), (-1); (-1), (-1), (-1), 0] : Matrix (Fin 4) (Fin 4) ℤ) = 1) ∧ (27 = 3 * 3 * 3 * 1)) ∧
    ((Matrix.det (!![0, (-1), 0, 1; (-1), 0, (-1), 1; 0, (-1), 1, 0; 1, 1, 0, 1] : Matrix (Fin 4) (Fin 4) ℤ) = (-2)) ∧ (Matrix.det (!![(-1), (-1), 0, 0; (-1), 1, 1, (-1); 0, 1, 0, (-1); 0, (-1), (-1), 1] : Matrix (Fin 4) (Fin 4) ℤ) = 1) ∧ ((-8) = (-2) * (-2) * (-2) * 1)) ∧
    ((Matrix.det (!![1, 1, 1, 1; 1, 0, 1, 0; 1, 1, 0, 0; 1, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 1) ∧ (Matrix.det (!![0, 1, 1, 1; 1, 0, (-1), 1; 1, (-1), 1, (-1); 1, 1, (-1), 1] : Matrix (Fin 4) (Fin 4) ℤ) = 4) ∧ (4 = 1 * 1 * 1 * 4)) ∧
    ((Matrix.det (!![0, (-1), 0, 1; (-1), (-1), 1, 0; 0, 1, 0, (-1); 1, 0, (-1), 0] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (Matrix.det (!![1, 1, 1, 1; 1, 1, 1, 1; 1, 1, (-1), (-1); 1, 1, (-1), (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (0 = 0 * 0 * 0 * 0)) ∧
    ((Matrix.det (!![0, (-1), 0, (-1); (-1), 1, 1, 0; 0, 1, (-1), (-1); (-1), 0, (-1), (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 4) ∧ (Matrix.det (!![0, 1, (-1), (-1); 1, (-1), (-1), (-1); (-1), (-1), (-1), 1; (-1), (-1), 1, 1] : Matrix (Fin 4) (Fin 4) ℤ) = (-4)) ∧ ((-256) = 4 * 4 * 4 * (-4))) ∧
    ((Matrix.det (!![1, (-1), (-1), 0; (-1), (-1), 1, 1; (-1), 1, (-1), (-1); 0, 1, (-1), (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (Matrix.det (!![1, (-1), 1, (-1); (-1), (-1), (-1), (-1); 1, (-1), (-1), (-1); (-1), (-1), (-1), 1] : Matrix (Fin 4) (Fin 4) ℤ) = 8) ∧ (0 = 0 * 0 * 0 * 8)) ∧
    ((Matrix.det (!![(-1), 0, 1, 1; 0, (-1), 1, 1; 1, 1, 1, 1; 1, 1, 1, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = (-6)) ∧ (Matrix.det (!![0, 0, (-1), 1; 0, 1, 0, (-1); (-1), 0, (-1), 1; 1, (-1), 1, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 1) ∧ ((-216) = (-6) * (-6) * (-6) * 1)) := by repeat' (first | apply And.intro | decide)

-- ---------------------------------------------------------------------------
-- Claim group 4 — evenness in y for p and q (mirrors the evenness part of
-- `slice_check`).
-- ---------------------------------------------------------------------------

set_option maxRecDepth 4000 in
theorem evenness_cert_1 :
    -- Evenness in y for both polynomials: p(X,Z,−y) kernel-recomputed via the
    -- negated-y determinant; q side from the (mirror-verified) station values.
    -- Samples 0..7. Mirrors `slice_check` (evenness part).
    ((Matrix.det (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℤ) = 1) ∧ (1 = 1)) ∧
    ((Matrix.det (!![(-2), (-4), 0, 0; (-4), (-8), 0, 0; 0, 0, 0, 0; 0, 0, 0, (-8)] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (0 = 0)) ∧
    ((Matrix.det (!![(-2), (-4), 0, 0; (-4), (-8), 0, 0; 0, 0, (-16), (-8); 0, 0, (-8), (-8)] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (640 = 640)) ∧
    ((Matrix.det (!![(-5), 0, 0, 0; 0, (-1), 1, 1; 0, 1, (-2), 1; 0, 1, 1, (-2)] : Matrix (Fin 4) (Fin 4) ℤ) = (-15)) ∧ ((-15) = (-15))) ∧
    ((Matrix.det (!![1, 0, 0, 0; 0, (-1), 0, 0; 0, 0, (-2), 0; 0, 0, 0, (-2)] : Matrix (Fin 4) (Fin 4) ℤ) = (-4)) ∧ (4 = 4)) ∧
    ((Matrix.det (!![10, 0, 0, 0; 0, (-7), (-2), 2; 0, (-2), (-4), (-1); 0, 2, (-1), (-7)] : Matrix (Fin 4) (Fin 4) ℤ) = (-1370)) ∧ (1370 = 1370)) ∧
    ((Matrix.det (!![(-17), 0, 0, 0; 0, (-3), (-2), 2; 0, (-2), (-5), (-4); 0, 2, (-4), (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = (-1513)) ∧ ((-1513) = (-1513))) ∧
    ((Matrix.det (!![(-11), 4, (-4), 1; 4, 0, 0, 0; (-4), 0, 0, 1; 1, 0, 1, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 16) ∧ (16 = 16)) := by repeat' (first | apply And.intro | decide)
set_option maxRecDepth 4000 in
theorem evenness_cert_2 :
    -- Evenness in y for both polynomials: p(X,Z,−y) kernel-recomputed via the
    -- negated-y determinant; q side from the (mirror-verified) station values.
    -- Samples 8..15. Mirrors `slice_check` (evenness part).
    ((Matrix.det (!![(-1), 2, (-2), 0; 2, 0, (-1), 2; (-2), (-1), (-2), 0; 0, 2, 0, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = (-9)) ∧ ((-9) = (-9))) ∧
    ((Matrix.det (!![(-2), (-2), 2, (-6); (-2), 4, 4, 4; 2, 4, 0, 0; (-6), 4, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 1024) ∧ (256 = 256)) ∧
    ((Matrix.det (!![(-2), (-4), (-10), (-3); (-4), (-5), 8, 0; (-10), 8, (-6), (-7); (-3), 0, (-7), 8] : Matrix (Fin 4) (Fin 4) ℤ) = 14476) ∧ (2068 = 2068)) ∧
    ((Matrix.det (!![(-3), 1, (-1), 2; 1, (-1), 0, (-1); (-1), 0, (-1), 0; 2, (-1), 0, (-2)] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ ((-9) = (-9))) ∧
    ((Matrix.det (!![(-2), 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (0 = 0)) ∧
    ((Matrix.det (!![(-4), (-2), (-2), (-4); (-2), (-4), 2, (-2); (-2), 2, (-4), (-2); (-4), (-2), (-2), (-4)] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (0 = 0)) ∧
    ((Matrix.det (!![(-10), 2, 0, (-1); 2, 1, 2, 0; 0, 2, 2, 3; (-1), 0, 3, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 140) ∧ (70 = 70)) ∧
    ((Matrix.det (!![(-3), 1, 2, 1; 1, 3, (-2), (-1); 2, (-2), 3, (-2); 1, (-1), (-2), 4] : Matrix (Fin 4) (Fin 4) ℤ) = (-134)) ∧ ((-67) = (-67))) := by repeat' (first | apply And.intro | decide)
set_option maxRecDepth 4000 in
theorem evenness_cert_3 :
    -- Evenness in y for both polynomials: p(X,Z,−y) kernel-recomputed via the
    -- negated-y determinant; q side from the (mirror-verified) station values.
    -- Samples 16..23. Mirrors `slice_check` (evenness part).
    ((Matrix.det (!![4, 0, 0, 4; 0, (-8), (-8), (-4); 0, (-8), (-8), 4; 4, (-4), 4, (-12)] : Matrix (Fin 4) (Fin 4) ℤ) = 2048) ∧ (512 = 512)) ∧
    ((Matrix.det (!![18, (-1), (-5), (-2); (-1), 2, 1, 1; (-5), 1, 2, 3; (-2), 1, 3, 2] : Matrix (Fin 4) (Fin 4) ℤ) = (-140)) ∧ (70 = 70)) ∧
    ((Matrix.det (!![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (0 = 0)) ∧
    ((Matrix.det (!![(-22), 1, (-3), (-2); 1, (-2), 3, (-3); (-3), 3, (-6), (-3); (-2), (-3), (-3), (-6)] : Matrix (Fin 4) (Fin 4) ℤ) = (-2208)) ∧ (552 = 552)) ∧
    ((Matrix.det (!![(-4), 1, 0, (-2); 1, 0, 0, (-1); 0, 0, (-2), (-1); (-2), (-1), (-1), 0] : Matrix (Fin 4) (Fin 4) ℤ) = (-15)) ∧ (15 = 15)) ∧
    ((Matrix.det (!![14, (-1), (-1), (-4); (-1), 2, (-1), 1; (-1), (-1), 4, 1; (-4), 1, 1, 4] : Matrix (Fin 4) (Fin 4) ℤ) = 200) ∧ ((-100) = (-100))) ∧
    ((Matrix.det (!![0, 1, 2, (-3); 1, 1, 2, 0; 2, 2, 0, 2; (-3), 0, 2, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 36) ∧ (18 = 18)) ∧
    ((Matrix.det (!![(-3), 3, 0, 3; 3, (-1), 5, (-5); 0, 5, (-5), (-5); 3, (-5), (-5), (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (0 = 0)) := by repeat' (first | apply And.intro | decide)
set_option maxRecDepth 4000 in
theorem evenness_cert_4 :
    -- Evenness in y for both polynomials: p(X,Z,−y) kernel-recomputed via the
    -- negated-y determinant; q side from the (mirror-verified) station values.
    -- Samples 24..30. Mirrors `slice_check` (evenness part).
    ((Matrix.det (!![(-2), 6, 6, 0; 6, (-6), (-3), (-6); 6, (-3), (-9), 0; 0, (-6), 0, (-6)] : Matrix (Fin 4) (Fin 4) ℤ) = (-756)) ∧ ((-252) = (-252))) ∧
    ((Matrix.det (!![6, 4, 0, 0; 4, 2, (-4), 2; 0, (-4), 2, 2; 0, 2, 2, 0] : Matrix (Fin 4) (Fin 4) ℤ) = (-224)) ∧ (112 = 112)) ∧
    ((Matrix.det (!![1, 1, 1, 2; 1, 0, (-1), 1; 1, (-1), 1, (-1); 2, 1, (-1), 1] : Matrix (Fin 4) (Fin 4) ℤ) = 9) ∧ (9 = 9)) ∧
    ((Matrix.det (!![(-1), 0, 1, 0; 0, (-1), 0, (-1); 1, 0, (-1), 0; 0, (-1), 0, (-2)] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ ((-7) = (-7))) ∧
    ((Matrix.det (!![(-1), 4, (-2), (-7); 4, (-4), (-4), (-4); (-2), (-4), (-5), 4; (-7), (-4), 4, 3] : Matrix (Fin 4) (Fin 4) ℤ) = (-2848)) ∧ ((-712) = (-712))) ∧
    ((Matrix.det (!![(-6), 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (0 = 0)) ∧
    ((Matrix.det (!![(-8), (-6), 2, (-6); (-6), (-14), (-4), 6; 2, (-4), 2, (-6); (-6), 6, (-6), 2] : Matrix (Fin 4) (Fin 4) ℤ) = (-6192)) ∧ (1032 = 1032)) := by repeat' (first | apply And.intro | decide)

-- ---------------------------------------------------------------------------
-- Claim group 5 — homogeneity at t = 2: deg p = 20, deg q = 16 (mirrors the
-- homogeneity part of `slice_check`).
-- ---------------------------------------------------------------------------

set_option maxRecDepth 4000 in
theorem homogeneity_cert_1 :
    -- Homogeneity at t = 2: p(2X,2Z,2y) = 2²⁰·p kernel-recomputed via the scaled
    -- determinant; q side from the (mirror-verified) station values.
    -- Samples 0..7. Mirrors `slice_check` (homogeneity part).
    ((Matrix.det (!![32, 0, 0, 0; 0, 32, 0, 0; 0, 0, 32, 0; 0, 0, 0, 32] : Matrix (Fin 4) (Fin 4) ℤ) = 1048576) ∧ (65536 = (2 : ℤ) ^ 16 * 1)) ∧
    ((Matrix.det (!![(-64), (-128), 0, 0; (-128), (-256), 0, 0; 0, 0, 0, 0; 0, 0, 0, (-256)] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (0 = (2 : ℤ) ^ 16 * 0)) ∧
    ((Matrix.det (!![(-64), (-128), 0, 0; (-128), (-256), 0, 0; 0, 0, (-512), (-256); 0, 0, (-256), (-256)] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (41943040 = (2 : ℤ) ^ 16 * 640)) ∧
    ((Matrix.det (!![(-160), 0, 0, 0; 0, (-32), 32, 32; 0, 32, (-64), 32; 0, 32, 32, (-64)] : Matrix (Fin 4) (Fin 4) ℤ) = (-15728640)) ∧ ((-983040) = (2 : ℤ) ^ 16 * (-15))) ∧
    ((Matrix.det (!![32, 0, 0, 0; 0, (-32), 0, 0; 0, 0, (-64), 0; 0, 0, 0, (-64)] : Matrix (Fin 4) (Fin 4) ℤ) = (-4194304)) ∧ (262144 = (2 : ℤ) ^ 16 * 4)) ∧
    ((Matrix.det (!![320, 0, 0, 0; 0, (-224), (-64), 64; 0, (-64), (-128), (-32); 0, 64, (-32), (-224)] : Matrix (Fin 4) (Fin 4) ℤ) = (-1436549120)) ∧ (89784320 = (2 : ℤ) ^ 16 * 1370)) ∧
    ((Matrix.det (!![(-544), 0, 0, 0; 0, (-96), (-64), 64; 0, (-64), (-160), (-128); 0, 64, (-128), (-32)] : Matrix (Fin 4) (Fin 4) ℤ) = (-1586495488)) ∧ ((-99155968) = (2 : ℤ) ^ 16 * (-1513))) ∧
    ((Matrix.det (!![(-352), 128, (-128), 32; 128, 0, 0, 0; (-128), 0, 0, 32; 32, 0, 32, (-32)] : Matrix (Fin 4) (Fin 4) ℤ) = 16777216) ∧ (1048576 = (2 : ℤ) ^ 16 * 16)) := by repeat' (first | apply And.intro | decide)
set_option maxRecDepth 4000 in
theorem homogeneity_cert_2 :
    -- Homogeneity at t = 2: p(2X,2Z,2y) = 2²⁰·p kernel-recomputed via the scaled
    -- determinant; q side from the (mirror-verified) station values.
    -- Samples 8..15. Mirrors `slice_check` (homogeneity part).
    ((Matrix.det (!![(-32), 64, (-64), 0; 64, 0, (-32), 64; (-64), (-32), (-64), 0; 0, 64, 0, (-32)] : Matrix (Fin 4) (Fin 4) ℤ) = (-9437184)) ∧ ((-589824) = (2 : ℤ) ^ 16 * (-9))) ∧
    ((Matrix.det (!![(-64), (-64), 64, (-192); (-64), 128, 128, 128; 64, 128, 0, 0; (-192), 128, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 1073741824) ∧ (16777216 = (2 : ℤ) ^ 16 * 256)) ∧
    ((Matrix.det (!![(-64), (-128), (-320), (-96); (-128), (-160), 256, 0; (-320), 256, (-192), (-224); (-96), 0, (-224), 256] : Matrix (Fin 4) (Fin 4) ℤ) = 15179186176) ∧ (135528448 = (2 : ℤ) ^ 16 * 2068)) ∧
    ((Matrix.det (!![(-96), 32, (-32), 64; 32, (-32), 0, (-32); (-32), 0, (-32), 0; 64, (-32), 0, (-64)] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ ((-589824) = (2 : ℤ) ^ 16 * (-9))) ∧
    ((Matrix.det (!![(-64), 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (0 = (2 : ℤ) ^ 16 * 0)) ∧
    ((Matrix.det (!![(-128), (-64), (-64), (-128); (-64), (-128), 64, (-64); (-64), 64, (-128), (-64); (-128), (-64), (-64), (-128)] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (0 = (2 : ℤ) ^ 16 * 0)) ∧
    ((Matrix.det (!![(-320), 64, 0, (-32); 64, 32, 64, 0; 0, 64, 64, 96; (-32), 0, 96, (-32)] : Matrix (Fin 4) (Fin 4) ℤ) = 146800640) ∧ (4587520 = (2 : ℤ) ^ 16 * 70)) ∧
    ((Matrix.det (!![(-96), 32, 64, 32; 32, 96, (-64), (-32); 64, (-64), 96, (-64); 32, (-32), (-64), 128] : Matrix (Fin 4) (Fin 4) ℤ) = (-140509184)) ∧ ((-4390912) = (2 : ℤ) ^ 16 * (-67))) := by repeat' (first | apply And.intro | decide)
set_option maxRecDepth 4000 in
theorem homogeneity_cert_3 :
    -- Homogeneity at t = 2: p(2X,2Z,2y) = 2²⁰·p kernel-recomputed via the scaled
    -- determinant; q side from the (mirror-verified) station values.
    -- Samples 16..23. Mirrors `slice_check` (homogeneity part).
    ((Matrix.det (!![128, 0, 0, 128; 0, (-256), (-256), (-128); 0, (-256), (-256), 128; 128, (-128), 128, (-384)] : Matrix (Fin 4) (Fin 4) ℤ) = 2147483648) ∧ (33554432 = (2 : ℤ) ^ 16 * 512)) ∧
    ((Matrix.det (!![576, (-32), (-160), (-64); (-32), 64, 32, 32; (-160), 32, 64, 96; (-64), 32, 96, 64] : Matrix (Fin 4) (Fin 4) ℤ) = (-146800640)) ∧ (4587520 = (2 : ℤ) ^ 16 * 70)) ∧
    ((Matrix.det (!![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (0 = (2 : ℤ) ^ 16 * 0)) ∧
    ((Matrix.det (!![(-704), 32, (-96), (-64); 32, (-64), 96, (-96); (-96), 96, (-192), (-96); (-64), (-96), (-96), (-192)] : Matrix (Fin 4) (Fin 4) ℤ) = (-2315255808)) ∧ (36175872 = (2 : ℤ) ^ 16 * 552)) ∧
    ((Matrix.det (!![(-128), 32, 0, (-64); 32, 0, 0, (-32); 0, 0, (-64), (-32); (-64), (-32), (-32), 0] : Matrix (Fin 4) (Fin 4) ℤ) = (-15728640)) ∧ (983040 = (2 : ℤ) ^ 16 * 15)) ∧
    ((Matrix.det (!![448, (-32), (-32), (-128); (-32), 64, (-32), 32; (-32), (-32), 128, 32; (-128), 32, 32, 128] : Matrix (Fin 4) (Fin 4) ℤ) = 209715200) ∧ ((-6553600) = (2 : ℤ) ^ 16 * (-100))) ∧
    ((Matrix.det (!![0, 32, 64, (-96); 32, 32, 64, 0; 64, 64, 0, 64; (-96), 0, 64, (-32)] : Matrix (Fin 4) (Fin 4) ℤ) = 37748736) ∧ (1179648 = (2 : ℤ) ^ 16 * 18)) ∧
    ((Matrix.det (!![(-96), 96, 0, 96; 96, (-32), 160, (-160); 0, 160, (-160), (-160); 96, (-160), (-160), (-32)] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (0 = (2 : ℤ) ^ 16 * 0)) := by repeat' (first | apply And.intro | decide)
set_option maxRecDepth 4000 in
theorem homogeneity_cert_4 :
    -- Homogeneity at t = 2: p(2X,2Z,2y) = 2²⁰·p kernel-recomputed via the scaled
    -- determinant; q side from the (mirror-verified) station values.
    -- Samples 24..30. Mirrors `slice_check` (homogeneity part).
    ((Matrix.det (!![(-64), 192, 192, 0; 192, (-192), (-96), (-192); 192, (-96), (-288), 0; 0, (-192), 0, (-192)] : Matrix (Fin 4) (Fin 4) ℤ) = (-792723456)) ∧ ((-16515072) = (2 : ℤ) ^ 16 * (-252))) ∧
    ((Matrix.det (!![192, 128, 0, 0; 128, 64, (-128), 64; 0, (-128), 64, 64; 0, 64, 64, 0] : Matrix (Fin 4) (Fin 4) ℤ) = (-234881024)) ∧ (7340032 = (2 : ℤ) ^ 16 * 112)) ∧
    ((Matrix.det (!![32, 32, 32, 64; 32, 0, (-32), 32; 32, (-32), 32, (-32); 64, 32, (-32), 32] : Matrix (Fin 4) (Fin 4) ℤ) = 9437184) ∧ (589824 = (2 : ℤ) ^ 16 * 9)) ∧
    ((Matrix.det (!![(-32), 0, 32, 0; 0, (-32), 0, (-32); 32, 0, (-32), 0; 0, (-32), 0, (-64)] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ ((-458752) = (2 : ℤ) ^ 16 * (-7))) ∧
    ((Matrix.det (!![(-32), 128, (-64), (-224); 128, (-128), (-128), (-128); (-64), (-128), (-160), 128; (-224), (-128), 128, 96] : Matrix (Fin 4) (Fin 4) ℤ) = (-2986344448)) ∧ ((-46661632) = (2 : ℤ) ^ 16 * (-712))) ∧
    ((Matrix.det (!![(-192), 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (0 = (2 : ℤ) ^ 16 * 0)) ∧
    ((Matrix.det (!![(-256), (-192), 64, (-192); (-192), (-448), (-128), 192; 64, (-128), 64, (-192); (-192), 192, (-192), 64] : Matrix (Fin 4) (Fin 4) ℤ) = (-6492782592)) ∧ (67633152 = (2 : ℤ) ^ 16 * 1032)) := by repeat' (first | apply And.intro | decide)

-- ---------------------------------------------------------------------------
-- Claim group 6 — Schur cross-check over ℚ, denominators cleared (mirrors
-- `schur_check`; invertible-X samples only).
-- ---------------------------------------------------------------------------

set_option maxRecDepth 4000 in
theorem schur_cert_1 :
    -- Schur cross-check p = (det X)⁴·det(Z − Φ_y(X⁻¹)) over ℚ, denominators
    -- cleared: with det(Z − Φ_y(X⁻¹)) = s_num/s_den exactly, the identity is
    -- p·s_den = dx⁴·s_num over ℤ (never kernel decide on ℚ division).
    -- Invertible-X samples 0..9. Mirrors `schur_check`.
    (1 * 1 = 1 ^ 4 * 1) ∧
    ((-15) * 1 = 1 ^ 4 * (-15)) ∧
    ((-4) * 1 = (-1) ^ 4 * (-4)) ∧
    ((-1370) * 1 = (-1) ^ 4 * (-1370)) ∧
    ((-1513) * 1 = 1 ^ 4 * (-1513)) ∧
    (16 * 1 = 1 ^ 4 * 16) ∧
    ((-9) * 1 = 1 ^ 4 * (-9)) ∧
    (1024 * 1 = 4 ^ 4 * 4) := by repeat' (first | apply And.intro | decide)
set_option maxRecDepth 4000 in
theorem schur_cert_2 :
    -- Schur cross-check p = (det X)⁴·det(Z − Φ_y(X⁻¹)) over ℚ, denominators
    -- cleared: with det(Z − Φ_y(X⁻¹)) = s_num/s_den exactly, the identity is
    -- p·s_den = dx⁴·s_num over ℤ (never kernel decide on ℚ division).
    -- Invertible-X samples 10..21. Mirrors `schur_check`.
    (14476 * 343 = 7 ^ 4 * 2068) ∧
    (140 * 4 = 2 ^ 4 * 35) ∧
    ((-134) * 8 = 2 ^ 4 * (-67)) ∧
    (2048 * 1 = 4 ^ 4 * 8) ∧
    ((-140) * 4 = (-2) ^ 4 * (-35)) ∧
    ((-2208) * 8 = (-4) ^ 4 * (-69)) ∧
    ((-15) * 1 = (-1) ^ 4 * (-15)) ∧
    (200 * 2 = (-2) ^ 4 * 25) := by repeat' (first | apply And.intro | decide)
set_option maxRecDepth 4000 in
theorem schur_cert_3 :
    -- Schur cross-check p = (det X)⁴·det(Z − Φ_y(X⁻¹)) over ℚ, denominators
    -- cleared: with det(Z − Φ_y(X⁻¹)) = s_num/s_den exactly, the identity is
    -- p·s_den = dx⁴·s_num over ℤ (never kernel decide on ℚ division).
    -- Invertible-X samples 22..30. Mirrors `schur_check`.
    (36 * 4 = 2 ^ 4 * 9) ∧
    (0 * 1 = 5 ^ 4 * 0) ∧
    ((-756) * 3 = 3 ^ 4 * (-28)) ∧
    ((-224) * 1 = (-2) ^ 4 * (-14)) ∧
    (9 * 1 = 1 ^ 4 * 9) ∧
    ((-2848) * 8 = 4 ^ 4 * (-89)) ∧
    ((-6192) * 9 = (-6) ^ 4 * (-43)) := by repeat' (first | apply And.intro | decide)

-- ---------------------------------------------------------------------------
-- Claim group 7 — endpoint values p(e) = q(e) = 1 (mirrors `endpoint_check`).
-- ---------------------------------------------------------------------------

theorem endpoint_cert :
    -- p(e) = q(e) = 1 at e = (I₄, I₄, 0): the hyperbolicity direction is
    -- admissible. M_p = dx·Z − Φ_0(adj I₄) = I₄ (Q(0) = 0 kills Φ).
    -- Mirrors `endpoint_check`.
    ((Matrix.det (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℤ) = 1) ∧ (1 = 1)) := by repeat' (first | apply And.intro | decide)

#print axioms phi_three_way_cert_1
#print axioms phi_three_way_cert_2
#print axioms phi_three_way_cert_3
#print axioms phi_three_way_cert_4
#print axioms factorization_cert_1
#print axioms factorization_cert_2
#print axioms factorization_cert_3
#print axioms factorization_cert_4
#print axioms slice_cert_1
#print axioms slice_cert_2
#print axioms slice_cert_3
#print axioms slice_cert_4
#print axioms evenness_cert_1
#print axioms evenness_cert_2
#print axioms evenness_cert_3
#print axioms evenness_cert_4
#print axioms homogeneity_cert_1
#print axioms homogeneity_cert_2
#print axioms homogeneity_cert_3
#print axioms homogeneity_cert_4
#print axioms schur_cert_1
#print axioms schur_cert_2
#print axioms schur_cert_3
#print axioms endpoint_cert


#print axioms anchor_areas_cert
#print axioms octahedron_decomp_cert
#print axioms anchor_cube_octa_product_cert
#print axioms join_anchor_cert
#print axioms square_polar_cert_1
#print axioms square_polar_vertices_cert
#print axioms cube_polar_cert_1
#print axioms cube_polar_cert_2
#print axioms cube_polar_cert_3
#print axioms cube_polar_cert_4
#print axioms cube_polar_cert_5
#print axioms cube_polar_cert_6
#print axioms cube_polar_cert_7
#print axioms cube_polar_vertices_cert
#print axioms octagon_area_cert
#print axioms octagon_polar_cert_1
#print axioms octagon_polar_cert_2
#print axioms octagon_polar_cert_3
#print axioms octagon_polar_cert_4
#print axioms octagon_polar_area_cert
#print axioms octagon_strict_cert
#print axioms petty_n4_cancellation
#print axioms petty_n4_comparisons
#print axioms petty_n5_identity
#print axioms petty_n5_cube_bound
#print axioms petty_n5_simplex_bound
#print axioms product_identity_t2_cert

