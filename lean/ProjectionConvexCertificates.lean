import Mathlib.Data.Nat.Factorial.Basic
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
num/den pairs); this library lands increments 1–4 — the Hanner recursion core, the
simplex Santaló instances, the projection-body certificates, and the cone-lift
structural core:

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
- Increment 4 certifies the generic algebraic core of the cone-lift checks; the
  sample-based checks (Φ three-way agreement, factorization p = (det X)·q including
  singular X, Schur cross-check, slice identity, evenness, homogeneity at t = 2) remain
  Rust executable checkpoints — Lean certification would need a reducing integer-
  determinant engine (Bareiss up to 16×16) plus an LCG mirror; future strengthening.

Deferred increments (recorded in the audit doc):
- Cone-lift sample-based checks (Φ agreement, factorization, Schur, slice/homogeneity)
  — need a reducing Bareiss engine port; Rust executable checkpoints stand meanwhile.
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
