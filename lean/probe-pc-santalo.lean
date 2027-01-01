import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic

open BigOperators

/-! # Probe — ProjectionConvexCertificates increment 2: simplex Santaló instances

Mirrors `mahler.rs::simplex_santalo` (paper 02, family 087 checkpoint): the standard
simplex Δ_n = conv(0, e₁..e_n) at its centroid c = 𝟙/(n+1), shifted body Δ' = Δ − c
with vertices vᵢ = uᵢ/(n+1) where u₀ = −𝟙 and uᵢ = (n+1)eᵢ − 𝟙. The polar
Δ'° = {x : ⟨uᵢ,x⟩ ≤ n+1} has its vertices from drop-one-constraint exact Cramer
solves; the station checks all candidates feasible and |Δ'|·|Δ'°| = (n+1)^(n+1)/(n!)²
for n = 2..5 by exact rational arithmetic.

The Σuᵢ = 0 identity makes every dropped-constraint candidate feasible uniformly:
⟨u_drop, y⟩ = −n(n+1) < n+1 (certified per-n below, and structurally by
`santalo_feasibility_identity`). The edge determinant is ±(n+1)^(n+1), which is
exactly why the product hits the bound. -/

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
