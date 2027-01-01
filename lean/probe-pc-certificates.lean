import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic

/-! # Probe — ProjectionConvexCertificates increment 1: Hanner recursion core

Mirrors `src/projection_convex/mahler.rs` (family 087 checkpoints): the Hanner-body
recursion from paper 01 and its two closure identities. The station's executable
checkpoint enumerates every Hanner tree of dimension ≤ 5 and checks P = 4^d/d! by
exact rational arithmetic; this probe proves the same identity structurally for ALL
trees (induction), which subsumes the enumeration. -/

open Nat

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
