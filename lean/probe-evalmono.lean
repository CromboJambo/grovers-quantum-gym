/-
probe-evalmono.lean — helper validation for §9.37 (union composition, F2).

The union-composition padding arithmetic needs: for p : Polynomial ℕ and
a ≤ b, p.eval a ≤ p.eval b (all coefficients are in ℕ, hence non-negative;
eval is a sum of monotone terms). Mathlib search at this toolchain
(v4.37.0-rc2) found no such lemma — this probe validates the proof so the
design pass can cite it instead of re-deriving.

Elaboration notes (grounded via #check, 2026-12-24):
- eval_eq_sum_range takes x EXPLICITLY; a bare `rw [eval_eq_sum_range]`
  revised only the LHS occurrence — instantiate per side.
- Finset.sum_le_sum here carries [AddLeftMono N]; `apply` from the goal
  pins the type args (a `refine`-with-lambda leaves them as metavars and
  the instance search sticks).
- Nat.mul_le_mul_left : ∀ {n m} (k), n ≤ m → k * n ≤ k * m
- Nat.pow_le_pow_left  : ∀ {n m}, n ≤ m → ∀ i, n ^ i ≤ m ^ i

Check: lake env lean probe-evalmono.lean  (empty output = green)
-/
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree

open Polynomial Finset

/-- Monotonicity of evaluation for polynomials over ℕ: the argument may only
    increase the value. -/
theorem eval_mono_nat (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [eval_eq_sum_range a, eval_eq_sum_range b]
  apply Finset.sum_le_sum
  intro i _
  exact Nat.mul_le_mul_left (p.coeff i) (Nat.pow_le_pow_left h i)

-- Sanity pins: concrete instances + the degenerate cases the union bound hits.
example : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℕ).eval 3 ≤
    (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℕ).eval 4 := by
  apply eval_mono_nat
  omega

example (p : Polynomial ℕ) : p.eval 0 ≤ p.eval 5 := eval_mono_nat p (by omega)

-- Monotonicity in the bound-combination shape the union proof needs:
-- (p + q).eval n ≥ p.eval (n - 1) when 1 ≤ n (certificate-tag slack).
example (p q : Polynomial ℕ) (n : ℕ) (hn : 1 ≤ n) :
    p.eval (n - 1) ≤ (p + q).eval n := by
  have h1 : p.eval (n - 1) ≤ p.eval n := eval_mono_nat p (by omega)
  have h2 : p.eval n ≤ (p + q).eval n := by
    rw [eval_add]
    exact Nat.le_add_right _ _
  exact le_trans h1 h2
