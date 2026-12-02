import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

open Complex Finset Fin

noncomputable section

def omega (n : ℕ) (k : ℤ) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ))

-- Test approach 1: direct field_simp + norm_cast
theorem test_core_eq_v1 (n : ℕ) (hn : 1 < n) (m : ℤ) (j : Fin n) :
    ((m : ℝ) / (n : ℝ)) * (j : ℂ) = (((j : ℤ) * m) : ℂ) / (n : ℂ) := by
  field_simp [ne_of_gt (Nat.lt_trans Nat.zero_lt_one hn)]
  norm_cast
  ring_nf

-- Test approach 2: push_cast first
theorem test_core_eq_v2 (n : ℕ) (hn : 1 < n) (m : ℤ) (j : Fin n) :
    ((m : ℝ) / (n : ℝ)) * (j : ℂ) = (((j : ℤ) * m) : ℂ) / (n : ℂ) := by
  push_cast
  field_simp [ne_of_gt (Nat.lt_trans Nat.zero_lt_one hn)]
  norm_cast

-- Test approach 3: simp with specific lemmas
theorem test_core_eq_v3 (n : ℕ) (hn : 1 < n) (m : ℤ) (j : Fin n) :
    ((m : ℝ) / (n : ℝ)) * (j : ℂ) = (((j : ℤ) * m) : ℂ) / (n : ℂ) := by
  simp [mul_assoc, mul_comm]
  field_simp [ne_of_gt (Nat.lt_trans Nat.zero_lt_one hn)]
  norm_cast

end
