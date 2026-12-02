import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential.Complex
import Mathlib.Tactic

open Complex Real

noncomputable section

/-- Test: can we relate Real.cos to Complex.exp? -/
theorem test_cos_exp (x : ℝ) :
    (Real.cos x : ℂ) = 0.5 * exp (I * x) + 0.5 * exp (-I * x) := by
  -- Try using Complex.cos
  have h1 : (Real.cos x : ℂ) = cos (x : ℂ) := by norm_cast
  rw [h1, Complex.cos]
  ring_nf

end
