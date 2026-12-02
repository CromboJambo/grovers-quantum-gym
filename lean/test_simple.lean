import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

open Complex

-- For real x: cos(x) as complex = (exp(I*x) + exp(-I*x))/2
theorem cos_as_exp_test (x : ℝ) :
    (Real.cos x : ℂ) = (Complex.exp (Complex.I * x) + Complex.exp (-Complex.I * x)) / 2 := by
  simp [Complex.ext_iff, Complex.exp_re, Complex.exp_im]
  norm_cast