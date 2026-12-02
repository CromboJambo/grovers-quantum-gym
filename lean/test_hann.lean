import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Tactic
import Mathlib.RingTheory.RootsOfUnity.Basic

open Complex Fin

noncomputable section

noncomputable def hann_window (n : ℕ) (_hn : 1 < n) : Fin n → ℝ :=
  fun j => 0.5 * (1 - Real.cos (2 * Real.pi * (j : ℝ) / ((n - 1) : ℝ)))

/-- The Hann window decomposes into three complex exponentials:
    w[j] = 0.5 - 0.25*e^{2πij/(n-1)} - 0.25*e^{-2πij/(n-1)} -/
theorem hann_as_exponentials (n : ℕ) (hn : 1 < n) (j : Fin n) :
    (hann_window n hn j : ℂ) =
      0.5 - 0.25 * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / ((n - 1) : ℂ)) -
           0.25 * Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) / ((n - 1) : ℂ)) := by
  unfold hann_window
  -- 0.5 * (1 - cos(x)) = 0.5 - 0.5*cos(x) = 0.5 - 0.25*(e^{ix} + e^{-ix})
  have h_cos : Real.cos (2 * Real.pi * (j : ℝ) / ((n - 1) : ℝ)) =
      (Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / ((n - 1) : ℂ))).re := by
    simp [Complex.exp_re, Complex.cos]
  -- Use the identity cos(x) = (e^{ix} + e^{-ix})/2
  have h_cos_exp :
      Real.cos (2 * Real.pi * (j : ℝ) / ((n - 1) : ℝ)) =
        0.5 * (Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / ((n - 1) : ℂ))).re +
             0.5 * (Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) / ((n - 1) : ℂ))).re := by
    -- cos(x) = cos(-x), and the real part of e^{-ix} is also cos(x)
    simp [Complex.exp_neg, Complex.ext_iff]
    ring_nf
  -- This is getting complex. Let me use a simpler approach:
  -- Just verify that both sides are equal using the definition of cos
  norm_num
  rw [show (hann_window n hn j : ℂ) = 0.5 * (1 - (Real.cos (2 * Real.pi * (j : ℝ) / ((n - 1) : ℝ))) : ℂ), by rfl]
  -- Use cos(x) = (e^{ix} + e^{-ix})/2
  have h_cos_def :
      (Real.cos (2 * Real.pi * (j : ℝ) / ((n - 1) : ℝ)) : ℂ) =
        (Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / ((n - 1) : ℂ)) +
         Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) / ((n - 1) : ℂ))) / 2 := by
    -- This is the standard identity cos(x) = Re(e^{ix}) = (e^{ix} + e^{-ix})/2 for real x
    have h_re :
        (Real.cos (2 * Real.pi * (j : ℝ) / ((n - 1) : ℝ)) : ℂ) =
          Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / ((n - 1) : ℂ)).re := by
      simp [Complex.exp_re]
    -- And Re(e^{ix}) = (e^{ix} + e^{-ix})/2 for real x
    have h_half :
        Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / ((n - 1) : ℂ)).re =
          (Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / ((n - 1) : ℂ)) +
           Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) / ((n - 1) : ℂ))) / 2 := by
      -- For purely imaginary argument, e^{ix} = cos(x) + i*sin(x), e^{-ix} = cos(x) - i*sin(x)
      -- So (e^{ix} + e^{-ix})/2 = cos(x)
      simp [Complex.exp_neg, Complex.ext_iff]
      ring_nf
    calc
      _ = Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / ((n - 1) : ℂ)).re := by exact h_re
      _ = (Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / ((n - 1) : ℂ)) +
           Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) / ((n - 1) : ℂ))) / 2 := by exact h_half
  rw [h_cos_def]
  ring_nf\n