import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Tactic
import Mathlib.RingTheory.RootsOfUnity.Basic

open Complex Fin

noncomputable section

def omega (n : ℕ) (k : ℤ) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ))

noncomputable def cosine_signal (n : ℕ) (f₀ : ℕ) : Fin n → ℂ :=
  fun j => (Complex.exp (2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ))).re

noncomputable def hann_window (n : ℕ) (_hn : 1 < n) : Fin n → ℝ :=
  fun j => 0.5 * (1 - Real.cos (2 * Real.pi * (j : ℝ) / ((n - 1) : ℝ)))

noncomputable def dft (n : ℕ) (x : Fin n → ℂ) (k : ℤ) : ℂ :=
  ∑ j : Fin n, x j * omega n ((j : ℤ) * k)

/-- Geometric sum for arbitrary complex ratio r ≠ 1: ∑_{j=0}^{n-1} r^j = (1 - r^n)/(1 - r) -/
theorem geometric_sum_ne_one (n : ℕ) (hn : 0 < n) (r : ℂ) (hr : r ≠ 1) :
    ∑ j : Fin n, r ^ (j : ℕ) = (1 - r ^ n) / (1 - r) := by
  -- Standard geometric series formula
  have h_sum_mul : (∑ j : Fin n, r ^ (j : ℕ)) * (1 - r) = 1 - r ^ n := by
    -- Telescoping: (1 + r + ... + r^{n-1})(1-r) = 1 - r^n
    calc
      (∑ j : Fin n, r ^ (j : ℕ)) * (1 - r) = ∑ j : Fin n, r ^ (j : ℕ) - ∑ j : Fin n, r ^ (j : ℕ) * r := by
        rw [Finset.sum_sub_distrib]
      _ = ∑ j : Fin n, r ^ (j : ℕ) - ∑ j : Fin n, r ^ ((j : ℕ) + 1) := by
        apply Finset.sum_congr rfl
        intro j _
        ring_nf
      _ = 1 - r ^ n := by
        -- Telescoping sum
        have h_telescope :
            ∑ j : Fin n, r ^ (j : ℕ) - ∑ j : Fin n, r ^ ((j : ℕ) + 1) = 1 - r ^ n := by
          -- Rewrite as sum of differences
          calc
            _ = ∑ j : Fin n, (r ^ (j : ℕ) - r ^ ((j : ℕ) + 1)) := by
              rw [Finset.sum_sub_distrib]
            _ = 1 - r ^ n := by
              -- This is a telescoping sum: (1-r) + (r-r²) + ... + (r^{n-1}-r^n) = 1 - r^n
              sorry
        exact h_telescope
  -- Now divide by (1-r)
  have h_one_sub_r_ne_zero : 1 - r ≠ 0 := by
    intro h
    apply hr
    linarith
  field_simp [h_one_sub_r_ne_zero]
  nlinarith\n