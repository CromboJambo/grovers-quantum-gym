import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Tactic

open Complex Fin

noncomputable def omega (n : ℕ) (k : ℤ) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ))

noncomputable def cosine_signal (n : ℕ) (f₀ : ℕ) : Fin n → ℂ :=
  fun j => (Complex.exp (2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ))).re

noncomputable def hann_window (n : ℕ) (_hn : 1 < n) : Fin n → ℝ :=
  fun j => 0.5 * (1 - Real.cos (2 * Real.pi * (j : ℝ) / ((n - 1) : ℝ)))

theorem cosine_as_exponentials (n : ℕ) (_hn : 0 < n) (f₀ : ℕ) (j : Fin n) :
    (cosine_signal n f₀ j : ℂ) =
      (Complex.exp (2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ)) +
       Complex.exp (-2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ))) / 2 := by
  unfold cosine_signal
  have h_cos : (Real.cos (2 * Real.pi * (f₀ : ℝ) * (j : ℝ) / (n : ℝ)) : ℂ) =
      0.5 * Complex.exp (Complex.I * (2 * Real.pi * (f₀ : ℝ) * (j : ℝ) / (n : ℝ))) +
      0.5 * Complex.exp (-Complex.I * (2 * Real.pi * (f₀ : ℝ) * (j : ℝ) / (n : ℝ))) := by
    have h1 : (Real.cos (2 * Real.pi * (f₀ : ℝ) * (j : ℝ) / (n : ℝ)) : ℂ) =
        Complex.cos ((2 * Real.pi * (f₀ : ℝ) * (j : ℝ) / (n : ℝ)) : ℂ) := by norm_cast
    rw [h1, Complex.cos]
    ring_nf
  simp [h_cos]
  ring_nf

theorem hann_as_exponentials (n : ℕ) (hn : 1 < n) (j : Fin n) :
    (hann_window n hn j : ℂ) =
      0.5 - 0.25 * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / ((n - 1) : ℂ)) -
      0.25 * Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) / ((n - 1) : ℂ)) := by
  unfold hann_window
  have h_cos : (Real.cos (2 * Real.pi * (j : ℝ) / ((n - 1) : ℝ)) : ℂ) =
      0.5 * Complex.exp (Complex.I * (2 * Real.pi * (j : ℝ) / ((n - 1) : ℝ))) +
      0.5 * Complex.exp (-Complex.I * (2 * Real.pi * (j : ℝ) / ((n - 1) : ℝ))) := by
    have h1 : (Real.cos (2 * Real.pi * (j : ℝ) / ((n - 1) : ℝ)) : ℂ) =
        Complex.cos ((2 * Real.pi * (j : ℝ) / ((n - 1) : ℝ)) : ℂ) := by norm_cast
    rw [h1, Complex.cos]
    ring_nf
  simp [h_cos]
  ring_nf

lemma exp_arg_carrier1_eq (n : ℕ) (f₀ k : ℕ) (j : Fin n) :
    2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ) -
      2 * Real.pi * Complex.I * ((k : ℂ) * (j : ℂ)) / (n : ℂ) =
    -(2 * Real.pi * Complex.I * (((k : ℂ) - (f₀ : ℂ)) * (j : ℂ)) / (n : ℂ)) := by
  field_simp
  ring_nf

lemma exp_arg_carrier2_eq (n : ℕ) (f₀ k : ℕ) (j : Fin n) :
    -(2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ)) -
      2 * Real.pi * Complex.I * ((k : ℂ) * (j : ℂ)) / (n : ℂ) =
    -(2 * Real.pi * Complex.I * (((k : ℂ) + (f₀ : ℂ)) * (j : ℂ)) / (n : ℂ)) := by
  field_simp
  ring_nf

lemma exp_arg_sideband1_eq (n : ℕ) (f₀ k : ℕ) (j : Fin n) :
    2 * Real.pi * Complex.I * (j : ℂ) / ((n - 1) : ℂ) +
      2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ) -
      2 * Real.pi * Complex.I * ((k : ℂ) * (j : ℂ)) / (n : ℂ) =
    -(2 * Real.pi * Complex.I * (((k : ℂ) - (f₀ : ℂ)) * (j : ℂ)) / (n : ℂ)) +
      2 * Real.pi * Complex.I * ((j : ℂ) / ((n - 1) : ℂ)) := by
  field_simp
  ring_nf

lemma exp_arg_sideband2_eq (n : ℕ) (f₀ k : ℕ) (j : Fin n) :
    2 * Real.pi * Complex.I * (j : ℂ) / ((n - 1) : ℂ) -
      2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ) -
      2 * Real.pi * Complex.I * ((k : ℂ) * (j : ℂ)) / (n : ℂ) =
    -(2 * Real.pi * Complex.I * (((k : ℂ) + (f₀ : ℂ)) * (j : ℂ)) / (n : ℂ)) +
      2 * Real.pi * Complex.I * ((j : ℂ) / ((n - 1) : ℂ)) := by
  field_simp
  ring_nf

lemma exp_arg_sideband3_eq (n : ℕ) (f₀ k : ℕ) (j : Fin n) :
    -(2 * Real.pi * Complex.I * (j : ℂ) / ((n - 1) : ℂ)) +
      2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ) -
      2 * Real.pi * Complex.I * ((k : ℂ) * (j : ℂ)) / (n : ℂ) =
    -(2 * Real.pi * Complex.I * (((k : ℂ) - (f₀ : ℂ)) * (j : ℂ)) / (n : ℂ)) -
      2 * Real.pi * Complex.I * ((j : ℂ) / ((n - 1) : ℂ)) := by
  field_simp
  ring_nf

lemma exp_arg_sideband4_eq (n : ℕ) (f₀ k : ℕ) (j : Fin n) :
    -(2 * Real.pi * Complex.I * (j : ℂ) / ((n - 1) : ℂ)) -
      2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ) -
      2 * Real.pi * Complex.I * ((k : ℂ) * (j : ℂ)) / (n : ℂ) =
    -(2 * Real.pi * Complex.I * (((k : ℂ) + (f₀ : ℂ)) * (j : ℂ)) / (n : ℂ)) -
      2 * Real.pi * Complex.I * ((j : ℂ) / ((n - 1) : ℂ)) := by
  field_simp
  ring_nf

theorem integrand_expansion_test (n : ℕ) (hn : 1 < n) (f₀ k : ℕ) (j : Fin n) :
    let α := 2 * Real.pi / (n : ℝ)
    let β₁ := ((k - (f₀ : ℝ)) * (j : ℝ))
    let β₂ := ((k + (f₀ : ℝ)) * (j : ℝ))
    let δ := (n : ℝ) * (j : ℝ) / ((n - 1) : ℝ)
    (hann_window n hn j : ℂ) *
    (cosine_signal n f₀ j : ℂ) *
    omega n ((j : ℤ) * k) =
      0.25 * Complex.exp (-Complex.I * α * β₁) +
      0.25 * Complex.exp (-Complex.I * α * β₂) -
      0.125 * Complex.exp (-Complex.I * α * (β₁ + δ)) -
      0.125 * Complex.exp (-Complex.I * α * (β₂ + δ)) -
      0.125 * Complex.exp (-Complex.I * α * (β₁ - δ)) -
      0.125 * Complex.exp (-Complex.I * α * (β₂ - δ)) := by
  have h_hann : (hann_window n hn j : ℂ) =
      0.5 - 0.25 * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / ((n - 1) : ℂ)) -
      0.25 * Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) / ((n - 1) : ℂ)) := by
    exact hann_as_exponentials n hn j
  have h_cos : (cosine_signal n f₀ j : ℂ) =
      (Complex.exp (2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ)) +
       Complex.exp (-2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ))) / 2 := by
    exact cosine_as_exponentials n (by omega) f₀ j
  have h_omega : omega n ((j : ℤ) * k) =
       Complex.exp (-2 * Real.pi * Complex.I * ((k : ℂ) * (j : ℂ)) / (n : ℂ)) := by
    unfold omega
    simp [mul_comm]
  rw [h_hann, h_cos, h_omega]
  ring_nf
  simp only [Complex.exp_add]
  -- Try to close with ring_nf after applying bridge lemmas via conv
  conv in Complex.exp (2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ) +
      (-2 * Real.pi * Complex.I * ((k : ℂ) * (j : ℂ)) / (n : ℂ))) {
    arg 1 { rw [exp_arg_carrier1_eq n f₀ k j] }
  }
  ring_nf
