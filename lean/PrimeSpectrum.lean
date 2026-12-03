import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Tactic

open Complex Fin

/-! ## Definitions -/

noncomputable def omega (n : ℕ) (k : ℤ) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ))

noncomputable def dft (n : ℕ) (x : Fin n → ℂ) (k : ℤ) : ℂ :=
  ∑ j : Fin n, x j * omega n ((j : ℤ) * k)

noncomputable def dft_power (n : ℕ) (x : Fin n → ℂ) (k : ℤ) : ℝ :=
  Complex.normSq (dft n x k)

noncomputable def cosine_signal (n : ℕ) (f₀ : ℕ) : Fin n → ℂ :=
  fun j => (Complex.exp (2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ))).re

noncomputable def hann_window (n : ℕ) (_hn : 1 < n) : Fin n → ℝ :=
  fun j => 0.5 * (1 - Real.cos (2 * Real.pi * (j : ℝ) / ((n - 1) : ℝ)))

/-! ## Lemma: star of omega -/

/-- The star (conjugate) of omega n k is omega n (-k). -/
theorem star_omega (n : ℕ) (_hn : 0 < n) (k : ℤ) :
    star (omega n k) = omega n (-k) := by
  unfold omega
  -- For complex z, star(exp z) = exp(star z)
  have h_exp_conj :
      star (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ))) =
        Complex.exp (star (-2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ))) := by
    have h_general : ∀ z : ℂ, star (exp z) = exp (star z) := by
      intro z
      exact (Complex.exp_conj z).symm
    exact h_general (-2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ))
  -- The argument -2πi·k/n is purely imaginary, so its star negates it.
  have h_star_arg :
      star (-2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) =
        2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ) := by
    -- For a purely imaginary number z = a*I, star(z) = -z
    have h_pure_im : (-2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)).re = 0 := by
      simp
    -- For z with re(z) = 0: star(z) = -z
    have h_neg :
        star (-2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) =
          -(-2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) := by
      rw [Complex.ext_iff]
      simp
      field_simp
    -- And -(-z) = z
    have h_simp :
        -(-2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) =
          2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ) := by ring_nf
    calc
      star (-2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) =
          -(-2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) := by exact h_neg
      _ = 2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ) := by exact h_simp
  -- And 2πi·k/n = -2πi·(-k)/n
  have h_neg_k :
      2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ) =
        -2 * Real.pi * Complex.I * (-k : ℂ) / (n : ℂ) := by ring_nf
  calc
    star (omega n k) = star (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ))) := rfl
    _ = Complex.exp (star (-2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ))) := by exact h_exp_conj
    _ = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) := by rw [h_star_arg]
    _ = Complex.exp (-2 * Real.pi * Complex.I * (-k : ℂ) / (n : ℂ)) := by rw [h_neg_k]
    _ = omega n (-k) := by unfold omega; rfl

/-! ## Theorem: DFT conjugate symmetry for real-valued signals -/

/-- For a real-valued signal x, the DFT at k is the conjugate of the DFT at -k. -/
theorem dft_conjugate_symmetry (n : ℕ) (hn : 0 < n) (x : Fin n → ℂ) (k : ℤ)
    (h_real : ∀ j, (x j).im = 0) :
    dft n x k = star (dft n x (-k)) := by
  unfold dft
  calc
    dft n x k = ∑ j : Fin n, x j * omega n ((j : ℤ) * k) := rfl
    _ = ∑ j : Fin n, star (x j * omega n ((j : ℤ) * (-k))) := by
      apply Finset.sum_congr rfl
      intro j _
      have h_x_real : star (x j) = x j := by
        -- If im = 0, then star z = z for complex z
        rw [Complex.ext_iff]
        simp [h_real j]
      have h_star_omega :
          star (omega n ((j : ℤ) * (-k))) = omega n ((j : ℤ) * k) := by
        -- star(omega n m) = omega n (-m), so with m = j*(-k):
        -- star(omega n (-jk)) = omega n (jk)
        rw [star_omega n hn ((j : ℤ) * (-k))]
        ring_nf
      calc
        x j * omega n ((j : ℤ) * k) = star (x j) * omega n ((j : ℤ) * k) := by rw [h_x_real]
        _ = star (x j) * star (omega n ((j : ℤ) * (-k))) := by rw [h_star_omega]
        _ = star (x j * omega n ((j : ℤ) * (-k))) := by
          -- For complex numbers: star(a*b) = star(a)*star(b)
          rw [← star_mul, mul_comm]
    _ = star (∑ j : Fin n, x j * omega n ((j : ℤ) * (-k))) := by
      rw [star_sum]
    _ = star (dft n x (-k)) := by unfold dft; rfl

/-! ## Lemma: Sum of roots of unity -/

/-- Sum of roots of unity: ∑ⱼ ωⁿ(jk) = n if n | k, else 0. -/
theorem omega_sum (n : ℕ) (hn : 0 < n) (k : ℤ) :
    ∑ j : Fin n, omega n ((j : ℤ) * k) = if (n : ℤ) ∣ k then (n : ℂ) else 0 := by
  -- Key fact: omega n ((j:ℤ)*k) = (omega n k)^j for natural j
  have h_ratio : ∀ j : Fin n, omega n ((j : ℤ) * k) = (omega n k) ^ (j : ℕ) := by
    intro j
    unfold omega
    -- Push the integer product cast into ℂ, then use exp (j * z) = exp z ^ j.
    push_cast
    rw [← Complex.exp_natCast_mul (j : ℕ)
        (-2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ))]
    congr 1
    ring
  -- Rewrite sum in terms of geometric series
  have h_sum :
      ∑ j : Fin n, omega n ((j : ℤ) * k) = ∑ j : Fin n, (omega n k) ^ (j : ℕ) := by
    apply Finset.sum_congr rfl
    intro j _
    exact h_ratio j
  split_ifs with h_div
  · -- Case n | k: omega n k = 1, sum of 1s is n
    have h_omega_one : omega n k = 1 := by
      unfold omega
      obtain ⟨m, hm⟩ := h_div
      rw [hm]
      -- Convert the divisible frequency to an integer multiple of 2πi.
      have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
      have hcast : (((n : ℤ) * m : ℤ) : ℂ) = (n : ℂ) * (m : ℂ) := by
        push_cast
        rfl
      rw [hcast]
      have hexp :
          -2 * Real.pi * Complex.I * ((n : ℂ) * (m : ℂ)) / (n : ℂ) =
            (-m) * (2 * Real.pi * Complex.I) := by
        field_simp
      rw [hexp]
      exact Complex.exp_int_mul_two_pi_mul_I (-m)
    calc
      ∑ j : Fin n, omega n ((j : ℤ) * k) = ∑ j : Fin n, (omega n k) ^ (j : ℕ) := by rw [h_sum]
      _ = ∑ j : Fin n, 1 := by apply Finset.sum_congr rfl; intro j _; rw [h_omega_one]; simp
      _ = n := by simp [Finset.sum_const]
      _ = (n : ℂ) := by norm_cast
  · -- Case ¬(n | k): geometric series with ratio r ≠ 1 and r^n = 1 sums to 0
    have h_omega_ne_one : omega n k ≠ 1 := by
      intro h
      unfold omega at h
      -- exp(-2πi·k/n) = 1 iff ∃ m, -2πi·k/n = 2πi·m, which implies n | k
      rw [Complex.exp_eq_one_iff] at h
      obtain ⟨m, hm⟩ := h
      have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
      field_simp [hnC] at hm
      ring_nf at hm
      norm_cast at hm
      -- Now hm is: (n : ℤ) * m = -k, so n | k
      have h_k_div_n : (n : ℤ) ∣ k := by
        use -m
        linarith
      exact h_div h_k_div_n
    have h_pow_n : (omega n k) ^ n = 1 := by
      unfold omega
      rw [← Complex.exp_natCast_mul]
      -- Now goal is: exp(n · (-2πi·k/n)) = 1
      have h_arg : ((n : ℂ) * (-2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ))) = 
                   (-2 * Real.pi * Complex.I * (k : ℂ)) := by
        field_simp [Nat.cast_ne_zero.mpr (ne_of_gt hn)]
      rw [h_arg]
      -- Now goal is: exp(-2πi·k) = 1
      have h_norm : (-2 * Real.pi * Complex.I * (k : ℂ)) = ((-k) : ℂ) * (2 * Real.pi * Complex.I) := by
        ring_nf
      rw [h_norm]
      exact Complex.exp_int_mul_two_pi_mul_I (-k)
    have h_geom_zero : ∑ j : Fin n, (omega n k) ^ (j : ℕ) = 0 := by
      -- For r ≠ 1: (r-1)·∑ⱼ r^j = r^n - 1. With r^n = 1 and r ≠ 1, sum = 0.
      have h_geom_eq : ((omega n k) - 1) * ∑ j ∈ Finset.range n, (omega n k) ^ j =
                        (omega n k) ^ n - 1 := by
        exact mul_geom_sum (omega n k) n
      rw [h_pow_n] at h_geom_eq
      -- Simplify RHS to 0
      have h_rhs : (1 : ℂ) - 1 = 0 := by norm_num
      rw [h_rhs] at h_geom_eq
      -- Now h_geom_eq says: ((omega n k) - 1) * S_range = 0
      have h_conv : ∑ j : Fin n, (omega n k) ^ (j : ℕ) = ∑ j ∈ Finset.range n, (omega n k) ^ j := by
        rw [Finset.sum_fin_eq_sum_range]
        apply Finset.sum_congr rfl
        intro i hi
        simp [Finset.mem_range.mp hi]
      rw [← h_conv] at h_geom_eq
      -- Now we have: ((omega n k) - 1) * S_fin = 0
      have h_cases : (omega n k - 1 = 0) ∨ (∑ j : Fin n, (omega n k) ^ (j : ℕ) = 0) := by
        apply mul_eq_zero.mp at h_geom_eq
        exact h_geom_eq
      cases h_cases with
      | inl h => exact False.elim (h_omega_ne_one (sub_eq_zero.mp h))
      | inr h => exact h
    calc
      ∑ j : Fin n, omega n ((j : ℤ) * k) = ∑ j : Fin n, (omega n k) ^ (j : ℕ) := by rw [h_sum]
      _ = 0 := h_geom_zero
/-! ## Lemma: Cosine as sum of exponentials -/

/-- The cosine signal can be written as the average of two complex exponentials. -/
theorem cosine_as_exponentials (n : ℕ) (_hn : 0 < n) (f₀ : ℕ) (j : Fin n) :
    cosine_signal n f₀ j =
      (Complex.exp (2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ)) +
       Complex.exp (-2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ))) / 2 := by
  simp only [cosine_signal]
  -- Re(z) = (z + star z) / 2 for any complex z
  have h_re_formula :
      (Complex.exp (2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ))).re =
        ((Complex.exp (2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ))) +
          star (Complex.exp (2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ)))) / 2 := by
    -- For any complex z: z.re = (z + star z) / 2
    have h_general : ∀ z : ℂ, ↑(z.re : ℝ) = (z + star z) / 2 := by
      intro z
      rw [Complex.ext_iff]
      simp
    exact h_general (Complex.exp (2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ)))
  -- star(exp(z)) = exp(star z), and for purely imaginary z, star z = -z
  have h_star_exp :
      star (Complex.exp (2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ))) =
        Complex.exp (-2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ)) := by
    have h_general : ∀ z : ℂ, star (exp z) = exp (star z) := by
      intro z
      exact (Complex.exp_conj z).symm
    -- 2πi·f₀·j/n is purely imaginary, so its star negates it
    have h_pure_im :
        (2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ)).re = 0 := by
      simp
    -- For purely imaginary z: star z = -z
    have h_neg :
        star (2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ)) =
          -(2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ)) := by
      rw [Complex.ext_iff]
      simp [h_pure_im]
      ring_nf
    calc
      star (Complex.exp (2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ))) =
          Complex.exp (star (2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ))) := by
        exact h_general (2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ))
      _ = Complex.exp (-(2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ))) := by rw [h_neg]
      _ = Complex.exp (-2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ)) := by ring_nf
  rw [h_re_formula, h_star_exp]

/-! ## Main theorem: DFT of pure cosine -/

/-- The DFT of a pure cosine at its frequency bin has magnitude n/2. -/
theorem dft_cosine_integer_freq (n : ℕ) (hn : 0 < n) (f₀ : ℕ)
    (hf₀_pos : 0 < f₀) (hf₀_lt : 2 * f₀ < n) :
    ‖dft n (cosine_signal n f₀) (f₀ : ℤ)‖ = (n : ℝ) / 2 := by
  -- Strategy:
  -- 1. Expand dft using cosine_as_exponentials
  -- 2. Split into two sums
  -- 3. Apply omega_sum to each
  -- 4. First sum: n | (f₀ - f₀) = 0, so contributes n
  --    Second sum: n ∤ (f₀ + f₀) since 0 < 2f₀ < n, so contributes 0
  -- 5. Result: n/2
  unfold dft
  -- Step 1: Rewrite cosine_signal using exponential form
  have h_expand :
      ∑ j : Fin n, (cosine_signal n f₀ j : ℂ) * omega n ((j : ℤ) * (f₀ : ℤ)) =
        ∑ j : Fin n, 
          ((Complex.exp (2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ)) +
            Complex.exp (-2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ))) / 2) *
          omega n ((j : ℤ) * (f₀ : ℤ)) := by
    apply Finset.sum_congr rfl
    intro j _
    -- Cast cosine_signal to complex and use cosine_as_exponentials
    have h_cos : (cosine_signal n f₀ j : ℂ) = 
        (Complex.exp (2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ)) +
         Complex.exp (-2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ))) / 2 := by
      exact_mod_cast cosine_as_exponentials n hn f₀ j
    rw [h_cos]
  -- Step 2: Split into two sums using linearity
  have h_split :
      ∑ j : Fin n, 
          ((Complex.exp (2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ)) +
            Complex.exp (-2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ))) / 2) *
          omega n ((j : ℤ) * (f₀ : ℤ)) =
        (∑ j : Fin n, 
           Complex.exp (2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ)) *
           omega n ((j : ℤ) * (f₀ : ℤ))) / 2 +
        (∑ j : Fin n, 
           Complex.exp (-2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ)) *
           omega n ((j : ℤ) * (f₀ : ℤ))) / 2 := by
    calc
      _ = ∑ j : Fin n, 
            ((Complex.exp (2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ)) *
              omega n ((j : ℤ) * (f₀ : ℤ))) / 2 +
             (Complex.exp (-2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ)) *
              omega n ((j : ℤ) * (f₀ : ℤ))) / 2) := by
        apply Finset.sum_congr rfl
        intro j _
        ring_nf
      _ = ∑ j : Fin n, 
            (Complex.exp (2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ)) *
             omega n ((j : ℤ) * (f₀ : ℤ))) / 2 +
          ∑ j : Fin n, 
            (Complex.exp (-2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ)) *
             omega n ((j : ℤ) * (f₀ : ℤ))) / 2 := by
        rw [Finset.sum_add_distrib]
      _ = (∑ j : Fin n, 
             Complex.exp (2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ)) *
             omega n ((j : ℤ) * (f₀ : ℤ))) / 2 +
          (∑ j : Fin n, 
             Complex.exp (-2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ)) *
             omega n ((j : ℤ) * (f₀ : ℤ))) / 2 := by
        rw [Finset.sum_div, Finset.sum_div]
  -- Step 3: Simplify first sum using exp identity (heavy arithmetic - sorry)
  have h_first_sum :
      ∑ j : Fin n, 
        Complex.exp (2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ)) *
        omega n ((j : ℤ) * (f₀ : ℤ)) = (n : ℂ) := by
    -- Each term is exp(2πi·f₀·j/n) * exp(-2πi·f₀·j/n) = exp(0) = 1
    -- So the sum is ∑ 1 = n
    have h_each_term : ∀ j : Fin n, 
        Complex.exp (2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ)) *
        omega n ((j : ℤ) * (f₀ : ℤ)) = 1 := by
      intro j
      unfold omega
      rw [← Complex.exp_add]
      push_cast
      field_simp [Nat.cast_ne_zero.mpr (ne_of_gt hn)]
      ring_nf
      simp
    calc
      ∑ j : Fin n, 
          Complex.exp (2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ)) *
          omega n ((j : ℤ) * (f₀ : ℤ)) =
        ∑ j : Fin n, 1 := by apply Finset.sum_congr rfl; intro j _; exact h_each_term j
      _ = (n : ℂ) := by simp [Finset.sum_const, Finset.card_univ]
  -- Step 4: Simplify second sum using omega_sum
  have h_second_sum :
      ∑ j : Fin n, 
        Complex.exp (-2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ)) *
        omega n ((j : ℤ) * (f₀ : ℤ)) = 0 := by
    -- Each term is exp(-2πi·f₀·j/n) * exp(-2πi·f₀·j/n) = exp(-4πi·f₀·j/n)
    -- = omega n ((j:ℤ)*(2*f₀))
    -- So the sum is ∑ omega n ((j:ℤ)*(2*f₀))
    -- Since 0 < 2*f₀ < n, we have n ∤ 2*f₀, so omega_sum gives 0
    have h_each_term : ∀ j : Fin n, 
        Complex.exp (-2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ)) *
        omega n ((j : ℤ) * (f₀ : ℤ)) = omega n ((j : ℤ) * (2 * f₀)) := by
      intro j
      unfold omega
      rw [← Complex.exp_add]
      push_cast
      field_simp [Nat.cast_ne_zero.mpr (ne_of_gt hn)]
      ring_nf
    have h_sum_eq :
        ∑ j : Fin n, 
          Complex.exp (-2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ)) *
          omega n ((j : ℤ) * (f₀ : ℤ)) =
        ∑ j : Fin n, omega n ((j : ℤ) * (2 * f₀)) := by
      apply Finset.sum_congr rfl
      intro j _
      exact h_each_term j
    rw [h_sum_eq]
    -- Apply omega_sum with k = 2*f₀
    have h_not_div : ¬(n : ℤ) ∣ (2 * f₀ : ℤ) := by
      intro h_div
      -- If n | 2*f₀ and n > 0, then either 2*f₀ = 0 or 2*f₀ ≥ n
      -- Since f₀ > 0, we have 2*f₀ > 0, so 2*f₀ ≥ n
      have h_nonneg : 0 ≤ (2 * f₀ : ℤ) := by positivity
      have h_pos : 0 < (n : ℤ) := by exact_mod_cast hn
      have h_ge : (2 * f₀ : ℕ) ≥ n := by
        -- From n | 2*f₀ and 0 < n, we get 2*f₀ = n*k for some k ≥ 1
        obtain ⟨m, hm⟩ := h_div
        have h_m_pos : 0 < m := by
          by_contra h_m_nonpos
          push Not at h_m_nonpos
          -- If m ≤ 0, then 2*f₀ = n*m ≤ 0, but 2*f₀ > 0
          have h_le_zero : (n : ℤ) * m ≤ 0 := by
            nlinarith [h_pos, h_m_nonpos]
          linarith [h_nonneg, hm.symm]
        -- So 2*f₀ = n*m ≥ n*1 = n
        have h_eq : (n : ℤ) * m = (2 * f₀ : ℤ) := by exact_mod_cast hm.symm
        have h_ge_int : (2 * f₀ : ℤ) ≥ (n : ℤ) := by
          nlinarith [h_pos, h_m_pos]
        exact_mod_cast h_ge_int
      -- But we know 2*f₀ < n, contradiction
      linarith [hf₀_lt]
    rw [omega_sum n hn ((2 * f₀) : ℤ)]
    simp [h_not_div]
  -- Step 5: Combine results
  calc
    ‖dft n (cosine_signal n f₀) (f₀ : ℤ)‖ =
        ‖∑ j : Fin n, (cosine_signal n f₀ j : ℂ) * omega n ((j : ℤ) * (f₀ : ℤ))‖ := by rfl
    _ = ‖(∑ j : Fin n, 
             Complex.exp (2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ)) *
             omega n ((j : ℤ) * (f₀ : ℤ))) / 2 +
         (∑ j : Fin n, 
             Complex.exp (-2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ)) *
             omega n ((j : ℤ) * (f₀ : ℤ))) / 2‖ := by rw [h_expand, h_split]
    _ = ‖(n : ℂ) / 2 + 0 / 2‖ := by rw [h_first_sum, h_second_sum]
    _ = ‖(n : ℂ) / 2‖ := by simp
    _ = (n : ℝ) / 2 := by
      -- For real n > 0: ‖(n:ℂ)/2‖ = |n/2| = n/2
      rw [Complex.norm_def]
      simp

/-- The DFT power of a pure cosine at its frequency bin is (n/2)². -/
theorem dft_power_pure_cosine (n : ℕ) (hn : 0 < n) (f₀ : ℕ)
    (hf₀_pos : 0 < f₀) (hf₀_lt : 2 * f₀ < n) :
    dft_power n (cosine_signal n f₀) (f₀ : ℤ) = ((n : ℝ) / 2) ^ 2 := by
  unfold dft_power
  -- From dft_cosine_integer_freq, ‖DFT‖ = n/2.
  have h_mag : ‖dft n (cosine_signal n f₀) (f₀ : ℤ)‖ = (n : ℝ) / 2 :=
    dft_cosine_integer_freq n hn f₀ hf₀_pos hf₀_lt
  -- For complex z: normSq z = ‖z‖²
  have h_normsq :
      Complex.normSq (dft n (cosine_signal n f₀) (f₀ : ℤ)) =
        ‖dft n (cosine_signal n f₀) (f₀ : ℤ)‖ ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
  rw [h_normsq, h_mag]

namespace tests

/-- For n=4, f₀=1: the cosine signal is [1, 0, -1, 0] and DFT at bin 1 has magnitude 2. -/
example : ‖dft 4 (cosine_signal 4 1) 1‖ = 2 := by
  have h_x0 : cosine_signal 4 1 0 = 1 := by
    simp [cosine_signal]
  have h_x1 : cosine_signal 4 1 1 = 0 := by
    have h_re : (Complex.exp (2 * Real.pi * Complex.I * (1 : ℂ) * (1 : ℂ) / (4 : ℂ))).re = 0 := by
      rw [Complex.exp_re]
      norm_num
      ring_nf
      convert Real.cos_pi_div_two using 1; ring_nf
    simp only [cosine_signal]
    exact_mod_cast h_re
  have h_x2 : cosine_signal 4 1 2 = -1 := by
    have h_re : (Complex.exp (2 * Real.pi * Complex.I * (1 : ℂ) * (2 : ℂ) / (4 : ℂ))).re = -1 := by
      rw [Complex.exp_re]
      norm_num
      ring_nf
      rw [Real.cos_pi]
    simp only [cosine_signal]
    exact_mod_cast h_re
  have h_x3 : cosine_signal 4 1 3 = 0 := by
    have h_re : (Complex.exp (2 * Real.pi * Complex.I * (1 : ℂ) * (3 : ℂ) / (4 : ℂ))).re = 0 := by
      rw [Complex.exp_re]
      norm_num
      ring_nf
      rw [show Real.pi * (3 / 2 : ℝ) = Real.pi / 2 + Real.pi by ring,
        Real.cos_add_pi, Real.cos_pi_div_two]
      norm_num
    simp only [cosine_signal]
    exact_mod_cast h_re
  have h_omega0 : omega 4 0 = 1 := by simp [omega]
  have h_omega2 : omega 4 2 = -1 := by
    unfold omega
    convert Complex.exp_neg_pi_mul_I using 1; push_cast; ring_nf
  simp [dft, Fin.sum_univ_succ, h_x0, h_x1, h_x2, h_x3, h_omega0, h_omega2]
  norm_num

end tests

/-! ## All-bins characterization -/

/-- The DFT of a pure cosine is supported exactly at the frequency bins congruent to ±f₀ mod n.
    At each such bin, the magnitude is n/2, except when f₀ ≡ -f₀ (mod n) (DC or Nyquist),
    where the two peaks coincide and the magnitude is n. -/
theorem dft_cosine_all_bins (n : ℕ) (hn : 0 < n) (f₀ : ℕ) (k : ℤ) :
    ‖dft n (cosine_signal n f₀) k‖ =
      (if (n : ℤ) ∣ (k - ↑f₀) then (n : ℝ) / 2 else 0) +
      (if (n : ℤ) ∣ (k + ↑f₀) then (n : ℝ) / 2 else 0) := by
  -- Strategy: expand cosine as exponentials, split into two sums,
  -- apply omega_sum to each.
  unfold dft
  -- Step 1: Rewrite cosine_signal using exponential form
  have h_expand :
      ∑ j : Fin n, (cosine_signal n f₀ j : ℂ) * omega n ((j : ℤ) * k) =
        ∑ j : Fin n,
          ((Complex.exp (2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ)) +
            Complex.exp (-2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ))) / 2) *
          omega n ((j : ℤ) * k) := by
    apply Finset.sum_congr rfl
    intro j _
    have h_cos : (cosine_signal n f₀ j : ℂ) =
        (Complex.exp (2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ)) +
         Complex.exp (-2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ))) / 2 := by
      exact_mod_cast cosine_as_exponentials n hn f₀ j
    rw [h_cos]
  -- Step 2: Split into two sums using linearity
  have h_split :
      ∑ j : Fin n,
          ((Complex.exp (2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ)) +
            Complex.exp (-2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ))) / 2) *
          omega n ((j : ℤ) * k) =
        (∑ j : Fin n,
           Complex.exp (2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ)) *
           omega n ((j : ℤ) * k)) / 2 +
        (∑ j : Fin n,
           Complex.exp (-2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ)) *
           omega n ((j : ℤ) * k)) / 2 := by
    calc
      _ = ∑ j : Fin n,
            ((Complex.exp (2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ)) *
              omega n ((j : ℤ) * k)) / 2 +
             (Complex.exp (-2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ)) *
              omega n ((j : ℤ) * k)) / 2) := by
        apply Finset.sum_congr rfl
        intro j _
        ring_nf
      _ = ∑ j : Fin n,
            (Complex.exp (2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ)) *
             omega n ((j : ℤ) * k)) / 2 +
          ∑ j : Fin n,
            (Complex.exp (-2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ)) *
             omega n ((j : ℤ) * k)) / 2 := by
        rw [Finset.sum_add_distrib]
      _ = (∑ j : Fin n,
             Complex.exp (2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ)) *
             omega n ((j : ℤ) * k)) / 2 +
          (∑ j : Fin n,
             Complex.exp (-2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ)) *
             omega n ((j : ℤ) * k)) / 2 := by
        rw [Finset.sum_div, Finset.sum_div]
  -- Step 3: First sum reduces to omega_sum with frequency (k - f₀)
  have h_first :
      ∑ j : Fin n,
        Complex.exp (2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ)) *
        omega n ((j : ℤ) * k) =
        ∑ j : Fin n, omega n ((j : ℤ) * (k - ↑f₀)) := by
    apply Finset.sum_congr rfl
    intro j _
    -- Show: exp(2πi·f₀·j/n) · exp(-2πi·k·j/n) = exp(-2πi·(k-f₀)·j/n)
    unfold omega
    rw [← Complex.exp_add]
    push_cast
    field_simp [Nat.cast_ne_zero.mpr (ne_of_gt hn)]
    ring_nf
  -- Step 4: Second sum reduces to omega_sum with frequency (k + f₀)
  have h_second :
      ∑ j : Fin n,
        Complex.exp (-2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ)) *
        omega n ((j : ℤ) * k) =
        ∑ j : Fin n, omega n ((j : ℤ) * (k + ↑f₀)) := by
    apply Finset.sum_congr rfl
    intro j _
    -- Show: exp(-2πi·f₀·j/n) · exp(-2πi·k·j/n) = exp(-2πi·(k+f₀)·j/n)
    unfold omega
    rw [← Complex.exp_add]
    push_cast
    field_simp [Nat.cast_ne_zero.mpr (ne_of_gt hn)]
    ring_nf
  -- Step 5: Apply omega_sum to both sums
  have h_first_omega :
      ∑ j : Fin n, omega n ((j : ℤ) * (k - ↑f₀)) =
        if (n : ℤ) ∣ (k - ↑f₀) then (n : ℂ) else 0 := by
    apply omega_sum n hn
  have h_second_omega :
      ∑ j : Fin n, omega n ((j : ℤ) * (k + ↑f₀)) =
        if (n : ℤ) ∣ (k + ↑f₀) then (n : ℂ) else 0 := by
    apply omega_sum n hn
  -- Step 6: Combine results
  calc
    ‖dft n (cosine_signal n f₀) k‖ =
        ‖∑ j : Fin n, (cosine_signal n f₀ j : ℂ) * omega n ((j : ℤ) * k)‖ := by rfl
    _ = ‖(∑ j : Fin n,
            Complex.exp (2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ)) *
            omega n ((j : ℤ) * k)) / 2 +
        (∑ j : Fin n,
            Complex.exp (-2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ)) *
            omega n ((j : ℤ) * k)) / 2‖ := by
      rw [h_expand, h_split]
    _ = ‖(∑ j : Fin n, omega n ((j : ℤ) * (k - ↑f₀))) / 2 +
        (∑ j : Fin n, omega n ((j : ℤ) * (k + ↑f₀))) / 2‖ := by
      rw [h_first, h_second]
    _ = ‖(if (n : ℤ) ∣ (k - ↑f₀) then (n : ℂ) else 0) / 2 +
        (if (n : ℤ) ∣ (k + ↑f₀) then (n : ℂ) else 0) / 2‖ := by
      rw [h_first_omega, h_second_omega]
    _ = (if (n : ℤ) ∣ (k - ↑f₀) then (n : ℝ) / 2 else 0) +
        (if (n : ℤ) ∣ (k + ↑f₀) then (n : ℝ) / 2 else 0) := by
      -- Handle the four cases of the two if-statements
      split_ifs with h1 h2
      · -- Both true: ‖(n/2) + (n/2)‖ = n
        norm_num
      · -- First true, second false: ‖(n/2) + 0‖ = n/2
        norm_num
      · -- First false, second true: ‖0 + (n/2)‖ = n/2
        norm_num
      · -- Both false: ‖0 + 0‖ = 0
        simp


/-- Euler's formula for real cosine: cos(x) = (e^{ix} + e^{-ix})/2 -/
theorem cos_as_exponentials (x : ℝ) :
    (Real.cos x : ℂ) = 0.5 * Complex.exp (Complex.I * x) + 0.5 * Complex.exp (-Complex.I * x) := by
  have h1 : (Real.cos x : ℂ) = Complex.cos (x : ℂ) := by norm_cast
  rw [h1, Complex.cos]
  ring_nf

/-- Test: Hann window as exponentials using the identity above -/
theorem test_hann_exp_form (n : ℕ) (hn : 1 < n) (j : Fin n) :
    0.5 * (1 - (Real.cos (2 * Real.pi * (j : ℝ) / ((n - 1) : ℝ))) : ℂ) =
      0.5 - 0.25 * Complex.exp (Complex.I * (2 * Real.pi * (j : ℝ) / ((n - 1) : ℝ))) -
            0.25 * Complex.exp (-Complex.I * (2 * Real.pi * (j : ℝ) / ((n - 1) : ℝ))) := by
  have h1 : (Real.cos (2 * Real.pi * (j : ℝ) / ((n - 1) : ℝ)) : ℂ) =
      Complex.cos ((2 * Real.pi * (j : ℝ) / ((n - 1) : ℝ)) : ℂ) := by norm_cast
  rw [h1, Complex.cos]
  ring_nf




/-- Test: cosine signal as exponentials -/
theorem test_cosine_exp_form (n : ℕ) (hn : 0 < n) (f₀ : ℕ) (j : Fin n) :
    (Real.cos (2 * Real.pi * (f₀ : ℝ) * (j : ℝ) / (n : ℝ)) : ℂ) =
      0.5 * Complex.exp (Complex.I * (2 * Real.pi * (f₀ : ℝ) * (j : ℝ) / (n : ℝ))) +
            0.5 * Complex.exp (-Complex.I * (2 * Real.pi * (f₀ : ℝ) * (j : ℝ) / (n : ℝ))) := by
  have h1 : (Real.cos (2 * Real.pi * (f₀ : ℝ) * (j : ℝ) / (n : ℝ)) : ℂ) =
      Complex.cos ((2 * Real.pi * (f₀ : ℝ) * (j : ℝ) / (n : ℝ)) : ℂ) := by norm_cast
  rw [h1, Complex.cos]
  ring_nf

/-- Geometric sum for complex exponential -/
noncomputable def geometric_sum (n : ℕ) (β : ℝ) : ℂ :=
  ∑ j : Fin n, Complex.exp (-2 * Real.pi * Complex.I * β * (j : ℂ))


/-- Generalized geometric sum with exponential envelope e^(σj).
Each sample contributes q^j where q = exp(σ - 2πiβ).
When σ = 0, this reduces to geometric_sum n β.
Negative σ gives compressive (decaying) oscillators; positive σ gives expansive (growing). -/
noncomputable def env_geometric_sum (n : ℕ) (σ : ℝ) (β : ℝ) : ℂ :=
  ∑ j : Fin n, Complex.exp ((σ - 2 * Real.pi * Complex.I * β) * (j : ℂ))

/-- Zero-rate reduction: σ = 0 recovers the standard geometric sum. -/
theorem env_geometric_sum_zero_rate (n : ℕ) (β : ℝ) :
    env_geometric_sum n 0 β = geometric_sum n β := by
  unfold env_geometric_sum geometric_sum
  apply Finset.sum_congr rfl
  intro j _
  -- Show: exp((0 - 2πiβ)*j) = exp(-2πiβ*j)
  have h_arg : ((0 - 2 * Real.pi * Complex.I * β : ℂ) * (j : ℂ)) = (-2 * Real.pi * Complex.I * β * (j : ℂ)) := by
    ring_nf
  rw [h_arg]

/-- Envelope-real scalar identity: Real.exp(σj) as a complex number equals Complex.exp(σj). -/
theorem real_exp_as_complex_exp (σ : ℝ) (x : ℝ) :
    (Real.exp (σ * x) : ℂ) = Complex.exp ((σ * x) : ℂ) := by
  -- This is the canonical embedding of reals into complexes for exp
  norm_cast

/-- Envelope combination: multiplying a complex exponential by the real envelope
combines into a single complex exponential with shifted argument. -/
theorem env_combine_exp (σ : ℝ) (j : Fin n) (z : ℂ) :
    (Real.exp (σ * (j : ℝ)) : ℂ) * Complex.exp z =
      Complex.exp ((σ * (j : ℝ)) + z) := by
  -- Real.exp(x) as complex = Complex.exp(x), then use exp_add
  have h1 : (Real.exp (σ * (j : ℝ)) : ℂ) = Complex.exp ((σ * (j : ℝ)) : ℂ) := by
    norm_cast
  rw [h1]
  exact Complex.exp_add ((σ * (j : ℝ)) : ℂ) z

/-- Generalized integrand expansion with exponential envelope e^(σj).
Each of the six frequency components receives the same growth/decay factor. -/
theorem integrand_expansion_env (n : ℕ) (hn : 1 < n) (f₀ k : ℕ) (σ : ℝ) (j : Fin n) :
    let α := 2 * Real.pi / (n : ℝ)
    let β₁ := ((k - (f₀ : ℝ)) * (j : ℝ))
    let β₂ := ((k + (f₀ : ℝ)) * (j : ℝ))
    let δ := (n : ℝ) * (j : ℝ) / ((n - 1) : ℝ)
    Real.exp (σ * (j : ℝ)) * 
    (hann_window n hn j : ℂ) *
    (cosine_signal n f₀ j : ℂ) *
    omega n ((j : ℤ) * k) =
      0.25 * Complex.exp (σ * (j : ℝ) - Complex.I * α * β₁) +
      0.25 * Complex.exp (σ * (j : ℝ) - Complex.I * α * β₂) -
      0.125 * Complex.exp (σ * (j : ℝ) - Complex.I * α * (β₁ + δ)) -
      0.125 * Complex.exp (σ * (j : ℝ) - Complex.I * α * (β₂ + δ)) -
      0.125 * Complex.exp (σ * (j : ℝ) - Complex.I * α * (β₁ - δ)) -
      0.125 * Complex.exp (σ * (j : ℝ) - Complex.I * α * (β₂ - δ)) := by
  -- Start from the existing integrand_expansion
  have h_base : 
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
    exact integrand_expansion n hn f₀ k j
  -- Multiply both sides by Real.exp(σ*j) and combine with each exponential
  let α := 2 * Real.pi / (n : ℝ)
  let β₁ := ((k - (f₀ : ℝ)) * (j : ℝ))
  let β₂ := ((k + (f₀ : ℝ)) * (j : ℝ))
  let δ := (n : ℝ) * (j : ℝ) / ((n - 1) : ℝ)
  have h_env1 : (Real.exp (σ * (j : ℝ)) : ℂ) * Complex.exp (-Complex.I * α * β₁) =
      Complex.exp (σ * (j : ℝ) - Complex.I * α * β₁) := by
    exact env_combine_exp σ j (-Complex.I * α * β₁)
  have h_env2 : (Real.exp (σ * (j : ℝ)) : ℂ) * Complex.exp (-Complex.I * α * β₂) =
      Complex.exp (σ * (j : ℝ) - Complex.I * α * β₂) := by
    exact env_combine_exp σ j (-Complex.I * α * β₂)
  have h_env3 : (Real.exp (σ * (j : ℝ)) : ℂ) * Complex.exp (-Complex.I * α * (β₁ + δ)) =
      Complex.exp (σ * (j : ℝ) - Complex.I * α * (β₁ + δ)) := by
    exact env_combine_exp σ j (-Complex.I * α * (β₁ + δ))
  have h_env4 : (Real.exp (σ * (j : ℝ)) : ℂ) * Complex.exp (-Complex.I * α * (β₂ + δ)) =
      Complex.exp (σ * (j : ℝ) - Complex.I * α * (β₂ + δ)) := by
    exact env_combine_exp σ j (-Complex.I * α * (β₂ + δ))
  have h_env5 : (Real.exp (σ * (j : ℝ)) : ℂ) * Complex.exp (-Complex.I * α * (β₁ - δ)) =
      Complex.exp (σ * (j : ℝ) - Complex.I * α * (β₁ - δ)) := by
    exact env_combine_exp σ j (-Complex.I * α * (β₁ - δ))
  have h_env6 : (Real.exp (σ * (j : ℝ)) : ℂ) * Complex.exp (-Complex.I * α * (β₂ - δ)) =
      Complex.exp (σ * (j : ℝ) - Complex.I * α * (β₂ - δ)) := by
    exact env_combine_exp σ j (-Complex.I * α * (β₂ - δ))
  -- Now combine: multiply the base expansion by the envelope
  calc
    Real.exp (σ * (j : ℝ)) * 
      (hann_window n hn j : ℂ) *
      (cosine_signal n f₀ j : ℂ) *
      omega n ((j : ℤ) * k) =
      (Real.exp (σ * (j : ℝ)) : ℂ) * 
        ((hann_window n hn j : ℂ) * (cosine_signal n f₀ j : ℂ) * omega n ((j : ℤ) * k)) := by
      norm_cast
      ring_nf
    _ = (Real.exp (σ * (j : ℝ)) : ℂ) * 
        (0.25 * Complex.exp (-Complex.I * α * β₁) +
         0.25 * Complex.exp (-Complex.I * α * β₂) -
         0.125 * Complex.exp (-Complex.I * α * (β₁ + δ)) -
         0.125 * Complex.exp (-Complex.I * α * (β₂ + δ)) -
         0.125 * Complex.exp (-Complex.I * α * (β₁ - δ)) -
         0.125 * Complex.exp (-Complex.I * α * (β₂ - δ))) := by
      -- Use the base expansion (with let bindings unfolded)
      simp only [h_base]
    _ = 0.25 * ((Real.exp (σ * (j : ℝ)) : ℂ) * Complex.exp (-Complex.I * α * β₁)) +
        0.25 * ((Real.exp (σ * (j : ℝ)) : ℂ) * Complex.exp (-Complex.I * α * β₂)) -
        0.125 * ((Real.exp (σ * (j : ℝ)) : ℂ) * Complex.exp (-Complex.I * α * (β₁ + δ))) -
        0.125 * ((Real.exp (σ * (j : ℝ)) : ℂ) * Complex.exp (-Complex.I * α * (β₂ + δ))) -
        0.125 * ((Real.exp (σ * (j : ℝ)) : ℂ) * Complex.exp (-Complex.I * α * (β₁ - δ))) -
        0.125 * ((Real.exp (σ * (j : ℝ)) : ℂ) * Complex.exp (-Complex.I * α * (β₂ - δ))) := by
      ring_nf
    _ = 0.25 * Complex.exp (σ * (j : ℝ) - Complex.I * α * β₁) +
        0.25 * Complex.exp (σ * (j : ℝ) - Complex.I * α * β₂) -
        0.125 * Complex.exp (σ * (j : ℝ) - Complex.I * α * (β₁ + δ)) -
        0.125 * Complex.exp (σ * (j : ℝ) - Complex.I * α * (β₂ + δ)) -
        0.125 * Complex.exp (σ * (j : ℝ) - Complex.I * α * (β₁ - δ)) -
        0.125 * Complex.exp (σ * (j : ℝ) - Complex.I * α * (β₂ - δ)) := by
      rw [h_env1, h_env2, h_env3, h_env4, h_env5, h_env6]

/-- Generalized windowed DFT cosine decomposition with exponential envelope e^(σj).
The six frequency components retain the existing carrier and Hann-sideband structure;
each receives the same growth/decay factor through env_geometric_sum. -/
theorem windowed_dft_cosine_decomposition_env (n : ℕ) (hn : 1 < n) (f₀ k : ℕ) (σ : ℝ) :
    ∑ j : Fin n,
        Real.exp (σ * (j : ℝ)) *
        (hann_window n hn j : ℂ) *
        (cosine_signal n f₀ j : ℂ) *
        omega n ((j : ℤ) * k) =
      0.25 * env_geometric_sum n σ ((k - (f₀ : ℝ)) / (n : ℝ)) +
      0.25 * env_geometric_sum n σ ((k + (f₀ : ℝ)) / (n : ℝ)) -
      0.125 * env_geometric_sum n σ ((k - (f₀ : ℝ)) / (n : ℝ) - 1 / ((n - 1) : ℝ)) -
      0.125 * env_geometric_sum n σ ((k + (f₀ : ℝ)) / (n : ℝ) - 1 / ((n - 1) : ℝ)) -
      0.125 * env_geometric_sum n σ ((k - (f₀ : ℝ)) / (n : ℝ) + 1 / ((n - 1) : ℝ)) -
      0.125 * env_geometric_sum n σ ((k + (f₀ : ℝ)) / (n : ℝ) + 1 / ((n - 1) : ℝ)) := by
  -- Helper lemmas showing each envelope-combined exponential matches env_geometric_sum form
  have h_ne_one : (n : ℝ) - 1 ≠ 0 := by
    have hn' : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    linarith
  
  -- For each of the 6 terms, show the pointwise exponential equals the env_geometric_sum summand form
  have h_g1 : ∀ (j : Fin n),
      Complex.exp (σ * (j : ℝ) - Complex.I * (2 * Real.pi / (n : ℝ)) * ((k - (f₀ : ℝ)) * (j : ℝ))) =
        Complex.exp ((σ - 2 * Real.pi * Complex.I * (((k - (f₀ : ℝ)) / (n : ℝ)) : ℂ)) * (j : ℂ)) := by
    intro j
    apply congrArg Complex.exp
    field_simp [show (n : ℝ) ≠ 0 by positivity]
    norm_cast
    ring_nf
  
  have h_g2 : ∀ (j : Fin n),
      Complex.exp (σ * (j : ℝ) - Complex.I * (2 * Real.pi / (n : ℝ)) * ((k + (f₀ : ℝ)) * (j : ℝ))) =
        Complex.exp ((σ - 2 * Real.pi * Complex.I * (((k + (f₀ : ℝ)) / (n : ℝ)) : ℂ)) * (j : ℂ)) := by
    intro j
    apply congrArg Complex.exp
    field_simp [show (n : ℝ) ≠ 0 by positivity]
    norm_cast
    ring_nf
  
  have h_g3 : ∀ (j : Fin n),
      let β₁ := (k - (f₀ : ℝ)) * (j : ℝ)
      let δ := (n : ℝ) * (j : ℝ) / ((n - 1) : ℝ)
      Complex.exp (σ * (j : ℝ) - Complex.I * (2 * Real.pi / (n : ℝ)) * (β₁ + δ)) =
        Complex.exp ((σ - 2 * Real.pi * Complex.I * ((((k - (f₀ : ℝ)) / (n : ℝ)) + 1 / ((n - 1) : ℝ)) : ℂ)) * (j : ℂ)) := by
    intro j
    dsimp only
    apply congrArg Complex.exp
    field_simp [show (n : ℝ) ≠ 0 by positivity, h_ne_one]
    norm_cast
    ring_nf
  
  have h_g4 : ∀ (j : Fin n),
      let β₂ := (k + (f₀ : ℝ)) * (j : ℝ)
      let δ := (n : ℝ) * (j : ℝ) / ((n - 1) : ℝ)
      Complex.exp (σ * (j : ℝ) - Complex.I * (2 * Real.pi / (n : ℝ)) * (β₂ + δ)) =
        Complex.exp ((σ - 2 * Real.pi * Complex.I * ((((k + (f₀ : ℝ)) / (n : ℝ)) + 1 / ((n - 1) : ℝ)) : ℂ)) * (j : ℂ)) := by
    intro j
    dsimp only
    apply congrArg Complex.exp
    field_simp [show (n : ℝ) ≠ 0 by positivity, h_ne_one]
    norm_cast
    ring_nf
  
  have h_g5 : ∀ (j : Fin n),
      let β₁ := (k - (f₀ : ℝ)) * (j : ℝ)
      let δ := (n : ℝ) * (j : ℝ) / ((n - 1) : ℝ)
      Complex.exp (σ * (j : ℝ) - Complex.I * (2 * Real.pi / (n : ℝ)) * (β₁ - δ)) =
        Complex.exp ((σ - 2 * Real.pi * Complex.I * ((((k - (f₀ : ℝ)) / (n : ℝ)) - 1 / ((n - 1) : ℝ)) : ℂ)) * (j : ℂ)) := by
    intro j
    dsimp only
    apply congrArg Complex.exp
    field_simp [show (n : ℝ) ≠ 0 by positivity, h_ne_one]
    norm_cast
    ring_nf
  
  have h_g6 : ∀ (j : Fin n),
      let β₂ := (k + (f₀ : ℝ)) * (j : ℝ)
      let δ := (n : ℝ) * (j : ℝ) / ((n - 1) : ℝ)
      Complex.exp (σ * (j : ℝ) - Complex.I * (2 * Real.pi / (n : ℝ)) * (β₂ - δ)) =
        Complex.exp ((σ - 2 * Real.pi * Complex.I * ((((k + (f₀ : ℝ)) / (n : ℝ)) - 1 / ((n - 1) : ℝ)) : ℂ)) * (j : ℂ)) := by
    intro j
    dsimp only
    apply congrArg Complex.exp
    field_simp [show (n : ℝ) ≠ 0 by positivity, h_ne_one]
    norm_cast
    ring_nf
  
  -- Main proof steps
  have h_step1 : ∑ j : Fin n, 
        Real.exp (σ * (j : ℝ)) *
        (hann_window n hn j : ℂ) *
        (cosine_signal n f₀ j : ℂ) *
        omega n ((j : ℤ) * k) =
      ∑ j : Fin n, 
          (0.25 * Complex.exp (σ * (j : ℝ) - Complex.I * (2 * Real.pi / (n : ℝ)) * ((k - (f₀ : ℝ)) * (j : ℝ))) +
           0.25 * Complex.exp (σ * (j : ℝ) - Complex.I * (2 * Real.pi / (n : ℝ)) * ((k + (f₀ : ℝ)) * (j : ℝ))) -
           0.125 * Complex.exp (σ * (j : ℝ) - Complex.I * (2 * Real.pi / (n : ℝ)) * 
             (((k - (f₀ : ℝ)) * (j : ℝ)) + ((n : ℝ) * (j : ℝ) / ((n - 1) : ℝ)))) -
           0.125 * Complex.exp (σ * (j : ℝ) - Complex.I * (2 * Real.pi / (n : ℝ)) * 
             (((k + (f₀ : ℝ)) * (j : ℝ)) + ((n : ℝ) * (j : ℝ) / ((n - 1) : ℝ)))) -
           0.125 * Complex.exp (σ * (j : ℝ) - Complex.I * (2 * Real.pi / (n : ℝ)) * 
             (((k - (f₀ : ℝ)) * (j : ℝ)) - ((n : ℝ) * (j : ℝ) / ((n - 1) : ℝ)))) -
           0.125 * Complex.exp (σ * (j : ℝ) - Complex.I * (2 * Real.pi / (n : ℝ)) * 
             (((k + (f₀ : ℝ)) * (j : ℝ)) - ((n : ℝ) * (j : ℝ) / ((n - 1) : ℝ)))) ) := by
    rw [Finset.sum_congr rfl (fun j _ => integrand_expansion_env n hn f₀ k σ j)]
  
  have h_step2 : ∑ j : Fin n, 
          (0.25 * Complex.exp (σ * (j : ℝ) - Complex.I * (2 * Real.pi / (n : ℝ)) * ((k - (f₀ : ℝ)) * (j : ℝ))) +
           0.25 * Complex.exp (σ * (j : ℝ) - Complex.I * (2 * Real.pi / (n : ℝ)) * ((k + (f₀ : ℝ)) * (j : ℝ))) -
           0.125 * Complex.exp (σ * (j : ℝ) - Complex.I * (2 * Real.pi / (n : ℝ)) * 
             (((k - (f₀ : ℝ)) * (j : ℝ)) + ((n : ℝ) * (j : ℝ) / ((n - 1) : ℝ)))) -
           0.125 * Complex.exp (σ * (j : ℝ) - Complex.I * (2 * Real.pi / (n : ℝ)) * 
             (((k + (f₀ : ℝ)) * (j : ℝ)) + ((n : ℝ) * (j : ℝ) / ((n - 1) : ℝ)))) -
           0.125 * Complex.exp (σ * (j : ℝ) - Complex.I * (2 * Real.pi / (n : ℝ)) * 
             (((k - (f₀ : ℝ)) * (j : ℝ)) - ((n : ℝ) * (j : ℝ) / ((n - 1) : ℝ)))) -
           0.125 * Complex.exp (σ * (j : ℝ) - Complex.I * (2 * Real.pi / (n : ℝ)) * 
             (((k + (f₀ : ℝ)) * (j : ℝ)) - ((n : ℝ) * (j : ℝ) / ((n - 1) : ℝ)))))) =
      0.25 * ∑ j : Fin n, Complex.exp (σ * (j : ℝ) - Complex.I * (2 * Real.pi / (n : ℝ)) * ((k - (f₀ : ℝ)) * (j : ℝ))) + 
      0.25 * ∑ j : Fin n, Complex.exp (σ * (j : ℝ) - Complex.I * (2 * Real.pi / (n : ℝ)) * ((k + (f₀ : ℝ)) * (j : ℝ))) - 
      0.125 * ∑ j : Fin n, Complex.exp (σ * (j : ℝ) - Complex.I * (2 * Real.pi / (n : ℝ)) * (((k - (f₀ : ℝ)) * (j : ℝ)) + ((n : ℝ) * (j : ℝ) / ((n - 1) : ℝ)))) - 
      0.125 * ∑ j : Fin n, Complex.exp (σ * (j : ℝ) - Complex.I * (2 * Real.pi / (n : ℝ)) * (((k + (f₀ : ℝ)) * (j : ℝ)) + ((n : ℝ) * (j : ℝ) / ((n - 1) : ℝ)))) - 
      0.125 * ∑ j : Fin n, Complex.exp (σ * (j : ℝ) - Complex.I * (2 * Real.pi / (n : ℝ)) * (((k - (f₀ : ℝ)) * (j : ℝ)) - ((n : ℝ) * (j : ℝ) / ((n - 1) : ℝ)))) - 
      0.125 * ∑ j : Fin n, Complex.exp (σ * (j : ℝ) - Complex.I * (2 * Real.pi / (n : ℝ)) * (((k + (f₀ : ℝ)) * (j : ℝ)) - ((n : ℝ) * (j : ℝ) / ((n - 1) : ℝ)))) ) := by
    simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  
  have h_step3 : 
      0.25 * ∑ j : Fin n, Complex.exp (σ * (j : ℝ) - Complex.I * (2 * Real.pi / (n : ℝ)) * ((k - (f₀ : ℝ)) * (j : ℝ))) + 
      0.25 * ∑ j : Fin n, Complex.exp (σ * (j : ℝ) - Complex.I * (2 * Real.pi / (n : ℝ)) * ((k + (f₀ : ℝ)) * (j : ℝ))) - 
      0.125 * ∑ j : Fin n, Complex.exp (σ * (j : ℝ) - Complex.I * (2 * Real.pi / (n : ℝ)) * (((k - (f₀ : ℝ)) * (j : ℝ)) + ((n : ℝ) * (j : ℝ) / ((n - 1) : ℝ)))) - 
      0.125 * ∑ j : Fin n, Complex.exp (σ * (j : ℝ) - Complex.I * (2 * Real.pi / (n : ℝ)) * (((k + (f₀ : ℝ)) * (j : ℝ)) + ((n : ℝ) * (j : ℝ) / ((n - 1) : ℝ)))) - 
      0.125 * ∑ j : Fin n, Complex.exp (σ * (j : ℝ) - Complex.I * (2 * Real.pi / (n : ℝ)) * (((k - (f₀ : ℝ)) * (j : ℝ)) - ((n : ℝ) * (j : ℝ) / ((n - 1) : ℝ)))) - 
      0.125 * ∑ j : Fin n, Complex.exp (σ * (j : ℝ) - Complex.I * (2 * Real.pi / (n : ℝ)) * (((k + (f₀ : ℝ)) * (j : ℝ)) - ((n : ℝ) * (j : ℝ) / ((n - 1) : ℝ)))) =
      0.25 * env_geometric_sum n σ ((k - (f₀ : ℝ)) / (n : ℝ)) +
          0.25 * env_geometric_sum n σ ((k + (f₀ : ℝ)) / (n : ℝ)) -
          0.125 * env_geometric_sum n σ (((k - (f₀ : ℝ)) / (n : ℝ)) + 1 / ((n - 1) : ℝ)) -
          0.125 * env_geometric_sum n σ (((k + (f₀ : ℝ)) / (n : ℝ)) + 1 / ((n - 1) : ℝ)) -
          0.125 * env_geometric_sum n σ (((k - (f₀ : ℝ)) / (n : ℝ)) - 1 / ((n - 1) : ℝ)) -
          0.125 * env_geometric_sum n σ (((k + (f₀ : ℝ)) / (n : ℝ)) - 1 / ((n - 1) : ℝ))) := by
    simp [env_geometric_sum]
    simp_all [h_g1, h_g2, h_g3, h_g4, h_g5, h_g6]
  
  have h_step4 : 
      0.25 * env_geometric_sum n σ ((k - (f₀ : ℝ)) / (n : ℝ)) +
          0.25 * env_geometric_sum n σ ((k + (f₀ : ℝ)) / (n : ℝ)) -
          0.125 * env_geometric_sum n σ (((k - (f₀ : ℝ)) / (n : ℝ)) + 1 / ((n - 1) : ℝ)) -
          0.125 * env_geometric_sum n σ (((k + (f₀ : ℝ)) / (n : ℝ)) + 1 / ((n - 1) : ℝ)) -
          0.125 * env_geometric_sum n σ (((k - (f₀ : ℝ)) / (n : ℝ)) - 1 / ((n - 1) : ℝ)) -
          0.125 * env_geometric_sum n σ (((k + (f₀ : ℝ)) / (n : ℝ)) - 1 / ((n - 1) : ℝ))) =
      0.25 * env_geometric_sum n σ ((k - (f₀ : ℝ)) / (n : ℝ)) +
          0.25 * env_geometric_sum n σ ((k + (f₀ : ℝ)) / (n : ℝ)) -
          0.125 * env_geometric_sum n σ ((k - (f₀ : ℝ)) / (n : ℝ) - 1 / ((n - 1) : ℝ)) -
          0.125 * env_geometric_sum n σ ((k + (f₀ : ℝ)) / (n : ℝ) - 1 / ((n - 1) : ℝ)) -
          0.125 * env_geometric_sum n σ ((k - (f₀ : ℝ)) / (n : ℝ) + 1 / ((n - 1) : ℝ)) -
          0.125 * env_geometric_sum n σ ((k + (f₀ : ℝ)) / (n : ℝ) + 1 / ((n - 1) : ℝ))) := by
    ring_nf
  
  exact h_step1.trans h_step2.trans h_step3.trans h_step4.symm

/-- Zero-rate reduction for the windowed decomposition: σ = 0 recovers the existing theorem. -/
theorem windowed_dft_cosine_decomposition_env_zero (n : ℕ) (hn : 1 < n) (f₀ k : ℕ) :
    (∑ j : Fin n,
        Real.exp (0 * (j : ℝ)) *
        (hann_window n hn j : ℂ) *
        (cosine_signal n f₀ j : ℂ) *
        omega n ((j : ℤ) * k)) =
    0.25 * geometric_sum n ((k - (f₀ : ℝ)) / (n : ℝ)) +
    0.25 * geometric_sum n ((k + (f₀ : ℝ)) / (n : ℝ)) -
    0.125 * geometric_sum n ((k - (f₀ : ℝ)) / (n : ℝ) - 1 / ((n - 1) : ℝ)) -
    0.125 * geometric_sum n ((k + (f₀ : ℝ)) / (n : ℝ) - 1 / ((n - 1) : ℝ)) -
    0.125 * geometric_sum n ((k - (f₀ : ℝ)) / (n : ℝ) + 1 / ((n - 1) : ℝ)) -
    0.125 * geometric_sum n ((k + (f₀ : ℝ)) / (n : ℝ) + 1 / ((n - 1) : ℝ)) := by
  -- Use the generalized theorem with σ = 0, then reduce each env_geometric_sum to geometric_sum
  have h_gen := windowed_dft_cosine_decomposition_env n hn f₀ k 0
  simp [Real.exp_zero, Real.mul_zero] at h_gen
  rw [h_gen]
  -- Now rewrite each env_geometric_sum n 0 β as geometric_sum n β
  repeat (rw [env_geometric_sum_zero_rate])
  ring_nf


-- Product-to-sum identity derived from cos_add and cos_sub
theorem product_to_sum_cos (x y : ℝ) :
    Real.cos x * Real.cos y = (Real.cos (x - y) + Real.cos (x + y)) / 2 := by
  have h₁ : Real.cos (x + y) = Real.cos x * Real.cos y - Real.sin x * Real.sin y := by
    rw [Real.cos_add]
  have h₂ : Real.cos (x - y) = Real.cos x * Real.cos y + Real.sin x * Real.sin y := by
    rw [Real.cos_sub]
  have h_sum : Real.cos (x - y) + Real.cos (x + y) = 2 * Real.cos x * Real.cos y := by
    rw [h₂, h₁]
    ring_nf
  rw [h_sum]
  field_simp

/-- Hann window as sum of three complex exponentials. -/
theorem hann_as_exponentials (n : ℕ) (hn : 1 < n) (j : Fin n) :
    (hann_window n hn j : ℂ) =
      0.5 - 0.25 * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / ((n - 1) : ℂ)) -
      0.25 * Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) / ((n - 1) : ℂ)) := by
-- Direct proof using the definition of hann_window
  unfold hann_window
  -- Use the identity cos(x) = (exp(ix) + exp(-ix))/2
  have h_cos : (Real.cos (2 * Real.pi * (j : ℝ) / ((n - 1) : ℝ)) : ℂ) =
      0.5 * Complex.exp (Complex.I * (2 * Real.pi * (j : ℝ) / ((n - 1) : ℝ))) +
      0.5 * Complex.exp (-Complex.I * (2 * Real.pi * (j : ℝ) / ((n - 1) : ℝ))) := by
    -- Use the same pattern as test_hann_exp_form: norm_cast then rw [Complex.cos]
    have h1 : (Real.cos (2 * Real.pi * (j : ℝ) / ((n - 1) : ℝ)) : ℂ) =
        Complex.cos ((2 * Real.pi * (j : ℝ) / ((n - 1) : ℝ)) : ℂ) := by norm_cast
    rw [h1, Complex.cos]
    ring_nf
  -- Substitute and simplify
  simp [h_cos]
  ring_nf


lemma hann_cosine_product_expand (A B C D W : ℂ) :
    ((0.5 - 0.25*A - 0.25*B) * ((C + D)/2)) * W =
      0.25*C*W + 0.25*D*W - 0.125*A*C*W - 0.125*A*D*W - 0.125*B*C*W - 0.125*B*D*W := by
  ring

/-- Finite sum of exponentials equals geometric sum. -/
theorem exp_sum_eq_geometric_sum (n : ℕ) (β : ℝ) :
    ∑ j : Fin n, Complex.exp (-2 * Real.pi * Complex.I * β * (j : ℂ)) =
      geometric_sum n β := by
  rfl

/-- Single exponential term equals omega power. -/
theorem exp_term_eq_omega (n : ℕ) (hn : 0 < n) (m : ℤ) (j : ℕ) :
    Complex.exp (-2 * Real.pi * Complex.I * ((m : ℝ) / (n : ℝ)) * (j : ℂ)) =
       omega n m ^ (j : ℕ) := by
  unfold omega
  rw [← Complex.exp_mul_natCast]
  congr 1
  push_cast
  field_simp [Nat.cast_ne_zero.mpr (ne_of_gt hn)]




/-- Pointwise expansion of the windowed DFT integrand into exponentials.

The unwindowed terms have frequencies `(k ± f₀) / n`. The Hann window contributes
sidebands shifted by `±1 / (n - 1)`. In this exponent form, with
`α = 2π / n` and `β₁, β₂ = (k ∓ f₀) * j`, the sideband offset is
`δ = n * j / (n - 1)`, so that `α * δ = 2π * j / (n - 1)`.

PROOF STATUS: The identity is stated with the corrected frequency scaling; its proof
below remains incomplete. -/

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



/-- Abstract form of the Hann-windowed DFT integrand expansion.
Proves the identity at the level of abstract exponential arguments, avoiding
the term-shape matching issues in the main proof. -/
lemma hann_dft_integrand_identity (a b c d : ℂ) :
    (-4 : ℂ) * Complex.exp (d + b - c) + (-4 : ℂ) * Complex.exp (d - b - c) +
        (-4 : ℂ) * Complex.exp (-d + b - c) + (-4 : ℂ) * Complex.exp (-d - b - c) +
        8 * Complex.exp (b - c) + 8 * Complex.exp (-b - c) =
      8 * Complex.exp (b - c) + 8 * Complex.exp (-b - c) +
          (-4 : ℂ) * Complex.exp (-d + b - c) + (-4 : ℂ) * Complex.exp (-d - b - c) +
          (-4 : ℂ) * Complex.exp (d + b - c) + (-4 : ℂ) * Complex.exp (d - b - c) := by
  -- Both sides have the same terms with the same coefficients, just in different orders.
  -- Use ring to reorder summands and close the goal.
  ring

/-- Abstract identity for the Hann-windowed DFT integrand expansion.
Proves that the product of a Hann window, cosine signal, and DFT kernel
expands to the expected sum of carrier and sideband terms, using abstract
variables x (sideband shift), y (carrier frequency), z (DFT frequency). -/
lemma hann_dft_abstract_identity (x y z : ℂ) :
    ((1 / 2 : ℂ) - (1 / 4 : ℂ) * Complex.exp x - (1 / 4 : ℂ) * Complex.exp (-x)) *
      ((Complex.exp y + Complex.exp (-y)) / 2) * Complex.exp (-z) =
      (1 / 4 : ℂ) * Complex.exp (y - z) + (1 / 4 : ℂ) * Complex.exp (-y - z) -
        (1 / 8 : ℂ) * Complex.exp (x + y - z) - (1 / 8 : ℂ) * Complex.exp (x - y - z) -
        (1 / 8 : ℂ) * Complex.exp (-x + y - z) - (1 / 8 : ℂ) * Complex.exp (-x - y - z) := by
  -- Expand the product algebraically
  ring_nf
  -- Combine adjacent exponentials: exp(a) * exp(b) → exp(a + b)
  simp only [← Complex.exp_add]
  -- Now both sides have identical terms (just in different orders).
  -- Use ring to reorder summands and close the goal.
  ring

theorem integrand_expansion (n : ℕ) (hn : 1 < n) (f₀ k : ℕ) (j : Fin n) :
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
  -- Use the corrected frequency scaling from Codex
  -- With α = 2π/n, β₁ = (k-f₀)j, β₂ = (k+f₀)j, δ = nj/(n-1):
  -- The Hann window sidebands have offset α*δ = 2πj/(n-1), matching the definition.
-- Use the exponential forms of Hann window and cosine signal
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
  -- Define the frequency parameters explicitly (matching the theorem statement)
  let α := 2 * Real.pi / (n : ℝ)
  let β₁ := ((k - (f₀ : ℝ)) * (j : ℝ))
  let β₂ := ((k + (f₀ : ℝ)) * (j : ℝ))
  let δ := (n : ℝ) * (j : ℝ) / ((n - 1) : ℝ)
  -- Use the abstract identity lemma with concrete values for x, y, z.
  let x : ℂ := 2 * Real.pi * Complex.I * (j : ℂ) / ((n - 1) : ℂ)
  let y : ℂ := 2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ)
  let z : ℂ := 2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (n : ℂ)
  -- Show the goal by expanding the LHS and matching each term with the RHS.
  rw [h_hann, h_cos, h_omega]
  -- Expand the product algebraically
  ring_nf
  -- Combine adjacent exponentials: exp(a) * exp(b) → exp(a + b)
  simp only [← Complex.exp_add]
  -- Now both sides have six exponential terms with coefficients.
  -- Show each term on the LHS equals the corresponding term on the RHS.
  -- The arguments differ by syntactic form but are mathematically equal.
  -- Use congrArg Complex.exp for each argument equality.
  have h_a1 : 2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ) -
      2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (n : ℂ) =
    -Complex.I * α * β₁ := by
    simp [α, β₁]
    field_simp [show (n : ℝ) ≠ 0 from by norm_cast; positivity]
    ring_nf
  have h_a2 : -(2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ)) -
      2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (n : ℂ) =
    -Complex.I * α * β₂ := by
      simp [α, β₂]
      field_simp [show (n : ℝ) ≠ 0 from by norm_cast; positivity]
      ring_nf
  have h_n_sub_one_cast : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    simp
  have h_n_sub_one_ne : (n : ℂ) - 1 ≠ 0 := by
    have hnR : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    intro h
    have hR : (n : ℝ) - 1 = 0 := by exact_mod_cast h
    exact (ne_of_gt (sub_pos.mpr hnR)) hR
  have h_n_ne : (n : ℂ) ≠ 0 := by
    exact_mod_cast (show n ≠ 0 by omega)
  have h_a3 : 2 * Real.pi * Complex.I * (j : ℂ) / ((n - 1) : ℂ) +
      2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ) -
      2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (n : ℂ) =
    -Complex.I * α * (β₁ - δ) := by
      unfold α β₁ δ
      push_cast
      rw [← h_n_sub_one_cast]
      field_simp [h_n_ne, h_n_sub_one_ne]
      ring_nf
  have h_a4 : 2 * Real.pi * Complex.I * (j : ℂ) / ((n - 1) : ℂ) -
      2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ) -
      2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (n : ℂ) =
    -Complex.I * α * (β₂ - δ) := by
      unfold α β₂ δ
      push_cast
      rw [← h_n_sub_one_cast]
      field_simp [h_n_ne, h_n_sub_one_ne]
      ring_nf
  have h_a5 : -(2 * Real.pi * Complex.I * (j : ℂ) / ((n - 1) : ℂ)) +
      2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ) -
      2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (n : ℂ) =
    -Complex.I * α * (β₁ + δ) := by
      unfold α β₁ δ
      push_cast
      rw [← h_n_sub_one_cast]
      field_simp [h_n_ne, h_n_sub_one_ne]
      ring_nf
  have h_a6 : -(2 * Real.pi * Complex.I * (j : ℂ) / ((n - 1) : ℂ)) -
      2 * Real.pi * Complex.I * (f₀ : ℂ) * (j : ℂ) / (n : ℂ) -
      2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (n : ℂ) =
    -Complex.I * α * (β₂ + δ) := by
      unfold α β₂ δ
      push_cast
      rw [← h_n_sub_one_cast]
      field_simp [h_n_ne, h_n_sub_one_ne]
      ring_nf
  -- Normalize the bridge equations to match the expanded exponential arguments.
  ring_nf at h_a1 h_a2 h_a3 h_a4 h_a5 h_a6
  -- Rewrite each exponential term using the argument equalities
  rw [congrArg Complex.exp h_a1, congrArg Complex.exp h_a2,
      congrArg Complex.exp h_a3, congrArg Complex.exp h_a4,
      congrArg Complex.exp h_a5, congrArg Complex.exp h_a6]
  -- Now both sides have identical terms. Close with ring.
  ring

/-- The Hann-windowed DFT of a cosine has base frequencies `(k ± f₀) / n` and
four sidebands `(k ± f₀) / n ± 1 / (n - 1)`. This is the geometric-sum form of
`integrand_expansion`; its proof remains incomplete. -/
theorem windowed_dft_cosine_decomposition (n : ℕ) (hn : 1 < n) (f₀ k : ℕ) :
    ∑ j : Fin n,
        (hann_window n hn j : ℂ) *
        (cosine_signal n f₀ j : ℂ) *
        omega n ((j : ℤ) * k) =
      0.25 * geometric_sum n ((k - (f₀ : ℝ)) / (n : ℝ)) +
      0.25 * geometric_sum n ((k + (f₀ : ℝ)) / (n : ℝ)) -
      0.125 * geometric_sum n ((k - (f₀ : ℝ)) / (n : ℝ) - 1 / ((n - 1) : ℝ)) -
      0.125 * geometric_sum n ((k + (f₀ : ℝ)) / (n : ℝ) - 1 / ((n - 1) : ℝ)) -
      0.125 * geometric_sum n ((k - (f₀ : ℝ)) / (n : ℝ) + 1 / ((n - 1) : ℝ)) -
0.125 * geometric_sum n ((k + (f₀ : ℝ)) / (n : ℝ) + 1 / ((n - 1) : ℝ)) := by
  -- Helper lemmas: show each exponential term matches a geometric_sum term form.
  -- Strategy: prove the real-valued exponent equality first, then apply congrArg Complex.exp.
  have h_ne_one : (n : ℝ) - 1 ≠ 0 := by
    have hn' : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    linarith
  
  have h_g1_real : ∀ (j : Fin n),
      (2 * Real.pi / (n : ℝ)) * ((k - (f₀ : ℝ)) * (j : ℝ)) =
        2 * Real.pi * (((k - (f₀ : ℝ)) / (n : ℝ))) * (j : ℝ) := by
    intro j
    field_simp [show (n : ℝ) ≠ 0 by positivity]
  
  have h_g1 : ∀ (j : Fin n),
      Complex.exp (-Complex.I * (2 * Real.pi / (n : ℝ)) * ((k - (f₀ : ℝ)) * (j : ℝ))) =
        Complex.exp (-2 * Real.pi * Complex.I * (((k - (f₀ : ℝ)) / (n : ℝ)) : ℂ) * (j : ℂ)) := by
    intro j
    apply congrArg Complex.exp
    field_simp [show (n : ℝ) ≠ 0 by positivity]
    norm_cast
  
  have h_g2_real : ∀ (j : Fin n),
      (2 * Real.pi / (n : ℝ)) * ((k + (f₀ : ℝ)) * (j : ℝ)) =
        2 * Real.pi * (((k + (f₀ : ℝ)) / (n : ℝ))) * (j : ℝ) := by
    intro j
    field_simp [show (n : ℝ) ≠ 0 by positivity]
  
  have h_g2 : ∀ (j : Fin n),
      Complex.exp (-Complex.I * (2 * Real.pi / (n : ℝ)) * ((k + (f₀ : ℝ)) * (j : ℝ))) =
        Complex.exp (-2 * Real.pi * Complex.I * (((k + (f₀ : ℝ)) / (n : ℝ)) : ℂ) * (j : ℂ)) := by
    intro j
    apply congrArg Complex.exp
    field_simp [show (n : ℝ) ≠ 0 by positivity]
    norm_cast
  
  have h_g3_real : ∀ (j : Fin n),
      let β₁ := (k - (f₀ : ℝ)) * (j : ℝ)
      let δ := (n : ℝ) * (j : ℝ) / ((n - 1) : ℝ)
      (2 * Real.pi / (n : ℝ)) * (β₁ + δ) = 2 * Real.pi * (((k - (f₀ : ℝ)) / (n : ℝ)) + 1 / ((n - 1) : ℝ)) * (j : ℝ) := by
    intro j
    dsimp only
    field_simp [show (n : ℝ) ≠ 0 by positivity, h_ne_one]
  
  have h_g3 : ∀ (j : Fin n),
      Complex.exp (-Complex.I * (2 * Real.pi / (n : ℝ)) * 
        (((k - (f₀ : ℝ)) * (j : ℝ)) + ((n : ℝ) * (j : ℝ) / ((n - 1) : ℝ)))) =
        Complex.exp (-2 * Real.pi * Complex.I * 
          ((((k - (f₀ : ℝ)) / (n : ℝ)) + 1 / ((n - 1) : ℝ)) : ℂ) * (j : ℂ)) := by
    intro j
    apply congrArg Complex.exp
    field_simp [show (n : ℝ) ≠ 0 by positivity, h_ne_one]
    norm_cast
    ring_nf
  
  have h_g4_real : ∀ (j : Fin n),
      let β₂ := (k + (f₀ : ℝ)) * (j : ℝ)
      let δ := (n : ℝ) * (j : ℝ) / ((n - 1) : ℝ)
      (2 * Real.pi / (n : ℝ)) * (β₂ + δ) = 2 * Real.pi * (((k + (f₀ : ℝ)) / (n : ℝ)) + 1 / ((n - 1) : ℝ)) * (j : ℝ) := by
    intro j
    dsimp only
    field_simp [show (n : ℝ) ≠ 0 by positivity, h_ne_one]
  
  have h_g4 : ∀ (j : Fin n),
      Complex.exp (-Complex.I * (2 * Real.pi / (n : ℝ)) * 
        (((k + (f₀ : ℝ)) * (j : ℝ)) + ((n : ℝ) * (j : ℝ) / ((n - 1) : ℝ)))) =
        Complex.exp (-2 * Real.pi * Complex.I * 
          ((((k + (f₀ : ℝ)) / (n : ℝ)) + 1 / ((n - 1) : ℝ)) : ℂ) * (j : ℂ)) := by
    intro j
    apply congrArg Complex.exp
    field_simp [show (n : ℝ) ≠ 0 by positivity, h_ne_one]
    norm_cast
    ring_nf
  
  have h_g5_real : ∀ (j : Fin n),
      let β₁ := (k - (f₀ : ℝ)) * (j : ℝ)
      let δ := (n : ℝ) * (j : ℝ) / ((n - 1) : ℝ)
      (2 * Real.pi / (n : ℝ)) * (β₁ - δ) = 2 * Real.pi * (((k - (f₀ : ℝ)) / (n : ℝ)) - 1 / ((n - 1) : ℝ)) * (j : ℝ) := by
    intro j
    dsimp only
    field_simp [show (n : ℝ) ≠ 0 by positivity, h_ne_one]
  
  have h_g5 : ∀ (j : Fin n),
      Complex.exp (-Complex.I * (2 * Real.pi / (n : ℝ)) * 
        (((k - (f₀ : ℝ)) * (j : ℝ)) - ((n : ℝ) * (j : ℝ) / ((n - 1) : ℝ)))) =
        Complex.exp (-2 * Real.pi * Complex.I * 
          ((((k - (f₀ : ℝ)) / (n : ℝ)) - 1 / ((n - 1) : ℝ)) : ℂ) * (j : ℂ)) := by
    intro j
    apply congrArg Complex.exp
    field_simp [show (n : ℝ) ≠ 0 by positivity, h_ne_one]
    norm_cast
    ring_nf
  
  have h_g6_real : ∀ (j : Fin n),
      let β₂ := (k + (f₀ : ℝ)) * (j : ℝ)
      let δ := (n : ℝ) * (j : ℝ) / ((n - 1) : ℝ)
      (2 * Real.pi / (n : ℝ)) * (β₂ - δ) = 2 * Real.pi * (((k + (f₀ : ℝ)) / (n : ℝ)) - 1 / ((n - 1) : ℝ)) * (j : ℝ) := by
    intro j
    dsimp only
    field_simp [show (n : ℝ) ≠ 0 by positivity, h_ne_one]
  
  have h_g6 : ∀ (j : Fin n),
      Complex.exp (-Complex.I * (2 * Real.pi / (n : ℝ)) * 
        (((k + (f₀ : ℝ)) * (j : ℝ)) - ((n : ℝ) * (j : ℝ) / ((n - 1) : ℝ)))) =
        Complex.exp (-2 * Real.pi * Complex.I * 
          ((((k + (f₀ : ℝ)) / (n : ℝ)) - 1 / ((n - 1) : ℝ)) : ℂ) * (j : ℂ)) := by
    intro j
    apply congrArg Complex.exp
    field_simp [show (n : ℝ) ≠ 0 by positivity, h_ne_one]
    norm_cast
    ring_nf
  
  -- Main proof: rewrite summands using integrand_expansion, distribute sum, match geometric sums
  have h_step1 : ∑ j : Fin n, (hann_window n hn j : ℂ) * (cosine_signal n f₀ j : ℂ) * omega n ((j : ℤ) * k) =
      ∑ j : Fin n, 
          (0.25 * Complex.exp (-Complex.I * (2 * Real.pi / (n : ℝ)) * ((k - (f₀ : ℝ)) * (j : ℝ))) +
           0.25 * Complex.exp (-Complex.I * (2 * Real.pi / (n : ℝ)) * ((k + (f₀ : ℝ)) * (j : ℝ))) -
           0.125 * Complex.exp (-Complex.I * (2 * Real.pi / (n : ℝ)) * 
             (((k - (f₀ : ℝ)) * (j : ℝ)) + ((n : ℝ) * (j : ℝ) / ((n - 1) : ℝ)))) -
           0.125 * Complex.exp (-Complex.I * (2 * Real.pi / (n : ℝ)) * 
             (((k + (f₀ : ℝ)) * (j : ℝ)) + ((n : ℝ) * (j : ℝ) / ((n - 1) : ℝ)))) -
           0.125 * Complex.exp (-Complex.I * (2 * Real.pi / (n : ℝ)) * 
             (((k - (f₀ : ℝ)) * (j : ℝ)) - ((n : ℝ) * (j : ℝ) / ((n - 1) : ℝ)))) -
           0.125 * Complex.exp (-Complex.I * (2 * Real.pi / (n : ℝ)) * 
             (((k + (f₀ : ℝ)) * (j : ℝ)) - ((n : ℝ) * (j : ℝ) / ((n - 1) : ℝ)))) ) := by
    rw [Finset.sum_congr rfl (fun j _ => integrand_expansion n hn f₀ k j)]
  
  have h_step2 : ∑ j : Fin n, 
          (0.25 * Complex.exp (-Complex.I * (2 * Real.pi / (n : ℝ)) * ((k - (f₀ : ℝ)) * (j : ℝ))) +
           0.25 * Complex.exp (-Complex.I * (2 * Real.pi / (n : ℝ)) * ((k + (f₀ : ℝ)) * (j : ℝ))) -
           0.125 * Complex.exp (-Complex.I * (2 * Real.pi / (n : ℝ)) * 
             (((k - (f₀ : ℝ)) * (j : ℝ)) + ((n : ℝ) * (j : ℝ) / ((n - 1) : ℝ)))) -
           0.125 * Complex.exp (-Complex.I * (2 * Real.pi / (n : ℝ)) * 
             (((k + (f₀ : ℝ)) * (j : ℝ)) + ((n : ℝ) * (j : ℝ) / ((n - 1) : ℝ)))) -
           0.125 * Complex.exp (-Complex.I * (2 * Real.pi / (n : ℝ)) * 
             (((k - (f₀ : ℝ)) * (j : ℝ)) - ((n : ℝ) * (j : ℝ) / ((n - 1) : ℝ)))) -
           0.125 * Complex.exp (-Complex.I * (2 * Real.pi / (n : ℝ)) * 
             (((k + (f₀ : ℝ)) * (j : ℝ)) - ((n : ℝ) * (j : ℝ) / ((n - 1) : ℝ)))))) =
      0.25 * ∑ j : Fin n, Complex.exp (-Complex.I * (2 * Real.pi / (n : ℝ)) * ((k - (f₀ : ℝ)) * (j : ℝ))) + 
      0.25 * ∑ j : Fin n, Complex.exp (-Complex.I * (2 * Real.pi / (n : ℝ)) * ((k + (f₀ : ℝ)) * (j : ℝ))) - 
      0.125 * ∑ j : Fin n, Complex.exp (-Complex.I * (2 * Real.pi / (n : ℝ)) * (((k - (f₀ : ℝ)) * (j : ℝ)) + ((n : ℝ) * (j : ℝ) / ((n - 1) : ℝ)))) - 
      0.125 * ∑ j : Fin n, Complex.exp (-Complex.I * (2 * Real.pi / (n : ℝ)) * (((k + (f₀ : ℝ)) * (j : ℝ)) + ((n : ℝ) * (j : ℝ) / ((n - 1) : ℝ)))) - 
      0.125 * ∑ j : Fin n, Complex.exp (-Complex.I * (2 * Real.pi / (n : ℝ)) * (((k - (f₀ : ℝ)) * (j : ℝ)) - ((n : ℝ) * (j : ℝ) / ((n - 1) : ℝ)))) - 
      0.125 * ∑ j : Fin n, Complex.exp (-Complex.I * (2 * Real.pi / (n : ℝ)) * (((k + (f₀ : ℝ)) * (j : ℝ)) - ((n : ℝ) * (j : ℝ) / ((n - 1) : ℝ)))) ) := by
    simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  
  have h_step3 : 
      0.25 * ∑ j : Fin n, Complex.exp (-Complex.I * (2 * Real.pi / (n : ℝ)) * ((k - (f₀ : ℝ)) * (j : ℝ))) + 
      0.25 * ∑ j : Fin n, Complex.exp (-Complex.I * (2 * Real.pi / (n : ℝ)) * ((k + (f₀ : ℝ)) * (j : ℝ))) - 
      0.125 * ∑ j : Fin n, Complex.exp (-Complex.I * (2 * Real.pi / (n : ℝ)) * (((k - (f₀ : ℝ)) * (j : ℝ)) + ((n : ℝ) * (j : ℝ) / ((n - 1) : ℝ)))) - 
      0.125 * ∑ j : Fin n, Complex.exp (-Complex.I * (2 * Real.pi / (n : ℝ)) * (((k + (f₀ : ℝ)) * (j : ℝ)) + ((n : ℝ) * (j : ℝ) / ((n - 1) : ℝ)))) - 
      0.125 * ∑ j : Fin n, Complex.exp (-Complex.I * (2 * Real.pi / (n : ℝ)) * (((k - (f₀ : ℝ)) * (j : ℝ)) - ((n : ℝ) * (j : ℝ) / ((n - 1) : ℝ)))) - 
      0.125 * ∑ j : Fin n, Complex.exp (-Complex.I * (2 * Real.pi / (n : ℝ)) * (((k + (f₀ : ℝ)) * (j : ℝ)) - ((n : ℝ) * (j : ℝ) / ((n - 1) : ℝ)))) =
      0.25 * geometric_sum n ((k - (f₀ : ℝ)) / (n : ℝ)) +
          0.25 * geometric_sum n ((k + (f₀ : ℝ)) / (n : ℝ)) -
          0.125 * geometric_sum n (((k - (f₀ : ℝ)) / (n : ℝ)) + 1 / ((n - 1) : ℝ)) -
          0.125 * geometric_sum n (((k + (f₀ : ℝ)) / (n : ℝ)) + 1 / ((n - 1) : ℝ)) -
          0.125 * geometric_sum n (((k - (f₀ : ℝ)) / (n : ℝ)) - 1 / ((n - 1) : ℝ)) -
          0.125 * geometric_sum n (((k + (f₀ : ℝ)) / (n : ℝ)) - 1 / ((n - 1) : ℝ))) := by
    simp [geometric_sum]
    simp_all [h_g1, h_g2, h_g3, h_g4, h_g5, h_g6]
  
  have h_step4 : 
      0.25 * geometric_sum n ((k - (f₀ : ℝ)) / (n : ℝ)) +
          0.25 * geometric_sum n ((k + (f₀ : ℝ)) / (n : ℝ)) -
          0.125 * geometric_sum n (((k - (f₀ : ℝ)) / (n : ℝ)) + 1 / ((n - 1) : ℝ)) -
          0.125 * geometric_sum n (((k + (f₀ : ℝ)) / (n : ℝ)) + 1 / ((n - 1) : ℝ)) -
          0.125 * geometric_sum n (((k - (f₀ : ℝ)) / (n : ℝ)) - 1 / ((n - 1) : ℝ)) -
          0.125 * geometric_sum n (((k + (f₀ : ℝ)) / (n : ℝ)) - 1 / ((n - 1) : ℝ))) =
      0.25 * geometric_sum n ((k - (f₀ : ℝ)) / (n : ℝ)) +
          0.25 * geometric_sum n ((k + (f₀ : ℝ)) / (n : ℝ)) -
          0.125 * geometric_sum n ((k - (f₀ : ℝ)) / (n : ℝ) - 1 / ((n - 1) : ℝ)) -
          0.125 * geometric_sum n ((k + (f₀ : ℝ)) / (n : ℝ) - 1 / ((n - 1) : ℝ)) -
          0.125 * geometric_sum n ((k - (f₀ : ℝ)) / (n : ℝ) + 1 / ((n - 1) : ℝ)) -
          0.125 * geometric_sum n ((k + (f₀ : ℝ)) / (n : ℝ) + 1 / ((n - 1) : ℝ))) := by
    ring_nf
  
  exact h_step1.trans h_step2.trans h_step3.trans h_step4.symm

