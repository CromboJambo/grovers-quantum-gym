import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Magnitude geometry — Leinster magnitude and Schoenberg realizability, formalized

Formal companion to experiments 6–8 of the Rust MDS station
(`src/multidimensional_scaling.rs` in this repository). Everything here is
established mathematics:

* **Two-point magnitude** (Leinster, *The magnitude of metric spaces*,
  Documenta Math. **18** (2013), 857–905): for two points at distance `L > 0`,
  Leinster's weighting equation `Z · w = 1` — similarity matrix
  `Z i j = exp (-d(i, j))` — has the unique constant solution
  `w = 1 / (1 + exp (-L))`, and the magnitude is
  `|X₂| = 2 / (1 + exp (-L))`, strictly between the merged value `1` and the
  separated limit `2`.

* **Star metric** on four points (`0` center, `1 2 3` leaves; `d(c,l) = 1`,
  `d(l,l') = 2`): an explicit *positive* weighting solves `Z · w = 1`, with
  magnitude `|star| = 2 (2e − 1) / (e + 1) ≈ 2.386` — yet the mean-zero
  witness `ξ = (3, −1, −1, −1)` gives `∑ ξᵢ ξⱼ d(i,j)² = 6 > 0`, so the star
  is **not of negative type** and admits no isometric embedding into any real
  inner product space.

These two facts together formalize experiment 8's punchline:
**realizability and magnitude are independent invariants.**

* **n-point equilateral magnitude** (generalizing the two-point case): for
  `Fin n` with all pairwise distances `L > 0`, Leinster's system has the unique
  constant weighting `1 / (1 + (n - 1) * exp (-L))`, giving magnitude
  `|X_n| = n / (1 + (n - 1) * exp (-L))` — strictly between the merged value
  `1` and the point count `n` once `n ≥ 2`. The formula specializes to the
  two-point theorem at `n = 2`; the constant weighting is the formal shadow of
  vertex-transitivity: every point has an identical similarity row, so no point
  can be distinguished by its magnitude data.

* **Fiber structure**: for `n ≥ 2` the map `L ↦ |X_n(L)|` is strictly
  increasing, so every magnitude `m` with `1 < m < n` is attained by exactly
  one positive side length — explicit witness `L = log (m (n - 1) / (n - m))`.
  The star's magnitude lies in the triangle fiber, and the unique triangle
  there *is* realizable: explicit planar coordinates (`triPoint`) certify all
  six distances. Magnitude alone therefore does not determine realizability —
  the star shares its magnitude value with a geometry that embeds in the
  plane, yet embeds nowhere itself.

Scope notes:
1. Only Schoenberg's easy direction (embeddable ⟹ negative type) is used —
   mathlib already supplies it as `inner_sum_smul_sum_smul_of_sum_eq_zero`;
   the converse is neither needed nor formalized here.
2. As of the pinned mathlib rev (`8b31bd71`), no theory of metric magnitude
   exists in mathlib; the weighting equations are formalized from scratch.
3. Numerical evaluations (e.g. `|star| ≈ 2.386`) live in the Rust station;
   this file carries exact statements only.
-/

noncomputable section

open Real

open scoped BigOperators InnerProductSpace

section TwoPoint

/-- The two-point metric space at separation `L`: zero on the diagonal, `L`
off-diagonal. -/
def pairDist (L : ℝ) (i j : Fin 2) : ℝ := if i = j then 0 else L

/-- Leinster's weighting for the two-point space: the constant function
`1 / (1 + exp (-L))`. -/
def twoPointWeighting (L : ℝ) : Fin 2 → ℝ := fun _ => 1 / (1 + exp (-L))

/-- The two-point weighting solves Leinster's system `Z · w = 1`, where the
similarity matrix is `Z i j = exp (-(pairDist L i j))`. -/
theorem twoPointWeighting_solves (L : ℝ) :
    ∀ i : Fin 2, ∑ j : Fin 2, exp (-(pairDist L i j)) * twoPointWeighting L j = 1 := by
  have hne : 1 + exp (-L) ≠ 0 := by linarith [exp_pos (-L)]
  intro i
  fin_cases i <;>
    simp (config := {decide := true}) [pairDist, twoPointWeighting, Fin.sum_univ_two,
      exp_zero] <;>
    field_simp <;>
    ring

/-- For separated points (`L > 0`) the two-point weighting is the *unique*
solution of Leinster's system — so the magnitude is well-defined. -/
theorem twoPointWeighting_unique (L : ℝ) (hL : 0 < L) :
    ∃! w : Fin 2 → ℝ, ∀ i : Fin 2, ∑ j : Fin 2, exp (-(pairDist L i j)) * w j = 1 := by
  have ha0 : 0 < exp (-L) := exp_pos _
  have ha1 : exp (-L) < 1 := exp_lt_one_iff.mpr (by linarith)
  refine ⟨twoPointWeighting L, twoPointWeighting_solves L, ?_⟩
  intro w hw
  have e0 := hw 0
  have e1 := hw 1
  simp (config := {decide := true}) [pairDist, Fin.sum_univ_two, exp_zero] at e0 e1
  -- e0 : w 0 + exp (-L) * w 1 = 1 and e1 : exp (-L) * w 0 + w 1 = 1
  have hsub : (1 - exp (-L)) * (w 0 - w 1) = 0 := by linear_combination e0 - e1
  have hww : w 0 = w 1 := by
    apply eq_of_sub_eq_zero
    refine mul_left_cancel₀ (by linarith : 1 - exp (-L) ≠ 0) ?_
    rw [hsub, mul_zero]
  have hw0 : w 0 = 1 / (1 + exp (-L)) := by
    have e0' : w 0 + exp (-L) * w 0 = 1 := by
      have := e0
      rw [hww.symm] at this
      exact this
    have key : w 0 * (1 + exp (-L)) = 1 := by linear_combination e0'
    have hne2 : 1 + exp (-L) ≠ 0 := by linarith
    calc w 0 = w 0 * (1 + exp (-L)) / (1 + exp (-L)) := by field_simp <;> ring
      _ = 1 / (1 + exp (-L)) := by rw [key]
  funext i
  fin_cases i
  · simp only [twoPointWeighting]
    exact hw0
  · show w (1 : Fin 2) = twoPointWeighting L (1 : Fin 2)
    simp only [twoPointWeighting]
    rw [← hww]
    exact hw0

/-- The magnitude of the two-point space at distance `L`:
`|X₂| = 2 / (1 + exp (-L))` (Leinster 2011). -/
def twoPointMagnitude (L : ℝ) : ℝ := ∑ i : Fin 2, twoPointWeighting L i

theorem twoPointMagnitude_eq (L : ℝ) : twoPointMagnitude L = 2 / (1 + exp (-L)) := by
  have hne : 1 + exp (-L) ≠ 0 := by linarith [exp_pos (-L)]
  simp only [twoPointMagnitude, twoPointWeighting, Fin.sum_univ_two]
  field_simp <;> ring

/-- For separated points the two-point magnitude lies strictly between the
merged value `1` and the maximally separated limit `2`. -/
theorem twoPointMagnitude_bounds (L : ℝ) (hL : 0 < L) :
    1 < twoPointMagnitude L ∧ twoPointMagnitude L < 2 := by
  have ha0 : 0 < exp (-L) := exp_pos _
  have ha1 : exp (-L) < 1 := exp_lt_one_iff.mpr (by linarith)
  have h1a : 0 < 1 + exp (-L) := by linarith
  rw [twoPointMagnitude_eq]
  constructor
  · rw [lt_div_iff₀ h1a]
    ring_nf
    linarith
  · rw [div_lt_iff₀ h1a]
    ring_nf
    linarith

end TwoPoint

section Equilateral

/-- The equilateral metric space on `Fin n` at separation `L`: zero on the
diagonal, `L` off-diagonal. -/
def equilateralDist (n : ℕ) (L : ℝ) (i j : Fin n) : ℝ := if i = j then 0 else L

theorem equilateralDist_self (n : ℕ) (L : ℝ) (i : Fin n) :
    equilateralDist n L i i = 0 := by
  rw [equilateralDist, ite_eq_left rfl]

theorem equilateralDist_nonneg (n : ℕ) (L : ℝ) (hL : 0 ≤ L) (i j : Fin n) :
    0 ≤ equilateralDist n L i j := by
  rw [equilateralDist]
  by_cases hij : i = j
  · rw [ite_eq_left hij]
  · rw [ite_eq_right hij]
    exact hL

/-- The triangle inequality for the equilateral metric: with all off-diagonal
distances equal, `d(i,j) ≤ d(i,k) + d(k,j)` holds by case analysis on which
of the three pairs coincides. -/
theorem equilateralDist_triangle (n : ℕ) (L : ℝ) (hL : 0 ≤ L) (i j k : Fin n) :
    equilateralDist n L i j ≤ equilateralDist n L i k + equilateralDist n L k j := by
  by_cases hij : i = j
  · have hlhs : equilateralDist n L i j = 0 := by rw [equilateralDist, ite_eq_left hij]
    linarith [equilateralDist_nonneg n L hL i k, equilateralDist_nonneg n L hL k j]
  · have hlhs : equilateralDist n L i j = L := by rw [equilateralDist, ite_eq_right hij]
    by_cases hik : i = k
    · by_cases hkj : k = j
      · exact absurd (hik.trans hkj) hij
      · have d1 : equilateralDist n L i k = 0 := by rw [equilateralDist, ite_eq_left hik]
        have d2 : equilateralDist n L k j = L := by rw [equilateralDist, ite_eq_right hkj]
        linarith
    · by_cases hkj : k = j
      · have d1 : equilateralDist n L i k = L := by rw [equilateralDist, ite_eq_right hik]
        have d2 : equilateralDist n L k j = 0 := by rw [equilateralDist, ite_eq_left hkj]
        linarith
      · have d1 : equilateralDist n L i k = L := by rw [equilateralDist, ite_eq_right hik]
        have d2 : equilateralDist n L k j = L := by rw [equilateralDist, ite_eq_right hkj]
        linarith

/-- The denominator `1 + (n - 1) * exp (-L)` is positive for every `n` and every
separation `L > 0`: even at `n = 0` it equals `1 - exp (-L) > 0`. -/
theorem equilateral_den_pos (n : ℕ) (L : ℝ) (hL : 0 < L) :
    (0 : ℝ) < 1 + ((n : ℝ) - 1) * exp (-L) := by
  have ha0 : 0 < exp (-L) := exp_pos _
  have ha1 : exp (-L) < 1 := exp_lt_one_iff.mpr (by linarith)
  have hn1 : (-1 : ℝ) ≤ (n : ℝ) - 1 := by
    have hcast : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hmul : (-1 : ℝ) * exp (-L) ≤ ((n : ℝ) - 1) * exp (-L) :=
    mul_le_mul_of_nonneg_right hn1 (le_of_lt ha0)
  linarith

/-- Leinster's weighting for the equilateral space: by vertex-transitivity every
point carries the same weight `1 / (1 + (n - 1) * exp (-L))`. -/
def equilateralWeighting (n : ℕ) (L : ℝ) : Fin n → ℝ :=
  fun _ => 1 / (1 + ((n : ℝ) - 1) * exp (-L))

/-- The constant weighting solves Leinster's system for the equilateral space:
each similarity row has one `1` and `n - 1` factors `exp (-L)`, so the row sum
is `1 + (n - 1) * exp (-L)` and cancels against the weight. -/
theorem equilateralWeighting_solves (n : ℕ) (L : ℝ) (hL : 0 < L) :
    ∀ i : Fin n, ∑ j : Fin n, exp (-(equilateralDist n L i j)) * equilateralWeighting n L j = 1 := by
  have hden : (0 : ℝ) < 1 + ((n : ℝ) - 1) * exp (-L) := equilateral_den_pos n L hL
  intro i
  -- the similarity row sums to `1 + (n - 1) * exp (-L)`
  have hrow : ∑ j : Fin n, exp (-(equilateralDist n L i j))
      = 1 + ((n : ℝ) - 1) * exp (-L) := by
    have hZ : ∀ j : Fin n, exp (-(equilateralDist n L i j))
        = exp (-L) + (if i = j then 1 - exp (-L) else 0) := by
      intro j
      rw [equilateralDist]
      by_cases hij : i = j
      · rw [ite_eq_left hij, ite_eq_left hij, neg_zero, exp_zero]
        ring
      · rw [ite_eq_right hij, ite_eq_right hij]
        ring
    simp_rw [hZ, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  -- row sum times the constant weight is 1
  simp only [equilateralWeighting]
  rw [← Finset.sum_mul, hrow, one_div]
  exact mul_inv_cancel₀ (ne_of_gt hden)

/-- For separated points the equilateral weighting is the *unique* solution of
Leinster's system — so the n-point magnitude is well-defined. The proof sums the
row identity over all `i` to pin down the total weight, then cancels pointwise;
no division is needed until the final step. -/
theorem equilateralWeighting_unique (n : ℕ) (L : ℝ) (hL : 0 < L) :
    ∃! w : Fin n → ℝ, ∀ i : Fin n,
      ∑ j : Fin n, exp (-(equilateralDist n L i j)) * w j = 1 := by
  have ha0 : 0 < exp (-L) := exp_pos _
  have ha1 : exp (-L) < 1 := exp_lt_one_iff.mpr (by linarith)
  have hden : (0 : ℝ) < 1 + ((n : ℝ) - 1) * exp (-L) := equilateral_den_pos n L hL
  have h1ma : (1 : ℝ) - exp (-L) ≠ 0 := by linarith
  refine ⟨equilateralWeighting n L, equilateralWeighting_solves n L hL, ?_⟩
  intro w hw
  -- row identity for any solution: `(1 - a) * w i = 1 - a * ∑ j, w j`
  have hrow : ∀ i : Fin n, (1 - exp (-L)) * w i
      = 1 - exp (-L) * ∑ j : Fin n, w j := by
    intro i
    have hi := hw i
    have hpt : ∀ j : Fin n, exp (-(equilateralDist n L i j)) * w j
        = exp (-L) * w j + (if i = j then (1 - exp (-L)) * w j else 0) := by
      intro j
      rw [equilateralDist]
      by_cases hij : i = j
      · rw [ite_eq_left hij, ite_eq_left hij, neg_zero, exp_zero, one_mul]
        ring
      · rw [ite_eq_right hij, ite_eq_right hij]
        ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum] at hi
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hi
    linarith
  -- summing the row identity over all i gives `T * (1 + (n-1)a) = n`
  have hT : (∑ i : Fin n, w i) * (1 + ((n : ℝ) - 1) * exp (-L)) = (n : ℝ) := by
    have h2 : (1 - exp (-L)) * ∑ i : Fin n, w i
        = (n : ℝ) * (1 - exp (-L) * ∑ i : Fin n, w i) := by
      rw [Finset.mul_sum]
      simp_rw [hrow]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linear_combination h2
  -- pointwise: `w i * D = 1`, hence `w i = 1 / D`
  funext i
  simp only [equilateralWeighting]
  have hr := hrow i
  have hkey : (1 - exp (-L)) * (w i * (1 + ((n : ℝ) - 1) * exp (-L))) = 1 - exp (-L) := by
    calc (1 - exp (-L)) * (w i * (1 + ((n : ℝ) - 1) * exp (-L)))
        = ((1 - exp (-L)) * w i) * (1 + ((n : ℝ) - 1) * exp (-L)) := by ring
      _ = (1 - exp (-L) * ∑ j : Fin n, w j) * (1 + ((n : ℝ) - 1) * exp (-L)) := by rw [hr]
      _ = (1 + ((n : ℝ) - 1) * exp (-L))
            - exp (-L) * ((∑ j : Fin n, w j) * (1 + ((n : ℝ) - 1) * exp (-L))) := by ring
      _ = (1 + ((n : ℝ) - 1) * exp (-L)) - exp (-L) * (n : ℝ) := by rw [hT]
      _ = 1 - exp (-L) := by ring
  have hwiD : w i * (1 + ((n : ℝ) - 1) * exp (-L)) = 1 := by
    apply mul_left_cancel₀ h1ma
    rw [mul_one]
    exact hkey
  rw [eq_div_iff (ne_of_gt hden)]
  exact hwiD

/-- The magnitude of the equilateral space on `Fin n`:
`|X_n| = n / (1 + (n - 1) * exp (-L))`. -/
def equilateralMagnitude (n : ℕ) (L : ℝ) : ℝ := ∑ i : Fin n, equilateralWeighting n L i

theorem equilateralMagnitude_eq (n : ℕ) (L : ℝ) :
    equilateralMagnitude n L = (n : ℝ) / (1 + ((n : ℝ) - 1) * exp (-L)) := by
  simp only [equilateralMagnitude, equilateralWeighting]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div,
    div_eq_mul_inv]

theorem equilateralMagnitude_one (L : ℝ) : equilateralMagnitude 1 L = 1 := by
  rw [equilateralMagnitude_eq, Nat.cast_one, sub_self, zero_mul, add_zero, div_one]

/-- The n-point formula specializes to Leinster's two-point magnitude at `n = 2`. -/
theorem equilateral_two_consistency (L : ℝ) : equilateralMagnitude 2 L = twoPointMagnitude L := by
  rw [equilateralMagnitude_eq, twoPointMagnitude_eq]
  rw [show ((2 : ℕ) : ℝ) = 2 from by norm_num, show (2 : ℝ) - 1 = 1 from by norm_num, one_mul]

/-- For `n ≥ 2` separated points the magnitude lies strictly between the merged
value `1` and the point count `n`: adding points to an equilateral space moves
the magnitude toward `n`, never past it. -/
theorem equilateralMagnitude_bounds (n : ℕ) (L : ℝ) (hL : 0 < L) (hn : 2 ≤ n) :
    1 < equilateralMagnitude n L ∧ equilateralMagnitude n L < (n : ℝ) := by
  have ha1 : exp (-L) < 1 := exp_lt_one_iff.mpr (by linarith)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hD1 : (1 : ℝ) < 1 + ((n : ℝ) - 1) * exp (-L) := by
    have h1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have h2 : (0 : ℝ) < ((n : ℝ) - 1) * exp (-L) := mul_pos h1 (exp_pos _)
    linarith
  have hD2 : 1 + ((n : ℝ) - 1) * exp (-L) < (n : ℝ) := by
    have h1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have h2 : ((n : ℝ) - 1) * exp (-L) < ((n : ℝ) - 1) * 1 :=
      mul_lt_mul_of_pos_left ha1 h1
    linarith
  have hden : (0 : ℝ) < 1 + ((n : ℝ) - 1) * exp (-L) := by linarith
  rw [equilateralMagnitude_eq n L]
  constructor
  · rw [one_lt_div hden]
    exact hD2
  · rw [div_lt_iff₀ hden]
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    calc (n : ℝ) = (n : ℝ) * 1 := by ring
      _ < (n : ℝ) * (1 + ((n : ℝ) - 1) * exp (-L)) := mul_lt_mul_of_pos_left hD1 hn0

end Equilateral

section NegativeType

/-- Embeddable configurations are always of negative type — the easy direction
of Schoenberg's theorem (1935), already in mathlib as
`inner_sum_smul_sum_smul_of_sum_eq_zero`; assembled here into the
quadratic-form shape used by the star certificate. -/
theorem embedded_negative_type {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {n : Type*} [Fintype n] (p : n → F) (ξ : n → ℝ) (hξ : ∑ i, ξ i = 0) :
    ∑ i, ∑ j, ξ i * ξ j * (‖p i - p j‖ * ‖p i - p j‖) ≤ 0 := by
  have hpol := inner_sum_smul_sum_smul_of_sum_eq_zero p hξ p hξ
  have hL : 0 ≤ ⟪∑ i, ξ i • p i, ∑ i, ξ i • p i⟫_ℝ := by
    rw [real_inner_self_eq_norm_mul_norm]
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [hpol] at hL
  linarith

end NegativeType

section Star

/-- The star metric on four points: `0` is the center, `1 2 3` are leaves;
`d(center, leaf) = 1`, `d(leaf, leaf') = 2` for distinct leaves. -/
def starDist (i j : Fin 4) : ℝ :=
  if i = 0 then (if j = 0 then 0 else 1) else if j = 0 then 1 else if i = j then 0 else 2

/-- Explicit weighting for the star: center `(1 - 2a)/(1 + a)`, leaves `1/(1+a)`,
where `a = exp (-1)`. All weights are strictly positive (below). -/
def starWeight (i : Fin 4) : ℝ :=
  if i = 0 then (1 - 2 * exp (-1)) / (1 + exp (-1)) else 1 / (1 + exp (-1))

/-- `exp (-2) = exp (-1) * exp (-1)` — the leaf–leaf similarity factorizes. -/
private theorem star_exp_two : exp (-(2 : ℝ)) = exp (-1) * exp (-1) := by
  rw [show (-(2 : ℝ)) = (-1 : ℝ) + (-1 : ℝ) by norm_num, exp_add]

theorem star_weight_solves :
    ∀ i : Fin 4, ∑ j : Fin 4, exp (-(starDist i j)) * starWeight j = 1 := by
  have hne : 1 + exp (-1) ≠ 0 := by linarith [exp_pos (-1)]
  intro i
  fin_cases i
  · -- center row: `c + 3 a t = 1`
    simp (config := {decide := true}) [starDist, starWeight, Fin.sum_univ_four, exp_zero] <;>
      field_simp <;> ring
  all_goals
    -- leaf rows: `a c + t + 2 a² t = 1`
    simp (config := {decide := true}) [starDist, starWeight, Fin.sum_univ_four, exp_zero,
      star_exp_two] <;>
    field_simp <;> ring

theorem star_weight_pos (i : Fin 4) : 0 < starWeight i := by
  have ha : 0 < 1 + exp (-1) := by linarith [exp_pos (-1)]
  have he : 2 < exp 1 := by
    have := add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    linarith
  have hlt : exp (-1) < 1 / 2 := by
    rw [exp_neg, inv_eq_one_div]
    exact (one_div_lt_one_div (exp_pos _) (by norm_num)).mpr he
  simp only [starWeight]
  split
  · exact div_pos (by linarith) ha
  · exact one_div_pos.mpr ha

/-- The magnitude of the star metric. -/
def starMagnitude : ℝ := ∑ i : Fin 4, starWeight i

theorem star_magnitude_eq : starMagnitude = 2 * (2 * exp 1 - 1) / (exp 1 + 1) := by
  have hne : exp 1 ≠ 0 := ne_of_gt (exp_pos _)
  have hpos : 0 < exp 1 := exp_pos _
  have hne' : exp 1 + 1 ≠ 0 := by linarith
  have hinv : 0 < (exp 1)⁻¹ := inv_pos.mpr hpos
  have hne2 : 1 + (exp 1)⁻¹ ≠ 0 := by linarith
  simp (config := {decide := true}) [starMagnitude, starWeight, Fin.sum_univ_four]
  try rw [exp_neg]
  field_simp
  ring

theorem star_magnitude_pos : 0 < starMagnitude := by
  show 0 < ∑ i : Fin 4, starWeight i
  exact Finset.sum_pos (fun i _ => star_weight_pos i) Finset.univ_nonempty

/-- Mean-zero witness for the star: `ξ = (3, −1, −1, −1)` — center weight 3,
each leaf −1. -/
def starWitness : Fin 4 → ℝ := fun i => if i = 0 then 3 else -1

theorem starWitness_sum : ∑ i : Fin 4, starWitness i = 0 := by
  simp (config := {decide := true}) [starWitness, Fin.sum_univ_four]
  norm_num

/-- The negative-type defect of the star at `ξ`: `∑ ξᵢ ξⱼ d(i,j)² = 6 > 0`. -/
theorem star_witness_value :
    ∑ i : Fin 4, ∑ j : Fin 4,
      starWitness i * starWitness j * (starDist i j * starDist i j) = 6 := by
  simp (config := {decide := true}) [starWitness, starDist, Fin.sum_univ_four]
  norm_num

/-- The star metric is not of negative type: the mean-zero witness above gives
a strictly positive quadratic form. -/
theorem star_not_negative_type :
    ∃ ξ : Fin 4 → ℝ, ∑ i, ξ i = 0 ∧
      0 < ∑ i, ∑ j, ξ i * ξ j * (starDist i j * starDist i j) :=
  ⟨starWitness, starWitness_sum, by rw [star_witness_value]; norm_num⟩

/-- **The star metric admits no isometric embedding into any real inner product
space.** This is the certificate behind experiment 8: realizability fails where
magnitude survives. -/
theorem star_not_embeddable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {p : Fin 4 → F} (hp : ∀ i j : Fin 4, ‖p i - p j‖ = starDist i j) : False := by
  have hle := embedded_negative_type p starWitness starWitness_sum
  simp_rw [hp] at hle
  rw [star_witness_value] at hle
  linarith

/-- No Euclidean configuration realizes the star metric. -/
theorem star_no_euclidean_embedding :
    ¬ ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
      (p : Fin 4 → F), ∀ i j : Fin 4, ‖p i - p j‖ = starDist i j := by
  rintro ⟨F, _, _, p, hp⟩
  exact star_not_embeddable hp

/-- **Experiment 8, formalized: realizability and magnitude are independent.**
The star metric is not realizable in any Euclidean space, yet it carries a
strictly positive Leinster weighting, so its magnitude exists and is positive. -/
theorem star_independence :
    (¬ ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
        (p : Fin 4 → F), ∀ i j : Fin 4, ‖p i - p j‖ = starDist i j) ∧
      0 < starMagnitude :=
  ⟨star_no_euclidean_embedding, star_magnitude_pos⟩

end Star

/- ## Fiber structure and planar realizability -/

section Fiber

/-- For `n ≥ 2` the magnitude of the equilateral space is strictly increasing in
the side length: separating the points further always increases magnitude. -/
theorem equilateralMagnitude_strictMono (n : ℕ) (hn : 2 ≤ n) :
    StrictMono (equilateralMagnitude n) := by
  intro a b hab
  rw [equilateralMagnitude_eq, equilateralMagnitude_eq]
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by linarith : 0 < n)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have he : exp (-b) < exp (-a) := exp_strictMono.lt_iff_lt.mpr (neg_lt_neg hab)
  have hD1 : (0 : ℝ) < 1 + ((n : ℝ) - 1) * exp (-a) := by
    have := mul_nonneg (le_of_lt hn1) (le_of_lt (exp_pos (-a)))
    linarith
  have hD2 : (0 : ℝ) < 1 + ((n : ℝ) - 1) * exp (-b) := by
    have := mul_nonneg (le_of_lt hn1) (le_of_lt (exp_pos (-b)))
    linarith
  have hD : 1 + ((n : ℝ) - 1) * exp (-b) < 1 + ((n : ℝ) - 1) * exp (-a) := by
    linarith [mul_lt_mul_of_pos_left he hn1]
  have hinv : (1 + ((n : ℝ) - 1) * exp (-a))⁻¹ < (1 + ((n : ℝ) - 1) * exp (-b))⁻¹ := by
    rw [← one_div, ← one_div]
    exact (one_div_lt_one_div hD1 hD2).mpr hD
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_lt_mul_of_pos_left hinv hn'

/-- Every magnitude value strictly between the merged limit `1` and the point
count `n` is attained by exactly one positive side length — the equilateral
spaces form a fiber bundle over the magnitude axis, parameterized by `L`.
The witness is explicit: `L = log (m (n - 1) / (n - m))`. -/
theorem equilateralMagnitude_fiber (n : ℕ) (hn : 2 ≤ n) {m : ℝ} (hm1 : 1 < m)
    (hmn : m < (n : ℝ)) :
    ∃! L : ℝ, 0 < L ∧ equilateralMagnitude n L = m := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by linarith : 0 < n)
    linarith
  have hnm : (0 : ℝ) < (n : ℝ) - m := by linarith
  have hm : (0 : ℝ) < m := by linarith
  have harg1 : (1 : ℝ) < m * ((n : ℝ) - 1) / ((n : ℝ) - m) := by
    rw [one_lt_div hnm]
    nlinarith
  have hx : (0 : ℝ) < m * ((n : ℝ) - 1) / ((n : ℝ) - m) :=
    div_pos (mul_pos hm hn1) hnm
  have hwit : equilateralMagnitude n (log (m * ((n : ℝ) - 1) / ((n : ℝ) - m))) = m := by
    rw [equilateralMagnitude_eq, exp_neg, exp_log hx]
    field_simp [hn0]
    ring
  refine ⟨log (m * ((n : ℝ) - 1) / ((n : ℝ) - m)), ⟨log_pos harg1, hwit⟩, ?_⟩
  intro L hL
  exact (equilateralMagnitude_strictMono n hn).injective (hL.2.trans hwit.symm)

/-- The star's magnitude lies strictly between the merged value `1` and `3`:
numerically `|star| = 2(2e − 1)/(e + 1) ≈ 2.386`. -/
theorem star_magnitude_range : 1 < starMagnitude ∧ starMagnitude < 3 := by
  rw [star_magnitude_eq]
  have h2 : 2 < exp 1 := exp_one_gt_two
  have h3 : exp 1 < 3 := exp_one_lt_three
  have hpos : (0 : ℝ) < exp 1 + 1 := by linarith
  constructor
  · rw [lt_div_iff₀ hpos]
    linarith
  · rw [div_lt_iff₀ hpos]
    linarith

/-- The star's magnitude sits in the triangle fiber: there is a unique positive
side length whose equilateral triangle has magnitude `|star|`. -/
theorem star_fiber_triangle :
    ∃! L : ℝ, 0 < L ∧ equilateralMagnitude 3 L = starMagnitude :=
  equilateralMagnitude_fiber 3 (by norm_num) star_magnitude_range.1
    (by exact_mod_cast star_magnitude_range.2)

/-- Planar coordinates of an equilateral triangle of side `L`: vertex `0` at the
origin, vertex `1` on the positive x-axis, vertex `2` in the upper half-plane. -/
def triComp (L : ℝ) (i : Fin 3) : Fin 2 → ℝ :=
  if i = 0 then fun _ => 0
  else if i = 1 then fun k => if k = 0 then L else 0
  else fun k => if k = 0 then L / 2 else L * sqrt 3 / 2

/-- The realized triangle: three points of the Euclidean plane, one per vertex. -/
def triPoint (L : ℝ) : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  fun i => WithLp.toLp 2 (triComp L i)

/-- The realized triangle has exactly the equilateral distance profile: all six
pairwise distances equal `L`. This is the first explicit realizability
certificate in the development. -/
theorem triPoint_dist (L : ℝ) (hL : 0 < L) (i j : Fin 3) :
    ‖triPoint L i - triPoint L j‖ = equilateralDist 3 L i j := by
  have hsq : ‖triPoint L i - triPoint L j‖ ^ 2 = (equilateralDist 3 L i j) ^ 2 := by
    fin_cases i <;> fin_cases j <;>
      simp (config := {decide := true}) [triPoint, triComp, equilateralDist,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] <;>
      ring_nf <;>
      rw [sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)] <;>
      ring
  have hnn : 0 ≤ equilateralDist 3 L i j := by
    fin_cases i <;> fin_cases j <;> simp [equilateralDist] <;> positivity
  exact (sq_eq_sq₀ (norm_nonneg _) hnn).mp hsq

/-- Every three-point equilateral space is realizable: for each `L > 0` there
are three points of the Euclidean plane with all pairwise distances `L`. -/
theorem equilateral_triangle_realizable (L : ℝ) (hL : 0 < L) :
    ∃ p : Fin 3 → EuclideanSpace ℝ (Fin 2), ∀ i j, ‖p i - p j‖ = equilateralDist 3 L i j :=
  ⟨triPoint L, triPoint_dist L hL⟩

/-- **Magnitude does not determine realizability.** Over the star's magnitude
`≈ 2.386` there is a realizable geometry — an equilateral triangle with that
magnitude embeds isometrically in the Euclidean plane — while the star itself,
of the same magnitude, admits no isometric embedding into any real inner
product space. -/
theorem star_fiber_realizable :
    (∃ (L₀ : ℝ) (p : Fin 3 → EuclideanSpace ℝ (Fin 2)),
        0 < L₀ ∧ equilateralMagnitude 3 L₀ = starMagnitude ∧
        ∀ i j, ‖p i - p j‖ = equilateralDist 3 L₀ i j) ∧
    ¬ ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
      (p : Fin 4 → F), ∀ i j : Fin 4, ‖p i - p j‖ = starDist i j := by
  obtain ⟨L₀, ⟨hL₀, hM⟩, -⟩ := star_fiber_triangle
  exact ⟨⟨L₀, triPoint L₀, hL₀, hM, triPoint_dist L₀ hL₀⟩,
    star_no_euclidean_embedding⟩

end Fiber