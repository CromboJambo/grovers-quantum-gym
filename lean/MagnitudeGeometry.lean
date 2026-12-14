import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Magnitude geometry — Leinster magnitude and Schoenberg realizability, formalized

Formal companion to experiments 6–8 of the Rust MDS station
(`src/multidimensional_scaling.rs` in this repository). Everything here is
established mathematics:

* **Two-point magnitude** (Leinster, *The magnitude of metric spaces*,
  Documenta Math. **124** (2011), 339–385): for two points at distance `L > 0`,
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

The last two facts together formalize experiment 8's punchline:
**realizability and magnitude are independent invariants.**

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
  field_simp <;> ring

theorem star_magnitude_pos : 0 < starMagnitude := by
  show 0 < ∑ i : Fin 4, starWeight i
  exact Finset.sum_pos (fun i _ => star_weight_pos i) Finset.univ_nonempty

/-- Mean-zero witness for the star: `ξ = (3, −1, −1, −1)` — center weight 3,
each leaf −1. -/
def starWitness : Fin 4 → ℝ := fun i => if i = 0 then 3 else -1

theorem starWitness_sum : ∑ i : Fin 4, starWitness i = 0 := by
  simp (config := {decide := true}) [starWitness, Fin.sum_univ_four] <;> norm_num

/-- The negative-type defect of the star at `ξ`: `∑ ξᵢ ξⱼ d(i,j)² = 6 > 0`. -/
theorem star_witness_value :
    ∑ i : Fin 4, ∑ j : Fin 4,
      starWitness i * starWitness j * (starDist i j * starDist i j) = 6 := by
  simp (config := {decide := true}) [starWitness, starDist, Fin.sum_univ_four] <;> norm_num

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