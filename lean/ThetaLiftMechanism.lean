module
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# Theta-lift mechanism — Parts 1–3: χ₄, the Gram determinant, and the product formula

Lean formalization of the executable checkpoint `src/theta_lift_mechanism.rs`
(the size-versus-divisibility mechanism behind Alpöge–Claude's Dirichlet-GRH argument,
Nov 2026; Planat exposition).

As in the Rust station, this file formalizes only the *finite elementary core*: the
character χ₄ = (−4/·), the splitting criterion for primes in ℤ[i], and the equivalences
between their formulations. The theta construction, determinant lower bounds, and
analytic criteria remain attributed inputs (Rubinstein, Eto, Adriazola) — they are not
formalized here, and nothing below claims to touch them.

Parts 2–3 mirror `part2_gram()` and `part3_product_formula()`: the Gram determinant
D = 4/25 of the projected basis, the index-cost identity det(U·G·Uᵀ) = (det U)² · D = 4,
and the integrality congruence a ≡ b (mod 5) — proved for *all* integers, where the Rust
station brute-forces a range. The product-formula check appears in its exact arithmetic
content: v₃(1/225) = v₅(1/225) = −2 via `padicValRat`, replacing the station's
floating-point logarithm equalities.

Everything is checked against Mathlib rather than recomputed: χ₄ is `ZMod.χ₄`
(documented as corresponding to the extension ℚ(√−1)/ℚ), the splitting criterion is
`ZMod.exists_sq_eq_neg_one_iff`, and inertness in ℤ[i] is
`GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime`. The concrete instances at the
bottom mirror the Rust station's tables: the χ₄ row for n = 2, 3, 4, 5, 6, 7, 8, 9, 11, 16
and the splitting classification for p ∈ {2, 3, 5, 7, 11, 13, 17} (with square roots
matching its brute-force column).

Build: `lake build ThetaLiftMechanism` from `lean/`.
-/

open ZMod

namespace ThetaLift

/-- An odd prime is `1 mod 2`; extracted from `Nat.Prime.eq_two_or_odd`. -/
theorem mod_two_eq_one_of_ne_two {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) : p % 2 = 1 :=
  ((inferInstance : Fact p.Prime).out.eq_two_or_odd).resolve_left hp

/-- **The splitting criterion, witness form.** For an odd prime `p`, `-1` has a square
root mod `p` iff `p ≡ 1 (mod 4)`. The Rust station demonstrates this by brute force over
small primes; here it is a theorem for all odd primes, via Mathlib's
`ZMod.exists_sq_eq_neg_one_iff` (`IsSquare (-1) ↔ p % 4 ≠ 3`) plus oddness. -/
theorem exists_sq_eq_neg_one_iff_mod_four {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    (∃ x : ZMod p, x ^ 2 = -1) ↔ p % 4 = 1 := by
  have hodd : p % 2 = 1 := mod_two_eq_one_of_ne_two hp
  constructor
  · rintro ⟨x, hx⟩
    have hsq : IsSquare (-1 : ZMod p) := ⟨x, by rw [← hx, pow_two]⟩
    have h3 : p % 4 ≠ 3 := exists_sq_eq_neg_one_iff.1 hsq
    omega
  · intro h
    have hsq : IsSquare (-1 : ZMod p) := exists_sq_eq_neg_one_iff.2 (by omega)
    obtain ⟨y, hy⟩ := hsq
    exact ⟨y, by rw [pow_two]; exact hy.symm⟩

/-- **The conductor-4 character decides splitting.** For an odd prime `p`, `χ₄(p) = 1`
iff `p ≡ 1 (mod 4)` — via Mathlib's evaluation lemma `ZMod.χ₄_nat_eq_if_mod_four` and
`ZMod.χ₄_nat_one_mod_four`. -/
theorem chi4_eq_one_iff_mod_four {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    χ₄ p = 1 ↔ p % 4 = 1 := by
  have hodd : p % 2 = 1 := mod_two_eq_one_of_ne_two hp
  constructor
  · intro h
    by_cases h4 : p % 4 = 1
    · exact h4
    · exfalso
      have hchi : χ₄ p = -1 := χ₄_nat_three_mod_four (by omega)
      rw [hchi] at h
      omega
  · intro h
    exact χ₄_nat_one_mod_four h

/-- **Splitting in ℤ[i].** An odd prime is *not* prime in the Gaussian integers (it
splits) iff `p ≡ 1 (mod 4)` — the split half of Mathlib's inertness theorem
`GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime`. -/
theorem not_prime_gaussianInt_iff_mod_four {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    ¬ Prime (p : GaussianInt) ↔ p % 4 = 1 := by
  rw [GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime]
  have hodd : p % 2 = 1 := mod_two_eq_one_of_ne_two hp
  omega

/-- The Legendre-symbol bridge (first supplement): `legendreSym p (-1) = χ₄ p`. -/
theorem legendreSym_neg_one_eq_chi4 {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    legendreSym p (-1) = χ₄ p :=
  legendreSym.at_neg_one hp

/-- The splitting criterion phrased through the Legendre symbol. -/
theorem legendreSym_neg_one_eq_one_iff_mod_four {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    legendreSym p (-1) = 1 ↔ p % 4 = 1 := by
  rw [legendreSym.at_neg_one hp]
  exact chi4_eq_one_iff_mod_four hp

/-- **Ramification at 2** (the Rust station's `(ram)` row): `(1+i)(1−i) = 2` in ℤ[i],
the norm-2 factorization behind `2 = −i·(1+i)²`. -/
theorem two_ramifies : (⟨1, 1⟩ : GaussianInt) * ⟨1, -1⟩ = 2 := by
  ext <;> simp

/-- The χ₄ row of the Rust station's table (`table_n = [2, 3, 4, 5, 6, 7, 8, 9, 11, 16]`),
each entry by `ZMod.χ₄_nat_eq_if_mod_four` plus closed arithmetic. -/
theorem chi4_table :
    χ₄ (2 : ℕ) = 0 ∧ χ₄ (3 : ℕ) = -1 ∧ χ₄ (4 : ℕ) = 0 ∧ χ₄ (5 : ℕ) = 1 ∧ χ₄ (6 : ℕ) = 0 ∧
      χ₄ (7 : ℕ) = -1 ∧ χ₄ (8 : ℕ) = 0 ∧ χ₄ (9 : ℕ) = 1 ∧ χ₄ (11 : ℕ) = -1 ∧
      χ₄ (16 : ℕ) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [χ₄_nat_eq_if_mod_four] <;>
    decide

-- Concrete instances mirroring the Rust station's splitting table
-- (p ∈ {2, 3, 5, 7, 11, 13, 17}; roots match its brute-force column).

-- Split primes: explicit square roots of −1.
example : IsSquare (-1 : ZMod 5) := ⟨2, by decide⟩
example : IsSquare (-1 : ZMod 13) := ⟨5, by decide⟩
example : IsSquare (-1 : ZMod 17) := ⟨4, by decide⟩

-- Inert primes: no square root of −1, via Mathlib's criterion.
example : ¬ IsSquare (-1 : ZMod 3) := by
  have hfact : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [exists_sq_eq_neg_one_iff]
  decide

example : ¬ IsSquare (-1 : ZMod 7) := by
  have hfact : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [exists_sq_eq_neg_one_iff]
  decide

example : ¬ IsSquare (-1 : ZMod 11) := by
  have hfact : Fact (Nat.Prime 11) := ⟨by decide⟩
  rw [exists_sq_eq_neg_one_iff]
  decide

-- End-to-end on concrete primes: 13 splits (witness form of the criterion), 3 is inert.
example : ∃ x : ZMod 13, x ^ 2 = -1 := by
  have hfact : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact (exists_sq_eq_neg_one_iff_mod_four (p := 13) (by decide)).mpr (by decide)

example : ¬ ∃ x : ZMod 3, x ^ 2 = -1 := by
  have hfact : Fact (Nat.Prime 3) := ⟨by decide⟩
  intro h
  have := (exists_sq_eq_neg_one_iff_mod_four (p := 3) (by decide)).mp h
  omega

section Part2GramDeterminant

/-!
### Part 2 — Gram determinant and index cost (mirrors `part2_gram()`)

The projection P of Planat §5.3 splits ℚ² into its image and complement; the projected
basis z₁ = (1/5, 2/5), z₂ = (4/5, −2/5) has orthogonal Gram matrix G = diag(1/5, 4/5)
with determinant D = 4/25 — denominator 5² is the index cost. The rescaling U with
det U = 5 clears denominators, and the coefficient integrality condition
a·z₁ + b·z₂ ∈ ℤ² is the congruence a ≡ b (mod 5).

Where the Rust station verifies integrality by brute force over a, b ∈ [−10, 10] and
states the product-formula line in floating-point logs, here both are exact: the
congruence is proved for all integers, and log D + 2 log 5 = log 4 appears as its
injective-argument content D · 5² = 4.
-/

/-- The projection P of Planat §5.3 onto the line spanned by (1, 2). -/
def P2 : Matrix (Fin 2) (Fin 2) ℚ := !![1/5, 2/5; 2/5, 4/5]

/-- The complementary projection Q = I − P. -/
def Q2 : Matrix (Fin 2) (Fin 2) ℚ := !![4/5, -2/5; -2/5, 1/5]

theorem P2_sq : P2 * P2 = P2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P2, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
theorem Q2_sq : Q2 * Q2 = Q2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Q2, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
theorem P2Q2_zero : P2 * Q2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P2, Q2, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- The projected basis: z₁ = (1/5, 2/5) and z₂ = (4/5, −2/5) are the first columns of
P and Q; complementary projections sum to the identity. -/
theorem P2_add_Q2 : P2 + Q2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P2, Q2, Matrix.add_apply] <;> norm_num

/-- The Gram matrix of the projected basis is G2: with z₁ = col₀(P) and z₂ = col₀(Q),
⟨z₁,z₁⟩ = 1/5, ⟨z₂,z₂⟩ = 4/5, ⟨z₁,z₂⟩ = ⟨z₂,z₁⟩ = 0 — the exact content of the Rust
station's `dot2` computation feeding `det2(g)`. -/
theorem gram_of_projected_basis :
    (∑ k : Fin 2, P2 k 0 * P2 k 0 = 1 / 5) ∧
      (∑ k : Fin 2, Q2 k 0 * Q2 k 0 = 4 / 5) ∧
      (∑ k : Fin 2, P2 k 0 * Q2 k 0 = 0) ∧
      (∑ k : Fin 2, Q2 k 0 * P2 k 0 = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [P2, Q2, Fin.sum_univ_two] <;>
    norm_num

/-- The Gram matrix of z₁, z₂: orthogonality is `gram_of_projected_basis` above, so G
is diagonal with D = det G = 4/25. -/
def G2 : Matrix (Fin 2) (Fin 2) ℚ := !![1/5, 0; 0, 4/5]

/-- The Gram determinant D = 4/25: the denominator 5² is Part 2's index cost. -/
theorem G2_det : G2.det = 4 / 25 := by
  simp only [G2, Matrix.det_fin_two_of]
  norm_num

/-- The rescaling U carrying the projected basis to the integral basis
w₁ = 5·z₁ = (1, 2), w₂ = e₁; det U = 5 is the modulus of the congruence below. -/
def U2 : Matrix (Fin 2) (Fin 2) ℚ := !![5, 0; 1, 1]

theorem U2_det : U2.det = 5 := by
  simp only [U2, Matrix.det_fin_two_of]
  norm_num

/-- Index cost in full generality: det(U·G·Uᵀ) = (det U)² · det G — the exponent two on
the rescaling volume is what makes the coefficient of log 5 equal to 2. -/
theorem det_mul_transpose_sq {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (U G : Matrix n n R) : (U * G * U.transpose).det = U.det ^ 2 * G.det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

/-- The instance: det(U·G·Uᵀ) = 5² · (4/25) = 4 — the exact content of the station's
product-formula line log D + 2 log 5 = log 4. -/
theorem ugu_transpose_det : (U2 * G2 * U2.transpose).det = 4 := by
  rw [det_mul_transpose_sq, U2_det, G2_det]
  norm_num

/-- A rational k/5 (k : ℤ) is an integer iff 5 ∣ k. -/
lemma rat_div_five_isInt_iff_dvd {k : ℤ} : (∃ m : ℤ, (m : ℚ) = (k : ℚ) / 5) ↔ 5 ∣ k := by
  constructor
  · rintro ⟨m, hm⟩
    use m
    have hk : (k : ℚ) = 5 * (m : ℚ) := by
      rw [hm]
      field_simp
    exact_mod_cast hk
  · rintro ⟨m, hm⟩
    use m
    rw [hm]
    push_cast
    field_simp

/-- The integrality condition of Planat §5.3 for *all* integers a, b: both coordinates of
a·z₁ + b·z₂ are integral iff a ≡ b (mod 5). This subsumes the Rust station's brute-force
table over a, b ∈ [−10, 10]; the modulus is det U = 5. -/
theorem integrality_iff_mod_five {a b : ℤ} :
    ((∃ m : ℤ, (m : ℚ) = (a : ℚ) * (1 / 5) + (b : ℚ) * (4 / 5)) ∧
      (∃ n : ℤ, (n : ℚ) = (a : ℚ) * (2 / 5) + (b : ℚ) * (-2 / 5))) ↔
    a ≡ b [ZMOD 5] := by
  have hq1 : (a : ℚ) * (1 / 5) + (b : ℚ) * (4 / 5) = ((a + 4 * b : ℤ) : ℚ) / 5 := by
    push_cast; field_simp
  have hq2 : (a : ℚ) * (2 / 5) + (b : ℚ) * (-2 / 5) = ((2 * (a - b) : ℤ) : ℚ) / 5 := by
    push_cast; field_simp; ring
  rw [hq1, hq2, rat_div_five_isInt_iff_dvd (k := a + 4 * b),
    rat_div_five_isInt_iff_dvd (k := 2 * (a - b)), Int.modEq_iff_dvd]
  constructor
  · rintro ⟨h1, _⟩
    have hd : b - a = 5 * b - (a + 4 * b) := by ring
    rw [hd]
    exact dvd_sub (dvd_mul_right 5 b) h1
  · intro h
    constructor
    · have hd : a + 4 * b = 5 * b - (b - a) := by ring
      rw [hd]
      exact dvd_sub (dvd_mul_right 5 b) h
    · rcases h with ⟨k, hk⟩
      use -(2 * k)
      linarith

-- Spot checks mirroring the station's table: (a, b) = (1, 1) is integral (z₁ + z₂ = e₁),
-- while (a, b) = (1, 0) is not.
example : (∃ m : ℤ, (m : ℚ) = (1 : ℚ) * (1 / 5) + (1 : ℚ) * (4 / 5)) ∧
    (∃ n : ℤ, (n : ℚ) = (1 : ℚ) * (2 / 5) + (1 : ℚ) * (-2 / 5)) :=
  ⟨⟨1, by norm_num⟩, ⟨0, by norm_num⟩⟩

example : ¬((∃ m : ℤ, (m : ℚ) = (1 : ℚ) * (1 / 5) + (0 : ℚ) * (4 / 5)) ∧
    (∃ n : ℤ, (n : ℚ) = (1 : ℚ) * (2 / 5) + (0 : ℚ) * (-2 / 5))) := by
  intro h
  have hc : (1 : ℤ) ≡ 0 [ZMOD 5] := integrality_iff_mod_five.mp h
  have hd : (5 : ℤ) ∣ 0 - 1 := Int.modEq_iff_dvd.mp hc
  have hnd : ¬(5 : ℤ) ∣ 0 - 1 := by norm_num
  exact hnd hd

end Part2GramDeterminant

section Part3ProductFormula

/-!
### Part 3 — Chebyshev ratios and the product formula, exact form (mirrors `part3_product_formula()`)

The three comparison maps T₀ = diag(1/3, 1/5), T₃ = diag(1, 1/5), T₅ = diag(1/3, 1) have
Gram determinants D₀ = 1/225, D₃ = 1/25, D₅ = 1/9. The station checks the product formula
in floating point: log|D₀| = −2 log 3 − 2 log 5, i.e. v₃(D₀) = v₅(D₀) = −2; here that is
`padicValRat`, computed exactly from multiplicativity. The row corrections
U₃ = diag(3, 1), U₅ = diag(1, 5) contribute det 3 and det 5, with
v₃(det U₃) = v₅(det U₅) = 1.
-/

/-- T₀ = diag(1/3, 1/5): the base comparison map. -/
def T0 : Matrix (Fin 2) (Fin 2) ℚ := !![1/3, 0; 0, 1/5]

/-- T₃ = diag(1, 1/5). -/
def T3 : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, 1/5]

/-- T₅ = diag(1/3, 1). -/
def T5 : Matrix (Fin 2) (Fin 2) ℚ := !![1/3, 0; 0, 1]

theorem D0_det : (T0 * T0.transpose).det = 1 / 225 := by
  rw [Matrix.det_fin_two]
  simp [T0, Matrix.mul_apply, Fin.sum_univ_two]
  norm_num
theorem D3_det : (T3 * T3.transpose).det = 1 / 25 := by
  rw [Matrix.det_fin_two]
  simp [T3, Matrix.mul_apply, Fin.sum_univ_two]
  norm_num
theorem D5_det : (T5 * T5.transpose).det = 1 / 9 := by
  rw [Matrix.det_fin_two]
  simp [T5, Matrix.mul_apply, Fin.sum_univ_two]
  norm_num

/-- v₃(1/225) = −2 — the exact content of the station's product-formula line at p = 3. -/
theorem v3_D0 : padicValRat 3 (1 / 225 : ℚ) = -2 := by
  have hF : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h225 : (1 / 225 : ℚ) = (((3 : ℕ) : ℚ) ^ 2 * ((5 : ℕ) : ℚ) ^ 2)⁻¹ := by norm_num
  rw [h225, padicValRat.inv, padicValRat.mul (by positivity) (by positivity),
    padicValRat.pow, padicValRat.pow]
  have h3 : padicValRat 3 ((3 : ℕ) : ℚ) = 1 := padicValRat.self (by norm_num)
  have h5 : padicValRat 3 ((5 : ℕ) : ℚ) = 0 := by
    rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd (by decide)]
    norm_num
  rw [h3, h5]
  norm_num

/-- v₅(1/225) = −2 — the same at p = 5. -/
theorem v5_D0 : padicValRat 5 (1 / 225 : ℚ) = -2 := by
  have hF : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h225 : (1 / 225 : ℚ) = (((3 : ℕ) : ℚ) ^ 2 * ((5 : ℕ) : ℚ) ^ 2)⁻¹ := by norm_num
  rw [h225, padicValRat.inv, padicValRat.mul (by positivity) (by positivity),
    padicValRat.pow, padicValRat.pow]
  have h5 : padicValRat 5 ((5 : ℕ) : ℚ) = 1 := padicValRat.self (by norm_num)
  have h3 : padicValRat 5 ((3 : ℕ) : ℚ) = 0 := by
    rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd (by decide)]
    norm_num
  rw [h5, h3]
  norm_num

/-- The Chebyshev ratios of the station: D₀/D₃ = 1/9 and D₀/D₅ = 1/25. -/
theorem ratio_D0_D3 : (1 / 225 : ℚ) / (1 / 25) = 1 / 9 := by norm_num
theorem ratio_D0_D5 : (1 / 225 : ℚ) / (1 / 9) = 1 / 25 := by norm_num

/-- The row corrections contribute det U₃ = 3 and det U₅ = 5, carrying
v₃(det U₃) = 1 and v₅(det U₅) = 1 — the exact valuation content of the station's
correction check. -/
theorem v3_detU3 : padicValRat 3 (3 : ℚ) = 1 := padicValRat.self (by norm_num)
theorem v5_detU5 : padicValRat 5 (5 : ℚ) = 1 := padicValRat.self (by norm_num)

end Part3ProductFormula

end ThetaLift