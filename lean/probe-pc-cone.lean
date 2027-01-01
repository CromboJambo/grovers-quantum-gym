import Mathlib.Tactic

/-! # Probe — ProjectionConvexCertificates increment 4: cone-lift structural checks

Mirrors the certifiable core of `cone_lifts.rs` (family 095, papers 06/08): the
Choi–Lam triple identity b(z,y) = z^TQ(y)z = y^TM(z)y in GENERIC form (the station
checks it at 73 sample points — 3 coordinate + 8 sign vectors + 64 LCG points;
the polynomial identity subsumes all of them at once), the paper's proof landmarks
b(eᵢ,eᵢ) = 1 and b(σ,σ) = 0 on sign vectors, and the dimension/degree bookkeeping
(dim 𝒱 = 23, deg p = 20, deg q = 16).

Division of labor: the sample-based checks (Φ three-way agreement, factorization
p = (det X)·q including singular X, Schur cross-check, slice identity, evenness,
homogeneity at t = 2) remain Rust executable checkpoints — Lean certification would
need a reducing integer-determinant engine (Bareiss over ℤ up to 16×16) plus an LCG
mirror; recorded as a future strengthening. The big theorems (p homogeneous of
degree 20 in 23 variables, hyperbolic w.r.t. e = (I₄,I₄,0), no finite SDP
representation in the original coordinates, exact lift with auxiliary variables)
are attributed external results per the station's own header — not formalization
targets. -/

-- ---------------------------------------------------------------------------
-- Theorem 12 — Choi–Lam triple identity, generic form. b(z,y) expanded exactly
-- as `b_form` computes it (Σzᵢ²yᵢ² + Σzᵢ²y²_(i+1) − 2Σ_(i<j) zᵢyᵢzⱼyⱼ, cyclic);
-- the middle expression is z^TQ(y)z with Q(y)_ii = yᵢ²+y²_(i+1), Q_ij = −yᵢyⱼ;
-- the right expression is y^TM(z)y with M(z) the matrix of b(z,·). All three
-- are the same degree-4 polynomial — `ring` closes both equalities.
-- ---------------------------------------------------------------------------

theorem choi_lam_triple (z₁ z₂ z₃ y₁ y₂ y₃ : ℤ) :
    ((z₁*z₁)*(y₁*y₁) + (z₁*z₁)*(y₂*y₂) + (z₂*z₂)*(y₂*y₂) +
     (z₂*z₂)*(y₃*y₃) + (z₃*z₃)*(y₃*y₃) + (z₃*z₃)*(y₁*y₁) -
      2*((z₁*y₁)*(z₂*y₂) + (z₁*y₁)*(z₃*y₃) + (z₂*y₂)*(z₃*y₃))) =
    (z₁*z₁*(y₁*y₁ + y₂*y₂) + z₂*z₂*(y₂*y₂ + y₃*y₃) + z₃*z₃*(y₃*y₃ + y₁*y₁) -
      2*((z₁*y₁)*(z₂*y₂) + (z₁*y₁)*(z₃*y₃) + (z₂*y₂)*(z₃*y₃))) ∧
    ((z₁*z₁)*(y₁*y₁) + (z₁*z₁)*(y₂*y₂) + (z₂*z₂)*(y₂*y₂) +
     (z₂*z₂)*(y₃*y₃) + (z₃*z₃)*(y₃*y₃) + (z₃*z₃)*(y₁*y₁) -
      2*((z₁*y₁)*(z₂*y₂) + (z₁*y₁)*(z₃*y₃) + (z₂*y₂)*(z₃*y₃))) =
    ((z₁*z₁ + z₃*z₃)*(y₁*y₁) + (z₂*z₂ + z₁*z₁)*(y₂*y₂) +
     (z₃*z₃ + z₂*z₂)*(y₃*y₃) -
      2*((z₁*z₂)*(y₁*y₂) + (z₁*z₃)*(y₁*y₃) + (z₂*z₃)*(y₂*y₃))) := by
  refine ⟨?_, ?_⟩ <;> ring

-- ---------------------------------------------------------------------------
-- Theorem 13 — the paper's proof landmarks: b(eᵢ,eᵢ) = 1 on the three
-- coordinate vectors and b(σ,σ) = 0 on all eight sign vectors (expressions
-- generated from `b_form`'s exact loop structure with components substituted).
-- ---------------------------------------------------------------------------

set_option maxRecDepth 4000 in
theorem choi_lam_landmarks :
    (((1*1)*(1*1) + (1*1)*(0*0) + (0*0)*(0*0) + (0*0)*(0*0) + (0*0)*(0*0) + (0*0)*(1*1)) - 2*((1*1)*(0*0) + (1*1)*(0*0) + (0*0)*(0*0)) = 1) ∧  -- b(e_1, e_1) = 1
    (((0*0)*(0*0) + (0*0)*(1*1) + (1*1)*(1*1) + (1*1)*(0*0) + (0*0)*(0*0) + (0*0)*(0*0)) - 2*((0*0)*(1*1) + (0*0)*(0*0) + (1*1)*(0*0)) = 1) ∧  -- b(e_2, e_2) = 1
    (((0*0)*(0*0) + (0*0)*(0*0) + (0*0)*(0*0) + (0*0)*(1*1) + (1*1)*(1*1) + (1*1)*(0*0)) - 2*((0*0)*(0*0) + (0*0)*(1*1) + (0*0)*(1*1)) = 1) ∧  -- b(e_3, e_3) = 1
    (((-1*-1)*(-1*-1) + (-1*-1)*(-1*-1) + (-1*-1)*(-1*-1) + (-1*-1)*(-1*-1) + (-1*-1)*(-1*-1) + (-1*-1)*(-1*-1)) - 2*((-1*-1)*(-1*-1) + (-1*-1)*(-1*-1) + (-1*-1)*(-1*-1)) = 0) ∧  -- b(-1,-1,-1) = 0
    (((-1*-1)*(-1*-1) + (-1*-1)*(-1*-1) + (-1*-1)*(-1*-1) + (-1*-1)*(1*1) + (1*1)*(1*1) + (1*1)*(-1*-1)) - 2*((-1*-1)*(-1*-1) + (-1*-1)*(1*1) + (-1*-1)*(1*1)) = 0) ∧  -- b(-1,-1,1) = 0
    (((-1*-1)*(-1*-1) + (-1*-1)*(1*1) + (1*1)*(1*1) + (1*1)*(-1*-1) + (-1*-1)*(-1*-1) + (-1*-1)*(-1*-1)) - 2*((-1*-1)*(1*1) + (-1*-1)*(-1*-1) + (1*1)*(-1*-1)) = 0) ∧  -- b(-1,1,-1) = 0
    (((-1*-1)*(-1*-1) + (-1*-1)*(1*1) + (1*1)*(1*1) + (1*1)*(1*1) + (1*1)*(1*1) + (1*1)*(-1*-1)) - 2*((-1*-1)*(1*1) + (-1*-1)*(1*1) + (1*1)*(1*1)) = 0) ∧  -- b(-1,1,1) = 0
    (((1*1)*(1*1) + (1*1)*(-1*-1) + (-1*-1)*(-1*-1) + (-1*-1)*(-1*-1) + (-1*-1)*(-1*-1) + (-1*-1)*(1*1)) - 2*((1*1)*(-1*-1) + (1*1)*(-1*-1) + (-1*-1)*(-1*-1)) = 0) ∧  -- b(1,-1,-1) = 0
    (((1*1)*(1*1) + (1*1)*(-1*-1) + (-1*-1)*(-1*-1) + (-1*-1)*(1*1) + (1*1)*(1*1) + (1*1)*(1*1)) - 2*((1*1)*(-1*-1) + (1*1)*(1*1) + (-1*-1)*(1*1)) = 0) ∧  -- b(1,-1,1) = 0
    (((1*1)*(1*1) + (1*1)*(1*1) + (1*1)*(1*1) + (1*1)*(-1*-1) + (-1*-1)*(-1*-1) + (-1*-1)*(1*1)) - 2*((1*1)*(1*1) + (1*1)*(-1*-1) + (1*1)*(-1*-1)) = 0) ∧  -- b(1,1,-1) = 0
    (((1*1)*(1*1) + (1*1)*(1*1) + (1*1)*(1*1) + (1*1)*(1*1) + (1*1)*(1*1) + (1*1)*(1*1)) - 2*((1*1)*(1*1) + (1*1)*(1*1) + (1*1)*(1*1)) = 0)   -- b(1,1,1) = 0
    := by decide

-- ---------------------------------------------------------------------------
-- Theorem 14 — dimension/degree bookkeeping: dim 𝒱 = dim Sym⁴ + dim Sym⁴ + 3 =
-- 10+10+3 = 23; the p-determinant matrix has entry degree 5 ((det X)·Z: 4+1;
-- Φ_y(adj X): adjugate 3 + Q(y) 2) → deg p = 4·5 = 20 → deg q = 20−4 = 16.
-- ---------------------------------------------------------------------------

theorem cone_bookkeeping :
    (4 * 5 / 2 = 10) ∧ (10 + 10 + 3 = 23) ∧ (4 * 5 = 20) ∧ (20 - 4 = 16) := by decide

#print axioms choi_lam_triple
#print axioms choi_lam_landmarks
#print axioms cone_bookkeeping
