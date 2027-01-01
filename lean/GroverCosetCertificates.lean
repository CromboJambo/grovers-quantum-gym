/-
GroverCosetCertificates — kernel-certified orbit-stabilizer structure for the
`grover_coset_search` station (src/grover_coset_search.rs).

Closes the audit §8 Lean-artifact decision (docs/lean/audit-2026-12-15.md):
the station was reset to 0.0.1 / `formalized: false` in Dec 2026 because its
notes described Rust-side verification with no Lean artifact. This library
supplies the artifact — GENERAL theorems about the station's mathematical
structure, not just instance dumps:

  G = (S_m)^k acts on A = {0,…,m−1}^k componentwise (HSPSkeleton's
  `RefactoringGroup k m` / `Program k m`, via mathlib's Pi.mulAction').

Theorems (all axiom receipts clean; build: `lake build GroverCosetCertificates`):

  1. refactoring_transitive            — A is a single orbit of G, for all k, m
                                         (per-slot Equiv.swap construction)
  2. refactoring_hsp_promise           — g•p = h•p ↔ h⁻¹·g ∈ Stab(p), general;
                                         subsumes the station's verify_hsp_promise
  3. refactoring_orbit_stabilizer_identity
                                       — |orbit|·|Stab| = |G| (mathlib's
                                         orbit-stabilizer theorem, instantiated)
  4. refactoring_card_group            — |G| = (m!)^k
  5. refactoring_card_orbit            — |orbit(p)| = m^k  (via transitivity)
  6. refactoring_card_stabilizer       — |Stab(p)| = ((m−1)!)^k for m ≥ 1
                                         (from 3+4+5 and m! = m·(m−1)!)
  7. station_instance_arithmetic       — the station's two verified instances as
                                         exact ℕ arithmetic: (m=4,k=5): 24⁵ =
                                         7962624, 6⁵ = 7776, 4⁵ = 1024,
                                         7962624 = 7776·1024; (m=3,k=2): 36/4/9,
                                         36 = 4·9; S₃ = 6, S₄ = 24 (pure decide)
  8. grover_iterations_1024            — ⌊(π/4)·√1024⌋ = ⌊8π⌋ = 25 from
                                         mathlib's π bounds (pi_gt_d6/pi_lt_d6)

Attributed, not certified here: the station's Grover success-probability bound
(sin² > 0.95 at optimal iterations) is a real-analysis float computation — stays
a Rust checkpoint. Related libraries: HSPSkeleton (structure + stabilizer
membership + equivariant HSP promise), ExprLocallyNameless (orbitFunction,
hsp_promise for the renaming case).

Toolchain: Lean 4.37 / pinned mathlib. Probe: lean/probe-grover-coset.lean.
-/

import HSPSkeleton
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

open MulAction

/-! # Probe — GroverCosetCertificates

Closes the audit §8 `grover_coset_search` Lean-artifact decision with a real artifact:
the station's orbit-stabilizer structure (G = (S_m)^k acting on A = {0,…,m−1}^k) gets
GENERAL theorems — transitivity (A is a single orbit), the HSP promise for all
instances, and the full cardinality chain |orbit|·|Stab| = |G| with
|G| = (m!)^k, |orbit| = m^k, |Stab| = ((m−1)!)^k — plus the station's two verified
instance arithmetic bundles and the Grover iteration count ⌊(π/4)·√1024⌋ = 25 via
mathlib's π bounds. Builds on HSPSkeleton's `Program`/`RefactoringGroup`/
`refactoring_stabilizer` (the Pi.mulAction' pointwise action). -/

-- ---------------------------------------------------------------------------
-- Theorem 1 — transitivity: A is a single orbit of G, for ALL k and m.
-- Per slot, the swap (p i) (q i) carries p to q; `swap_apply_left` is
-- unconditional in mathlib (a = b case: swap a a = 1).
-- ---------------------------------------------------------------------------

theorem refactoring_transitive (k m : ℕ) (p q : Program k m) :
    ∃ g : RefactoringGroup k m, g • p = q :=
  ⟨fun i => Equiv.swap (p i) (q i), funext fun i => Equiv.swap_apply_left _ _⟩

instance refactoring_isPretransitive (k m : ℕ) :
    IsPretransitive (RefactoringGroup k m) (Program k m) where
  exists_smul_eq := refactoring_transitive k m

-- Orbit of a finite group is finite, so its subtype is fintype-able. Provided
-- globally so every statement below mentioning `Fintype.card ↥(orbit …)`
-- synthesizes without proof-local instances.
noncomputable instance refactoring_fintype_orbit (k m : ℕ) (p : Program k m) :
    Fintype ↥(orbit (RefactoringGroup k m) p) :=
  (Finite.finite_mulAction_orbit p).fintype

-- ---------------------------------------------------------------------------
-- Theorem 2 — HSP promise in general form: g•p = h•p ↔ h⁻¹·g ∈ Stab(p).
-- Subsumes the station's `verify_hsp_promise` pair-counting check for every
-- instance (and mirrors ExprLocallyNameless.hsp_promise / HSPSkeleton's
-- equivariant version at the group level).
-- ---------------------------------------------------------------------------

theorem refactoring_hsp_promise (k m : ℕ) (g h : RefactoringGroup k m) (p : Program k m) :
    g • p = h • p ↔ h⁻¹ * g ∈ stabilizer (RefactoringGroup k m) p := by
  constructor
  · intro H
    rw [mem_stabilizer_iff]
    calc (h⁻¹ * g) • p = h⁻¹ • (g • p) := mul_smul _ _ _
      _ = h⁻¹ • (h • p) := by rw [H]
      _ = (h⁻¹ * h) • p := (mul_smul _ _ _).symm
      _ = p := by rw [inv_mul_cancel, one_smul]
  · intro H
    rw [mem_stabilizer_iff] at H
    have hsmul := congr_arg (h • ·) H
    -- hsmul : h • ((h⁻¹ * g) • p) = h • p; LHS = (h * (h⁻¹ * g)) • p = g • p
    simp only [← mul_smul] at hsmul
    have hassoc : h * (h⁻¹ * g) = g := by
      rw [← mul_assoc, mul_inv_cancel, one_mul]
    rw [hassoc] at hsmul
    exact hsmul

-- ---------------------------------------------------------------------------
-- Theorem 3 — orbit-stabilizer identity (mathlib's theorem, instantiated).
-- ---------------------------------------------------------------------------

theorem refactoring_orbit_stabilizer_identity (k m : ℕ) (p : Program k m) :
    Fintype.card (orbit (RefactoringGroup k m) p) *
      Fintype.card (stabilizer (RefactoringGroup k m) p) =
      Fintype.card (RefactoringGroup k m) :=
  card_orbit_mul_card_stabilizer_eq_card_group (RefactoringGroup k m) p

-- ---------------------------------------------------------------------------
-- Theorem 4 — |G| = (m!)^k for all k, m.
-- ---------------------------------------------------------------------------

theorem refactoring_card_group (k m : ℕ) :
    Fintype.card (RefactoringGroup k m) = (Nat.factorial m) ^ k := by
  have hperm : Fintype.card (Equiv.Perm (Fin m)) = Nat.factorial m := by
    rw [← Nat.card_eq_fintype_card, Nat.card_perm, Nat.card_eq_fintype_card,
        Fintype.card_fin]
  calc Fintype.card (RefactoringGroup k m)
      = ∏ _i : Fin k, Fintype.card (Equiv.Perm (Fin m)) := Fintype.card_pi
    _ = (Nat.factorial m) ^ k := by
        rw [hperm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

-- ---------------------------------------------------------------------------
-- Theorem 5 — |orbit(p)| = m^k for all p (transitivity ⇒ orbit = univ).
-- ---------------------------------------------------------------------------

theorem refactoring_card_orbit (k m : ℕ) (p : Program k m) :
    Fintype.card (orbit (RefactoringGroup k m) p) = m ^ k := by
  have hcard : Fintype.card (Program k m) = m ^ k := by
    calc Fintype.card (Fin k → Fin m)
        = ∏ _i : Fin k, Fintype.card (Fin m) := Fintype.card_pi
      _ = ∏ _i : Fin k, m := by simp only [Fintype.card_fin]
      _ = m ^ k := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  -- orbit ≃ Program k m: injective by subtype eta, surjective by transitivity
  have e : ↥(orbit (RefactoringGroup k m) p) ≃ Program k m := by
    apply Equiv.ofBijective (fun x : ↥(orbit (RefactoringGroup k m) p) => x.1)
    constructor
    · intro ⟨a, ha⟩ ⟨b, hb⟩ hab
      exact Subtype.ext hab
    · intro q
      obtain ⟨g, hg⟩ := refactoring_transitive k m p q
      exact ⟨⟨q, ⟨g, hg⟩⟩, rfl⟩
  rw [Fintype.card_congr e]
  exact hcard

-- ---------------------------------------------------------------------------
-- Theorem 6 — |Stab(p)| = ((m−1)!)^k for m ≥ 1. Follows from 3+4+5 and
-- m! = m·(m−1)! (factorial_succ), cancelling m^k ≠ 0.
-- ---------------------------------------------------------------------------

theorem refactoring_card_stabilizer (k m : ℕ) (hm : 1 ≤ m) (p : Program k m) :
    Fintype.card (stabilizer (RefactoringGroup k m) p) = (Nat.factorial (m - 1)) ^ k := by
  have h1 := refactoring_orbit_stabilizer_identity k m p
  rw [refactoring_card_orbit, refactoring_card_group] at h1
  -- h1 : m^k * |Stab| = (m!)^k
  have hfact : Nat.factorial m = m * Nat.factorial (m - 1) := by
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 :=
      Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm)
    exact (Nat.factorial_succ n).symm
  have hpow : (Nat.factorial m) ^ k = m ^ k * (Nat.factorial (m - 1)) ^ k := by
    rw [hfact, mul_pow]
  rw [hpow] at h1
  have hm' : 0 < m := by omega
  exact Nat.mul_left_cancel (pow_pos hm' k) h1

-- ---------------------------------------------------------------------------
-- Theorem 7 — the station's two verified instances, exact arithmetic.
-- Mirrors test_group_order / test_assignment_space_size /
-- test_orbit_stabilizer_algebraic (m=4,k=5: 24⁵ = 7962624, 6⁵ = 7776, 1024) /
-- test_orbit_stabilizer_enumerated (m=3,k=2: 36/4/9) /
-- test_symmetric_group_enumeration (S₃ = 6, S₄ = 24).
-- ---------------------------------------------------------------------------

theorem station_instance_arithmetic :
    (Nat.factorial 4 ^ 5 = 7962624) ∧ (Nat.factorial 3 ^ 5 = 7776) ∧ (4 ^ 5 = 1024) ∧
    (7962624 = 7776 * 1024) ∧ (7962624 % 7776 = 0) ∧
    (Nat.factorial 3 ^ 2 = 36) ∧ (Nat.factorial 2 ^ 2 = 4) ∧ (3 ^ 2 = 9) ∧ (36 = 4 * 9) ∧
    (Nat.factorial 3 = 6) ∧ (Nat.factorial 4 = 24) := by decide

-- ---------------------------------------------------------------------------
-- Theorem 8 — Grover iteration count for N = 1024: ⌊(π/4)·√1024⌋ = ⌊8π⌋ = 25,
-- from mathlib's π bounds (3.141592 < π < 3.141593 ⇒ 25 ≤ 8π < 26). Mirrors
-- test_grover_correct_iterations' iteration-count claim (the success-probability
-- bound stays a Rust float checkpoint — analysis, not finite arithmetic).
-- ---------------------------------------------------------------------------

theorem grover_iterations_1024 : Nat.floor ((Real.pi / 4) * Real.sqrt 1024) = 25 := by
  have hsqrt : Real.sqrt (1024 : ℝ) = 32 := by
    have h : (1024 : ℝ) = (32 : ℝ) ^ 2 := by norm_num
    rw [h, Real.sqrt_sq] <;> norm_num
  rw [hsqrt]
  have hlo : (25 : ℝ) ≤ Real.pi / 4 * 32 := by
    have := Real.pi_gt_d6
    norm_num at this ⊢
    linarith
  have hhi : Real.pi / 4 * 32 < (25 : ℝ) + 1 := by
    have := Real.pi_lt_d6
    norm_num at this ⊢
    linarith
  rw [Nat.floor_eq_iff]
  · exact ⟨hlo, hhi⟩
  · positivity

#print axioms refactoring_transitive
#print axioms refactoring_hsp_promise
#print axioms refactoring_orbit_stabilizer_identity
#print axioms refactoring_card_group
#print axioms refactoring_card_orbit
#print axioms refactoring_card_stabilizer
#print axioms station_instance_arithmetic
#print axioms grover_iterations_1024
