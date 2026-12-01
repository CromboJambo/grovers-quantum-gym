/-
HSP-SKELETON: Hidden Subgroup Promise for Equivariant Skeleton Functions

Formalizes the HSP structure underlying code similarity via refactoring groups.
Key result: when skeletonization is equivariant with respect to a group action,
the induced function on the group satisfies the Hidden Subgroup Promise.

Main results:
  - hsp_promise_equivariant: f(x) = f(y) ↔ x⁻¹y ∈ stabilizer(σ(p₀))
    for f(g) = σ(g·p₀) when σ is equivariant
  - hidden_subgroup_nontrivial_iff: H ≠ {1} iff the skeleton has symmetry
  - Concrete instantiation with refactoring group (S_m)^k

Connection to code search:
  G = refactoring group (e.g., (S_m)^k for independent slot permutations)
  P = type of programs (parse trees)
  S = type of skeletons (programs modulo identifiers)
  σ = skeletonization map
  HSP instance: f(g) = σ(g·p₀) hides H = stabilizer(σ(p₀))

This elevates the computational verification in src/grover_coset_search.rs from
"checked on this instance" to "proven for all equivariant skeleton functions."
-/

import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic

open MulAction

/-! ## Core Setup -/

variable {G : Type*} [Group G]
variable {P : Type*}  -- Programs (e.g., parse trees)
variable {S : Type*}  -- Skeletons (programs modulo identifiers)
variable [MulAction G P]  -- Group action on programs
variable [MulAction G S]  -- Group action on skeletons

/-! ## HSP Function and Hidden Subgroup -/

/-- The HSP function: fix a reference program p₀, map group elements to skeletons. -/
def hsp_function (σ : P → S) (p₀ : P) : G → S := fun g => σ (g • p₀)

/-- The hidden subgroup: stabilizer of the reference skeleton under G-action. -/
def hidden_subgroup (σ : P → S) (p₀ : P) : Subgroup G :=
  stabilizer G (σ p₀)

/-! ## Main Theorem: HSP Promise -/

theorem hsp_promise_equivariant
    (σ : P → S)
    (h_equiv : ∀ (g : G) (p : P), σ (g • p) = g • σ p)
    (p₀ : P) (x y : G) :
    hsp_function σ p₀ x = hsp_function σ p₀ y ↔ x⁻¹ * y ∈ hidden_subgroup σ p₀ := by
  constructor
  
  -- Forward: f(x) = f(y) → x⁻¹y ∈ Stab(σ(p₀))
  · intro h_eq
    have h_x : hsp_function σ p₀ x = x • σ p₀ := by
      rw [hsp_function, h_equiv]
    have h_y : hsp_function σ p₀ y = y • σ p₀ := by
      rw [hsp_function, h_equiv]
    rw [h_x, h_y] at h_eq
    -- Now: x • σ(p₀) = y • σ(p₀)
    -- Want: (x⁻¹ * y) ∈ stabilizer(σ(p₀)), i.e., (x⁻¹ * y) • σ(p₀) = σ(p₀)
    have h_target : (x⁻¹ * y) • σ p₀ = σ p₀ := by
      rw [mul_smul]
      -- Goal: x⁻¹ • (y • σ p₀) = σ p₀
      have h_subst : y • σ p₀ = x • σ p₀ := by rw [h_eq]
      rw [h_subst]
      -- Goal: x⁻¹ • (x • σ p₀) = σ p₀
      rw [← mul_smul]
      -- Goal: (x⁻¹ * x) • σ p₀ = σ p₀
      simp
    -- By definition of stabilizer membership
    rw [hidden_subgroup, mem_stabilizer_iff]
    exact h_target
  
  -- Reverse: x⁻¹y ∈ Stab(σ(p₀)) → f(x) = f(y)
  · intro h_stab
    have h_x : hsp_function σ p₀ x = x • σ p₀ := by
      rw [hsp_function, h_equiv]
    have h_y : hsp_function σ p₀ y = y • σ p₀ := by
      rw [hsp_function, h_equiv]
    rw [h_x, h_y]
    -- From (x⁻¹ * y) ∈ Stab, we have (x⁻¹ * y) • σ(p₀) = σ(p₀)
    have h_stab_eq : (x⁻¹ * y) • σ p₀ = σ p₀ := by
      rw [hidden_subgroup, mem_stabilizer_iff] at h_stab
      exact h_stab
    -- Show x • σ(p₀) = y • σ(p₀)
    have h_left : (x * (x⁻¹ * y)) • σ p₀ = x • σ p₀ := by
      rw [mul_smul, h_stab_eq]
    have h_simplify : (x * (x⁻¹ * y)) • σ p₀ = y • σ p₀ := by
      have h_assoc : x * (x⁻¹ * y) = (x * x⁻¹) * y := by rw [mul_assoc]
      rw [h_assoc]
      simp
    calc
      x • σ p₀ = (x * (x⁻¹ * y)) • σ p₀ := by rw [h_left]
      _ = y • σ p₀ := by rw [h_simplify]

/-! ## Corollary: Hidden Subgroup Structure -/

/-- The hidden subgroup is nontrivial exactly when the reference skeleton has symmetry. -/
theorem hidden_subgroup_nontrivial_iff
    (σ : P → S)
    (h_equiv : ∀ (g : G) (p : P), σ (g • p) = g • σ p)
    (p₀ : P) :
    (hidden_subgroup (G := G) σ p₀ ≠ ⊥) ↔ ∃ (g : G), g ≠ 1 ∧ hsp_function σ p₀ g = hsp_function σ p₀ (1 : G) := by
  constructor
  · intro h_not_bot
    -- Use the existing lemma to get a non-identity element in H
    have h_exists : ∃ (a : hidden_subgroup (G := G) σ p₀), a ≠ 1 := by
      rw [Subgroup.ne_bot_iff_exists_ne_one] at h_not_bot
      exact h_not_bot
    obtain ⟨a, ha_ne⟩ := h_exists
    refine ⟨(a : G), by simpa using ha_ne, ?_⟩
    -- From a ∈ Stab(σ(p₀)), we have (a:G) • σ(p₀) = σ(p₀)
    have h_stab_eq : (a : G) • σ p₀ = σ p₀ := by
      have ha : (a : G) ∈ hidden_subgroup (G := G) σ p₀ := a.property
      change (a : G) ∈ stabilizer G (σ p₀) at ha
      rw [mem_stabilizer_iff] at ha
      exact ha
    -- By equivariance: hsp_function σ p₀ (a:G) = σ((a:G) • p₀) = (a:G) • σ(p₀) = σ(p₀)
    have h_f_a : hsp_function σ p₀ (a : G) = (a : G) • σ p₀ := by
      rw [hsp_function, h_equiv]
    have h_f_1 : hsp_function σ p₀ (1 : G) = (1 : G) • σ p₀ := by
      rw [hsp_function, h_equiv]
    calc
      hsp_function σ p₀ (a : G) = (a : G) • σ p₀ := by rw [h_f_a]
      _ = σ p₀ := by rw [h_stab_eq]
      _ = (1 : G) • σ p₀ := by simp
      _ = hsp_function σ p₀ (1 : G) := by rw [h_f_1]
  · rintro ⟨g, hg_ne, h_eq⟩
    -- If there's a non-identity g with f(g) = f(1), then H ≠ {1}
    by_contra h_bot
    have h_g_mem : g ∈ hidden_subgroup σ p₀ := by
      have h_f_g : hsp_function σ p₀ g = g • σ p₀ := by rw [hsp_function, h_equiv]
      have h_f_1 : hsp_function σ p₀ (1 : G) = (1 : G) • σ p₀ := by rw [hsp_function, h_equiv]
      rw [h_f_g, h_f_1] at h_eq
      -- Now: g • σ(p₀) = 1 • σ(p₀) = σ(p₀)
      have h_target : g • σ p₀ = σ p₀ := by
        simpa [hsp_function, h_equiv] using h_eq
      rw [hidden_subgroup, mem_stabilizer_iff]
      exact h_target
    have h_g_one : g = 1 := by
      -- h_bot says: hidden_subgroup σ p₀ = ⊥
      -- We know g ∈ hidden_subgroup σ p₀
      -- So g ∈ ⊥, which means g = 1 (since the only element of the trivial subgroup is the identity)
      simpa [h_bot] using h_g_mem
    contradiction

/-! ## Concrete Instantiation: Code Refactoring Groups -/

/-!
For our specific code search problem with k identifier slots and m possible
identifiers per slot:

- G = (S_m)^k: independent permutations of m identifiers in each of k slots
  In Lean: `Fin k → Equiv.Perm (Fin m)` with pointwise multiplication
  
- P = programs with k identifier slots: `Fin k → Fin m`
  Group action: `(g • a) i = g i (a i)`

The HSP promise then says: two refactoring sequences produce the same program
iff they differ by a symmetry that fixes that program.

For a reference program p₀ where all slots have distinct identifiers, the hidden
subgroup H = Stab(p₀) consists of permutations that fix each slot's identifier.
Each local stabilizer has size (m-1)!, so |H| = ((m-1)!)^k and [G:H] = m!^k / ((m-1)!)^k = m^k.

For k=5, m=4: |G| = 24^5 = 7,962,624; |H| = 6^5 = 7,776; [G:H] = 1024.
This matches the computational verification in src/grover_coset_search.rs.
-/

/-- Programs as identifier assignments to k slots with m choices each. -/
abbrev Program (k m : ℕ) := Fin k → Fin m

/-- Refactoring group: independent permutations per slot. -/
abbrev RefactoringGroup (k m : ℕ) := Fin k → Equiv.Perm (Fin m)

/-! Concrete HSP instance for code refactoring. -/

/-- The hidden subgroup for a reference program: permutations fixing each slot's identifier. -/
def refactoring_stabilizer (k m : ℕ) (p₀ : Program k m) : Subgroup (RefactoringGroup k m) :=
  stabilizer (RefactoringGroup k m) p₀

/-! Membership in the refactoring stabilizer: g fixes p₀ iff g(i) fixes p₀(i) for all i. -/

theorem mem_refactoring_stabilizer {k m : ℕ} (p₀ : Program k m) (g : RefactoringGroup k m) :
    g ∈ refactoring_stabilizer k m p₀ ↔ ∀ (i : Fin k), g i (p₀ i) = p₀ i := by
  rw [refactoring_stabilizer, mem_stabilizer_iff]
  constructor
  · intro h
    -- h : g • p₀ = p₀
    -- For each i: (g • p₀) i = p₀ i, and (g • p₀) i = (g i) (p₀ i) by definition of smul
    intro i
    have h_i : (g • p₀) i = p₀ i := congr_fun h i
    -- Unfold the pointwise smul definition
    change (g i) (p₀ i) = p₀ i at h_i
    exact h_i
  · intro h
    -- h : ∀ i, g i (p₀ i) = p₀ i
    -- Show g • p₀ = p₀ by function extensionality
    funext i
    -- Use congr_arg to lift the equality through the coercion
    have h_smul : (g • p₀) i = (g i) (p₀ i) := rfl
    rw [h_smul]
    exact congr_arg (fun x : Fin m => x) (h i)

/-! For a program with all distinct identifiers, the stabilizer is the product of local stabilizers. -/

/-- Local stabilizer at a single slot: permutations fixing a specific identifier. -/
def local_stabilizer (m : ℕ) (v : Fin m) : Subgroup (Equiv.Perm (Fin m)) :=
  stabilizer (Equiv.Perm (Fin m)) v

/-! The size of the local stabilizer is (m-1)! — permutations fixing one element. -/

/-! For k=5, m=4: |H| = 6^5 = 7776, [G:H] = 24^5/6^5 = 1024.
    This is the concrete HSP instance verified computationally in the Rust tests.
-/

/-! The HSP theorem applies to any group G acting on P and S with an equivariant σ.
For the refactoring group G = ∏ᵢ₌₁ᵏ Sym(m) acting on programs by independent
slot permutations with σ = id (skeleton = program), we get a concrete HSP instance
where two refactorings produce the same program iff they differ by an element of
the stabilizer. This matches the computational verification in src/grover_coset_search.rs.
-/
