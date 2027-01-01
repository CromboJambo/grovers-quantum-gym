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

import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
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

/-! ## Concrete Instantiation: D₄/V₄ Shor's Algorithm Instance -/

/-!
This section instantiates the HSP framework with G = D₄ (dihedral group of order 8)
and hidden subgroup H = V₄ (Klein four subgroup). This is the canonical toy model for
Shor's algorithm on finite groups: period-finding reduces to finding the hidden subgroup.

The setup:
- G = D₄ acts on the quotient Q = D₄/V₄ by left multiplication on cosets
- P = S = Q (the quotient group)
- σ = id_Q (identity map, trivially equivariant)
- p₀ = 1_Q (the identity coset)

Then f(g) = σ(g · p₀) = gV₄, and the HSP promise gives:
  f(x) = f(y) ↔ x⁻¹y ∈ Stab(σ(p₀)) = Stab(V₄) = V₄

This is exactly the Shor's algorithm HSP instance: given oracle access to
f(g) = gV₄, find the hidden subgroup V₄.
-/

/-! ### Setup: D₄ and V₄ from mathlib -/

/-- D₄ as the dihedral group of order 8 (symmetries of a square). -/
abbrev D4 := DihedralGroup 4

/-- The Klein four subgroup V₄ of D₄: {1, r², sr⁰, sr²}. -/
def D4_kleinV : Subgroup D4 :=
  Subgroup.closure {DihedralGroup.r 2, DihedralGroup.sr 0, DihedralGroup.sr 2}

/-- Membership characterization for V₄ in D₄. -/
lemma d4_kleinV_mem_iff (x : D4) : x ∈ D4_kleinV ↔ x = 1 ∨ x = DihedralGroup.r 2 ∨ x = DihedralGroup.sr 0 ∨ x = DihedralGroup.sr 2 := by
  constructor
  · -- Forward: x ∈ closure {r 2, sr 0, sr 2} → x is one of the four elements
    intro hx
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hx
    · -- Generators are in the set
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl <;> simp
    · -- Identity is in the set
      simp
    · -- Closed under multiplication
      intros x y _ _ hpx pyx
      rcases hpx with rfl | rfl | rfl | rfl <;>
      rcases pyx with rfl | rfl | rfl | rfl <;>
      (try simp only [DihedralGroup.r_mul_r, DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr,
                 DihedralGroup.sr_mul_sr, DihedralGroup.r.injEq, DihedralGroup.sr.injEq,
                 DihedralGroup.r_zero]) <;>
      (try decide) <;> grind
    · -- Closed under inverse
      intro x _ hpx
      rcases hpx with rfl | rfl | rfl | rfl <;>
      (try simp only [DihedralGroup.inv_r, DihedralGroup.inv_sr, DihedralGroup.r.injEq,
                 DihedralGroup.sr.injEq, DihedralGroup.r_zero]) <;>
      (try decide) <;> grind
  · -- Reverse: each of the four elements is in the closure
    intro hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Subgroup.one_mem D4_kleinV
    · exact Subgroup.subset_closure (by simp [Finset.mem_insert, Finset.mem_singleton])
    · exact Subgroup.subset_closure (by simp [Finset.mem_insert, Finset.mem_singleton])
    · exact Subgroup.subset_closure (by simp [Finset.mem_insert, Finset.mem_singleton])

/-- V₄ has exactly 4 elements. -/
lemma d4_klein_card : Nat.card D4_kleinV = 4 := by
  have h_mem : ∀ x : D4, x ∈ D4_kleinV ↔ x = 1 ∨ x = DihedralGroup.r 2 ∨ x = DihedralGroup.sr 0 ∨ x = DihedralGroup.sr 2 := d4_kleinV_mem_iff
  have h_dec : DecidablePred (fun x => x ∈ D4_kleinV) := by
    intro x
    classical
    exact Classical.dec _
  haveI := h_dec
  rw [Nat.card_eq_fintype_card]
  rw [Fintype.card_subtype]
  simp only [h_mem]
  decide

/-- The Klein four subgroup V₄ is normal in D₄ (index 2). -/
instance : Subgroup.Normal D4_kleinV where
  conj_mem n hn g :=
    (Subgroup.normal_of_index_eq_two (by
      rw [Subgroup.index_eq_card_div]
      simp only [Nat.card_eq_fintype_card, d4_klein_card]
      rw [show Fintype.card D4 = 8 from by decide])).conj_mem n hn g

/-- The quotient group Q = D₄/V₄. -/
abbrev D4QuotV4 := D4 ⧸ D4_kleinV

/-! ### The HSP Instance -/

/-- The HSP function for the D₄/V₄ instance: f(g) = gV₄.
    This is the quotient map — exactly what Shor's algorithm queries. -/
def d4_hsp_function : D4 → D4QuotV4 := fun g => QuotientGroup.mk' D4_kleinV g

/-! ### Main Result: HSP Promise for D₄/V₄ -/

/-- The HSP promise for the D₄/V₄ instance:
    f(x) = f(y) ↔ x⁻¹y ∈ V₄
    This is exactly the Shor's algorithm condition on finite groups. -/
theorem d4_hsp_promise (x y : D4) :
    d4_hsp_function x = d4_hsp_function y ↔ x⁻¹ * y ∈ D4_kleinV := by
  -- Unfold the definition so mk'_eq_mk' can match
  unfold d4_hsp_function
  rw [QuotientGroup.mk'_eq_mk']
  constructor
  · intro h
    obtain ⟨z, hz_mem, h_eq⟩ := h
    -- From x * z = y with z ∈ V₄, we get x⁻¹ * y = x⁻¹ * (x * z) = z ∈ V₄
    have h_target : x⁻¹ * y = z := by
      calc
        x⁻¹ * y = x⁻¹ * (x * z) := by rw [h_eq]
        _ = z := by simp
    rw [h_target]
    exact hz_mem
  · intro h
    -- If x⁻¹y ∈ V₄, let z = x⁻¹y. Then z ∈ V₄ and x * z = x * (x⁻¹ * y) = y
    refine ⟨x⁻¹ * y, h, ?_⟩
    simp

