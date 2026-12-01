import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.Tactic

open MulAction

/-! # Locally nameless expressions

Bound variables are de Bruijn indices and carry no names. Permutations act only
on free variables. This is distinct from the global-renaming model in
`AlphaRenaming.lean`.
-/

inductive ExprLN (α : Type) : Type where
  | fvar : α → ExprLN α
  | bvar : Nat → ExprLN α
  | app : ExprLN α → ExprLN α → ExprLN α
  | lam : ExprLN α → ExprLN α
  deriving DecidableEq, Repr

namespace ExprLN

/-- Permute free variable names; bound indices are invariant. -/
def permute {α : Type} (σ : Equiv.Perm α) : ExprLN α → ExprLN α
  | .fvar x => .fvar (σ x)
  | .bvar n => .bvar n
  | .app e₁ e₂ => .app (permute σ e₁) (permute σ e₂)
  | .lam body => .lam (permute σ body)

theorem permute_one {α : Type} [DecidableEq α] (e : ExprLN α) :
    permute (1 : Equiv.Perm α) e = e := by
  induction e with
  | fvar x => simp [permute]
  | bvar n => rfl
  | app e₁ e₂ ih₁ ih₂ => simp [permute, ih₁, ih₂]
  | lam body ih => simp [permute, ih]

theorem permute_mul {α : Type} [DecidableEq α] (σ τ : Equiv.Perm α) (e : ExprLN α) :
    permute (σ * τ) e = permute σ (permute τ e) := by
  induction e with
  | fvar x => simp [permute]
  | bvar n => rfl
  | app e₁ e₂ ih₁ ih₂ => simp [permute, ih₁, ih₂]
  | lam body ih => simp [permute, ih]

instance permMulAction {α : Type} [DecidableEq α] : MulAction (Equiv.Perm α) (ExprLN α) where
  smul σ e := permute σ e
  one_smul e := permute_one e
  mul_smul σ τ e := permute_mul σ τ e

/-- Shift indices at or above cutoff `c` by `d`. -/
def shift (d c : Nat) : ExprLN α → ExprLN α
  | .fvar x => .fvar x
  | .bvar n => if c ≤ n then .bvar (n + d) else .bvar n
  | .app e₁ e₂ => .app (shift d c e₁) (shift d c e₂)
  | .lam body => .lam (shift d (c + 1) body)

/-- De Bruijn substitution: replace index `j` by `u` and remove that index,
    decrementing larger indices. Under a lambda, the target index and
    replacement are lifted to account for the new binder. -/
def substBound (j : Nat) (u : ExprLN α) : ExprLN α → ExprLN α
  | .fvar x => .fvar x
  | .bvar n => if n = j then u else if j < n then .bvar (n - 1) else .bvar n
  | .app e₁ e₂ => .app (substBound j u e₁) (substBound j u e₂)
  | .lam body => .lam (substBound (j + 1) (shift 1 0 u) body)

theorem permute_shift {α : Type} [DecidableEq α] (σ : Equiv.Perm α)
    (d c : Nat) (e : ExprLN α) :
    permute σ (shift d c e) = shift d c (permute σ e) := by
  induction e generalizing c with
  | fvar x => rfl
  | bvar n => by_cases h : c ≤ n <;> simp [permute, shift, h]
  | app e₁ e₂ ih₁ ih₂ => simp [permute, shift, ih₁, ih₂]
  | lam body ih => simp [permute, shift, ih]

theorem permute_substBound {α : Type} [DecidableEq α] (σ : Equiv.Perm α)
    (j : Nat) (u e : ExprLN α) :
    permute σ (substBound j u e) = substBound j (permute σ u) (permute σ e) := by
  induction e generalizing j u with
  | fvar x => rfl
  | bvar n =>
      by_cases h : n = j
      · subst n
        simp [permute, substBound]
      · by_cases hlt : j < n
        · simp [permute, substBound, h, hlt]
        · simp [permute, substBound, h, hlt]
  | app e₁ e₂ ih₁ ih₂ => simp [permute, substBound, ih₁, ih₂]
  | lam body ih => simp [permute, substBound, ih, permute_shift]

/-- Names occurring free in a locally nameless expression. -/
def freeVars : ExprLN α → Set α
  | .fvar x => {x}
  | .bvar _ => ∅
  | .app e₁ e₂ => freeVars e₁ ∪ freeVars e₂
  | .lam body => freeVars body

/-- Skeleton preserving free names and exact bound-variable indices. -/
inductive Skeleton (α : Type) : Type where
  | fvar : α → Skeleton α
  | bvar : Nat → Skeleton α
  | app : Skeleton α → Skeleton α → Skeleton α
  | lam : Skeleton α → Skeleton α
  deriving DecidableEq, Repr

/-- Skeletonization is structural: bound indices are preserved verbatim. -/
def skeletonize : ExprLN α → Skeleton α
  | .fvar x => .fvar x
  | .bvar n => .bvar n
  | .app e₁ e₂ => .app (skeletonize e₁) (skeletonize e₂)
  | .lam body => .lam (skeletonize body)

def permuteSkeleton {α : Type} (σ : Equiv.Perm α) : Skeleton α → Skeleton α
  | .fvar x => .fvar (σ x)
  | .bvar n => .bvar n
  | .app s₁ s₂ => .app (permuteSkeleton σ s₁) (permuteSkeleton σ s₂)
  | .lam s => .lam (permuteSkeleton σ s)

def skeletonFreeVars : Skeleton α → Set α
  | .fvar x => {x}
  | .bvar _ => ∅
  | .app s₁ s₂ => skeletonFreeVars s₁ ∪ skeletonFreeVars s₂
  | .lam s => skeletonFreeVars s

theorem skeletonize_equivariant {α : Type} [DecidableEq α]
    (σ : Equiv.Perm α) (e : ExprLN α) :
    skeletonize (permute σ e) = permuteSkeleton σ (skeletonize e) := by
  induction e with
  | fvar x => rfl
  | bvar n => rfl
  | app e₁ e₂ ih₁ ih₂ => simp [permute, skeletonize, permuteSkeleton, ih₁, ih₂]
  | lam body ih => simp [permute, skeletonize, permuteSkeleton, ih]

/-- Permutations fixing a locally nameless skeleton's free names fix it. -/
theorem permuteSkeleton_fix_iff {α : Type} [DecidableEq α]
    (σ : Equiv.Perm α) (s : Skeleton α) :
    permuteSkeleton σ s = s ↔ ∀ x ∈ skeletonFreeVars s, σ x = x := by
  induction s with
  | fvar x => simp [permuteSkeleton, skeletonFreeVars]
  | bvar n => simp [permuteSkeleton, skeletonFreeVars]
  | app s₁ s₂ ih₁ ih₂ =>
      simp [permuteSkeleton, skeletonFreeVars, ih₁, ih₂, or_imp]
      constructor
      · rintro ⟨h₁, h₂⟩ x
        exact ⟨fun hx => h₁ x hx, fun hx => h₂ x hx⟩
      · intro h
        constructor
        · intro x hx
          exact (h x).1 hx
        · intro x hx
          exact (h x).2 hx
  | lam s ih => simpa [permuteSkeleton, skeletonFreeVars] using ih

theorem skeletonFreeVars_skeletonize {α : Type} (e : ExprLN α) :
    skeletonFreeVars (skeletonize e) = freeVars e := by
  induction e with
  | fvar x => rfl
  | bvar n => rfl
  | app e₁ e₂ ih₁ ih₂ => simp [skeletonize, skeletonFreeVars, freeVars, ih₁, ih₂]
  | lam body ih => simp [skeletonize, skeletonFreeVars, freeVars, ih]

/-- The skeleton action is a group action; bound indices remain fixed. -/
theorem permuteSkeleton_one {α : Type} [DecidableEq α] (s : Skeleton α) :
    permuteSkeleton (1 : Equiv.Perm α) s = s := by
  induction s with
  | fvar x => simp [permuteSkeleton]
  | bvar n => rfl
  | app s₁ s₂ ih₁ ih₂ => simp [permuteSkeleton, ih₁, ih₂]
  | lam s ih => simp [permuteSkeleton, ih]

theorem permuteSkeleton_mul {α : Type} [DecidableEq α]
    (σ τ : Equiv.Perm α) (s : Skeleton α) :
    permuteSkeleton (σ * τ) s = permuteSkeleton σ (permuteSkeleton τ s) := by
  induction s with
  | fvar x => simp [permuteSkeleton]
  | bvar n => rfl
  | app s₁ s₂ ih₁ ih₂ => simp [permuteSkeleton, ih₁, ih₂]
  | lam s ih => simp [permuteSkeleton, ih]

instance permMulActionSkeleton {α : Type} [DecidableEq α] : MulAction (Equiv.Perm α) (Skeleton α) where
  smul σ s := permuteSkeleton σ s
  one_smul s := permuteSkeleton_one s
  mul_smul σ τ s := permuteSkeleton_mul σ τ s

def skeletonStabilizer {α : Type} [DecidableEq α] (s : Skeleton α) :
    Subgroup (Equiv.Perm α) := stabilizer (Equiv.Perm α) s

theorem skeletonStabilizer_char {α : Type} [DecidableEq α] (s : Skeleton α) :
    skeletonStabilizer s = ⨅ x ∈ skeletonFreeVars s,
      MulAction.stabilizer (Equiv.Perm α) x := by
  ext σ
  simp [skeletonStabilizer]
  exact permuteSkeleton_fix_iff σ s

/-- For a locally nameless source expression, only its genuine free variables
constrain the skeleton stabilizer. Bound-variable indices impose no constraint. -/
theorem skeletonizeStabilizer_char {α : Type} [DecidableEq α] (e : ExprLN α) :
    skeletonStabilizer (skeletonize e) = ⨅ x ∈ freeVars e,
      MulAction.stabilizer (Equiv.Perm α) x := by
  rw [skeletonStabilizer_char, skeletonFreeVars_skeletonize]


/-! ## Phase 3: Hidden Subgroup Problem Formalization -/

/-!
The HSP structure for alpha-renaming on locally nameless expressions:
- Group: G = Sym(α) (permutations of names)
- Hidden subgroup: H = Stab(e₀) = {σ | σ • e₀ = e₀}
- Orbit function: f(σ) = skeletonize(σ • e₀)
- Promise: f(σ) = f(τ) ↔ τ⁻¹ * σ ∈ H

This is a concrete HSP instance derived from program structure.
-/

/-- The orbit function for a fixed expression: maps permutations to skeletons. -/
def orbitFunction {α : Type} (e₀ : ExprLN α) : Equiv.Perm α → Skeleton α
  | σ => skeletonize (permute σ e₀)

/-- If a permutation fixes all free variables of an expression, it fixes the
    expression itself. Bound variables are structural (de Bruijn indices) and
    invariant under renaming. -/
theorem permute_fixesFV_iff {α : Type} [DecidableEq α] 
    (σ : Equiv.Perm α) (e : ExprLN α) :
    permute σ e = e ↔ ∀ x ∈ freeVars e, σ x = x := by
  induction e generalizing σ with
  | fvar x =>
    simp [permute, freeVars]
  | bvar n =>
    simp [permute, freeVars]
  | app e₁ e₂ ih_e₁ ih_e₂ =>
    simp [permute, freeVars, ih_e₁ σ, ih_e₂ σ]
    constructor
    · intro h x hx
      cases hx with
      | inl h₁ => exact h.1 x h₁
      | inr h₂ => exact h.2 x h₂
    · intro h
      constructor
      · intro x hx
        exact h x (Or.inl hx)
      · intro x hx
        exact h x (Or.inr hx)
  | lam body ih_body =>
    simp [permute, freeVars]
    exact ih_body σ

/-- HSP PROMISE (direct form): Two permutations produce the same expression
    iff they differ by an element of the stabilizer. -/
theorem hsp_promise_direct {α : Type} [DecidableEq α] 
    (e₀ : ExprLN α) (σ τ : Equiv.Perm α) :
    permute σ e₀ = permute τ e₀ ↔ permute (τ.symm * σ) e₀ = e₀ := by
  constructor
  · intro h
    -- Apply τ⁻¹ to both sides using the group action property
    have h₁ : permute (τ.symm * σ) e₀ = permute (τ.symm * τ) e₀ := by
      rw [permute_mul, h, permute_mul]
    -- Use MulAction: (g⁻¹*g)•x = 1•x = x
    have h₂ : (τ.symm * τ : Equiv.Perm α) = 1 := by
      ext x
      simp [Equiv.mul_def, Equiv.trans_apply]
    have h₃ : permute (τ.symm * τ) e₀ = e₀ := by
      rw [h₂]
      simp [permute_one]
    rw [h₃] at h₁
    exact h₁
  · intro h
    -- σ•e₀ = τ•(τ⁻¹•σ•e₀) = τ•e₀
    have h₁ : (σ : Equiv.Perm α) = τ * (τ.symm * σ) := by
      ext x
      simp [Equiv.mul_def, Equiv.trans_apply]
    have h₂ : permute σ e₀ = permute (τ * (τ.symm * σ)) e₀ := congr_arg (fun p => permute p e₀) h₁
    have h₃ : permute (τ * (τ.symm * σ)) e₀ = permute τ (permute (τ.symm * σ) e₀) := by
      rw [permute_mul]
    have h₄ : permute τ (permute (τ.symm * σ) e₀) = permute τ e₀ := by
      rw [h]
    calc
      permute σ e₀ = permute (τ * (τ.symm * σ)) e₀ := h₂
      _ = permute τ (permute (τ.symm * σ) e₀) := h₃
      _ = permute τ e₀ := h₄

/-- HSP PROMISE (orbit function form): Two permutations produce the same
    skeleton iff they differ by an element of the stabilizer. -/
theorem hsp_promise {α : Type} [DecidableEq α] 
    (e₀ : ExprLN α) (σ τ : Equiv.Perm α) :
    orbitFunction e₀ σ = orbitFunction e₀ τ ↔ 
      permute (τ.symm * σ) e₀ = e₀ := by
  constructor
  · intro h
    -- f(σ) = f(τ): unfold and use equivariance
    have h₁ : permuteSkeleton σ (skeletonize e₀) = permuteSkeleton τ (skeletonize e₀) := by
      dsimp [orbitFunction] at h
      rw [skeletonize_equivariant, skeletonize_equivariant] at h
      exact h
    -- Apply τ⁻¹ to both sides: τ⁻¹•σ fixes skel(e₀)
    have h₂ : (τ.symm * τ : Equiv.Perm α) = 1 := by
      ext x
      simp [Equiv.mul_def, Equiv.trans_apply]
    have h₃ : permuteSkeleton (τ.symm * σ) (skeletonize e₀) = skeletonize e₀ := by
      calc
        permuteSkeleton (τ.symm * σ) (skeletonize e₀) 
          = permuteSkeleton τ.symm (permuteSkeleton σ (skeletonize e₀)) := by rw [permuteSkeleton_mul]
        _ = permuteSkeleton τ.symm (permuteSkeleton τ (skeletonize e₀)) := by rw [h₁]
        _ = permuteSkeleton (τ.symm * τ) (skeletonize e₀) := by rw [permuteSkeleton_mul]
        _ = permuteSkeleton 1 (skeletonize e₀) := by rw [h₂]
        _ = skeletonize e₀ := by simp [permuteSkeleton_one]
    -- By fix_iff: τ⁻¹*σ fixes all free names in skel(e₀) = FV(e₀)
    have h₄ : ∀ x ∈ freeVars e₀, (τ.symm * σ) x = x := by
      intro x hx
      have h₅ : ∀ y ∈ skeletonFreeVars (skeletonize e₀), (τ.symm * σ) y = y :=
        (permuteSkeleton_fix_iff (τ.symm * σ) (skeletonize e₀)).1 h₃
      rw [skeletonFreeVars_skeletonize] at h₅
      exact h₅ x hx
    -- By permute_fixesFV_iff: τ⁻¹*σ fixes e₀
    exact (permute_fixesFV_iff (τ.symm * σ) e₀).2 h₄
  · intro h
    -- If τ⁻¹*σ fixes e₀, then σ•e₀ = τ•e₀
    have h₁ : (σ : Equiv.Perm α) = τ * (τ.symm * σ) := by
      ext x
      simp [Equiv.mul_def, Equiv.trans_apply]
    have h₂ : permute σ e₀ = permute τ e₀ := by
      calc
        permute σ e₀ 
          = permute (τ * (τ.symm * σ)) e₀ := by exact congr_arg (fun p => permute p e₀) h₁
          _ = permute τ (permute (τ.symm * σ) e₀) := by rw [permute_mul]
          _ = permute τ e₀ := by rw [h]
    -- By equivariance: skel(σ•e₀) = skel(τ•e₀)
    have h₃ : skeletonize (permute σ e₀) = skeletonize (permute τ e₀) := by rw [h₂]
    simpa [orbitFunction, skeletonize_equivariant] using h₃


/-! ## Phase 3b: Concrete HSP Structure -/

/-!
Poking at the concrete algebraic structure of the hidden subgroup.
-/

/-- Membership in the stabilizer of an expression is equivalent to fixing
    all its free variables pointwise. This is the subgroup-theoretic form
    of permute_fixesFV_iff. -/
theorem mem_stabilizer_iff_fixes_FVs {α : Type} [DecidableEq α] 
    (e₀ : ExprLN α) (σ : Equiv.Perm α) :
    σ ∈ MulAction.stabilizer (Equiv.Perm α) e₀ ↔ 
      ∀ x ∈ freeVars e₀, σ x = x := by
  exact permute_fixesFV_iff σ e₀

/-- If an expression has at least one free variable, there exist permutations
    in the full symmetric group that do NOT fix the expression (assuming α
    has at least 2 elements). This shows the HSP instance is non-degenerate. -/
theorem stabilizer_not_full_when_has_FV {α : Type} [DecidableEq α] 
    (e₀ : ExprLN α) (x : α) (hx : x ∈ freeVars e₀)
    (y : α) (hxy : x ≠ y) :
    ¬ ∀ σ : Equiv.Perm α, permute σ e₀ = e₀ := by
  -- If every permutation fixed e₀, then in particular a permutation moving x would fix it
  -- But permute_fixesFV_iff says that requires fixing x
  intro h_all
  have h₁ : ∀ σ : Equiv.Perm α, ∀ z ∈ freeVars e₀, σ z = z := by
    intro σ z hz
    exact (permute_fixesFV_iff σ e₀).1 (h_all σ) z hz
  -- We need a permutation that moves x. Construct one using Equiv.swap if available
  -- or use the fact that there exists some permutation with σ x ≠ x
  have h₂ : ∃ σ : Equiv.Perm α, σ x ≠ x := by
    classical
    -- Use choice to construct a permutation swapping x and y
    exact ⟨Equiv.swap x y, by
      intro h
      have h₁ : (Equiv.swap x y) x = y := Equiv.swap_apply_left x y
      rw [h₁] at h
      exact hxy (Eq.symm h)⟩
  obtain ⟨σ, h_moves⟩ := h₂
  have h₃ : σ x = x := h₁ σ x hx
  contradiction

/-- Concrete example: for the expression (λ. fvar x) where x is a free variable,
    σ stabilizes it iff σ fixes x. -/
example {α : Type} [DecidableEq α] (x : α) (σ : Equiv.Perm α) :
    σ ∈ MulAction.stabilizer (Equiv.Perm α) (ExprLN.lam (ExprLN.fvar x)) ↔ 
      σ x = x := by
  rw [mem_stabilizer_iff_fixes_FVs]
  simp [freeVars]


/-/ Phase 3c: HSP coset structure — the function is constant on cosets of the stabilizer -/

section CosetStructure

variable {α : Type} [DecidableEq α]

/-- The HSP promise function is constant on right cosets of the stabilizer:
    f(σ * h) = f(σ) for all h ∈ Stab(e₀). This is the structural reason
    why quantum HSP algorithms can solve this problem — the function
    encodes the coset structure of G/Stab(e₀). -/
theorem hsp_function_constant_on_cosets {e₀ : ExprLN α} 
    (σ : Equiv.Perm α) (h : MulAction.stabilizer (Equiv.Perm α) e₀) :
    orbitFunction e₀ (σ * h.val) = orbitFunction e₀ σ := by
  have h_stab : permute h.val e₀ = e₀ := h.2
  calc orbitFunction e₀ (σ * h.val) 
      = skeletonize (permute (σ * h.val) e₀) := rfl
    _ = skeletonize (permute σ (permute h.val e₀)) := by
        change skeletonize ((σ * h.val) • e₀) = skeletonize (σ • (h.val • e₀))
        rw [mul_smul]
    _ = skeletonize (permute σ e₀) := by
        rw [h_stab]
    _ = orbitFunction e₀ σ := rfl

/-- The HSP promise in stabilizer form: f(σ) = f(τ) iff τ⁻¹*σ ∈ Stab(e₀).
    This is the standard HSP formulation — the hidden subgroup is Stab(e₀). -/
theorem hsp_promise_stabilizer_form {e₀ : ExprLN α} 
    (σ τ : Equiv.Perm α) :
    orbitFunction e₀ σ = orbitFunction e₀ τ ↔ 
      τ.symm * σ ∈ MulAction.stabilizer (Equiv.Perm α) e₀ := by
  constructor
  · intro h_eq
    -- f(σ) = f(τ) → permute (τ.symm * σ) e₀ = e₀ (by HSP promise)
    have h₁ : permute (τ.symm * σ) e₀ = e₀ := by
      rw [hsp_promise] at h_eq
      exact h_eq
    -- Stabilizer membership is definitionally permute (τ.symm*σ) e₀ = e₀
    exact h₁
  · intro h_mem
    -- τ.symm * σ ∈ Stab is definitionally permute (τ.symm * σ) e₀ = e₀
    rw [hsp_promise]
    exact h_mem

end CosetStructure

/-/ Phase 3d: Oracle model — f depends only on σ restricted to FV(e₀) -/

section OracleModel

variable {α : Type} [DecidableEq α]

/-- The orbit function depends only on the action of σ on the free variables
    of e₀. If two permutations agree on FV(e₀), they give the same orbit
    function value. This is what makes f an efficient HSP oracle: the
    effective input size is k = |FV(e₀)|, not n = |α|. -/
theorem orbitFunction_respects_restriction {e₀ : ExprLN α} 
    (σ τ : Equiv.Perm α) (h : ∀ x ∈ freeVars e₀, σ x = τ x) :
    orbitFunction e₀ σ = orbitFunction e₀ τ := by
  -- From HSP promise: f(σ) = f(τ) ↔ τ⁻¹*σ ∈ Stab(e₀)
  rw [hsp_promise_stabilizer_form]
  -- Stabilizer membership means fixing all FVs pointwise
  rw [mem_stabilizer_iff_fixes_FVs]
  intro x hx
  have h₁ : σ x = τ x := h x hx
  calc (τ.symm * σ) x 
      = τ.symm (σ x) := rfl
    _ = τ.symm (τ x) := by rw [h₁]
    _ = x := by simp

/-- For an expression with exactly one free variable x, the orbit function
    determines where x is sent: f(σ) = f(τ) → σ(x) = τ(x). This is the
    simplest nontrivial HSP instance — it encodes a "find the image" problem. -/
theorem orbitFunction_determines_image {e₀ : ExprLN α} 
    (x : α) (hx : freeVars e₀ = {x}) 
    (σ τ : Equiv.Perm α) :
    orbitFunction e₀ σ = orbitFunction e₀ τ → σ x = τ x := by
  intro h_eq
  -- f(σ) = f(τ) → τ⁻¹*σ ∈ Stab(e₀)
  have h₁ : τ.symm * σ ∈ MulAction.stabilizer (Equiv.Perm α) e₀ := by
    rw [hsp_promise_stabilizer_form] at h_eq
    exact h_eq
  -- Stabilizer membership means fixing all FVs, including x
  have h₂ : ∀ y ∈ freeVars e₀, (τ.symm * σ) y = y := by
    rw [mem_stabilizer_iff_fixes_FVs] at h₁
    exact h₁
  have h₃ : (τ.symm * σ) x = x := h₂ x (by rw [hx]; simp)
  -- (τ⁻¹*σ)(x) = x means τ⁻¹(σ(x)) = x, so σ(x) = τ(x)
  have h₄ : τ.symm (σ x) = x := by
    calc τ.symm (σ x) 
        = (τ.symm * σ) x := rfl
      _ = x := h₃
  -- Apply τ to both sides: σ(x) = τ(x)
  have h₅ : σ x = τ x := by
    calc σ x 
        = τ (τ.symm (σ x)) := by simp
      _ = τ x := by rw [h₄]
  exact h₅

end OracleModel

/-/ Phase 3e: Finite HSP structure — number of cosets for finite α -/

section FiniteHSPStructure

variable {α : Type} [Fintype α] [DecidableEq α]

/-- For single-FV expressions over finite α, distinct images of x give
    distinct orbit function values. This means the HSP oracle can
    distinguish between all n possible cosets. -/
theorem orbitFunction_injective_on_images {e₀ : ExprLN α} 
    (x : α) (hx : freeVars e₀ = {x}) 
    (σ τ : Equiv.Perm α) :
    σ x ≠ τ x → orbitFunction e₀ σ ≠ orbitFunction e₀ τ := by
  intro h_ne h_eq
  have h_same : σ x = τ x := orbitFunction_determines_image x hx σ τ h_eq
  exact h_ne h_same

/-- For each y ∈ α, there exists a permutation sending x to y. -/
theorem orbitFunction_representative_exists {e₀ : ExprLN α} 
    (x : α) (hx : freeVars e₀ = {x}) 
    (y : α) :
    ∃ σ : Equiv.Perm α, σ x = y := by
  use Equiv.swap x y
  simp [Equiv.swap_apply_left]

/-- For single-FV expressions over finite α with |α| = n ≥ 2, the orbit
    function takes at least 2 distinct values. This shows the HSP instance
    is nontrivial — the oracle actually distinguishes between cosets. -/
theorem orbitFunction_nontrivial {e₀ : ExprLN α} 
    (x : α) (hx : freeVars e₀ = {x}) 
    (n : ℕ) (hn : Fintype.card α = n) (hn_ge2 : 2 ≤ n) :
    ∃ s₁ s₂ : Skeleton α, s₁ ≠ s₂ ∧ 
        s₁ ∈ Set.range (orbitFunction e₀) ∧ 
        s₂ ∈ Set.range (orbitFunction e₀) := by
  -- Since |α| ≥ 2, there exists y ≠ x
  have h_exists_y : ∃ y : α, y ≠ x := by
    classical
    -- If every element equals x, then |α| ≤ 1, contradicting |α| ≥ 2
    by_contra h_all_eq_x
    push_neg at h_all_eq_x
    -- All elements equal x means Finset.univ has cardinality ≤ 1
    have h_card_le_one : Fintype.card α ≤ 1 := by
      -- If all elements are equal to x, then the set of all elements is {x}
      have h_univ_eq : (Finset.univ : Finset α) = {x} := by
        apply Finset.ext
        intro a
        simp [h_all_eq_x a]
      simp [Fintype.card, h_univ_eq]
    rw [hn] at h_card_le_one
    linarith
  obtain ⟨y, h_ne⟩ := h_exists_y
  -- f(id) and f(swap x y) are distinct because they give different images of x
  use orbitFunction e₀ 1, orbitFunction e₀ (Equiv.swap x y)
  constructor
  · -- They're distinct because id(x) = x ≠ y = swap(x,y)(x)
    intro h_eq
    have h_same : (1 : Equiv.Perm α) x = Equiv.swap x y x := 
        orbitFunction_determines_image x hx 1 (Equiv.swap x y) h_eq
    simp [Equiv.swap_apply_left] at h_same
    exact h_ne h_same.symm
  · constructor
    · exact Set.mem_range.mpr ⟨1, rfl⟩
    · exact Set.mem_range.mpr ⟨Equiv.swap x y, rfl⟩

end FiniteHSPStructure
/-/ Phase 3f (multi-FV HSP): see docs/lean/hsp-multi-fv-spec.md for target theorem
    and proof strategy. Structural induction on e₀ with generalizing σ τ; key
    pitfall is that IHs are implications not iffs, and `injection` works where
    `cases` fails after simp. -/


end ExprLN