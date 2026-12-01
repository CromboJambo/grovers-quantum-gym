import Mathlib.GroupTheory.GroupAction.Basic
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

end ExprLN
