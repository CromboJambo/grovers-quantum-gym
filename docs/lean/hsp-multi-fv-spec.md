# Multi-Free-Variable HSP Precision Pass (Phase 3f)

## Status: IN PROGRESS — structural theorem, build failing on tactic details

Target file: `lean/ExprLocallyNameless.lean`
Build command: `lake build ExprLocallyNameless` in `lean/`

## Target Theorem

```lean
theorem orbitFunction_multi_FV_iff {α : Type} [DecidableEq α] 
    {e₀ : ExprLN α} (σ τ : Equiv.Perm α) :
    orbitFunction e₀ σ = orbitFunction e₀ τ ↔ ∀ x ∈ freeVars e₀, σ x = τ x
```

This generalizes:
- **Backward direction** (`→`): already proven as `orbitFunction_respects_restriction` (Phase 3d)
- **Forward direction** (`←`, k=1 case): already proven as `orbitFunction_determines_image` (Phase 3d)
- **What's new**: the forward direction for arbitrary k distinct FVs

## Proof Strategy

Structural induction on e₀ with `generalizing σ τ`. Key facts learned from build attempts:

1. **After `simp [orbitFunction, permute, skeletonize] at h_eq`**, Lean already applies constructor injectivity. For the fvar case, h_eq becomes `σ x = τ x` directly (not `fvar (σ x) = fvar (τ x)`).

2. **IH form**: When doing `induction e₀ generalizing σ τ` on the forward direction goal only, IHs have type:
   ```
   ih_e₁ σ τ : orbitFunction e₁ σ = orbitFunction e₁ τ → ∀ x ∈ freeVars e₁, σ x = τ x
   ```
   Apply as `ih_e₁ σ τ h_left x hxe₁` — NOT as an iff (no `.mp`).

3. **Extracting components**: After simp, use `injection h_eq with h_left _` for app cases and `injection h_eq with h_body` for lam cases. The `cases h_eq with | app ...` pattern fails because simp has already unfolded the structure.

4. **fvar case goal handling**: The goal is `∀ y ∈ freeVars (fvar x), σ y = τ y`. Use `simp [freeVars, Set.mem_singleton_iff] at hy ⊢` to reduce to `σ x = τ x`, then close with h_eq.

5. **bvar case**: No FVs, so the condition is vacuous. `simp [freeVars]` should close it (goal becomes `False → ...` or similar).

## Counting Theorem (follows from iff)

Once the iff is proven:
- For finite α with |α| = n and e₀ with exactly k distinct FVs
- The map σ ↦ restriction(σ, FV(e₀)) is surjective onto injective functions FV(e₀) → α
- Each fiber has size (n-k)! (pointwise stabilizer ≅ S_{n-k})
- Therefore |range(orbitFunction e₀)| = n! / (n-k)! = P(n,k)

This generalizes Phase 3e (k=1: n!/((n-1)!) = n distinct orbit values).

## Simon's Problem Correction (IMPORTANT)

The n=2, single-FV case is **NOT** Simon's problem:
- S₂ point stabilizer of a single element is trivial (size 1!)
- So the orbit function is injective — no hidden structure
- Simon's oracle is two-to-one, hiding a nontrivial subgroup of ℤ₂ᵐ
- The interesting regime for our HSP instance starts when k < n and (n-k)! > 1

## Open Question (post-theorem)

After proving the multi-FV counting theorem: does this family give a meaningful algorithmic problem at all, or is the next neat result about a different group action whose orbit oracle has genuine hidden-subgroup structure? The alpha-renaming HSP instance has stabilizer S_{n-k}, which is non-abelian for n-k ≥ 3 — and efficient quantum algorithms for non-abelian HSP are not known.

## Known Build Pitfalls

- `cases h_eq with | app ...` fails after simp — use `injection h_eq` instead
- IHs from `induction ... generalizing σ τ` on a one-directional goal are implications, not iffs
- `{x}` set notation in goals can trigger `Singleton α` typeclass errors — use `Set.mem_singleton_iff` explicitly
- No postfix factorial in Lean: use `Nat.factorial (n - k)`
