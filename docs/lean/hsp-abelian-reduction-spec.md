# HSP Abelian Reduction — Single Free Variable Case (Spec)

**Status**: Spec only — not yet formalized.  
**Depends on**: Phases 2-3d (all committed and proven).  
**Goal**: Show that the simplest nontrivial HSP instance from alpha-renaming
connects to known quantum algorithms via Abelian reduction.

## Mathematical Content

For an expression e₀ with exactly **one** free variable x over finite α with |α| = n:

### 1. Stabilizer Structure
```
Stab(e₀) = {σ ∈ S_n | σ(x) = x} ≅ S_{n-1}
```
The stabilizer is the symmetric group on the complement of {x}.
**Formalization needed**: Isomorphism between `MulAction.stabilizer (Equiv.Perm α) e₀`
and `Equiv.Perm (α \ {x})` (permutations fixing x pointwise).

### 2. Coset Structure
```
S_n / Stab(e₀) has n cosets
Each coset corresponds to where x is sent: σ·Stab = {τ | τ(x) = σ(x)}
The quotient is in bijection with α itself
```
**Formalization needed**: 
- `Fintype` instances for the stabilizer subgroup and quotient
- Explicit bijection between cosets and elements of α
- Show `orbitFunction e₀` induces a well-defined function on cosets

### 3. Connection to Known Quantum Algorithms
The problem "given oracle access to f(σ) = skel(σ•e₀), find which coset σ is in"
is equivalent to "find σ(x)". This connects to:

- **n = 2**: Reduces to Simon's problem structure (hidden subgroup {id, swap})
- **General n**: Non-Abelian HSP for S_n with hidden subgroup S_{n-1}
  - Efficient quantum algorithms exist for Abelian HSP (Shor, Simon)
  - For S_n specifically: no known efficient general algorithm
  - But this specific subgroup structure (point stabilizer) may be tractable

### 4. What "Abelian Reduction" Means Here
The full HSP on S_n is hard. But:
- The quotient S_n/S_{n-1} ≅ α is Abelian (trivially — it's just a set)
- Fourier analysis on S_n restricted to this quotient may yield an efficient algorithm
- This is the "Abelian reduction" angle: reduce non-Abelian HSP to something tractable

## Formalization Plan (when we get here)

### Step 1: Finite Setup
```lean
section SingleFVCase
variable {α : Type} [Fintype α] [DecidableEq α] (n : ℕ) (hn : Fintype.card α = n)
variable (e₀ : ExprLN α) (x : α) (hx : freeVars e₀ = {x})
```

### Step 2: Stabilizer Isomorphism
```lean
-- Stab(e₀) ≅ permutations of (α \ {x})
theorem stabilizer_is_point_stabilizer : 
    MulAction.stabilizer (Equiv.Perm α) e₀ = 
      {σ : Equiv.Perm α | σ x = x} := by ...

-- And this is isomorphic to S_{n-1}
theorem stabilizer_iso_sym_group_complement : ...
```

### Step 3: Coset Enumeration
```lean
-- The n cosets are indexed by where x is sent
def cosetOfImage (y : α) : Set (Equiv.Perm α) := 
    {σ | σ x = y}

theorem cosets_partition : ...
theorem orbitFunction_constant_on_cosets_of_image : ...
```

### Step 4: Complexity Statement
```lean
-- The oracle f has n distinct values (one per coset)
theorem orbitFunction_has_n_values : 
    Fintype.card (Set.range (orbitFunction e₀)) = n := by ...
```

## Open Questions

1. **Efficient quantum algorithm**: Is there actually an efficient quantum algorithm
   for this specific HSP instance? The answer is probably "yes for small n, unknown in general"
   since S_n HSP is not known to be in BQP for arbitrary subgroups.

2. **Connection to Grover's**: For the single-FV case, can we frame this as a
   search problem solvable by Grover's algorithm? (Searching for σ(x) among n possibilities
   gives √n speedup — but that's not exponential.)

3. **When does it become interesting?** The HSP becomes genuinely quantum-interesting
   when the hidden subgroup has a structure that allows efficient Fourier sampling.
   For S_{n-1} ⊂ S_n, this is an open question in general.

## Why This Matters for the Project

This is where the "neat algos along the way" angle kicks in:
- Even if we don't get exponential speedup, the formalization clarifies
  exactly what structure makes HSP tractable
- The single-FV case is simple enough to fully analyze
- It gives a concrete benchmark: "can a quantum computer find σ(x) faster than classical?"
