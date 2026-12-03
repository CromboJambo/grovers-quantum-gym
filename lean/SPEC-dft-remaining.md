# DFT Formalization — Remaining Work Spec

**File:** `lean/PrimeSpectrum.lean`  
**Status:** Build SUCCESS, 3 sorries remaining  
**Last commit:** `904fde3` (bridge lemmas proven)

## Current State

### Proven (no sorries):
- `cos_as_exponentials` — `(Real.cos x : ℂ) = 0.5 * exp(I*x) + 0.5 * exp(-I*x)`
- `test_hann_exp_form`, `test_cosine_exp_form` — explicit exponential forms
- `product_to_sum_cos` — `cos x * cos y = (cos(x-y) + cos(x+y)) / 2`
- `hann_as_exponentials` — Hann window in exponential form
- `exp_term_eq_omega` — `Complex.exp (-2πi f₀ j / n) = omega n (-f₀)` (proved by Codex)
- `h_cos` bridge in `integrand_expansion` (proved by Codex)
- **6 bridge lemmas** (`exp_arg_carrier1_eq` through `exp_arg_sideband4_eq`) — field arithmetic identities showing each combined exponential argument equals the target form

### Sorries (3):
1. **Final step of `integrand_expansion`** (~line 757) — after `simp only [Complex.exp_add]`, need to show 6 exponential terms on LHS match 6 on RHS via bridge lemmas
2. **`windowed_dft_cosine_decomposition`** — sum pointwise identity over `Fin n`, apply geometric sum to each term
3. (Line 313 is in a comment only, not an actual sorry)

## Remaining Work

### Task 1: Close final step of `integrand_expansion`

**Goal:** After `rw [h_hann, h_cos, h_omega]`, `ring_nf`, and `simp only [Complex.exp_add]`, prove the resulting equality of sums.

**Approach:**
- Use `conv` to target each exponential term individually in the sum
- For each term, rewrite its argument using the corresponding bridge lemma
- Apply `congrArg Complex.exp` to convert argument equality into exponential equality
- Close with `ring_nf` after all 6 terms are normalized

**Bridge lemmas available:**
```lean
exp_arg_carrier1_eq (n f₀ k : ℕ) (j : Fin n) :
    2πi f₀ j / n - 2πi k j / n = -2πi (k-f₀) j / n

exp_arg_carrier2_eq (n f₀ k : ℕ) (j : Fin n) :
    -2πi f₀ j / n - 2πi k j / n = -2πi (k+f₀) j / n

exp_arg_sideband1_eq (n f₀ k : ℕ) (j : Fin n) :
    2πi j/(n-1) + 2πi f₀ j/n - 2πi k j/n = -2πi(k-f₀)j/n + 2πi j/(n-1)

exp_arg_sideband2_eq (n f₀ k : ℕ) (j : Fin n) :
    2πi j/(n-1) - 2πi f₀ j/n - 2πi k j/n = -2πi(k+f₀)j/n + 2πi j/(n-1)

exp_arg_sideband3_eq (n f₀ k : ℕ) (j : Fin n) :
    -2πi j/(n-1) + 2πi f₀ j/n - 2πi k j/n = -2πi(k-f₀)j/n - 2πi j/(n-1)

exp_arg_sideband4_eq (n f₀ k : ℕ) (j : Fin n) :
    -2πi j/(n-1) - 2πi f₀ j/n - 2πi k j/n = -2πi(k+f₀)j/n - 2πi j/(n-1)
```

**Key gotchas discovered:**
- `rw` with `congrArg Complex.exp (bridge_lemma ...)` fails — the arguments in the goal after `ring_nf` may be in a different syntactic form than what the bridge lemma expects
- `simp [bridge_lemmas]` doesn't work — simp doesn't automatically transform `a = b` into `exp(a) = exp(b)` inside a sum
- `congr 1` causes kernel timeouts (200K heartbeats) on complex expressions — avoid it
- Use `conv` with explicit term targeting, or create intermediate `have` statements for each exponential equality

**Suggested tactic sequence:**
```lean
-- After simp only [Complex.exp_add]:
conv in ... {  -- target first LHS exponential argument
  rw [exp_arg_carrier1_eq n f₀ k j]
}
-- repeat for all 6 terms
ring_nf
```

Or alternatively:
```lean
have h1 : Complex.exp (arg1_lhs) = Complex.exp (arg1_rhs) :=
    congrArg Complex.exp (exp_arg_carrier1_eq n f₀ k j)
-- ... h2 through h6 similarly
rw [h1, h2, h3, h4, h5, h6]
ring_nf
```

### Task 2: Prove `windowed_dft_cosine_decomposition`

**Goal:** Show that the windowed DFT of a cosine signal decomposes into 6 frequency components (2 carriers + 4 sidebands) with specific coefficients.

**Approach:**
1. Start from `integrand_expansion` (once proven) — it gives the pointwise identity for each `j : Fin n`
2. Sum both sides over `Finset.univ : Finset (Fin n)` using `Finset.sum_congr`
3. Apply the geometric sum lemma to each of the 6 exponential terms:
   ```lean
   ∑ j in univ, Complex.exp (-Complex.I * α * β * (j : ℂ)) = 
       (if ω^n = 1 then n else (1 - ω^n) / (1 - ω))
   ```
4. Simplify using the fact that `ω = exp(-2πi * freq / n)` and handle the cases where `freq` is an integer multiple of `n` (carrier peaks) vs. non-integer (sideband leakage)

**Key definitions:**
```lean
noncomputable def omega (n : ℕ) (k : ℤ) : ℂ := 
    Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ))

-- Geometric sum (already exists in Mathlib, or define locally):
lemma geometric_sum_exp (n : ℕ) (ω : ℂ) (hω : ω ≠ 1) :
    ∑ j in Finset.range n, ω ^ (j : ℕ) = (1 - ω ^ n) / (1 - ω)
```

**Key gotchas:**
- The sum is over `Fin n` not `Finset.range n` — need to convert or use `Finset.univ` on `Fin n`
- Handle the case where the geometric ratio equals 1 (resonance at carrier frequencies) separately
- The coefficients (0.25 for carriers, -0.125 for sidebands) come from the Hann window expansion

## Build & Test Commands

```bash
cd lean/
lake build PrimeSpectrum        # check compilation
grep -c sorry PrimeSpectrum.lean  # count remaining sorries
```

## Reference Files

- `src/prime_spectrum_harmonic.rs` — Rust computational verification of the same decomposition
- `.lake/packages/mathlib/Mathlib/Analysis/Complex/Trigonometric.lean` — Mathlib trig lemmas (note: `two_mul_cos_mul_cos` exists but qualification issues make it hard to use)

## Strategy Notes

- Break proofs into small steps to avoid kernel timeouts (200K+ heartbeats observed with calc-based approaches on complex expressions)
- Use `sorry` as placeholders for blocked subgoals — focus on identifying what's provable vs. blocked
- Prefer `have` statements over inline `let` bindings in proofs (statement-level lets aren't in proof context)
- `Complex.ext` works well to separate Re/Im goals when complex normalization explodes
- The working template for exponential identities is: `norm_cast` + `rw [Complex.cos]` + `ring_nf`
