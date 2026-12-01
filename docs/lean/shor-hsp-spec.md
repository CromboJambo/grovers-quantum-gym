# Shor Period-Finding as Abelian HSP (Phase 3g)

## Status: SPEC — not yet formalized

Target file: `lean/ShorHSP.lean` (new)
Build command: `lake build ShorHSP` in `lean/`
Rust checkpoint: `src/shor.rs` (`formalized: false` → flip to `true` when done)

## The Thought Experiment Connection

The counting/pairing intuition from the 2026-12-01 session converges here:

- **"Three is 1.5 pairs"** = changing measurement basis (n → n/2). Irregularity doesn't disappear; it becomes legible in new coordinates.
- **"Oscillation isn't progress, it's reference-point change"** = the period r of f(x) = a^x mod N is real structure (multiplicative order), but detecting it requires changing basis (Fourier transform quantumly, continued fractions classically).
- **"Nine closes the structure"** = squares as fixed points of multiplicative symmetry; a^(r/2) ≡ -1 mod N is the "exception" case where the half-period doesn't yield factors.

This phase formalizes: **the oscillation is real AND you need the right basis to see it.** Both halves of the tension are true, and that's why Shor works.

## Mathematical Content

For coprime a, N with r = multiplicative order of a mod N:

### 1. Periodicity (the oscillation is real)
```
f(x) = a^x mod N is periodic with period r
∀ x : ℤ, f(x + r) = f(x)
r is the MINIMAL positive period
```
**Formalization**: `ZMod.natCast_pow_eq_one_iff` or direct construction of `Nat.card (mulOrder a)` in `(ZMod N)ˣ`.

### 2. HSP Promise (the hidden subgroup structure)
```
f(x) = f(y) ↔ x - y ∈ r·ℤ
ker(f) = {x : ℤ | a^x ≡ 1 (mod N)} = r·ℤ
```
This is exactly the Abelian HSP promise on G = ℤ (additive):
- Hidden subgroup H = r·ℤ (cyclic, infinite index in ℤ)
- f is constant on cosets of H
- f takes distinct values on distinct cosets (within one period)

**Formalization**: Build on `HSPSkeleton.lean` framework with G = AddGroup ℤ, or state directly as a kernel characterization.

### 3. The Basis Change (why you can't see the period directly)
```
In x-space: f(x) looks pseudo-random for large N
In frequency space (Fourier): sharp peaks at multiples of 1/r
The QFT is the change of basis that makes r legible
```
**Formalization target** (lightweight, not full quantum formalization):
- State that the Fourier transform of f over [0, M) has peaks where k·M/r ∈ ℤ
- This connects to `src/fft.rs` and the continued fraction extraction in `src/shor.rs`

### 4. Factor Extraction (the payoff)
```
If r is even and a^(r/2) ≢ -1 (mod N):
  gcd(a^(r/2) - 1, N) and gcd(a^(r/2) + 1, N) are nontrivial factors
```
**Formalization**: Direct number theory using `Nat.gcd`, modular arithmetic in `ZMod`.

## Proof Strategy

### Step 1: Setup and Multiplicative Order
```lean
import Mathlib.NumberTheory.ModularOrder
import Mathlib.Algebra.GroupPower.OrderOf
import Mathlib.Tactic

variable {N a : ℕ} (hN : 1 < N) (ha : Nat.Coprime a N)

-- The multiplicative order exists and divides φ(N)
have h_order_pos : 0 < Nat.modOrder ha := by ...
```

### Step 2: Periodicity
```lean
def shor_function : ℤ → ZMod N := fun x => (a ^ x.natAbs).cast

theorem shor_function_periodic (r : ℕ) (hr : r = Nat.modOrder ha) :
    ∀ x : ℤ, shor_function hN ha (x + ↑r) = shor_function hN ha x := by ...
```

### Step 3: HSP Promise (kernel characterization)
```lean
theorem shor_hsp_promise (r : ℕ) (hr : r = Nat.modOrder ha) :
    ∀ x y : ℤ, shor_function hN ha x = shor_function hN ha y ↔ 
      ∃ k : ℤ, x - y = ↑k * ↑r := by ...
```

### Step 4: Factor Extraction
```lean
theorem shor_factor_extraction (r : ℕ) (hr : r = Nat.modOrder ha)
    (h_even : Even r) (h_not_neg_one : (a ^ (r / 2)) % N ≠ N - 1) :
    let p := Nat.gcd ((a ^ (r / 2)) - 1) N
    1 < p ∧ p < N ∧ p * (N / p) = N := by ...
```

## Why Abelian HSP Here (vs the Alpha-Renaming Case)

The alpha-renaming HSP (Phases 3b-3f) uses G = S_n with hidden subgroup S_{n-k}:
- Non-Abelian for n-k ≥ 3
- No known efficient general quantum algorithm
- The "interesting" but hard case

Shor's HSP uses G = ℤ (Abelian):
- Hidden subgroup r·ℤ is cyclic
- Efficient quantum algorithm EXISTS (that's Shor)
- This is where the "neat algo" actually works

The contrast is instructive: **the counting intuition leads to both, but only the Abelian case has a known efficient solution.** That's not a flaw in the intuition — it's a precise statement about which symmetries are tractable.

## Connection to Existing Code

- `src/shor.rs`: Rust checkpoint with `classical_period_finding` and `shor_factor`. Tests verify small cases (15 = 3×5, 10 = 2×5).
- `src/fft.rs`: FFT implementation relevant to the "basis change" step.
- `lean/HSPSkeleton.lean`: General HSP framework — Phase 3g can either instantiate it or stand alone as a number-theoretic result.

## Success Criteria

1. `lake build ShorHSP` passes with no sorrys
2. Theorems 1-4 above are proven (periodicity, HSP promise, [basis change statement], factor extraction)
3. Flip `formalized: true` in `src/shor.rs` StationMeta
4. Commit with message matching pattern: `proof(lean): Shor period-finding as Abelian HSP (Phase 3g)`

## Open Questions (post-theorem)

1. **Full Fourier formalization**: Should we formalize the QFT peak-sharpening claim? That's heavy — maybe a separate phase or a Rust-only checkpoint with `formalized: false`.
2. **Connection to 3f**: The multi-FV HSP counting theorem (if completed) + this Abelian HSP gives two contrasting instances. Worth writing a comparison section in the docs.
3. **The "nine" case**: a^(r/2) ≡ -1 mod N is exactly when factor extraction fails for that particular a. This is the formalization of "nine closes the structure" — the symmetry is too perfect to break with this method, so you try a different base a.

## Known Pitfalls (from 3f experience)

- `Nat.modOrder` requires `Fact (Coprime a N)` — set up as instance early
- Working in ℤ vs ℕ for the domain: Shor's function is naturally on ℤ₀₊ but periodicity needs ℤ. Use `ZMod N` for codomain to avoid manual mod arithmetic.
- The HSP promise on ℤ has infinite kernel (r·ℤ) — this differs from the finite-group case in 3b-3f. State it as a coset equivalence relation rather than subgroup membership in a finite group.
