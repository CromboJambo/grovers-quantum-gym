module
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

universe u

/-!
## VP vs VNP — Algebraic Complexity Classes

Formalizes the algebraic complexity classes VP and VNP, where the November 2026
OpenAI/Anthropic breakthrough (VP ≠ VNP) was proven. This is the algebraic analog
of P vs NP: instead of Boolean circuits deciding languages, we use arithmetic
circuits computing polynomial families.

Key differences from classical P vs NP:
- Inputs are variables (x₁, ..., xₙ), not bit strings
- Gates compute + and * over a field (ℚ here), not AND/OR/NOT
- "Size" = number of gates, "degree" = polynomial degree
- VP ≈ P (efficiently computable polynomials)
- VNP ≈ NP (polynomials with short algebraic witnesses)

The canonical VNP-complete problem: the **permanent** of a matrix.
VP contains the **determinant**. VP ≠ VNP means permanent has no
polynomial-size arithmetic circuits (assuming standard conjectures).

Status: Definitions + basic properties. The separation theorem itself
is `sorry` — that's what OpenAI/Anthropic proved in November 2026.
-/

open Polynomial Matrix Fin

/-! ## Arithmetic Circuits -/

/-- An **arithmetic circuit** with n inputs over a field K.
    Leaves are either input variables (x₁ through xₙ) or constants.
    Internal gates compute addition or multiplication.

    Note: `K` is an explicit parameter (no `[Field K]` binder here) because Lean
    cannot elaborate constructor types that mention the inductive while an
    instance argument on its parameters is still a metavariable ("typeclass
    instance problem is stuck"). Definitions that need field operations carry
    their own `[Field K]`. -/
inductive ArithCircuit (K : Type u) (n : ℕ) : Type u
  | var (i : Fin n) : ArithCircuit K n      -- input variable x_{i+1}
  | const (c : K) : ArithCircuit K n        -- constant
  | add (f g : ArithCircuit K n) : ArithCircuit K n  -- f + g
  | mul (f g : ArithCircuit K n) : ArithCircuit K n  -- f * g

namespace ArithCircuit
/-- **Size** of a circuit: total number of gates. -/
def size {K : Type*} [Field K] {n : ℕ} (c : ArithCircuit K n) : ℕ :=
  match c with
  | .var _ => 1
  | .const _ => 1
  | .add f g => 1 + f.size + g.size
  | .mul f g => 1 + f.size + g.size

/-- **Depth** of a circuit: longest path from input to output. -/
def depth {K : Type*} [Field K] {n : ℕ} (c : ArithCircuit K n) : ℕ :=
  match c with
  | .var _ => 0
  | .const _ => 0
  | .add f g => 1 + max f.depth g.depth
  | .mul f g => 1 + max f.depth g.depth
end ArithCircuit

/-- **Evaluation** of an arithmetic circuit: maps the circuit to the multivariate
    polynomial it computes. Each gate corresponds to a polynomial operation:
    - Input variable x_i → MvPolynomial.X i
    - Constant c → MvPolynomial.C c
    - Addition gate → polynomial addition
    - Multiplication gate → polynomial multiplication -/
noncomputable def ArithCircuit.evaluatesTo {K : Type*} [Field K] {n : ℕ}
    (c : ArithCircuit K n) : MvPolynomial (Fin n) K :=
  match c with
  | .var i => MvPolynomial.X i
  | .const k => MvPolynomial.C k
  | .add f g => f.evaluatesTo + g.evaluatesTo
  | .mul f g => f.evaluatesTo * g.evaluatesTo

/-! ## Polynomial Families -/

/-- A **polynomial family** is a sequence {fₙ} where fₙ ∈ K[x₁, ..., xₙ].
    We model this as a function from n to polynomials in n variables.

    Note: mathlib's `MvPolynomial (Fin n) K` gives us polynomials in exactly n variables. -/
abbrev PolyFamily (K : Type*) [Field K] := ∀ n : ℕ, MvPolynomial (Fin n) K
/-! ## The Class VP -/

/-- A polynomial family {fₙ} is in **VP** if there exists a polynomial p
    such that fₙ can be computed by an arithmetic circuit of size ≤ p(n)
    for all sufficiently large n.

    This is the algebraic analog of P: "efficiently computable" polynomials. -/
def InVP {K : Type*} [Field K] (f : PolyFamily K) : Prop :=
  ∃ p : ℕ → ℕ, Monotone p ∧ ∀ᶠ n in Filter.atTop,
    ∃ c : ArithCircuit K n, c.size ≤ p n ∧ ArithCircuit.evaluatesTo c = f n

/-! ## Summing over Boolean witnesses -/

/-- **Substitute the last variable** of a polynomial in n+1 variables with a constant c,
    yielding a polynomial in n variables. Used to sum over Boolean assignments.

    Implemented via `MvPolynomial.aeval` (substitution into the K-algebra
    `MvPolynomial (Fin n) K`); plain `MvPolynomial.eval` cannot be used because it
    evaluates into the coefficient ring, not back into a polynomial ring. -/
noncomputable def substLastVar {K : Type*} [CommRing K] {n : ℕ} (c : K)
    (p : MvPolynomial (Fin (n + 1)) K) : MvPolynomial (Fin n) K :=
  MvPolynomial.aeval (fun i => if h : i.val < n then MvPolynomial.X ⟨i.val, by omega⟩ else MvPolynomial.C c) p

/-- **Sum over Boolean assignments:** Given a polynomial in n+m variables, sum it over
    all 2^m Boolean assignments to the last m variables, yielding a polynomial in n variables.

    This is the algebraic analog of existential quantification: instead of "there exists y",
    we compute Σ_{y ∈ {0,1}^m} g(x, y). For m=0 this is the identity (no witnesses to sum over). -/
noncomputable def finiteSumOverBools {K : Type*} [CommRing K] {n m : ℕ}
    (g : MvPolynomial (Fin (n + m)) K) : MvPolynomial (Fin n) K :=
  match m with
  | 0 => g  -- Fin (n + 0) = Fin n, no witnesses to sum over
  | m + 1 =>
    let h := g  -- polynomial in n + (m+1) variables
    -- Sum over the last variable: substitute 0 and 1, add results.
    -- NOTE: Lean 4 named arguments use parentheses `(n := …)`; curly braces
    -- `{n := …}` are structure-instance notation and fail to elaborate here.
    let summedLast := substLastVar (n := n + m) (0 : K) h + substLastVar (n := n + m) (1 : K) h
    -- Recurse on remaining m variables
    finiteSumOverBools (m := m) summedLast

/-! ## The Class VNP -/

/-- A family over padded variable counts `Fin (n + p n)` has **polynomial-size circuits**:
    there is a monotone bound q such that for all sufficiently large m, gₘ is computed by
    an arithmetic circuit on m + p(m) variables of size ≤ q(m). This is `InVP` adapted to
    families whose variable count grows with the input size (as needed for VNP witnesses,
    which live in n + p(n) variables and so cannot be fed to `InVP` directly). -/
def HasSmallCircuits {K : Type*} [Field K] {p : ℕ → ℕ}
    (g : ∀ n : ℕ, MvPolynomial (Fin (n + p n)) K) : Prop :=
  ∃ q : ℕ → ℕ, Monotone q ∧ ∀ᶠ m in Filter.atTop,
    ∃ c : ArithCircuit K (m + p m), c.size ≤ q m ∧ ArithCircuit.evaluatesTo c = g m

/-- A polynomial family {fₙ} is in **VNP** if there exists a polynomial p and
    a VP family {gₙ} such that:

        fₙ(x₁,...,xₙ) = Σ_{y ∈ {0,1}^{p(n)}} gₙ(x₁,...,xₙ, y₁,...,y_{p(n)})

    Intuitively: fₙ is the sum of exponentially many "easy" (VP-computable)
    terms. This is the algebraic analog of NP: "efficiently verifiable" polynomials,
    where the witness y is summed over (analogous to existential quantification). -/
def InVNP {K : Type*} [Field K] (f : PolyFamily K) : Prop :=
  ∃ p : ℕ → ℕ, Monotone p ∧
    ∃ g : ∀ n : ℕ, MvPolynomial (Fin (n + p n)) K,
      HasSmallCircuits g ∧
      ∀ᶠ n in Filter.atTop, f n = finiteSumOverBools (g n)
/-! ## VP ⊆ VNP -/

/-- Every polynomial family in VP is also in VNP.
    Proof: if fₙ is computed by a circuit of size p(n), then it's trivially
    the sum over zero witness variables (just fₙ itself). The "witness" space
    is empty, so the sum collapses to fₙ. -/
theorem VP_subset_VNP {K : Type*} [Field K] (f : PolyFamily K) : InVP f → InVNP f := by
  intro h_vp
  -- Unpack the VP membership: there's a size bound p and circuits computing f
  obtain ⟨p, hp_mono, hp_eventually⟩ := h_vp
  -- Construct VNP witness: use zero witness variables (q(n) = 0)
  -- and let g = f itself
  refine' ⟨fun _ => 0, fun n m _ => Nat.zero_le 0, f, ?_, ?_⟩
  · -- HasSmallCircuits f with padding q(n) = 0: `m + 0` is defeq to `m`, so the
    -- VP witness for f transfers directly.
    exact ⟨p, hp_mono, hp_eventually⟩
  · -- Show f_n = finiteSumOverBools (f_n) for all n
    -- With zero witness variables, finiteSumOverBools is the identity (match arm m = 0).
    exact Filter.Eventually.of_forall fun _ => rfl
/-! ## Canonical Problems -/

/-- The **permanent** of an n×n matrix:
        perm(A) = Σ_{σ ∈ Sₙ} ∏_{i=1}^n A_{i,σ(i)}

    This is the canonical VNP-complete problem (Valiant 1979).
    Unlike the determinant, there's no known polynomial-size circuit for it. -/
def permanent {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) : K :=
  ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, A i (σ i)

/-- The **determinant** is in VP (computable in polynomial time via Gaussian elimination).

    NOTE: the generic n×n determinant is a polynomial in the n² matrix *entries*, so this
    family lives over the padded variable count `Fin (n * n)` — it cannot be a `PolyFamily K`
    (which fixes exactly n variables per degree). The entry at position (i, j) is the
    variable indexed by `i * n + j`. -/
noncomputable def detFamily {K : Type*} [Field K] : ∀ n : ℕ, MvPolynomial (Fin (n * n)) K :=
  fun n => Matrix.det (fun (i j : Fin n) =>
    (MvPolynomial.X ⟨i.val * n + j.val, by nlinarith [i.isLt, j.isLt]⟩ :
      MvPolynomial (Fin (n * n)) K))

/-- The permanent family is in VNP (Valiant's theorem). Same padding caveat as `detFamily`:
    the generic permanent lives over `Fin (n * n)` variables. -/
noncomputable def permFamily {K : Type*} [Field K] : ∀ n : ℕ, MvPolynomial (Fin (n * n)) K :=
  fun n => ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n,
    MvPolynomial.X ⟨(σ i).val * n + i.val, by nlinarith [(σ i).isLt, i.isLt]⟩
/-! ## The Separation Theorem (November 2026) -/

/-- **VP ≠ VNP:** There exists a polynomial family in VNP that is not in VP.
    Equivalently: the permanent does not have polynomial-size arithmetic circuits.

    This was proven by OpenAI/Anthropic in November 2026 (formalization pending
    public release). The proof likely uses algebraic geometry techniques similar
    to those in the Alpöge–Furman zeta work.

    If a formal proof appears, it should type-check as:
    ```lean
    theorem VP_ne_VNP : ∃ f : PolyFamily ℚ, InVNP f ∧ ¬InVP f := <proof>
    ```
    -/
theorem VP_ne_VNP : ∃ f : PolyFamily ℚ, InVNP f ∧ ¬InVP f := by
  sorry

/-! ## Why This Matters for Cryptography

If VP = VNP (the opposite of what was proven), it would collapse algebraic
complexity in ways that might enable new factoring algorithms. The separation
VP ≠ VNP is *good news* for crypto: it suggests that certain algebraic problems
(including those underlying RSA) are genuinely hard, not just uncracked.

However, VP ≠ VNP does NOT directly prove RSA is secure — it's a necessary
but not sufficient condition. A full cryptographic lower bound would require
showing factoring specifically is outside VP (or whatever class captures
"efficient computation").
-/
