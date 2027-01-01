module
import Mathlib

/-! # ThreeObserversCertificates — kernel-checked certificates for the three-observers station

Scope per the station doc header's named path (`docs/station-plans/observer-cubes-cluster.md`,
increment A): audited in-repo Lean for the station's own finite claims. The station
(`src/three_observers.rs`) compares the archimedean observer |x|∞ against the p-adic
observers |x|ₚ (p = 2, 3) over a bounded range and verifies the product formula on all
fractions a/b with 1 ≤ a, b ≤ 64. This library formalizes exactly those finite claims:

- **Exp 1** — valuation correctness on the observer-table range (`val_correct_2/3`):
  p^(v_p(n)) ∣ n but p^(v_p(n)+1) ∤ n for every n ∈ 1..64, with `vP` a computable
  mirror of the station's `padic_val` while-loop.
- **Exp 3** — the ultrametric inequality in general form (`ultrametric_valuation`), via
  mathlib's `padicValRat.min_le_padicValRat_add`, plus the archimedean contrast witness
  (`archimedean_strong_fails`): the strong triangle inequality fails for |·|∞.
- **Exp 4** — the product formula as one kernel-checked sweep over all 4096 fractions
  a/b (`product_formula_sweep`), stated cross-multiplied over ℕ in the station's own
  exact-integer idiom.

Exp 2/5/6 (order inversions, ball structure, convergence) stay Rust checkpoints — they
are display statistics or limit statements, not finite certificates.

Fidelity notes:
- `vP` mirrors the station's loop structurally (fuel-bounded), so kernel `decide` can
  evaluate it; mathlib's `padicValRat` is noncomputable and cannot be decided directly.
- The ultrametric theorem uses mathlib valuations rather than `vP`; the bridge is that
  both compute the p-adic exponent (mathlib via `multiplicity`). The station's 0..64
  sweep remains as the executable checkpoint; this inequality is its general form.
- The product formula is cross-multiplied (numerator/denominator products over ℕ) rather
  than stated with ℚ division: kernel reduction of `HDiv` on ℚ does not go through under
  `decide` in this toolchain, and the cross-multiplied form is equivalent to the station's
  `Frac.is_one` check after normalized multiplication.
-/

namespace ThreeObserversCertificates

-- ═══ Part A: computable valuation mirroring Rust's padic_val loop ═══

/-- Bounded iteration of the `padic_val` while-loop (`while m % p == 0 { v += 1; m /= p }`),
with structural fuel so the kernel reduces it on concrete inputs. -/
def vLoop (fuel m p : ℕ) : ℕ :=
  match fuel with
  | 0 => 0
  | fuel' + 1 =>
      if m = 0 then 0
      else if p ∣ m then vLoop fuel' (m / p) p + 1
      else 0

/-- v_p(n): the exponent of p in n. For n = 0 this returns 0; the station
encodes v_p(0) = +∞ via d(0,0) = 0 instead (Rust returns None there).
Semantics guaranteed for p ≥ 2 (the observers are p = 2, 3). -/
def vP (p n : ℕ) : ℕ := vLoop n n p

example : vP 2 32 = 5 := by decide
example : vP 2 64 = 6 := by decide
example : vP 3 27 = 3 := by decide
example : vP 5 64 = 0 := by decide
example : vP 2 0 = 0 := by decide

-- ═══ Part B: exp 1 — valuation correctness on the observer-table range ═══

/-- The defining property of the valuations backing the observer table, for
every n in 1..64: p^(v_p(n)) divides n but p^(v_p(n)+1) does not. -/
theorem val_correct_2 : ∀ i : Fin 64,
    2 ^ vP 2 (i.val + 1) ∣ (i.val + 1) ∧ ¬(2 ^ (vP 2 (i.val + 1) + 1) ∣ (i.val + 1)) := by decide

theorem val_correct_3 : ∀ i : Fin 64,
    3 ^ vP 3 (i.val + 1) ∣ (i.val + 1) ∧ ¬(3 ^ (vP 3 (i.val + 1) + 1) ∣ (i.val + 1)) := by decide

-- ═══ Part C: exp 3 — ultrametric inequality (general form via mathlib) ═══

instance : Fact (Nat.Prime 2) := ⟨by decide⟩
instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- **Ultrametric inequality at the valuation level** — the station's exp-3 check,
in general form: v_p(x−z) ≥ min(v_p(x−y), v_p(y−z)) whenever x ≠ z. The degenerate
cases x = y / y = z hold automatically (mathlib's padicValRat p 0 = 0 makes one
side of the min zero); Rust skips x = z, which is exactly the hypothesis here.
Mathlib's `padicValRat.min_le_padicValRat_add` ("ultrametric property", per its
docstring) supplies the content; the station's 0..64 sweep remains as the
executable checkpoint (its valuation-level check is this inequality instantiated). -/
theorem ultrametric_valuation (x y z : ℚ) {p : ℕ} [hp : Fact p.Prime] (hxz : x ≠ z) :
    min (padicValRat p (x - y)) (padicValRat p (y - z)) ≤ padicValRat p (x - z) := by
  have hsum : (x - y) + (y - z) = x - z := by ring
  rw [← hsum]
  exact padicValRat.min_le_padicValRat_add (fun h => hxz (by linarith))

/-- The archimedean observer obeys only the WEAK triangle inequality — the
"radically different geometry" contrast of exp 3, witnessed: |0−2| = 2 >
max(|0−1|, |1−2|) = 1. -/
theorem archimedean_strong_fails : |(0 : ℤ) - 2| > max |(0 : ℤ) - 1| |(1 : ℤ) - 2| := by decide

-- ═══ Part D: exp 4 — product-formula sweep over all fractions a/b, 1 ≤ a,b ≤ 64 ═══

-- The kernel reduction of the full sweep needs generous depth/heartbeat budget
-- (house precedent: LatticeEnergyCertificates Finset computations).
set_option maxRecDepth 40000
set_option maxHeartbeats 1600000

/-- All primes ≤ 64 as a concrete list. List machinery (not Finset) keeps the
kernel reduction path clean for `decide` — no Multiset/Quot unfolding. The
station's factor list runs over primes dividing a or b only; every other prime
contributes the factor 1 (v = 0), so the two products are identical — and for
a, b ≤ 64 no relevant prime exceeds 64. -/
def primes64 : List ℕ := List.filter Nat.Prime (List.range' 2 63)

/-- **Product formula, bounded sweep** — |x|∞ · ∏ₚ|x|ₚ = 1 for every fraction
a/b with 1 ≤ a, b ≤ 64 (the station's 4096 certificates, as one kernel-checked
statement over Fin 64 × Fin 64).

Stated in the station's own integer idiom: CROSS-MULTIPLIED. Each p-adic factor
|x|_p = p^(−(v_p(a) − v_p(b))) contributes numerator p^(v_b − v_a) when v_a < v_b
and denominator p^(v_a − v_b) otherwise (exactly the sign split of
`product_formula_factors`); the formula (a/b)·∏|x|_p = 1 is then equivalent to
a·∏(numerators) = b·∏(denominators) over ℕ — no division anywhere, matching the
station's exact-integer arithmetic (its `Frac.is_one` check after normalized
multiplication is the same equivalence). Pure kernel `decide`, no floats. -/
theorem product_formula_sweep :
    ∀ i j : Fin 64,
      (i.val + 1) *
        (primes64.map (fun p =>
          if vP p (i.val + 1) < vP p (j.val + 1)
          then p ^ (vP p (j.val + 1) - vP p (i.val + 1)) else 1)).foldr (· * ·) 1
      =
      (j.val + 1) *
        (primes64.map (fun p =>
          if vP p (j.val + 1) ≤ vP p (i.val + 1)
          then p ^ (vP p (i.val + 1) - vP p (j.val + 1)) else 1)).foldr (· * ·) 1 := by
  decide

end ThreeObserversCertificates
