# ThetaLiftMechanism Audit — 2026-12-15

Protocol: `docs/lean/audit-2026-12-15.md` (refined versioning policy — station `0.1.0`
requires explicit target build, `#print axioms` closure with no `sorryAx`, and a
statement-fidelity note). Station: `theta_lift_mechanism` (`src/theta_lift_mechanism.rs`),
Planat exposition of Alpöge–Claude Dirichlet GRH (Nov 2026). Lean artifact:
`lean/ThetaLiftMechanism.lean` (module-system file, Lean 4.37-rc2 + pinned Mathlib).

## 1. Build results

- `lake build ThetaLiftMechanism`: **clean — zero errors, zero warnings**, verified via
  forced recompile (`touch` + rebuild; `✔ Built ThetaLiftMechanism`, 6643 jobs).
- The file begins with the `module` keyword, so its constants are not visible via classic
  import (same situation as §7 of the repo audit): the axiom sweep uses the concat method
  (source + `#print axioms` in one elaboration), per `scripts/lean-audit/concat-sweep.py`.

## 2. Axiom closure sweep

- Tool: `scripts/lean-audit/concat-sweep.py` (`ThetaLiftMechanism` added to `TARGETS`).
- Result: **35/35 named declarations extracted and resolved; rc=0; 0 unknown identifiers;
  0 other errors.**
- Every dependency lies within `[propext, Classical.choice, Quot.sound]`; several Part 1
  arithmetic lemmas depend on `propext` alone. **Zero `sorryAx`, zero `native_decide`.**
- Machine-readable record: `~/.hermes/cache/scratch/gym-audit/axioms-summary.json`
  (merged); log: `axioms-concat-ThetaLiftMechanism.log`.

Declaration inventory (35):

- **Part 1 — χ₄ splitting (8 theorems):** `mod_two_eq_one_of_ne_two`,
  `exists_sq_eq_neg_one_iff_mod_four`, `chi4_eq_one_iff_mod_four`,
  `not_prime_gaussianInt_iff_mod_four`, `legendreSym_neg_one_eq_chi4`,
  `legendreSym_neg_one_eq_one_iff_mod_four`, `two_ramifies`, `chi4_table`.
- **Part 2 — Gram determinant (4 defs + 11 theorems/lemmas):** `P2`, `Q2`, `G2`, `U2`;
  `P2_sq`, `Q2_sq`, `P2Q2_zero`, `P2_add_Q2`, `gram_of_projected_basis`, `G2_det`,
  `U2_det`, `det_mul_transpose_sq`, `ugu_transpose_det`, `rat_div_five_isInt_iff_dvd`,
  `integrality_iff_mod_five`.
- **Part 3 — product formula (3 defs + 9 theorems):** `T0`, `T3`, `T5`; `D0_det`,
  `D3_det`, `D5_det`, `v3_D0`, `v5_D0`, `ratio_D0_D3`, `ratio_D0_D5`, `v3_detU3`,
  `v5_detU5`.

The ~10 anonymous `example` blocks are not name-sweepable; they are elaboration-verified
by the build (a failing example fails `lake build`).

## 3. Statement-fidelity note (Lean ↔ Rust station)

### Part 1 — χ₄ and splitting

| Rust station claim | Lean counterpart | Verdict |
|---|---|---|
| χ₄ table, n ∈ {2,3,4,5,6,7,8,9,11,16} (Appendix A.2) | `chi4_table` + per-value theorems via `chi4_eq_one_iff_mod_four` | exact match; Lean proves the general criterion, Rust hard-codes rows |
| p odd splits ⟺ χ₄(p)=+1 ⟺ −1 is a square mod p (brute force p ∈ {3,5,7,11,13,17}) | `exists_sq_eq_neg_one_iff_mod_four` (all odd primes) + `legendreSym_neg_one_eq_chi4` bridge + concrete examples with witnesses (5, 13, 17 split; 3, 7, 11 inert) | Lean strictly stronger |
| ramification at 2 | `two_ramifies`: (1+i)(1−i) = 2 | match |
| λ₄(n) = Λ(n)(1−χ₄(n)) excess table | — | **not formalized, by design**: Rust computes it in f64 (`lambda_von_mangoldt -> Option<f64>`); its exact content is the χ₄ values, which are formalized; the excess itself involves real logs and sits outside the finite elementary core |

### Part 2 — Gram determinant and index cost

| Rust station claim | Lean counterpart | Verdict |
|---|---|---|
| P² = P, Q² = Q, PQ = 0 | `P2_sq`, `Q2_sq`, `P2Q2_zero` (+ `P2_add_Q2`: P + Q = I) | match; Lean adds the complement sum |
| Gram matrix g built from `dot2(z₁,z₁)`, `dot2(z₁,z₂)`, … with det 4/25 | `gram_of_projected_basis` (added during this audit — closes the derivation gap: G2 was previously *defined* as diag(1/5, 4/5); the dot products of the projected basis are now *proved* to be exactly its entries) + `G2_det` | match |
| det U = 5; det(UGUᵀ) = 4 | `U2_det`, `ugu_transpose_det`; general identity `det_mul_transpose_sq` over any CommRing | match; Lean adds the general form (the exponent 2 on det U is what makes the log-5 coefficient equal 2) |
| integrality a·z₁ + b·z₂ ∈ ℤ² ⟺ a ≡ b (mod 5), brute force a,b ∈ [−10,10]² | `integrality_iff_mod_five` + `rat_div_five_isInt_iff_dvd` | Lean strictly stronger (all integers) |
| floating-point line log D + 2 log 5 = log 4 | replaced by exact content D · 5² = 4 (`ugu_transpose_det`) | deliberate strengthening; the f64 version carries no additional exact-arithmetic content |

### Part 3 — Chebyshev product formula

| Rust station claim | Lean counterpart | Verdict |
|---|---|---|
| D₀ = det(T₀T₀ᵀ) = 1/225, T₀ = diag(1/3, 1/5) | `D0_det` | match |
| v₃(D₀) = v₅(D₀) = −2 (custom `rat_valuation` on reduced fractions) | `v3_D0`, `v5_D0` via Mathlib `padicValRat` lemma chains (`inv`/`mul`/`pow`/`self`/`of_nat`) | match; the valuation is now the library function itself |
| D₃ = 1/25, D₅ = 1/9; ratios D₀/D₃ = 1/9, D₀/D₅ = 1/25 | `D3_det`, `D5_det`, `ratio_D0_D3`, `ratio_D0_D5` | match |
| row corrections U₃ = diag(3,1), U₅ = diag(1,5) with v₃(det U₃) = v₅(det U₅) = 1 | `v3_detU3`, `v5_detU5` (stated on the determinants 3 and 5 directly; det of a diagonal matrix is definitional content) | match |
| floating-point check \|ln D₀ − (−2 ln 3 − 2 ln 5)\| < 1e-9 | replaced by exact valuation content: v₃ = v₅ = −2 gives log\|D₀\| = −2 log 3 − 2 log 5 exactly via \|x\|_p = p^{−v_p(x)} | deliberate strengthening; f64 version is a corollary |

### Verdict

Every exact-arithmetic claim of the Rust station has a Lean counterpart. Two floating-point
checkpoints are replaced by strictly stronger exact content; one table (λ₄ excess) is
deliberately left as a floating-point checkpoint whose exact content (the χ₄ values) is
formalized. The theta construction, determinant lower bounds, and analytic criteria remain
attributed inputs (Rubinstein, Eto, Adriazola) in both artifacts — nothing here claims to
touch the analytic core of Alpöge–Claude. No overclaims in either direction.

Station metadata bumped `0.0.1` → `0.1.0`, `formalized: false` → `true` per the refined
versioning policy.

## 4. Reproduction

```sh
cd lean && lake build ThetaLiftMechanism        # explicit target; clean build
python3 scripts/lean-audit/concat-sweep.py      # sweeps all TARGETS incl. ThetaLiftMechanism
cargo test --lib theta_lift                     # 7/7 Rust-side tests
```

## Evidence

```
✔ [6641/6643] Built ThetaLiftMechanism (3.9s)
Build completed successfully (6643 jobs).
[ThetaLiftMechanism] decls=35 resolved=35/35 rc=0 unknown=0 flagged=0
'deps: 35 declarations, all within [propext, Classical.choice, Quot.sound]; sorryAx: 0'
test result: ok. 7 passed; 0 failed; ... (theta_lift_mechanism)
```