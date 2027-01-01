# ThreeObserversCertificates Audit — 2027-01-01

Protocol: `docs/lean/audit-2026-12-15.md` (refined versioning policy); same-day precedents
(`docs/lean/tensor-rank-certificates-audit-2027-01-01.md`,
`docs/lean/lattice-energy-certificates-audit-2027-01-01.md`). Station:
`three_observers` (`src/three_observers.rs`). New library
`lean/ThreeObserversCertificates.lean` formalizing the station's own finite claims —
the path its doc header named ("audited in-repo Lean for this station's own finite
claims (valuations, ultrametric inequality on explicit ranges, product formula on
explicit fractions) — the theta-lift precedent shows the Mathlib lemmas make this
cheap"). Nothing here is chat-derived: every claim is the station's own, re-read
line-for-line against the Rust source during formalization.

## 1. Build results

- `lake build ThreeObserversCertificates`: **clean — zero errors, zero warnings**,
  verified via forced recompile. Full target build: 18359 jobs (unchanged graph plus
  the new target).
- Module-system file (house-standard `module` keyword); axiom sweep uses the concat
  method per `scripts/lean-audit/concat-sweep.py` (library added to `TARGETS`).

## 2. Axiom closure sweep

- Tool: `scripts/lean-audit/concat-sweep.py` (whole-suite re-run).
- Result: **8/8 named declarations extracted and resolved; rc=0; 0 unknown identifiers;
  0 other errors; 0 flagged** — every dependency lies within
  `[propext, Classical.choice, Quot.sound]`. **Zero `sorryAx`, zero `native_decide`**.
  (The 7 flags in the suite output are the pre-existing orphan `CookLevinControls`
  native_decide axioms, documented in earlier audits; untouched here.)

## 3. Declarations and fidelity

| Declaration | Kind | Content | Fidelity anchor |
|---|---|---|---|
| `vLoop` | def | Fuel-bounded iteration of the station's `padic_val` while-loop (`while m % p == 0 { v += 1; m /= p }`), structural on fuel so the kernel reduces it | `src/three_observers.rs` padic_val loop, one-for-one |
| `vP` | def | `v_p(n) := vLoop n n p`; returns 0 at n = 0 (Rust returns `None` there; the station encodes v_p(0) = +∞ via d(0,0) = 0 instead — noted in the docstring) | same |
| `val_correct_2` | thm (decide) | ∀ n ∈ 1..64: 2^(v₂(n)) ∣ n and 2^(v₂(n)+1) ∤ n — the defining property of the valuations backing exp 1's observer table | exp 1 table range |
| `val_correct_3` | thm (decide) | Same for p = 3 | exp 1 table range |
| `ultrametric_valuation` | thm (mathlib) | General form of exp 3's check: v_p(x−z) ≥ min(v_p(x−y), v_p(y−z)) for all x ≠ z over ℚ, via `padicValRat.min_le_padicValRat_add` ("ultrametric property" per its docstring) | exp 3 valuation-level check, generalized |
| `archimedean_strong_fails` | thm (decide) | Witness that the strong triangle inequality fails for \|·\|∞: \|0−2\| = 2 > max(\|0−1\|, \|1−2\|) = 1 — exp 3's "radically different geometry" contrast | exp 3 violation counter |
| `primes64` | def | All primes ≤ 64 as a concrete list (`List.filter Nat.Prime (List.range' 2 63)`) | station factor-list prime bound |
| `product_formula_sweep` | thm (decide) | **All 4096 product-formula certificates in one kernel-checked statement**: for every a/b with 1 ≤ a, b ≤ 64, cross-multiplied \|x\|∞ · ∏ₚ\|x\|ₚ = 1 over ℕ | exp 4 sweep, complete range |

Plus five anonymous `example` sanity checks on `vP` (32 ↦ 5, 64 ↦ 6, 27 ↦ 3, 64 at
p=5 ↦ 0, 0 ↦ 0) — not counted in the sweep's named-declaration total.

### Fidelity analysis

- **Exp 1 (observer table).** `val_correct_2/3` certify the defining divisibility
  property of the valuations for every n in the table range; the displayed distances
  d∞(0,n) = n, d₂ = 2^(−v₂), d₃ = 3^(−v₃) are definitional unfoldings of that. The
  Rust table remains the executable display checkpoint.
- **Exp 3 (ultrametric).** The Lean theorem is *strictly stronger* than the station's
  0..64 sweep: it holds for all rationals, with the x ≠ z hypothesis matching Rust's
  skip of x = z exactly; the degenerate cases x = y / y = z hold automatically because
  mathlib's `padicValRat p 0 = 0` zeroes one side of the min. The bridge between the
  station's own loop and mathlib's valuation is that both compute the p-adic exponent
  (mathlib via `multiplicity`); `padicValRat` is noncomputable, so a brute-force decide
  over it is impossible — the computable mirror `vP` serves the finite sweeps instead.
  The distance-level statement d(x,z) ≤ max(d(x,y), d(y,z)) follows from the valuation
  level by antitonicity of k ↦ p^(−k); the valuation level is what the Rust code checks
  and where the content lies, so that is what is formalized.
- **Exp 4 (product formula).** Stated CROSS-MULTIPLIED over ℕ: each factor \|x\|ₚ =
  p^(−(v_p(a) − v_p(b))) contributes numerator p^(v_b − v_a) when v_a < v_b and
  denominator p^(v_a − v_b) otherwise (exactly the sign split of
  `product_formula_factors`), and (a/b)·∏\|x\|ₚ = 1 is equivalent to
  a·∏(numerators) = b·∏(denominators). This matches the station's exact-integer
  arithmetic idiom — its `Frac.is_one` check after normalized multiplication is the
  same equivalence. Two range notes: (i) the station factors over primes dividing a or
  b only; every other prime contributes the factor 1 (v = 0), so the products are
  identical; (ii) for a, b ≤ 64 no relevant prime exceeds 64, so `primes64` is complete.
  Hand-check on the station's own example 8/9: p=2 gives denominator 2³ = 8, p=3 gives
  numerator 3² = 9, all else 1; LHS 8·9 = 72 = RHS 9·8 ✓. The kernel decides all 4096
  instances in one statement (~25 s elaboration).
- **Exp 2/5/6 (order inversions, balls, convergence).** Out of scope by design: display
  statistics and limit statements, not finite certificates. They remain Rust
  checkpoints.

## 4. Pitfalls discovered (feed the catalog)

1. **ℚ division is opaque to kernel `decide` in this toolchain.** Micro-test:
   `(1 : ℚ) / 1 = 1` and `(1 : ℚ) / 4 * 4 = 1` both fail "failed to reduce" under
   `decide`, while `(3 : ℚ) ^ 0 = 1`, `(1 : ℤ) / 1 = 1`, and all ℕ operations reduce
   fine. Resource bumps (maxRecDepth 40000, maxHeartbeats 1600000) do not help — it is
   a reduction-path blockage, not a budget issue. **Rule: state rational identities
   cross-multiplied over ℕ/ℤ for decide, or prove them with field lemmas; never expect
   `decide` to evaluate ℚ division.** (Root cause not chased further; the workaround is
   strictly more faithful here — it matches the station's own integer arithmetic.)
2. **Finset/Multiset Quot opacity.** `Finset.prod` over a computed finset
   (`(Finset.Icc 2 64).filter Nat.Prime`) does not reduce under `decide` — Multiset
   operations unfold through Quot.lift chains the kernel will not push. Concrete
   `List.map`/`List.foldr` over list-built data reduces cleanly. **Rule: for decide
   sweeps, prefer List machinery; reserve Finset for lemma-level work.**
3. **Big-operator ∏ notation did not parse** in the module-system file ("unexpected
   token 'in'") without a scope open; function forms (`Finset.prod`, `List.foldr`)
   parse and reduce cleanly. Kept the function forms — zero notation risk.
4. **`padicValRat` is noncomputable** (defined via `multiplicity`), so no decide-based
   certificate can mention it directly. Pattern that worked: computable mirror for the
   finite sweeps + mathlib lemma (`min_le_padicValRat_add`) for the general theorem.
5. **`set_option ... in` + docstring placement**: bare `set_option` commands before
   the declarations (house precedent) avoid the parse interaction entirely.

## 5. Scope exclusions

- The full product formula over ALL places of ℚ (∏ᵥ over every place, Ostrowski's
  theorem itself) — the station displays the bounded sweep only; the general statement
  needs adelic machinery well beyond this station's scope.
- Distance-level ultrametric statement (d(x,z) ≤ max(...)) as a separate theorem —
  derivable from `ultrametric_valuation` by monotonicity; recorded, not formalized.
- Ostrowski exhaustiveness, Hensel completion, ball/clopen geometry (exp 5), convergence
  contrast (exp 6) — attributed mathematics / limit statements, Rust checkpoints per
  the station's honesty section.

## 6. Version

Station bumped **0.0.1 → 0.1.0, `formalized: true`** — the tensor-rank precedent
(Lean pass ⇒ minor bump + flag), and the trigger its own doc header named. The Rust
suite is unaffected (10/10 green; the change is doc-comment + metadata only).
