# GroverCosetCertificates audit — 2027-01-01

Closes the `grover_coset_search` Lean-artifact decision from the Dec 15 full-repo
audit (§8): the station was reset to 0.0.1 / `formalized: false` because its notes
described Rust-side orbit-stabilizer verification with no Lean artifact cited. This
increment supplies the artifact and re-earns 0.1.0 per the refined versioning policy
(audited in-repo Lean for the station's own claims).

## Artifact

`lean/GroverCosetCertificates.lean` — 221 lines, 8 theorems + 2 instances, built on
HSPSkeleton's `Program k m := Fin k → Fin m` / `RefactoringGroup k m := Fin k →
Equiv.Perm (Fin m)` abbreviations (exactly the station's A and G) with mathlib's
`Pi.mulAction'` pointwise action (`(g • p) i = g i (p i)` holds by `rfl`, verified).

| # | Declaration | Statement | Station claim mirrored |
|---|---|---|---|
| 1 | `refactoring_transitive` | ∀ k m p q, ∃ g : G, g • p = q | header "A is a single orbit of G"; enumerated test's orbit_size = m^k |
| 2 | `refactoring_hsp_promise` | g•p = h•p ↔ h⁻¹·g ∈ Stab(p) (general) | `verify_hsp_promise` pair-counting check, all instances |
| 3 | `refactoring_orbit_stabilizer_identity` | \|orbit\|·\|Stab\| = \|G\| | `verify_orbit_stabilizer` algebraic core |
| 4 | `refactoring_card_group` | \|G\| = (m!)^k | group-order claim, general |
| 5 | `refactoring_card_orbit` | \|orbit(p)\| = m^k | assignment-space size, general |
| 6 | `refactoring_card_stabilizer` | \|Stab(p)\| = ((m−1)!)^k (m ≥ 1) | stabilizer-order claim, general |
| 7 | `station_instance_arithmetic` | exact ℕ bundle: 24⁵ = 7962624, 6⁵ = 7776, 4⁵ = 1024, 7962624 = 7776·1024, 7962624 % 7776 = 0; 36/4/9, 36 = 4·9; S₃ = 6, S₄ = 24 | `test_group_order`, `test_assignment_space_size`, both orbit-stabilizer tests' numbers, `test_symmetric_group_enumeration` |
| 8 | `grover_iterations_1024` | ⌊(π/4)·√1024⌋ = ⌊8π⌋ = 25 via mathlib π bounds (`pi_gt_d6`, `pi_lt_d6`) | `test_grover_correct_iterations` iteration count |

Instances: `refactoring_isPretransitive` (feeds theorem 5's orbit-univ route and any
future transitivity consumer), `refactoring_fintype_orbit` (noncomputable; orbit of a
finite group is fintype-able — needed at statement-elaboration time, see pitfalls).

## Build + receipts

- `lake build GroverCosetCertificates` — green in 3.5s (Lean 4.37, pinned mathlib).
- Import gate: fresh consumer file resolves all 10 declarations from the olean plus
  HSPSkeleton's `mem_refactoring_stabilizer` through the chain.
- Axiom receipts (olean-level): theorems 1–6 and 8 use `[propext, Classical.choice,
  Quot.sound]`; theorem 7 is propext-only (pure kernel `decide`). Zero `sorryAx`,
  zero `nativeDecide`.

## Statement fidelity

The Lean statements certify the station's **mathematical structure**, not its Rust code
path: the station represents permutations as one-line-notation `Vec<usize>` with its own
composition convention; the library uses mathlib's `Equiv.Perm` and proves the structure
the representation implements (orbit-stabilizer cardinalities, transitivity, HSP promise)
in general form. The station's enumeration tests remain the executable evidence for the
concrete code path — standard mechanism-certified / implementation-attributed division of
labor (theta-lift, projection-convex precedent).

Theorem 2's general iff subsumes `verify_hsp_promise`'s pair-counting check: counting
same-value pairs against same-coset pairs is the finite-instance corollary of
g•p = h•p ↔ h⁻¹·g ∈ Stab(p). Theorems 4–6 subsume both orbit-stabilizer tests' algebraic
claims for all k, m; theorem 7 pins the exact numbers the station's tests assert.

**Attributed, not certified**: the Grover success-probability bound (sin² > 0.95 at
optimal iterations) is a real-analysis float computation in `verify_grover_parameters` —
stays a Rust checkpoint. The m=3,k=2 group enumeration itself (36 elements walked) is
subsumed by the general theorems rather than re-enumerated.

## Pitfalls recorded (this increment)

1. `card_orbit_mul_card_stabilizer_eq_card_group` takes **G as an explicit first
   argument** (`∀ (G : Type u_1) {X} ...`) — term-mode application needs
   `(RefactoringGroup k m) p`, not `p`.
2. `inv_mul_self` / `mul_inv_self` were renamed to `inv_mul_cancel` / `mul_inv_cancel`
   in the pinned mathlib.
3. A theorem **statement** mentioning `Fintype.card ↥(orbit …)` needs its Fintype
   instance at elaboration time — proof-local `haveI` is too late; provide a file-level
   (noncomputable) instance deriving from `Finite.finite_mulAction_orbit`.
4. Rewriting under an instance-dependent term (`rw [huniv]` inside
   `Fintype.card ↥(orbit …)`) breaks the rw motive — build the equiv explicitly instead
   (`Equiv.ofBijective` + transitivity for surjectivity).
5. `Finset.prod_const` leaves a function-application base unreduced
   (`Fintype.card (Fin m) ^ univ.card`); reduce the base first or the closing rw chain
   fails with a residual goal.
6. `Nat.mul_left_cancel` takes `0 < a`, not `a ≠ 0`.
7. `Equiv.swap_apply_left` is **unconditional** in current mathlib (a = b case:
   swap a a = 1) — transitivity needs no per-slot case split.

## Version decision

Station re-earns **0.1.0 / `formalized: true`**: audit §8's condition was "formalized:
false until a Lean artifact exists"; the artifact now exists, builds explicitly, and its
receipts are clean — satisfying the refined policy's three requirements (explicit build,
axiom closure, statement-fidelity note above). The success-probability bound is recorded
as attributed float simulation, mirroring how projection-convex attributes display-tier
statistics.
