# SimpleTMToFinTM2 Discharge Audit — 2026-12-17

Protocol: `docs/lean/audit-2026-12-15.md` (refined versioning policy — explicit
target build, `#print axioms` closure with no `sorryAx`, and a statement-fidelity
note). Spec: `docs/lean/simpletm-to-fintm2-proof-spec.md` (created 2026-11-29,
status active at audit time). Lean artifact: `lean/SimpleTMToFinTM2.lean`
(classic-import library, target `lake build SimpleTMToFinTM2`).

No station metadata is attached to this artifact — the Turing machines station
(`src/turing.rs`) predates the `StationMeta` convention and cites no Lean
artifact (audit §3 lists only multidimensional_scaling, positional_tracing,
grover_coset_search). This discharge therefore updates the proof inventory and
spec status; there is no version bump.

## 1. Build results

- `lake build SimpleTMToFinTM2` from `lean/`: **clean, exit 0** ("Build
  completed successfully (6671 jobs)"). Remaining diagnostics are cosmetic only
  (Mathlib module-system import suggestions; unused simp-arg and
  unused-variable linter hints in pre-existing code).
- All three spec-target theorems are proved: `SimpleTMSim.simOneStep`,
  `SimpleTMSim.simAccepts`, `SimpleTMSim.simSoundness`. Zero `sorry`/`admit`
  remain anywhere in the file.

## 2. Axiom closure sweep

- Tool: `scripts/lean-audit/axiom-sweep.py` (import method — classic import;
  library built explicitly first).
- Result: **81/81 public declarations extracted and resolved; rc=0; 0 unknown
  identifiers; 0 log errors.** Union of dependencies: `[propext,
  Classical.choice, Quot.sound]` — the standard set, no new project axioms.
  **Zero `sorryAx`, zero `native_decide`.**
- Target theorems individually: `simOneStep`, `simAccepts`, `simSoundness`
  each depend on exactly `[propext, Classical.choice, Quot.sound]`.
- Verbatim log: `~/.hermes/cache/scratch/gym-audit/axioms-SimpleTMToFinTM2.log`
  (scratch is not committed — regenerate with the sweep tool).

## 3. Statement fidelity — what changed vs. the spec-era baseline

Nothing in the statements or semantics changed:

- The three target theorem statements are byte-identical (modulo whitespace) to
  the spec-era baseline `5b0fc37` (verified by extraction + normalized diff).
- `git diff 5b0fc37 HEAD -- lean/SimpleTMToFinTM2.lean` removes 24 lines, all
  of them tactic lines or `sorry`s inside proof bodies. No definition,
  statement, or semantic line was touched: `SimpleTM`, `Config.step`,
  `expandToInclude`, `writeAt`, the TM2 program, and `encodeConfig` are exactly
  as specified.

The spec anticipated the two design decisions the proofs required:

1. **Generalized invariant (spec §2).** The head-position invariant is
   disjunctive — `HeadInv c : (windowStart ≤ head ≤ windowStart + len) ∨
   (head = windowStart − 1)` — because `Config.step` writes at the old head and
   then moves, so a post-step head can lie one cell outside the new window.
   Initialization (`initial_headInv`) and preservation (`HeadInv_step`, iterated
   by `HeadInv_iterate`) are proved; the invariant drives the induction rather
   than being bypassed with extra assumptions.
2. **Boundary ("broken") configurations handled, not assumed away.** A mirror
   lemma family (`simOneStep_broken` + geometry/stack lemmas) covers configs
   whose head sits at `windowStart − 1`; `simOneStep_or` dispatches on the
   invariant. Early acceptance is explicit: the accepting branch of the TM2
   program halts with `true` on the output stack (`acceptStep`), and the
   backward direction proves no spurious halting (a halted predecessor admits no
   successor; tracking data contradicts a halted endpoint).

Both acceptance directions are proved from the existing semantics — forward by
run-level induction (`simRun_or`), backward by chain induction over
`ReflTransGen` (`simRun_converse`). No theorem weakening, no semantic edit.

## 4. Rust mirror divergence (recorded, not reconciled)

The executable checkpoint `src/simple_tm.rs` and the Lean model diverge at
window boundaries by design decision:

- **Lean `Config.step`** resolves out-of-window positions lazily (`tapeAt`
  returns `blank`); it does not expand the window after moving the head. A
  post-step head can therefore sit outside the window.
- **Rust `Config::step`** eagerly expands the window to include the new head
  position after every move (`expand_to_include`, simple_tm.rs:170-171).

Both agree on the symbol observed at every position (out-of-window reads are
blank either way); they differ in window materialization, which affects the
window-derived stack encodings at boundary steps. The spec forbade semantic
edits ("Do not change the semantics of ... `Config.step` ... merely to make
proofs easier"), so the formalization keeps Lean's semantics and the invariant
was generalized around it. Reconciling the two step conventions is future work
if window-level agreement between mirror and model is ever wanted; the Rust
suite (523 tests) continues to validate transition/stack logic executably.

## 5. Elaboration hazards found and fixed (for future Lean work in this repo)

- `cond` is `implicit_reducible`: simp leaves `bif false then … else …` stuck;
  collapse by defeq (`show` + iota, or trailing `rfl`). To case-split on a
  stuck Bool condition, `rw [Bool.cond_eq_ite]` first — `split` does not
  recognize `bif`.
- Option membership is definitionally equality (core: `x ∈ o ↔ o = some x`,
  `mem_def := .rfl`). Extract witnesses with `Option.mem_some.mp`; refute
  membership in `none` via `have h : none = some c := hmem; cases h` — direct
  `Option.noConfusion` application hits a universe mismatch.
- ReflTransGen chain induction: `induction h with | refl => … | @tail b c
  hrest hstep ih => …` — the `@tail` pattern names the intermediate config.
- Structure literals poison OfNat synthesis for subsequent indexed projections
  (`(toFinTM2 M).K`); annotate existentials with the full type and bridge with
  `show`/defeq instead of `rw`.
- Function iteration needs the explicit function: `(Config.step M)^[n]`, with
  `Function.iterate_succ_apply'` in induction steps.

## Evidence

- Build: `lake build SimpleTMToFinTM2` from `lean/`, exit 0 (6671 jobs).
- Sweep: `scripts/lean-audit/axiom-sweep.py`, targeted run on SimpleTMToFinTM2
  (81 decls extracted, rc=0, resolved 81/81, flagged 0).
- Statement check: normalized diff of the three target statements against
  baseline `5b0fc37` — identical; full-file diff shows only proof-body removals.
- Spec status flipped to discharged with this note as the record.