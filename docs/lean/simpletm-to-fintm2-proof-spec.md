---
title: Prove the SimpleTM-to-FinTM2 behavioral simulation
status: discharged
created: 2026-11-29
discharged: 2026-12-17
priority: high
---

# Agent Spec: Complete the SimpleTM → FinTM2 Simulation Proofs

## Goal

Replace the admitted proofs in `lean/SimpleTMToFinTM2.lean` with kernel-checked proofs establishing the intended one-step simulation and acceptance correspondence between the file's `SimpleTM` configurations and its `FinTM2` program.

A successful `lake build` while `sorry` remains is only an elaboration check; it does **not** satisfy this spec.

## Baseline

From the repository root, enter `lean/` and run:

```sh
lake build SimpleTMToFinTM2
```

At spec creation, this command exits successfully, but Lean reports admitted declarations in `simOneStep` (around line 537), `simAccepts` (around line 652), and `simSoundness` (around line 666). Existing linter/import warnings are not this task's scope.

## Scope and Constraints

- Work in `lean/SimpleTMToFinTM2.lean`; add narrowly scoped helper lemmas there as needed.
- Preserve unrelated working-tree changes. Do not commit unless explicitly asked.
- Do not change the semantics of `SimpleTM`, `Config.step`, the TM2 program, or theorem conclusions merely to make proofs easier.
- Do not add `sorry`, `admit`, new axioms, or assumptions that make the result vacuous. Do not hide admissions behind helper declarations.
- Do not conflate this file's semantics with the separate `Config.step` in `lean/PvsNP.lean`. That model has different finite-window behavior.
- If an existing theorem statement is false or too strong, stop and report a concrete counterexample or precise semantic mismatch before changing the statement or model. Any proposed statement/model change needs approval.

## Required Work

### 1. Audit the simulation relation and execution semantics

Read the definitions and theorem statements before editing. In particular, inspect:

- `Config.tapeAt`, `Config.expandToInclude`, `Config.writeAt`, and `Config.step` (approximately lines 69–118).
- `rightTapeStack`, `leftTapeStack`, and their invariants (approximately lines 200–405).
- `simOneStep`, `simAccepts`, and `simSoundness` (approximately lines 537–677).
- Mathlib's `.lake/packages/mathlib/Mathlib/Computability/TuringMachine/StackTuringMachine.lean`, especially `Stmt.branch`, `stepAux`, and `TM2.step`.

Before attempting the higher-level theorem, establish the exact direction/branch behavior of the TM2 statement and the exact transition/acceptance meaning of the existing theorem statements.

### 2. Establish a step-preserved tape/stack invariant

The current one-step proof has a window-bound premise. Audit whether the invariant is preserved after both left and right moves, including a head at either represented-window boundary. `Config.step` writes at the old head (expanding the window if necessary) and then moves the head; consequently, the post-step head can lie just outside the new window.

Prove an invariant/relation strong enough to:

1. hold for `Config.initial` and the simulator's initial stacks/state;
2. relate the simulated head symbol and both stack views to the SimpleTM tape;
3. be preserved by every non-accepting SimpleTM step in either direction; and
4. support the induction needed by the acceptance theorems.

Do not assume a proposed bound (including “head is inside the window” or “at most one cell outside”) is sufficient: prove initialization and preservation. If a generalized invariant is required, state it explicitly and prove it before using it downstream.

### 3. Complete `simOneStep`

Replace every admission in `simOneStep`. Prove the stack updates for both movement directions, including the write-before-move ordering, empty-stack/default-blank cases, and window-boundary cases. Prefer small named helper lemmas for list/stack transformations over unfolding the entire nested statement tree repeatedly.

Keep branch reasoning faithful to the actual Bool conditions in the program. Derive the selected direction from the exact symbol read at the head; do not rely on a definitional equality between a stack lookup and `Config.tapeAt` unless it has been proved from the invariant.

### 4. Prove acceptance correspondence

Replace the admissions in `simAccepts` and `simSoundness` using the established invariant and one-step result.

Handle early acceptance explicitly: the simulator halts when its state is accepting, so a proof cannot blindly simulate past an accepting configuration unless the SimpleTM semantics explicitly guarantees that is valid. If an acceptance predicate is existential over a run length, justify selecting the first accepting index (or use an equivalent argument) before lifting the one-step simulation.

Prove both directions required by the existing theorem statements:

- an accepting SimpleTM run yields a successful/accepting FinTM2 execution;
- a successful/accepting FinTM2 execution implies SimpleTM acceptance.

Do not infer the converse from only the forward simulation.

## Resources

- Mathlib implementation: `.lake/packages/mathlib/Mathlib/Computability/TuringMachine/StackTuringMachine.lean`.
- Project definitions and proof target: `lean/SimpleTMToFinTM2.lean`.
- Separate, non-identical finite-window model for comparison only: `lean/PvsNP.lean:330–419`.
- Use Lean to inspect exact lemma signatures instead of guessing list lemma arguments: `#check`, `#print`, and `#print axioms`. Search the pinned Mathlib source for `List.take`, `List.drop`, `getElem`, `reverse`, and `setElem` lemmas as needed.

## Acceptance Criteria

- `cd lean && lake build SimpleTMToFinTM2` succeeds.
- No `sorry`/`admit` remains in the target proof path, including helper lemmas used by the three target theorems.
- `#print axioms` for `simOneStep`, `simAccepts`, and `simSoundness` shows no `sorryAx` and no newly introduced project axiom. Standard Lean/Mathlib foundational axioms are acceptable; report them if present.
- The step-preserved invariant is stated and proved, including boundary cases, and used by the induction rather than bypassed with extra assumptions.
- Both acceptance directions are proved with the existing intended semantics; no theorem weakening or semantic edit is made without approval.
- Report the exact files changed, theorem/helper names completed, build command/result, remaining `sorry` count in the target file, and any unresolved limitation. Do not describe a build with admissions as completion.

## If Blocked

If a proof goal fails because the statement or model is inconsistent, provide:

1. the exact failing theorem/goal;
2. a minimal concrete configuration/transition demonstrating the mismatch, or a precise formal explanation;
3. why the current invariant cannot be preserved; and
4. the smallest proposed correction, clearly separating theorem-statement changes from semantics changes.

Do not replace the proof with a weaker theorem or an unapproved model change.

## Discharge (2026-12-17)

All acceptance criteria met; full record in
`docs/lean/simpletm-to-fintm2-discharge-2026-12-17.md`:

- `lake build SimpleTMToFinTM2` — clean, exit 0.
- Zero `sorry`/`admit` in the file; import-method axiom sweep 81/81 declarations
  resolved, zero sorryAx, dependencies within [propext, Classical.choice,
  Quot.sound] (`simOneStep`, `simAccepts`, `simSoundness` individually verified).
- The step-preserved invariant is stated and proved in generalized (disjunctive)
  form — `HeadInv`: head inside the window OR one cell left of it, with
  initialization, preservation, and iteration lemmas — and drives both
  inductions; boundary configurations are handled by the broken-config mirror
  lemma family rather than assumed away.
- Both acceptance directions proved from the existing semantics (forward:
  `simRun_or`; backward: `simRun_converse` chain induction with no spurious
  halting). All three target statements byte-identical to the spec-era baseline
  `5b0fc37` — no weakening, no semantic edit.
