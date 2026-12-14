---
name: pvsnp-matchlemma-handoff
title: PvsNP Cook-Levin completeness — match-lemma resumption handoff
status: active
created: 2026-12-13
priority: high
---

# PvsNP Cook-Levin Completeness — Match-Lemma Handoff

Resumption package for closing `cookLevinTable_accepting` (the completeness
match-lemma). Everything below was verified against the working tree on the
date above; re-confirm line numbers with `grep -n` before trusting them.

## Goal

Prove `cookLevinTable_accepting` in `lean/PvsNP.lean`: from a satisfying
assignment `ha : evalFormula (cookLevinFormula M T w) a`, show the final row of
the canonical iterated table accepts, i.e. `Config.isAccepting M (cookLevinTable M T w)[T]! = true`.

This is the last sorry on the critical path to `Cook_Levin`.

## Current state (verified)

- Repo: `~/projects/experiments/shor-grover-exploration`, branch `main`,
  HEAD `7a99115`, tree clean, `lake build PvsNP` green.
- **3 sorries** in `lean/PvsNP.lean`:
  - `:386` — `PolyTimeReducible.trans` (needs `TM2ComputableInPolyTime.comp`;
    **off critical path**, `Cook_Levin` never calls `.trans`). DEFERRED.
  - `:3233` — `cookLevinTable_accepting` ← **THE TARGET**.
  - `:4360` — `Cook_Levin` (needs SimpleTM ↔ FinTM2 bridge for the reduction
    function; depends on polytime-computability of the encoding).

## Inventory already proven & sorry-free (lean on these)

| Piece | Lemmas (line in PvsNP.lean) |
|---|---|
| Extract head/state/symbol from `a` | `satAssign_row0_headAtZero`:2343 · `satAssign_consistencyCell`:2372 · `satAssign_headHasStateAndSymbol`:2815 · `satAssign_uniqueHead`:2828 · `satAssign_uniqueState`:2897 |
| Symbol encoding | `encodedSym` + `encodedSym_spec`:3131 · `encodedSym_eq_of_symVar`:3157 |
| Base case (row 0) | `stepN_zero_tapeAgrees`:3190 |
| Table scaffolding | `stepN`:3089 · `stepN_zero`:3093 · `stepN_succ`:3096 · `cookLevinTable`:3100 |
| Step semantics to reconcile against | `Config.step_head`:480 · `Config.tapeAt_step`:774 · `Config.step_state`:788 |

## The remaining math — the induction step (row t → t+1)

### Gadget map (already read; do not re-derive)

- `gadget_transition`:1039 = foldr-AND of
  `transHeadLeaves(q,s)` / `transArriveFromLeft` / `transArriveFromRight` /
  `transNoHeadNearby` over all `q : Fin M.q`, `s : Bool`.
- `transHeadLeaves(q,s)`:925 is the implication
  `head(t,i) ∧ state(t,i,q) ∧ sym(t,i,s) ⟹ ¬head(t+1,i) ∧ sym(t+1,i,s')`
  where `(q',s',d) = M.delta q s`.

### Plan: conjunctive invariant through `induction t`

Carry all three agreements simultaneously:

1. **tape**: `∀ j ∈ tablePositions T w.length, tapeAt (stepN t) j = encodedSym a t j`
2. **head**: `stepN(t).head = i_t` where `i_t` is `a`'s unique head at row `t`
   (via `satAssign_uniqueHead`).
3. **state**: `stepN(t).state = q_t` (via `satAssign_headHasStateAndSymbol`).

**Step case:** fire `transHeadLeaves(q_t, s_t)` for the written symbol at `i_t`;
use the arrive/no-head clauses for "symbol unchanged elsewhere"; reconcile with
`Config.tapeAt_step` / `step_head` / `step_state`; case-split on δ-direction ×
head-position (and range guards).

**Close:** `gadget_accept` + head/state uniqueness forces
`(stepN T).state = M.accept`, hence the final row accepts.

## Pitfalls from the grind that produced this handoff

- **Keep gadgets unreduced.** Reason at the formula level (the
  `satAssign_uniqueState` / `encodedSym_eq_of_symVar` pattern). Premature
  `dsimp` over-reduces hypotheses into forms downstream tactics can't match.
- **Modern tactic names only:** `ite_eq_left` / `ite_eq_right` (not deprecated
  `if_pos` / `if_neg`), `push Not`.
- **Bool "not both" contradictions:** normalize `evalFormula (var …) a` to
  application form with `simp only [evalFormula] at …`, then close with
  `(by decide : ¬((false : Bool) = true))`.

## First concrete move in the fresh session

1. Load skill `lean-formalization`; open `lean/PvsNP.lean`.
2. Prove the **`transHeadLeaves` symbol-update extraction helper** — the most
   self-contained step fragment: from `a` marking head/state/symbol at `(t,i)`,
   extract that `a` marks `symVar(t+1, i, s')`.
3. Assemble the conjunctive-invariant induction around it and close
   `cookLevinTable_accepting`.

## Acceptance criteria

- `cookLevinTable_accepting` has no `sorry`; `lake build PvsNP` green.
- Sorry count drops from 3 to 2 (only `:386` trans and `:4360` Cook_Levin remain).
- No new linter warnings introduced on the touched code.

## Related files

- `lean/PvsNP.lean` — main formalization (~4557 lines).
- `lean/PvsNP_bridge_backup.txt` — original bridge that hand-waved this step
  with `aesop`; useful for cross-checking intent, not for reuse.
- `lean/SimpleTMToFinTM2.lean` — FinTM2 bridge (relevant to sorry `:4360`, deferred).