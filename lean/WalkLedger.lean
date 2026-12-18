import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Fintype.Prod
import PvsNP
import StreamModel
import WalkPhase

open Turing StateTransition TM2 Stmt

/-!
# WalkLedger — M3′c-1 step 5: bounded termination + step ledger (B.2 / B.4)

Shared substrate and the prelude cluster for the uniform trace correspondence (§9.36.L).
Dependency direction (U-4): PvsNP → StreamModel / WalkPhase → **WalkLedger** → assembly;
this file imports WalkPhase + StreamModel and never the reverse, and StreamModel stays
machine-free as a parallel branch.

## Scope (this increment)

Step 5 per the §9.36.I ruling sequence lands four *separate* claims — termination (B.2),
output equality (B.3), residue preservation (B.3′), ledger bound (B.4) — never conflated
(line-4640 discipline). This module currently carries the **shared substrate + prelude
cluster**:

- `WalkInstanceValid` — the minimal validity side condition `n ≥ 2|w|+1` (§I, U-1: no extra
  properties encoded for proof convenience; M.q ≥ 1 is automatic via Fin q fields, there is
  no |w| = 0 precondition, and x₀ = encodeLenPref w stays definitional, never a hypothesis).
- The prelude peel law `wl_peel_q_run`: exactly `j` PEEL_Q steps consume `j` leading falses
  from TAPE@0 and push them onto the Q/PSV accumulator at slot 8. This is the qBlock half of
  the handoff's "prelude cluster lemma confirmation" — it grounds count-driven consumption
  of the entry tape at the machine level (the start@2 marker-run confirmation rides the full
  prelude, a later increment).
- One-step lemmas for the prelude labels (`wl_step0_false` / `wl_step0_true` / `wl_step1` /
  `wl_step2`), the reusable iterate-peel helper (`wl_iterate_succ_of_step`), and the acc
  bookkeeping identity (`wl_replicate_acc`).

## Standing constraint (U-7 ruling, §9.36.M)

The Ctr ledger is **evidence of progress, not the termination argument**. Well-founded
descent must be established independently; the stride law and region-fuel consumption are
proved as invariants, never assumed because the regression instance works. 1498 is an
anchor, not the theorem. Instance pins are regression forever, never theorem assumptions,
and no instance numerics belong in general statements (ruling qualification 6).

## Remaining (future increments)

- Cluster framework: entry/exit boundary contracts as functions of (T,n,w,blank); fuel-pop
  law (TMARK@5 / RUNW@1 / RFWD@6 / BRUN@7 / TMARK2@4 decrease one marker per cell, total
  W = 2T+n+1); Ctr advance law (stride q+3 per cell; headIdx(k) = (k+1)(q+3)).
- B.2 `walk_terminates` via the lexicographic measure (region phase, fuel remaining in the
  current region, cycle-label descent) — AC-5b.
- B.4 `ledger T n w blank` upper bound with coefficients derived during proof — AC-5c.
-/

-- ================= Validity (§9.36.I signature, U-1 minimal) =================

/-- Walk-instance validity: the BRUN fuel count B = n − |x₀| = n − (2|w|+1) is a genuine
    natural number, i.e. `n ≥ 2|w|+1`. This is the ONLY validity side condition (§I / U-1):
    M.q ≥ 1 is automatic via Fin q fields, there is no |w| = 0 precondition (D-w0 resolved),
    and x₀ = encodeLenPref w is definitional — never a hypothesis. The truncated subtraction
    in `cfgWalkPhase`'s brun count is harmless exactly under this condition; the condition
    lives in theorem hypotheses, not in the entry config. -/
def WalkInstanceValid (n : ℕ) (w : List Bool) : Prop :=
  2 * w.length + 1 ≤ n

-- ================= Prelude run-stack shapes =================

/-- Run-stack shape for the PEEL_Q loop: slot 0 (TAPE) and slot 8 (Q/PSV accumulator) are
    overridden; every other census slot is inherited from S. Stated as an if-then-else on
    concrete Fin 27 indices so slot applications reduce by `rfl` — symbolic
    `Function.update` chains do not reduce when the index is not syntactically the updated
    one (probe-multiplication lesson). -/
def wlRunStk (tape : List Bool) (acc : List Bool) (S : Fin 27 → List Bool) :
    Fin 27 → List Bool :=
  fun k => if k = (0 : Fin 27) then tape else if k = (8 : Fin 27) then acc else S k

/-- Post-PEEL_BLANK stack shape: slot 0 = tape, slot 8 preserved, slots 26 (BLANK) and 9
    (ACC) receive the blank-bit and seed pushes on top of S's values. -/
def wlBlankStk (tape acc : List Bool) (b : Bool) (S : Fin 27 → List Bool) :
    Fin 27 → List Bool :=
  fun k => if k = (0 : Fin 27) then tape
           else if k = (8 : Fin 27) then acc
           else if k = (26 : Fin 27) then b :: S (26 : Fin 27)
           else if k = (9 : Fin 27) then false :: S (9 : Fin 27)
           else S k

-- ================= Prelude one-step lemmas =================
-- Each is a term-mode `Eq.trans` + `congrArg` assembly: the first component is `rfl` (the
-- machine's step unfolds by defeq at a concrete label), the second rewrites only the stack
-- argument via pointwise `Function.update` equalities. Rewriting inside the `Option` term
-- directly fails on label transparency, so the config equality is built with `congrArg`.

/-- PEEL_Q, tape head false: consume the head, push `false` to slot 8, stay at label 0. -/
theorem wl_step0_false (v : CCReg) (t acc : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (0 : Fin 168), v, wlRunStk (false :: t) acc S⟩ =
    some ⟨some (0 : Fin 168), (some false, v.2), wlRunStk t (false :: acc) S⟩ := by
  have hpt : ∀ k, Function.update (Function.update (wlRunStk (false :: t) acc S) (0 : Fin 27) t)
      (8 : Fin 27) (false :: acc) k = wlRunStk t (false :: acc) S k := by
    intro k
    have hcase : k = (0 : Fin 27) ∨ k = (8 : Fin 27) ∨
        (k ≠ (0 : Fin 27) ∧ k ≠ (8 : Fin 27)) := by omega
    rcases hcase with rfl | rfl | ⟨h0, h8⟩
    · simp [wlRunStk, Function.update]
    · simp [wlRunStk, Function.update]
    · simp [wlRunStk, Function.update, h0, h8]
  have hfg : Function.update (Function.update (wlRunStk (false :: t) acc S) (0 : Fin 27) t)
      (8 : Fin 27) (false :: acc) = wlRunStk t (false :: acc) S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (0 : Fin 168), v, wlRunStk (false :: t) acc S⟩ =
      some ⟨some (0 : Fin 168), (some false, v.2),
        Function.update (Function.update (wlRunStk (false :: t) acc S) (0 : Fin 27) t)
          (8 : Fin 27) (false :: acc)⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (0 : Fin 168), (some false, v.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

/-- PEEL_Q, tape head true: the qBlock terminator — pop the head, advance to label 1. -/
theorem wl_step0_true (v : CCReg) (t acc : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (0 : Fin 168), v, wlRunStk (true :: t) acc S⟩ =
    some ⟨some (1 : Fin 168), (some true, v.2), wlRunStk t acc S⟩ := by
  have hpt : ∀ k, Function.update (wlRunStk (true :: t) acc S) (0 : Fin 27) t k =
      wlRunStk t acc S k := by
    intro k
    have hcase : k = (0 : Fin 27) ∨ k ≠ (0 : Fin 27) := by omega
    rcases hcase with rfl | h0
    · simp [wlRunStk, Function.update]
    · simp [wlRunStk, Function.update, h0]
  have hfg : Function.update (wlRunStk (true :: t) acc S) (0 : Fin 27) t =
      wlRunStk t acc S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (0 : Fin 168), v, wlRunStk (true :: t) acc S⟩ =
      some ⟨some (1 : Fin 168), (some true, v.2),
        Function.update (wlRunStk (true :: t) acc S) (0 : Fin 27) t⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (1 : Fin 168), (some true, v.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

/-- PEEL_DELIM, label 1: pop the delimiter head, advance to label 2. -/
theorem wl_step1 (v : CCReg) (t acc : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (1 : Fin 168), v, wlRunStk (true :: t) acc S⟩ =
    some ⟨some (2 : Fin 168), (some true, v.2), wlRunStk t acc S⟩ := by
  have hpt : ∀ k, Function.update (wlRunStk (true :: t) acc S) (0 : Fin 27) t k =
      wlRunStk t acc S k := by
    intro k
    have hcase : k = (0 : Fin 27) ∨ k ≠ (0 : Fin 27) := by omega
    rcases hcase with rfl | h0
    · simp [wlRunStk, Function.update]
    · simp [wlRunStk, Function.update, h0]
  have hfg : Function.update (wlRunStk (true :: t) acc S) (0 : Fin 27) t =
      wlRunStk t acc S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (1 : Fin 168), v, wlRunStk (true :: t) acc S⟩ =
      some ⟨some (2 : Fin 168), (some true, v.2),
        Function.update (wlRunStk (true :: t) acc S) (0 : Fin 27) t⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (2 : Fin 168), (some true, v.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

/-- PEEL_BLANK, label 2: pop the blank bit `b`, push it to slot 26, seed slot 9 with
    `false`, advance to label 3 — the prelude hands off to the conversion region. -/
theorem wl_step2 (v : CCReg) (b : Bool) (t acc : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (2 : Fin 168), v, wlRunStk (b :: t) acc S⟩ =
    some ⟨some (3 : Fin 168), (some b, v.2), wlBlankStk t acc b S⟩ := by
  have hpt : ∀ k, Function.update
      (Function.update
        (Function.update (wlRunStk (b :: t) acc S) (0 : Fin 27) t)
        (26 : Fin 27) (b :: S (26 : Fin 27)))
      (9 : Fin 27) (false :: S (9 : Fin 27)) k = wlBlankStk t acc b S k := by
    intro k
    have hcase : k = (0 : Fin 27) ∨ k = (8 : Fin 27) ∨ k = (26 : Fin 27) ∨
        k = (9 : Fin 27) ∨ (k ≠ (0 : Fin 27) ∧ k ≠ (8 : Fin 27) ∧ k ≠ (26 : Fin 27) ∧ k ≠ (9 : Fin 27)) := by
      omega
    rcases hcase with rfl | rfl | rfl | rfl | ⟨h0, h8, h26, h9⟩
    · simp [wlBlankStk, Function.update]
    · simp [wlRunStk, wlBlankStk, Function.update]
    · simp [wlBlankStk, Function.update]
    · simp [wlBlankStk, Function.update]
    · simp [wlRunStk, wlBlankStk, Function.update, h0, h8, h26, h9]
  have hfg : Function.update
      (Function.update
        (Function.update (wlRunStk (b :: t) acc S) (0 : Fin 27) t)
        (26 : Fin 27) (b :: S (26 : Fin 27)))
      (9 : Fin 27) (false :: S (9 : Fin 27)) = wlBlankStk t acc b S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (2 : Fin 168), v, wlRunStk (b :: t) acc S⟩ =
      some ⟨some (3 : Fin 168), (some b, v.2),
        Function.update
          (Function.update
            (Function.update (wlRunStk (b :: t) acc S) (0 : Fin 27) t)
            (26 : Fin 27) (b :: S (26 : Fin 27)))
          (9 : Fin 27) (false :: S (9 : Fin 27))⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (3 : Fin 168), (some b, v.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

-- ================= Iterate peel helper + acc bookkeeping =================

/-- Reusable peel helper: one known step extends the iterate by one. `Function.iterate_succ_apply`
    decomposes inside-first (`f^[j.succ] x = f^[j] (f x)`), matching `j.succ` without Nat
    normalization; the step equality then transports through the remaining iterate. -/
theorem wl_iterate_succ_of_step {cfg cfg' : walkPhaseTM.Cfg}
    (h : walkPhaseTM.step cfg = some cfg') (j : ℕ) :
    (flip bind walkPhaseTM.step)^[j.succ] cfg =
    (flip bind walkPhaseTM.step)^[j] cfg' := by
  rw [Function.iterate_succ_apply]
  exact congrArg (fun o => (flip bind walkPhaseTM.step)^[j] o) h

/-- Acc bookkeeping: pushing one more false onto the accumulator is the same as extending the
    replicate run by one. -/
theorem wl_replicate_acc (j : ℕ) (acc0 : List Bool) :
    List.replicate j false ++ (false :: acc0) = List.replicate (j + 1) false ++ acc0 := by
  have h1 : List.replicate (j + 1) false = List.replicate j false ++ [false] := by
    rw [List.replicate_add]
    rfl
  rw [h1, List.append_assoc]
  rfl

-- ================= The qBlock peel law (prelude cluster core) =================

/-- **qBlock peel law.** Exactly `j` PEEL_Q steps consume `j` leading falses from TAPE@0 and
    push them onto the Q/PSV accumulator at slot 8, leaving the register's `.1` at `some false`
    (and the tape tail `rest` untouched below the peel point). This is the machine-level
    grounding of count-driven consumption of the entry qBlock: in `cfgWalkPhase` the tape is
    `encLenUnary M.q ++ [true, M.blank] ++ residue = replicate M.q false ++ …`, so instantiating
    `j := M.q`, `acc0 := []` consumes precisely the qBlock and yields `replicate M.q false` in
    slot 8. Proved by induction on `j`: the successor case peels one step with
    `wl_iterate_succ_of_step ∘ wl_step0_false`, applies the induction hypothesis, and
    reconciles the var if-form and acc list identity by a case split on `j = 0`. -/
theorem wl_peel_q_run : ∀ (j : ℕ) (rest : List Bool) (v : CCReg) (acc0 : List Bool)
    (S : Fin 27 → List Bool),
    (flip bind walkPhaseTM.step)^[j] (some ⟨some (0 : Fin 168), v,
        wlRunStk (List.replicate j false ++ rest) acc0 S⟩) =
    some ⟨some (0 : Fin 168), if j = 0 then v else (some false, v.2),
      wlRunStk rest (List.replicate j false ++ acc0) S⟩ := by
  intro j
  induction j with
  | zero =>
    intros rest v acc0 S
    rfl
  | succ j ih =>
    intros rest v acc0 S
    -- one PEEL_Q step consumes the leading false (configs inferred from hstep)
    have hstep : walkPhaseTM.step ⟨some (0 : Fin 168), v,
        wlRunStk (List.replicate j.succ false ++ rest) acc0 S⟩ =
        some ⟨some (0 : Fin 168), (some false, v.2),
          wlRunStk (List.replicate j false ++ rest) (false :: acc0) S⟩ :=
      wl_step0_false v (List.replicate j false ++ rest) acc0 S
    -- peel one step off the front of the iterate (helper infers cfg/cfg')
    have hpeel := wl_iterate_succ_of_step hstep j
    -- apply IH to the peeled config
    have hih := ih rest (some false, v.2) (false :: acc0) S
    -- chain: f^[j.succ] cfg₀ = some ⟨…ih form…⟩
    have hchain := Eq.trans hpeel hih
    -- reconcile with goal RHS: var ites resolve by case split on j, stk by list identity
    have hrec : (⟨some (0 : Fin 168),
        if j = 0 then (some false, v.2) else (some false, (some false, v.2).2),
        wlRunStk rest (List.replicate j false ++ false :: acc0) S⟩ : walkPhaseTM.Cfg) =
        ⟨some (0 : Fin 168),
          if j + 1 = 0 then v else (some false, v.2),
          wlRunStk rest (List.replicate (j + 1) false ++ acc0) S⟩ := by
      by_cases hj : j = 0
      · subst hj
        simp
      · simp [hj, wl_replicate_acc]
    exact Eq.trans hchain (congrArg some hrec)

-- ================= entry peel composition (qBlock + terminator + delim + blank) =================

/-- **Entry peel: `j` PEEL_Q steps + terminator + delimiter + blank = `j+3` steps to label 3.**
    Composes `wl_peel_q_run` (the qBlock run) with the three residual step lemmas
    (`wl_step0_true`, `wl_step1`, `wl_step2`). After `j+3` steps the machine reaches label 3
    with TAPE@0 = `t` (the residue below the peeled prefix), the Q/PSV accumulator holding
    `replicate j false`, and slot 26 seeded with the blank bit `b`. This is the entry-peel
    portion of the prelude cluster — it reaches label 3 (mid-prelude), not a region boundary.
    Induction on `j`: base case chains the three step lemmas through `wl_iterate_succ_of_step`;
    successor case peels one PEEL_Q step and applies the IH at the shifted register/accumulator,
    reconciling the accumulator via `wl_replicate_acc`. -/
theorem wl_entry_peel : ∀ (j : ℕ) (b : Bool) (t acc0 : List Bool) (v : CCReg)
    (S : Fin 27 → List Bool),
    (flip bind walkPhaseTM.step)^[j + 3]
      (some ⟨some (0 : Fin 168), v,
        wlRunStk (List.replicate j false ++ [true, true, b] ++ t) acc0 S⟩) =
    some ⟨some (3 : Fin 168), (some b, v.2),
      wlBlankStk t (List.replicate j false ++ acc0) b S⟩ := by
  intro j
  induction j with
  | zero =>
    intros b t acc0 v S
    have hA := wl_step0_true v ([true, b] ++ t) acc0 S
    have hB := wl_step1 (some true, v.2) ([b] ++ t) acc0 S
    have hC := wl_step2 (some true, v.2) b t acc0 S
    calc (flip bind walkPhaseTM.step)^[3]
          (some ⟨some (0 : Fin 168), v, wlRunStk ([true, true, b] ++ t) acc0 S⟩)
      _ = (flip bind walkPhaseTM.step)^[2]
          (some ⟨some (1 : Fin 168), (some true, v.2), wlRunStk ([true, b] ++ t) acc0 S⟩) := by
          rw [show (⟨some (0 : Fin 168), v, wlRunStk ([true, true, b] ++ t) acc0 S⟩ : walkPhaseTM.Cfg)
              = ⟨some (0 : Fin 168), v, wlRunStk (true :: ([true, b] ++ t)) acc0 S⟩ from rfl]
          exact wl_iterate_succ_of_step hA 2
      _ = (flip bind walkPhaseTM.step)^[1]
          (some ⟨some (2 : Fin 168), (some true, v.2), wlRunStk ([b] ++ t) acc0 S⟩) := by
          exact wl_iterate_succ_of_step hB 1
      _ = (flip bind walkPhaseTM.step)^[0]
          (some ⟨some (3 : Fin 168), (some b, v.2), wlBlankStk t acc0 b S⟩) := by
          exact wl_iterate_succ_of_step hC 0
      _ = some ⟨some (3 : Fin 168), (some b, v.2), wlBlankStk t acc0 b S⟩ := rfl
  | succ j ih =>
    intros b t acc0 v S
    have hstep : walkPhaseTM.step ⟨some (0 : Fin 168), v,
        wlRunStk (List.replicate j.succ false ++ [true, true, b] ++ t) acc0 S⟩ =
        some ⟨some (0 : Fin 168), (some false, v.2),
          wlRunStk (List.replicate j false ++ [true, true, b] ++ t) (false :: acc0) S⟩ :=
      wl_step0_false v (List.replicate j false ++ [true, true, b] ++ t) acc0 S
    have hpeel := wl_iterate_succ_of_step hstep (j + 3)
    have hih := ih b t (false :: acc0) (some false, v.2) S
    calc (flip bind walkPhaseTM.step)^[j.succ + 3]
          (some ⟨some (0 : Fin 168), v,
            wlRunStk (List.replicate j.succ false ++ [true, true, b] ++ t) acc0 S⟩)
      _ = (flip bind walkPhaseTM.step)^[j + 3]
          (some ⟨some (0 : Fin 168), (some false, v.2),
            wlRunStk (List.replicate j false ++ [true, true, b] ++ t) (false :: acc0) S⟩) := by
          exact hpeel
      _ = some ⟨some (3 : Fin 168), (some b, (some false, v.2).2),
            wlBlankStk t (List.replicate j false ++ (false :: acc0)) b S⟩ := by
          exact hih
      _ = some ⟨some (3 : Fin 168), (some b, v.2),
            wlBlankStk t (List.replicate j.succ false ++ acc0) b S⟩ := by
          simp [wl_replicate_acc]

#print axioms wl_entry_peel

-- ================= conversion region (label 3 QLOOP, first step) =================

/-- Conversion-region stack shape for label 3 (QLOOP): overrides TAPE@0 (untouched here),
    the Q-accumulator@8 (the false markers deposited by PEEL_Q), and the S-marker@11 that
    QLOOP pushes. All other slots stay abstract (`S`). Each conversion label has its own slot
    profile, so conversion step lemmas carry per-label stack shapes rather than reusing
    `wlRunStk`/`wlBlankStk`. -/
def wlConvStk (tape qAcc sStack : List Bool) (S : Fin 27 → List Bool) :
    Fin 27 → List Bool :=
  fun k => if k = (0 : Fin 27) then tape
           else if k = (8 : Fin 27) then qAcc
           else if k = (11 : Fin 27) then sStack
           else S k

/-- **QLOOP non-exhaustion (label 3, slot 8 has a head).** Pop one Q marker into register.1,
    push `true` onto the S-marker stack@11, reset the carry field (`.2.2.2.1`) to false, goto 4
    (ADV_c). The first step of the conversion cycle QLOOP → ADV_c → FIN_c → FLIP_c that consumes
    one q marker per cycle. Proved by the peel-lemma pattern: defeq `rfl` for the step's action,
    then a `Function.update` chain reconciled pointwise over Fin 27 (slots 0/8/11 special, rest
    abstract). -/
theorem wl_step3_cons (v : CCReg) (tape qRest sStack : List Bool) (marker : Bool)
    (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (3 : Fin 168), v,
        wlConvStk tape (marker :: qRest) sStack S⟩ =
    some ⟨some (4 : Fin 168),
      (some marker, v.2.1, v.2.2.1, false, v.2.2.2.2),
      wlConvStk tape qRest (true :: sStack) S⟩ := by
  have hpt : ∀ k, Function.update
      (Function.update (wlConvStk tape (marker :: qRest) sStack S) (8 : Fin 27) qRest)
      (11 : Fin 27) (true :: sStack) k = wlConvStk tape qRest (true :: sStack) S k := by
    intro k
    have hcase : k = (0 : Fin 27) ∨ k = (8 : Fin 27) ∨ k = (11 : Fin 27) ∨
        (k ≠ (0 : Fin 27) ∧ k ≠ (8 : Fin 27) ∧ k ≠ (11 : Fin 27)) := by omega
    rcases hcase with rfl | rfl | rfl | ⟨h0, h8, h11⟩
    · simp [wlConvStk, Function.update]
    · simp [wlConvStk, Function.update]
    · simp [wlConvStk, Function.update]
    · simp [wlConvStk, Function.update, h0, h8, h11]
  have hfg : Function.update
      (Function.update (wlConvStk tape (marker :: qRest) sStack S) (8 : Fin 27) qRest)
      (11 : Fin 27) (true :: sStack) = wlConvStk tape qRest (true :: sStack) S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (3 : Fin 168), v,
        wlConvStk tape (marker :: qRest) sStack S⟩ =
      some ⟨some (4 : Fin 168),
        (some marker, v.2.1, v.2.2.1, false, v.2.2.2.2),
        Function.update
          (Function.update (wlConvStk tape (marker :: qRest) sStack S) (8 : Fin 27) qRest)
          (11 : Fin 27) (true :: sStack)⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (4 : Fin 168),
          (some marker, v.2.1, v.2.2.1, false, v.2.2.2.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

#print axioms wl_step3_cons

-- ================= cfgWalkPhase bridge (entry tape ↔ peel law) =================

/-- The TAPE@0 component of the generalized entry config is exactly the encoded stream:
    qBlock + blankBlock + residue. Slot-0 projection of `cfgWalkPhase` reduces by
    `wpStk`'s if-then-else at index 0. -/
theorem wl_cfgWalkPhase_tape (M : SimpleTM) (T n : ℕ) (w residue : List Bool) :
    tapeAtWP (cfgWalkPhase M T n w residue) =
      encLenUnary M.q ++ [true, M.blank] ++ residue := by
  simp [tapeAtWP, cfgWalkPhase, wpStk]

/-- **qBlock decomposition of the entry tape.** Unfolding `encLenUnary M.q = replicate M.q
    false ++ [true]` exhibits the entry tape as `replicate M.q false ++ rest` — precisely the
    premise shape of `wl_peel_q_run`. Instantiating the peel law at `j := M.q`, `acc0 := []`
    therefore consumes exactly the qBlock's `M.q` leading falses and deposits `replicate M.q
    false` in the Q/PSV accumulator (slot 8): count-driven consumption of the entry tape is
    grounded at the machine level. The below-peel-point residue (`rest`) is never touched by
    PEEL_Q, which is why residue preservation (B.3′) is independent of this cluster. -/
theorem wl_cfgWalkPhase_tape_qBlock (M : SimpleTM) (T n : ℕ) (w residue : List Bool) :
    tapeAtWP (cfgWalkPhase M T n w residue) =
      List.replicate M.q false ++ ([true, true, M.blank] ++ residue) := by
  simp [tapeAtWP, cfgWalkPhase, wpStk, encLenUnary]

#print axioms wl_peel_q_run