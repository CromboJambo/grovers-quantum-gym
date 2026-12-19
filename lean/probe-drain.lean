import WalkPhase
import WalkLedger

open Turing StateTransition TM2 Stmt

/-!
# probe-drain — regression test for activeDrainRemainder grounding (M3′c-1, inc 3 cellWork).

Regression-tests the EXPORTED WalkLedger.wlDrainSlotL / wlActiveDrainRemainderL against walkPhaseTM's
actual step behavior. The drain-slot map is δ-code grounded (WalkPhase.lean :529/:537/:553/:574/
:585/:605/:616 — each single-slot drain stage pops exactly one Fin 27 stack); the machine examples
below confirm each drain label really pops its mapped slot and self-loops, so a future edit to either
the map or the δ table breaks this file.

Idiom (validated): native_decide reduces walkPhaseTM.step on a concrete config; `.stk`/`.l.val`
project cleanly; pair equalities `= some (len, labelVal)` give one reduction per label and avoid the
`BEq (Option walkPhaseTM.Λ)` / bare-Bool-goal synthesis gaps (assertions must be Props with a
Decidable instance — clean Option ℕ / pair equalities are).

Drain-slot map (all self-loop on a non-empty pop):
  46 RESTORE_C → 24 (Rc)    47 RESTORE_S → 25 (Rs)   48 NEWCTR → 21 (SumC)
  51 E3 → 23 (lenS)         53 E5 → 20 (SumS)        56 E8 → 22 (lenH)    58 E10 → 19 (H)
FUSED(41)'s three-stack pop is wlDepletionL's nested territory, not the flat single-slot drain.
-/

def initReg : CCReg := (none, none, none, false, false)

-- Exported drain-slot map values (drift guard: fails if WalkLedger.wlDrainSlotL changes).
example : wlDrainSlotL ⟨46, by decide⟩ = some 24 := rfl
example : wlDrainSlotL ⟨58, by decide⟩ = some 19 := rfl
example : wlDrainSlotL ⟨41, by decide⟩ = none := rfl -- FUSED: nested depletion, not flat drain

-- Machine verification: at each drain label with the mapped slot non-empty, one step pops it
-- (length 2 → 1) and self-loops. Each pair equality is one native_decide reduction.

example : ((walkPhaseTM.step ⟨some (46 : Fin 168), initReg,
    Function.update (fun _ => []) (24 : Fin 27) [true, false]⟩).map
    (fun c => ((c.stk (24 : Fin 27)).length,
      match c.l with | some l' => (l'.val : ℕ) | none => 999))) = some (1, 46) := by
  native_decide

example : ((walkPhaseTM.step ⟨some (47 : Fin 168), initReg,
    Function.update (fun _ => []) (25 : Fin 27) [true, false]⟩).map
    (fun c => ((c.stk (25 : Fin 27)).length,
      match c.l with | some l' => (l'.val : ℕ) | none => 999))) = some (1, 47) := by
  native_decide

example : ((walkPhaseTM.step ⟨some (48 : Fin 168), initReg,
    Function.update (fun _ => []) (21 : Fin 27) [true, false]⟩).map
    (fun c => ((c.stk (21 : Fin 27)).length,
      match c.l with | some l' => (l'.val : ℕ) | none => 999))) = some (1, 48) := by
  native_decide

example : ((walkPhaseTM.step ⟨some (51 : Fin 168), initReg,
    Function.update (fun _ => []) (23 : Fin 27) [true, false]⟩).map
    (fun c => ((c.stk (23 : Fin 27)).length,
      match c.l with | some l' => (l'.val : ℕ) | none => 999))) = some (1, 51) := by
  native_decide

example : ((walkPhaseTM.step ⟨some (53 : Fin 168), initReg,
    Function.update (fun _ => []) (20 : Fin 27) [true, false]⟩).map
    (fun c => ((c.stk (20 : Fin 27)).length,
      match c.l with | some l' => (l'.val : ℕ) | none => 999))) = some (1, 53) := by
  native_decide

example : ((walkPhaseTM.step ⟨some (56 : Fin 168), initReg,
    Function.update (fun _ => []) (22 : Fin 27) [true, false]⟩).map
    (fun c => ((c.stk (22 : Fin 27)).length,
      match c.l with | some l' => (l'.val : ℕ) | none => 999))) = some (1, 56) := by
  native_decide

example : ((walkPhaseTM.step ⟨some (58 : Fin 168), initReg,
    Function.update (fun _ => []) (19 : Fin 27) [true, false]⟩).map
    (fun c => ((c.stk (19 : Fin 27)).length,
      match c.l with | some l' => (l'.val : ℕ) | none => 999))) = some (1, 58) := by
  native_decide

-- wlActiveDrainRemainderL (exported) reduces to the drained stack's length; 0 off-drain.
example : wlActiveDrainRemainderL ⟨46, by decide⟩
    (Function.update (fun _ => []) (24 : Fin 27) [true, false]) = 2 := by native_decide
example : wlActiveDrainRemainderL ⟨49, by decide⟩
    (Function.update (fun _ => []) (18 : Fin 27) [true, false, true]) = 0 := by native_decide

#print axioms wlDrainSlotL
#print axioms wlActiveDrainRemainderL