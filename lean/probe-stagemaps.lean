import WalkPhase
import WalkLedger

open Turing StateTransition TM2 Stmt

/-!
# probe-stagemaps — regression test for the unified B/R cellWork maps (M3′c-1, inc 3 cont.)

Post-splice conversion: `wlCellStage` / `wlDrainSlot` / `wlActiveDrainRemainder` (and their Aux
tables + rfl pins) now live in WalkLedger.lean; this probe imports them and machine-verifies the
exported maps against `walkPhaseTM.step`. It guards the δ-code grounding of the NEW drain structures
that have no L analogue — rMat's PF/PT/SCR drains (133–136) and the DRAIN terminus (158) — plus two
representatives of the mirrored B/rDrain drains (121, 142). The remaining B/rDrain drains reuse δ
patterns already machine-verified for L in probe-drain.lean (pop one slot → branch none/some → push
target + self-loop), so they are pinned by rfl in WalkLedger rather than re-verified here.

Each example asserts: at label `l` with the drained stack non-empty, one step pops it (length 2→1)
and self-loops to `l`. Idiom: pair equality `(slotLength, nextLabel)` under native_decide.
-/

def initReg : CCReg := (none, none, none, false, false)

-- ===== rMat MAT_PF2_A(133) drains PF@12, self-loop. =====
example : ((walkPhaseTM.step ⟨some (133 : Fin 168), initReg,
    Function.update (fun _ => []) (12 : Fin 27) [true, false]⟩).map
    (fun c => ((c.stk (12 : Fin 27)).length,
      match c.l with | some l' => (l'.val : ℕ) | none => 999))) = some (1, 133) := by
  native_decide

-- ===== rMat MAT_PF2_B(134) drains SCR@11, self-loop. =====
example : ((walkPhaseTM.step ⟨some (134 : Fin 168), initReg,
    Function.update (fun _ => []) (11 : Fin 27) [true, false]⟩).map
    (fun c => ((c.stk (11 : Fin 27)).length,
      match c.l with | some l' => (l'.val : ℕ) | none => 999))) = some (1, 134) := by
  native_decide

-- ===== rMat MAT_PT2_A(135) drains PT@13, self-loop. =====
example : ((walkPhaseTM.step ⟨some (135 : Fin 168), initReg,
    Function.update (fun _ => []) (13 : Fin 27) [true, false]⟩).map
    (fun c => ((c.stk (13 : Fin 27)).length,
      match c.l with | some l' => (l'.val : ℕ) | none => 999))) = some (1, 135) := by
  native_decide

-- ===== rMat MAT_PT2_B(136) drains SCR@11, self-loop. =====
example : ((walkPhaseTM.step ⟨some (136 : Fin 168), initReg,
    Function.update (fun _ => []) (11 : Fin 27) [true, false]⟩).map
    (fun c => ((c.stk (11 : Fin 27)).length,
      match c.l with | some l' => (l'.val : ℕ) | none => 999))) = some (1, 136) := by
  native_decide

-- ===== rDrain DRAIN(158) drains O@18 → SCRATCH@10, self-loop. =====
example : ((walkPhaseTM.step ⟨some (158 : Fin 168), initReg,
    Function.update (fun _ => []) (18 : Fin 27) [true, false]⟩).map
    (fun c => ((c.stk (18 : Fin 27)).length,
      match c.l with | some l' => (l'.val : ℕ) | none => 999))) = some (1, 158) := by
  native_decide

-- ===== B RESTORE_S(121) drains Rs@25, self-loop (mirrors L RESTORE_S 47). =====
example : ((walkPhaseTM.step ⟨some (121 : Fin 168), initReg,
    Function.update (fun _ => []) (25 : Fin 27) [true, false]⟩).map
    (fun c => ((c.stk (25 : Fin 27)).length,
      match c.l with | some l' => (l'.val : ℕ) | none => 999))) = some (1, 121) := by
  native_decide

-- ===== rDrain RESTORE_C(142) drains Rc@24, self-loop (mirrors L RESTORE_C 46). =====
example : ((walkPhaseTM.step ⟨some (142 : Fin 168), initReg,
    Function.update (fun _ => []) (24 : Fin 27) [true, false]⟩).map
    (fun c => ((c.stk (24 : Fin 27)).length,
      match c.l with | some l' => (l'.val : ℕ) | none => 999))) = some (1, 142) := by
  native_decide

-- ===== wlActiveDrainRemainder reduces to the drained stack's length; 0 off-drain. =====
example : wlActiveDrainRemainder ⟨158, by decide⟩
    (Function.update (fun _ => []) (18 : Fin 27) [true, false, true]) = 3 := by native_decide
example : wlActiveDrainRemainder ⟨156, by decide⟩
    (Function.update (fun _ => []) (18 : Fin 27) [true, false]) = 0 := by native_decide

-- ===== Drift guards against the exported unified maps (rfl; distinct names from lib pins). =====
example : wlCellStage ⟨158, by decide⟩ = some 16 := rfl
example : wlDrainSlot ⟨158, by decide⟩ = some 18 := rfl
example : wlCellStage ⟨132, by decide⟩ = some 0 := rfl
example : wlCellStage ⟨155, by decide⟩ = none := rfl

#print axioms wlCellStageAux
#print axioms wlDrainSlotAux
#print axioms wlActiveDrainRemainder