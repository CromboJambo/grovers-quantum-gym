import WalkPhase
import WalkLedger

open Turing StateTransition TM2 Stmt

/-!
# probe-measure — regression test for inc 4c μ assembly (mode-dependent cellWork)

Post-splice conversion: `WlCellWorkMode` / `wlCellWorkModeOfLabel` / `wlRegionChainMax` /
`wlStagesRemaining` / `WlCellMeasure` / `wlCellWork` / `wlMeasure` now live in WalkLedger.lean; this
probe imports them and re-pins the evaluation facts against the exported definitions, plus the
native_decide stack grounding the lib deliberately omits (house style: zero native_decide in lib).

Owner ruling (2026-12-19): μ = (phasesRemaining, fuelRemaining, cellWork), outer components stable,
innermost component MODE-DEPENDENT — compute loop → `wlDepletionL`, FIN..E10 →
`lex(stagesRemaining, activeDrainRemainder)`, DRAIN tail → bounded work `|O@18|`. The measure
describes the machine's actual progress; no forced flat 4-chain. Descent theorem GATED — this is the
"assemble μ" half of inc 4 (§6:117), not the descent obligation.

The rfl pins mirror WalkLedger's evaluation pins (drift guard); the two native_decide examples add
concrete stack-value grounding for the compute and drain modes that the lib does not carry.
-/

-- ===== pins: mode indicator (label-only; one per mode + boundaries) =====
example : wlCellWorkModeOfLabel ⟨41, by decide⟩ = .compute := rfl
example : wlCellWorkModeOfLabel ⟨137, by decide⟩ = .compute := rfl
example : wlCellWorkModeOfLabel ⟨44, by decide⟩ = .chain := rfl
example : wlCellWorkModeOfLabel ⟨132, by decide⟩ = .chain := rfl
example : wlCellWorkModeOfLabel ⟨154, by decide⟩ = .chain := rfl
example : wlCellWorkModeOfLabel ⟨158, by decide⟩ = .drain := rfl
example : wlCellWorkModeOfLabel ⟨60, by decide⟩ = .idle := rfl
example : wlCellWorkModeOfLabel ⟨130, by decide⟩ = .idle := rfl

-- ===== pins: stagesRemaining (label-only; region boundaries) =====
example : wlStagesRemaining ⟨44, by decide⟩ = 14 := rfl   -- L FIN  (15-1)
example : wlStagesRemaining ⟨58, by decide⟩ = 0 := rfl    -- L E10  (15-15)
example : wlStagesRemaining ⟨120, by decide⟩ = 9 := rfl   -- B FIN_C (10-1)
example : wlStagesRemaining ⟨129, by decide⟩ = 0 := rfl   -- B E10  (10-10)
example : wlStagesRemaining ⟨132, by decide⟩ = 2 := rfl   -- rMat branch (2-0)
example : wlStagesRemaining ⟨136, by decide⟩ = 0 := rfl   -- rMat PT2_B (2-2)
example : wlStagesRemaining ⟨140, by decide⟩ = 14 := rfl  -- rDrain FIN (15-1)
example : wlStagesRemaining ⟨154, by decide⟩ = 0 := rfl   -- rDrain E10 (15-15)

-- ===== pins: regionChainMax =====
example : wlRegionChainMax .L = 15 := rfl
example : wlRegionChainMax .B = 10 := rfl
example : wlRegionChainMax .rMat = 2 := rfl
example : wlRegionChainMax .rDrain = 15 := rfl

-- ===== pins: cellWork mode-dispatch (structural, definitional) =====
example (stk : Fin 27 → List Bool) :
    wlCellWork ⟨41, by decide⟩ stk = .depletion (wlDepletionL stk) := rfl
example (stk : Fin 27 → List Bool) :
    wlCellWork ⟨158, by decide⟩ stk = .drainWork (wlActiveDrainRemainder ⟨158, by decide⟩ stk) := rfl
example (stk : Fin 27 → List Bool) :
    wlCellWork ⟨60, by decide⟩ stk = .idle := rfl

-- ===== pin: concrete μ evaluation (L FIN, empty stacks) =====
example : wlMeasure ⟨44, by decide⟩ (fun _ => []) = (5, 0, .chainStage 14 0) := rfl

-- ===== native_decide grounding: concrete stack values for compute + drain modes =====
-- compute label 41: depletion = |@14|+|@16|+|@17| = 1+2+0 = 3.
example : wlCellWork ⟨41, by decide⟩
    (Function.update (Function.update (Function.update (fun _ => [])
      (14 : Fin 27) [true]) (16 : Fin 27) [true, false]) (17 : Fin 27) []) = .depletion 3 := by
  native_decide
-- drain label 158: |O@18| = 3.
example : wlCellWork ⟨158, by decide⟩
    (Function.update (fun _ => []) (18 : Fin 27) [true, false, true]) = .drainWork 3 := by
  native_decide

#print axioms WlCellWorkMode
#print axioms wlCellWorkModeOfLabel
#print axioms wlRegionChainMax
#print axioms wlStagesRemaining
#print axioms WlCellMeasure
#print axioms wlCellWork
#print axioms wlMeasure