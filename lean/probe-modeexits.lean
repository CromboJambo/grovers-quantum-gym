import WalkLedger

open Turing StateTransition TM2 Stmt

-- ================= probe-modeexits — post-splice drift guards for inc 4l (step 7) =================
-- Re-pins every conjunct of the five mode-transition / region ties against the spliced library, so a
-- future δ-table or measure edit that moves a boundary breaks here before it silently invalidates a tie.

-- 1. DRAIN termination base — first halt fact.
example (v : CCReg) (scr : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (158 : Fin 168), v, wlDrainStk [] scr S⟩ =
    some ⟨none, (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), wlDrainStk [] scr S⟩ :=
  wl_drain_none v scr S

-- 2. E10 exit — chain→idle at floor of both components.
example : wlStagesRemaining ⟨58, by decide⟩ = 0 := rfl
example (o : List Bool) (S : Fin 27 → List Bool) :
    wlActiveDrainRemainder ⟨58, by decide⟩ (wlE10Stk [] o S) = 0 := by
  simp [wlActiveDrainRemainder, wlDrainSlot, wlDrainSlotAux, wlE10Stk]

-- 3. Compute exhaustion — depletion floor at the all-empty operand shape.
example (S : Fin 27 → List Bool) :
    wlDepletionL (wlFusedStk [] [] [] S) = 0 := by simp [wlDepletionL_fusedStk]
example : wlStagesRemaining ⟨44, by decide⟩ = 14 := rfl

-- 4. Drain exit — drain witness floor.
example (scr : List Bool) (S : Fin 27 → List Bool) :
    wlActiveDrainRemainder ⟨158, by decide⟩ (wlDrainStk [] scr S) = 0 := by
  simp [wlActiveDrainRemainder, wlDrainSlot, wlDrainSlotAux, wlDrainStk]

-- 5. First region transition — .L → .A, fuel floor, phase drop.
example : regionOf ⟨59, by decide⟩ = .L := rfl
example : regionOf ⟨161, by decide⟩ = .A := rfl
example (S : Fin 27 → List Bool) :
    wlFuelRemaining .L (wlLDrvStk [] S) = 0 := by
  simp [wlFuelRemaining, wlFuelSlot, wlLDrvStk]
example : wlPhasesRemaining .A < wlPhasesRemaining .L :=
  wlPhasesRemaining_lt_of_phase_lt .L .A (by decide)

-- full-tie re-checks against the spliced library (statement shapes unchanged by the splice).
example (v : CCReg) (o : List Bool) (S : Fin 27 → List Bool) :=
  wl_e10_exit_step_tie v o S
example (v : CCReg) (S : Fin 27 → List Bool) :=
  wl_fused_allnone_step_tie v S
example (v : CCReg) (scr : List Bool) (S : Fin 27 → List Bool) :=
  wl_drain_exit_step_tie v scr S
example (v : CCReg) (S : Fin 27 → List Bool) :=
  wl_ldriver_exit_region_tie v S

#print axioms wl_drain_none
#print axioms wl_e10_exit_step_tie
#print axioms wl_fused_allnone_step_tie
#print axioms wl_drain_exit_step_tie
#print axioms wl_ldriver_exit_region_tie