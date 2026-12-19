import WalkLedger

-- ================= probe-chaindesc — post-splice drift guard for inc 4m + inc 4n =================
-- Re-pins the reachability substrate, chain measure, advance/branch descent (inc 4m) and the drain-label
-- descent set (inc 4n: eta bridges, shaped cores, arbitrary-stack wrappers) against the BUILT WalkLedger
-- library. Catches: definition drift (orbit monad, chain measure), lost WF instance, a silently weakened
-- descent lemma, or a sorryAx leak. Run with `lake env lean probe-chaindesc.lean`.

open Turing StateTransition TM2 Stmt

-- 1. Orbit substrate is definitional.
example (cfg : walkPhaseTM.Cfg) : wlOrbit 0 cfg = some cfg := rfl
example (N : ℕ) (cfg : walkPhaseTM.Cfg) :
    wlOrbitLabel N cfg = (wlOrbit N cfg).bind (fun c => c.l) := rfl

-- 2. Peel-at-one still holds for a concrete step (SKELETON 60 → FUSED 41).
example (v : CCReg) (S : Fin 27 → List Bool) :
    wlOrbit 1 ⟨some (60 : Fin 168), v, S⟩ =
      wlOrbit 0 ⟨some (41 : Fin 168), v,
        Function.update S (18 : Fin 27) (false :: true :: false :: S (18 : Fin 27))⟩ :=
  wl_orbit_succ (wl_skeleton_step v S) 0

-- 3. Chain measure reduces on concrete labels; WL chain range is pinned.
example : wlStagesRemaining ⟨44, by decide⟩ = 14 := rfl
example : wlStagesRemaining ⟨58, by decide⟩ = 0 := rfl
example (S : Fin 27 → List Bool) (v : CCReg) :
    wlChainMeasure ⟨some (44 : Fin 168), v, S⟩ =
      (wlStagesRemaining ⟨44, by decide⟩, wlActiveDrainRemainder ⟨44, by decide⟩ S) := rfl

-- 4. WF instance survives.
example : WellFounded (Prod.Lex (· < ·) (· < ·) : ℕ × ℕ → ℕ × ℕ → Prop) := wl_chain_lex_wf

-- 5. Descent lemma instantiates for a representative advance label (E1: 49 → 50).
example (v : CCReg) (S : Fin 27 → List Bool) :
    ∃ cfg' : walkPhaseTM.Cfg,
      walkPhaseTM.step ⟨some (49 : Fin 168), v, S⟩ = some cfg' ∧
      wlChainLabel cfg' ∧
      Prod.Lex (· < ·) (· < ·) (wlChainMeasure cfg') (wlChainMeasure ⟨some (49 : Fin 168), v, S⟩) :=
  wl_chain_advance_descent (49 : Fin 168) v S (Or.inr (Or.inr (Or.inl rfl)))

-- 6. inc 4m axiom sweeps.
#print axioms wl_orbit_succ
#print axioms wl_chain_lex_wf
#print axioms wl_chain_advance_descent

-- ================= inc 4n — drain-label descent drift guards =================

-- 7. Eta bridges: any stack is wlXStk-shaped at its source/dest slots (pins slot numbers).
example (S : Fin 27 → List Bool) : wlRCStk (S 24) (S 16) S = S := wlRCStk_eta S
example (S : Fin 27 → List Bool) : wlRSStk (S 25) (S 14) S = S := wlRSStk_eta S
example (S : Fin 27 → List Bool) : wlNCStk (S 21) (S 17) S = S := wlNCStk_eta S
example (S : Fin 27 → List Bool) : wlE3Stk (S 23) (S 18) S = S := wlE3Stk_eta S
example (S : Fin 27 → List Bool) : wlE5Stk (S 20) (S 18) S = S := wlE5Stk_eta S
example (S : Fin 27 → List Bool) : wlE8Stk (S 22) (S 18) S = S := wlE8Stk_eta S
example (S : Fin 27 → List Bool) : wlE10Stk (S 19) (S 18) S = S := wlE10Stk_eta S

-- 8. Arbitrary-stack drain descent — the uniform interface (exits-to-59 or lex-descends), all 7 labels.
example (v : CCReg) (S : Fin 27 → List Bool) :
    ∃ cfg' : walkPhaseTM.Cfg,
      walkPhaseTM.step ⟨some (46 : Fin 168), v, S⟩ = some cfg' ∧
      (cfg'.l = some (59 : Fin 168) ∨
       (wlChainLabel cfg' ∧
        Prod.Lex (· < ·) (· < ·) (wlChainMeasure cfg')
          (wlChainMeasure ⟨some (46 : Fin 168), v, S⟩))) := wl_restore_c_descent v S
example (v : CCReg) (S : Fin 27 → List Bool) :
    ∃ cfg' : walkPhaseTM.Cfg,
      walkPhaseTM.step ⟨some (47 : Fin 168), v, S⟩ = some cfg' ∧
      (cfg'.l = some (59 : Fin 168) ∨
       (wlChainLabel cfg' ∧
        Prod.Lex (· < ·) (· < ·) (wlChainMeasure cfg')
          (wlChainMeasure ⟨some (47 : Fin 168), v, S⟩))) := wl_restore_s_descent v S
example (v : CCReg) (S : Fin 27 → List Bool) :
    ∃ cfg' : walkPhaseTM.Cfg,
      walkPhaseTM.step ⟨some (48 : Fin 168), v, S⟩ = some cfg' ∧
      (cfg'.l = some (59 : Fin 168) ∨
       (wlChainLabel cfg' ∧
        Prod.Lex (· < ·) (· < ·) (wlChainMeasure cfg')
          (wlChainMeasure ⟨some (48 : Fin 168), v, S⟩))) := wl_newctr_descent v S
example (v : CCReg) (S : Fin 27 → List Bool) :
    ∃ cfg' : walkPhaseTM.Cfg,
      walkPhaseTM.step ⟨some (51 : Fin 168), v, S⟩ = some cfg' ∧
      (cfg'.l = some (59 : Fin 168) ∨
       (wlChainLabel cfg' ∧
        Prod.Lex (· < ·) (· < ·) (wlChainMeasure cfg')
          (wlChainMeasure ⟨some (51 : Fin 168), v, S⟩))) := wl_e3_descent v S
example (v : CCReg) (S : Fin 27 → List Bool) :
    ∃ cfg' : walkPhaseTM.Cfg,
      walkPhaseTM.step ⟨some (53 : Fin 168), v, S⟩ = some cfg' ∧
      (cfg'.l = some (59 : Fin 168) ∨
       (wlChainLabel cfg' ∧
        Prod.Lex (· < ·) (· < ·) (wlChainMeasure cfg')
          (wlChainMeasure ⟨some (53 : Fin 168), v, S⟩))) := wl_e5_descent v S
example (v : CCReg) (S : Fin 27 → List Bool) :
    ∃ cfg' : walkPhaseTM.Cfg,
      walkPhaseTM.step ⟨some (56 : Fin 168), v, S⟩ = some cfg' ∧
      (cfg'.l = some (59 : Fin 168) ∨
       (wlChainLabel cfg' ∧
        Prod.Lex (· < ·) (· < ·) (wlChainMeasure cfg')
          (wlChainMeasure ⟨some (56 : Fin 168), v, S⟩))) := wl_e8_descent v S
example (v : CCReg) (S : Fin 27 → List Bool) :
    ∃ cfg' : walkPhaseTM.Cfg,
      walkPhaseTM.step ⟨some (58 : Fin 168), v, S⟩ = some cfg' ∧
      (cfg'.l = some (59 : Fin 168) ∨
       (wlChainLabel cfg' ∧
        Prod.Lex (· < ·) (· < ·) (wlChainMeasure cfg')
          (wlChainMeasure ⟨some (58 : Fin 168), v, S⟩))) := wl_e10_descent v S

-- 9. inc 4n axiom sweeps — no sorryAx across eta bridges, shaped cores, and wrappers.
#print axioms wlRCStk_eta
#print axioms wlRSStk_eta
#print axioms wlNCStk_eta
#print axioms wlE3Stk_eta
#print axioms wlE5Stk_eta
#print axioms wlE8Stk_eta
#print axioms wlE10Stk_eta
#print axioms wl_restore_c_descent_shaped
#print axioms wl_restore_s_descent_shaped
#print axioms wl_newctr_descent_shaped
#print axioms wl_e3_descent_shaped
#print axioms wl_e5_descent_shaped
#print axioms wl_e8_descent_shaped
#print axioms wl_e10_descent_shaped
#print axioms wl_restore_c_descent
#print axioms wl_restore_s_descent
#print axioms wl_newctr_descent
#print axioms wl_e3_descent
#print axioms wl_e5_descent
#print axioms wl_e8_descent
#print axioms wl_e10_descent

-- ================= inc 4o — WF assembly drift guards =================

-- Bridges: statement pins (restate the expected conclusion, proved by the lemma — a weakened
-- bridge statement breaks the pin).
example {l : Fin 168} {cfg cfg' : walkPhaseTM.Cfg}
    (hstep : walkPhaseTM.step cfg = some cfg') (h : wlReachesLabel l cfg') :
    wlReachesLabel l cfg := wl_reaches_of_step hstep h
example {cfg cfg' : walkPhaseTM.Cfg}
    (hstep : walkPhaseTM.step cfg = some cfg') (hl : cfg'.l = some (59 : Fin 168)) :
    wlReachesLabel (59 : Fin 168) cfg := wl_reaches_driver_of_exit hstep hl

-- Combined descent + headline assembly instantiate at concrete chain configs: FIN(44) exercises
-- advance routing, E10(58) exercises drain routing (the exit branch). A drift in the combined
-- lemma's disjunctive conclusion or the assembly's type breaks these.
example (v : CCReg) (S : Fin 27 → List Bool) :
    ∃ cfg' : walkPhaseTM.Cfg,
      walkPhaseTM.step ⟨some (44 : Fin 168), v, S⟩ = some cfg' ∧
      (cfg'.l = some (59 : Fin 168) ∨
       (wlChainLabel cfg' ∧ Prod.Lex (· < ·) (· < ·) (wlChainMeasure cfg')
         (wlChainMeasure ⟨some (44 : Fin 168), v, S⟩))) :=
  wl_chain_step_descent ⟨some (44 : Fin 168), v, S⟩ ⟨44, rfl, by decide, by decide⟩

example (v : CCReg) (S : Fin 27 → List Bool) :
    wlReachesLabel (59 : Fin 168) ⟨some (44 : Fin 168), v, S⟩ :=
  wl_chain_reaches_driver ⟨some (44 : Fin 168), v, S⟩ ⟨44, rfl, by decide, by decide⟩

example (v : CCReg) (S : Fin 27 → List Bool) :
    wlReachesLabel (59 : Fin 168) ⟨some (58 : Fin 168), v, S⟩ :=
  wl_chain_reaches_driver ⟨some (58 : Fin 168), v, S⟩ ⟨58, rfl, by decide, by decide⟩

-- inc 4o axiom sweeps — no sorryAx across bridges, case-split, combined descent, assembly.
#print axioms wl_reaches_of_step
#print axioms wl_reaches_driver_of_exit
#print axioms wl_chain_label_cases_all
#print axioms wl_chain_step_descent
#print axioms wl_chain_reaches_driver