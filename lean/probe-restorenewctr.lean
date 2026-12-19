import WalkPhase
import WalkLedger

open Turing StateTransition TM2 Stmt

/-!
# probe-restorenewctr — regression test for inc 4h RESTORE_C/RESTORE_S/NEWCTR step-ties

Post-splice conversion: the six `wl_restore_*_step_tie` / `wl_newctr_*_step_tie` conjunction lemmas now
live in WalkLedger.lean; this probe imports them and re-pins their components as a drift guard. Conjunct
`.2` is the descent payload — the `activeDrainRemainder` source-slot decrease for the three some-case ties,
and the `stagesRemaining` decrease for the three none-case ties. Conjunct `.1` (the machine step) is
projected for NEWCTR-some, the U-7 label, to confirm the machine-grounded conjunction survived splicing.

U-7 honored: the descent witnesses re-pinned here are the source-slot drain remainder (some) and
stagesRemaining (none) — never the Ctr@17 / depletion-stack refills, which are disposition only.
-/

-- ===== some-case activeDrainRemainder descent (.2) — all three drain loops =====
example (v : CCReg) (b : Bool) (rest o : List Bool) (S : Fin 27 → List Bool) :
    wlActiveDrainRemainder ⟨46, by decide⟩ (wlRCStk rest (b :: o) S)
      < wlActiveDrainRemainder ⟨46, by decide⟩ (wlRCStk (b :: rest) o S) :=
  (wl_restore_c_some_step_tie v b rest o S).2

example (v : CCReg) (b : Bool) (rest o : List Bool) (S : Fin 27 → List Bool) :
    wlActiveDrainRemainder ⟨47, by decide⟩ (wlRSStk rest (b :: o) S)
      < wlActiveDrainRemainder ⟨47, by decide⟩ (wlRSStk (b :: rest) o S) :=
  (wl_restore_s_some_step_tie v b rest o S).2

example (v : CCReg) (b : Bool) (rest o : List Bool) (S : Fin 27 → List Bool) :
    wlActiveDrainRemainder ⟨48, by decide⟩ (wlNCStk rest (b :: o) S)
      < wlActiveDrainRemainder ⟨48, by decide⟩ (wlNCStk (b :: rest) o S) :=
  (wl_newctr_some_step_tie v b rest o S).2

-- ===== none-case stagesRemaining descent (.2) — all three advancements =====
example (v : CCReg) (o : List Bool) (S : Fin 27 → List Bool) :
    wlStagesRemaining ⟨47, by decide⟩ < wlStagesRemaining ⟨46, by decide⟩ :=
  (wl_restore_c_none_step_tie v o S).2

example (v : CCReg) (o : List Bool) (S : Fin 27 → List Bool) :
    wlStagesRemaining ⟨48, by decide⟩ < wlStagesRemaining ⟨47, by decide⟩ :=
  (wl_restore_s_none_step_tie v o S).2

example (v : CCReg) (o : List Bool) (S : Fin 27 → List Bool) :
    wlStagesRemaining ⟨49, by decide⟩ < wlStagesRemaining ⟨48, by decide⟩ :=
  (wl_newctr_none_step_tie v o S).2

-- ===== structural check: NEWCTR-some step component (.1) is the machine transition (U-7 label) =====
example (v : CCReg) (b : Bool) (rest o : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (48 : Fin 168), v, wlNCStk (b :: rest) o S⟩ =
      some ⟨some (48 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlNCStk rest (b :: o) S⟩ :=
  (wl_newctr_some_step_tie v b rest o S).1

#print axioms wl_restore_c_some_step_tie
#print axioms wl_restore_s_some_step_tie
#print axioms wl_newctr_some_step_tie
#print axioms wl_restore_c_none_step_tie
#print axioms wl_restore_s_none_step_tie
#print axioms wl_newctr_none_step_tie