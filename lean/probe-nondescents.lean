import WalkPhase
import WalkLedger

open Turing StateTransition TM2 Stmt

/-!
# probe-nondescents — regression test for inc 4f none-case advancement + stagesRemaining descent

Post-splice conversion: the three `wl_e*_none_step_tie` conjunction lemmas now live in WalkLedger.lean;
this probe imports them and re-pins their components as a drift guard. Conjunct `.2` (the strict decrease
of `stagesRemaining`) is the inc-4f payload — projected for all three within-chain none-cases. Conjunct
`.1` is the landed `wl_e*_none` machine step; E3's `.1` is re-projected to confirm the conjunction survived
splicing intact. The E10 boundary guards (chain exit does NOT descend `stagesRemaining`) are re-pinned.

Safeguard honored: each step-tie's first conjunct IS the `walkPhaseTM.step` transition; the descent is a
property of that advancement, proved by kernel `decide` (no native_decide in lib).
-/

-- ===== stagesRemaining descent component (.2) — all three within-chain none-cases =====
example (v : CCReg) (o : List Bool) (S : Fin 27 → List Bool) :
    wlStagesRemaining ⟨52, by decide⟩ < wlStagesRemaining ⟨51, by decide⟩ :=
  (wl_e3_none_step_tie v o S).2

example (v : CCReg) (o : List Bool) (S : Fin 27 → List Bool) :
    wlStagesRemaining ⟨54, by decide⟩ < wlStagesRemaining ⟨53, by decide⟩ :=
  (wl_e5_none_step_tie v o S).2

example (v : CCReg) (o : List Bool) (S : Fin 27 → List Bool) :
    wlStagesRemaining ⟨57, by decide⟩ < wlStagesRemaining ⟨56, by decide⟩ :=
  (wl_e8_none_step_tie v o S).2

-- ===== structural check: E3's step component (.1) is the machine advancement itself =====
example (v : CCReg) (o : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (51 : Fin 168), v, wlE3Stk [] o S⟩ =
      some ⟨some (52 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlE3Stk [] o S⟩ :=
  (wl_e3_none_step_tie v o S).1

-- ===== E10 boundary guards: chain exit does NOT descend stagesRemaining (mode transition, deferred) =====
example : wlStagesRemaining ⟨58, by decide⟩ = 0 := rfl
example : wlStagesRemaining ⟨59, by decide⟩ = 0 := rfl

#print axioms wl_e3_none_step_tie
#print axioms wl_e5_none_step_tie
#print axioms wl_e8_none_step_tie