import WalkPhase
import WalkLedger

open Turing StateTransition TM2 Stmt

/-!
# probe-pushties — regression test for inc 4g push-tag step-ties

Post-splice conversion: the six `wl_e*_step_tie` triple-conjunction lemmas now live in WalkLedger.lean;
this probe imports them and re-pins their components as a drift guard. Conjunct `.2.1` (the exact-one
`stagesRemaining` decrement — the termination witness) is projected for all six push-tags. Conjunct `.2.2`
(the destination effect at O@18) is projected for a single-push (E4) and triple-push (E1) representative,
honoring the owner watch-point that the pushed resource's destination is verified independently of the
stage decrement. Conjunct `.1` (the machine step) is projected for E9, the boundary-adjacent tag. The
E10→DRIVER boundary guard is re-pinned: the chain exit is NOT a push-tag tie (separately classified mode
transition, roadmap step 7).

Projection anatomy for `A ∧ B ∧ C`: `.1` = A (step), `.2.1` = B (decrement), `.2.2` = C (destination).
-/

-- ===== stagesRemaining exact-decrement component (.2.1) — all six push-tags =====
example (v : CCReg) (S : Fin 27 → List Bool) :
    wlStagesRemaining ⟨49, by decide⟩ = wlStagesRemaining ⟨50, by decide⟩ + 1 :=
  (wl_e1_step_tie v S).2.1

example (v : CCReg) (S : Fin 27 → List Bool) :
    wlStagesRemaining ⟨50, by decide⟩ = wlStagesRemaining ⟨51, by decide⟩ + 1 :=
  (wl_e2_step_tie v S).2.1

example (v : CCReg) (S : Fin 27 → List Bool) :
    wlStagesRemaining ⟨52, by decide⟩ = wlStagesRemaining ⟨53, by decide⟩ + 1 :=
  (wl_e4_step_tie v S).2.1

example (v : CCReg) (S : Fin 27 → List Bool) :
    wlStagesRemaining ⟨54, by decide⟩ = wlStagesRemaining ⟨55, by decide⟩ + 1 :=
  (wl_e6_step_tie v S).2.1

example (v : CCReg) (S : Fin 27 → List Bool) :
    wlStagesRemaining ⟨55, by decide⟩ = wlStagesRemaining ⟨56, by decide⟩ + 1 :=
  (wl_e7_step_tie v S).2.1

example (v : CCReg) (S : Fin 27 → List Bool) :
    wlStagesRemaining ⟨57, by decide⟩ = wlStagesRemaining ⟨58, by decide⟩ + 1 :=
  (wl_e9_step_tie v S).2.1

-- ===== destination component (.2.2) — single-push (E4) and triple-push (E1) representatives =====
example (v : CCReg) (S : Fin 27 → List Bool) :
    (Function.update S (18 : Fin 27) (true :: S (18 : Fin 27))) (18 : Fin 27) = true :: S (18 : Fin 27) :=
  (wl_e4_step_tie v S).2.2

example (v : CCReg) (S : Fin 27 → List Bool) :
    (Function.update S (18 : Fin 27) (false :: true :: false :: S (18 : Fin 27))) (18 : Fin 27) =
      false :: true :: false :: S (18 : Fin 27) :=
  (wl_e1_step_tie v S).2.2

-- ===== step component (.1) — E9, the boundary-adjacent push-tag =====
example (v : CCReg) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (57 : Fin 168), v, S⟩ =
      some ⟨some (58 : Fin 168), v, Function.update S (18 : Fin 27) (true :: S (18 : Fin 27))⟩ :=
  (wl_e9_step_tie v S).1

-- ===== E10→DRIVER boundary guard: chain exit is NOT a push-tag tie (mode transition, step 7) =====
example : wlStagesRemaining ⟨58, by decide⟩ = 0 := rfl

#print axioms wl_e1_step_tie
#print axioms wl_e2_step_tie
#print axioms wl_e4_step_tie
#print axioms wl_e6_step_tie
#print axioms wl_e7_step_tie
#print axioms wl_e9_step_tie