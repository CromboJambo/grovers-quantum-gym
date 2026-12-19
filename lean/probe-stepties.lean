import WalkPhase
import WalkLedger

open Turing StateTransition TM2 Stmt

/-!
# probe-stepties — regression test for inc 4e E3/E5/E8/E10 some-case step-ties

Post-splice conversion: the four `wl_e*_some_step_tie` conjunction lemmas now live in WalkLedger.lean;
this probe imports them and re-pins their components as a drift guard. Conjunct `.2` (the strict decrease
of `wlActiveDrainRemainder`) is the inc-4e payload — projected for all four drain loops. Conjunct `.1`
is the landed `wl_e*_some` machine step (pinned in the step-facts section); E3's `.1` is re-projected here
to confirm the machine-grounded conjunction survived splicing intact.

Safeguard honored: each step-tie's first conjunct IS the `walkPhaseTM.step` transition (pop → reg.1,
push → O@18), so no abstract list-tail theorem stands in for the machine-transition theorem.
-/

-- ===== descent component (.2) — the inc-4e payload, all four drain loops =====
example (v : CCReg) (b : Bool) (rest o : List Bool) (S : Fin 27 → List Bool) :
    wlActiveDrainRemainder ⟨51, by decide⟩ (wlE3Stk rest (false :: o) S)
      < wlActiveDrainRemainder ⟨51, by decide⟩ (wlE3Stk (b :: rest) o S) :=
  (wl_e3_some_step_tie v b rest o S).2

example (v : CCReg) (b : Bool) (rest o : List Bool) (S : Fin 27 → List Bool) :
    wlActiveDrainRemainder ⟨53, by decide⟩ (wlE5Stk rest (b :: o) S)
      < wlActiveDrainRemainder ⟨53, by decide⟩ (wlE5Stk (b :: rest) o S) :=
  (wl_e5_some_step_tie v b rest o S).2

example (v : CCReg) (b : Bool) (rest o : List Bool) (S : Fin 27 → List Bool) :
    wlActiveDrainRemainder ⟨56, by decide⟩ (wlE8Stk rest (false :: o) S)
      < wlActiveDrainRemainder ⟨56, by decide⟩ (wlE8Stk (b :: rest) o S) :=
  (wl_e8_some_step_tie v b rest o S).2

example (v : CCReg) (b : Bool) (rest o : List Bool) (S : Fin 27 → List Bool) :
    wlActiveDrainRemainder ⟨58, by decide⟩ (wlE10Stk rest (b :: o) S)
      < wlActiveDrainRemainder ⟨58, by decide⟩ (wlE10Stk (b :: rest) o S) :=
  (wl_e10_some_step_tie v b rest o S).2

-- ===== structural check: E3's step component (.1) is the machine transition itself =====
example (v : CCReg) (b : Bool) (rest o : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (51 : Fin 168), v, wlE3Stk (b :: rest) o S⟩ =
      some ⟨some (51 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlE3Stk rest (false :: o) S⟩ :=
  (wl_e3_some_step_tie v b rest o S).1

#print axioms wl_e3_some_step_tie
#print axioms wl_e5_some_step_tie
#print axioms wl_e8_some_step_tie
#print axioms wl_e10_some_step_tie