import WalkPhase
import WalkLedger

open Turing StateTransition TM2 Stmt

/-!
# probe-finbranches — regression test for inc 4i FIN/FIN_C branch step-ties

Post-splice conversion: the four `wl_fin_*_step_tie` conjunction lemmas now live in WalkLedger.lean; this
probe imports them and re-pins their components as a drift guard. Conjunct `.2` (the strict decrease of
`stagesRemaining` across the label advancement) is projected for all four branches — FIN true/false (44→45)
and FIN_C true/false (45→46). Conjunct `.1` (the machine step) is projected for FIN-true, the carry-out
representative, to confirm the machine-grounded conjunction survived splicing. The carry-out destination
guards (wlFinStk emits into SumS@20 + lenS@23) are re-pinned.

Both branches of each label advance the label by one; only the push differs (true emits carry-out, false is
a no-push goto). The termination witness re-pinned here is the stagesRemaining advance — never the carry-out
pushes, which are disposition into slots drained by later E5/E3/NEWCTR loops.
-/

-- ===== stagesRemaining descent component (.2) — all four branches =====
example (A B C : Option Bool) (E : Bool) (S : Fin 27 → List Bool) :
    wlStagesRemaining ⟨45, by decide⟩ < wlStagesRemaining ⟨44, by decide⟩ :=
  (wl_fin_true_step_tie A B C E S).2

example (A B C : Option Bool) (E : Bool) (S : Fin 27 → List Bool) :
    wlStagesRemaining ⟨45, by decide⟩ < wlStagesRemaining ⟨44, by decide⟩ :=
  (wl_fin_false_step_tie A B C E S).2

example (A B C : Option Bool) (D : Bool) (S : Fin 27 → List Bool) :
    wlStagesRemaining ⟨46, by decide⟩ < wlStagesRemaining ⟨45, by decide⟩ :=
  (wl_fin_c_true_step_tie A B C D S).2

example (A B C : Option Bool) (D : Bool) (S : Fin 27 → List Bool) :
    wlStagesRemaining ⟨46, by decide⟩ < wlStagesRemaining ⟨45, by decide⟩ :=
  (wl_fin_c_false_step_tie A B C D S).2

-- ===== step component (.1) — FIN true, the carry-out representative =====
example (A B C : Option Bool) (E : Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (44 : Fin 168), (A, B, C, true, E), S⟩ =
      some ⟨some (45 : Fin 168), (A, B, C, true, E), wlFinStk S⟩ :=
  (wl_fin_true_step_tie A B C E S).1

-- ===== carry-out destination guards: FIN true emits into SumS@20 + lenS@23 =====
example (S : Fin 27 → List Bool) :
    wlFinStk S (20 : Fin 27) = true :: S (20 : Fin 27) := by simp [wlFinStk]
example (S : Fin 27 → List Bool) :
    wlFinStk S (23 : Fin 27) = false :: S (23 : Fin 27) := by simp [wlFinStk]

#print axioms wl_fin_true_step_tie
#print axioms wl_fin_false_step_tie
#print axioms wl_fin_c_true_step_tie
#print axioms wl_fin_c_false_step_tie