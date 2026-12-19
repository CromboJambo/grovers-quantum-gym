import WalkPhase
import WalkLedger

open Turing StateTransition TM2 Stmt

/-!
# probe-draintail — regression test for inc 4j DRAIN-tail step-tie

Post-splice conversion: `wlDrainStk`, `wl_drain_some`, and `wl_drain_some_step_tie` now live in
WalkLedger.lean; this probe imports them and re-pins their components as a drift guard. Conjunct `.2` is the
descent payload — the strict decrease of `wlActiveDrainRemainder 158` (= |O@18|, the cellWork drain component)
across the DRAIN self-loop. Conjunct `.1` (the machine step) is projected to confirm the machine-grounded
conjunction survived splicing, and `wl_drain_some` itself is re-pinned. The slot-map drift guard confirms the
drain measure at 158 reads O@18.

The DRAIN none-case (O@18 empty → halt) is the termination base, not a descent step; it is disposition for
the global assembly (step 7). U-7: SCRATCH@10 pushes are disposition, never the witness — the witness is the
O@18 drain remainder re-pinned here.
-/

-- ===== descent component (.2): |O@18| = wlActiveDrainRemainder 158 drops across the self-loop =====
example (v : CCReg) (b : Bool) (rest scr : List Bool) (S : Fin 27 → List Bool) :
    wlActiveDrainRemainder ⟨158, by decide⟩ (wlDrainStk rest (b :: scr) S)
      < wlActiveDrainRemainder ⟨158, by decide⟩ (wlDrainStk (b :: rest) scr S) :=
  (wl_drain_some_step_tie v b rest scr S).2

-- ===== step component (.1): the machine transition survived splicing =====
example (v : CCReg) (b : Bool) (rest scr : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (158 : Fin 168), v, wlDrainStk (b :: rest) scr S⟩ =
      some ⟨some (158 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlDrainStk rest (b :: scr) S⟩ :=
  (wl_drain_some_step_tie v b rest scr S).1

-- ===== step-fact re-pin: wl_drain_some is the exported DRAIN some-case transition =====
example (v : CCReg) (b : Bool) (rest scr : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (158 : Fin 168), v, wlDrainStk (b :: rest) scr S⟩ =
      some ⟨some (158 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlDrainStk rest (b :: scr) S⟩ :=
  wl_drain_some v b rest scr S

-- ===== slot-map drift guard: the drain measure at 158 reads O@18 =====
example (S : Fin 27 → List Bool) :
    wlActiveDrainRemainder ⟨158, by decide⟩ (wlDrainStk [true, false] [] S) = 2 := by
  simp [wlActiveDrainRemainder, wlDrainSlot, wlDrainSlotAux, wlDrainStk]

#print axioms wl_drain_some
#print axioms wl_drain_some_step_tie