import WalkPhase
import WalkLedger

open Turing StateTransition TM2 Stmt

/-!
# probe-draindescent — regression test for inc 4d chain-mode drain-descent measure core

Post-splice conversion: `wlActiveDrainRemainder_slot_tail_decrease` (+ `_strict`) now live in
WalkLedger.lean; this probe imports them and re-pins their application at every L E-chain drain site
(E3 lenS@23, E5 SumS@20, E8 lenH@22, E10 head@19) as a joint guard on the slot map + the descent
lemma. Each instantiation discharges the `hslot` side condition by `rfl` (the δ-code drain-slot reading),
so a drift in `wlDrainSlotAux` or in the lemma breaks this file.

Owner ruling req 3 (local descent): WF descent WITHIN each mode. This is the CHAIN-mode analog of the
compute loop's `wlDepletionL_tail_decrease`; every drain loop self-iterates by tailing its source slot,
dropping `wlActiveDrainRemainder` by exactly one while `stagesRemaining` rides the unchanged label.
-/

-- ===== instantiate the exported measure-core lemma at all four L drain sites (slot-map guard) =====
example (S : Fin 27 → List Bool) :
    wlActiveDrainRemainder ⟨51, by decide⟩ (Function.update S (23 : Fin 27) (S (23 : Fin 27)).tail)
      = (wlActiveDrainRemainder ⟨51, by decide⟩ S) - 1 :=
  wlActiveDrainRemainder_slot_tail_decrease ⟨51, by decide⟩ (23 : Fin 27) S rfl

example (S : Fin 27 → List Bool) :
    wlActiveDrainRemainder ⟨53, by decide⟩ (Function.update S (20 : Fin 27) (S (20 : Fin 27)).tail)
      = (wlActiveDrainRemainder ⟨53, by decide⟩ S) - 1 :=
  wlActiveDrainRemainder_slot_tail_decrease ⟨53, by decide⟩ (20 : Fin 27) S rfl

example (S : Fin 27 → List Bool) :
    wlActiveDrainRemainder ⟨56, by decide⟩ (Function.update S (22 : Fin 27) (S (22 : Fin 27)).tail)
      = (wlActiveDrainRemainder ⟨56, by decide⟩ S) - 1 :=
  wlActiveDrainRemainder_slot_tail_decrease ⟨56, by decide⟩ (22 : Fin 27) S rfl

example (S : Fin 27 → List Bool) :
    wlActiveDrainRemainder ⟨58, by decide⟩ (Function.update S (19 : Fin 27) (S (19 : Fin 27)).tail)
      = (wlActiveDrainRemainder ⟨58, by decide⟩ S) - 1 :=
  wlActiveDrainRemainder_slot_tail_decrease ⟨58, by decide⟩ (19 : Fin 27) S rfl

-- ===== strict version at E3 (representative some-case) =====
example (S : Fin 27 → List Bool) (h : 0 < (S (23 : Fin 27)).length) :
    wlActiveDrainRemainder ⟨51, by decide⟩ (Function.update S (23 : Fin 27) (S (23 : Fin 27)).tail)
      < wlActiveDrainRemainder ⟨51, by decide⟩ S :=
  wlActiveDrainRemainder_slot_tail_decrease_strict ⟨51, by decide⟩ (23 : Fin 27) S rfl h

-- ===== E3 stack-shape tie (the post-step shape the wl_e3_some step-fact realizes) =====
example : wlDrainSlot ⟨51, by decide⟩ = some (23 : Fin 27) := rfl

example (b : Bool) (rest o : List Bool) (S : Fin 27 → List Bool) :
    wlActiveDrainRemainder ⟨51, by decide⟩ (wlE3Stk rest (false :: o) S)
      < wlActiveDrainRemainder ⟨51, by decide⟩ (wlE3Stk (b :: rest) o S) := by
  simp [wlActiveDrainRemainder, wlDrainSlot, wlDrainSlotAux, wlE3Stk]

#print axioms wlActiveDrainRemainder_slot_tail_decrease
#print axioms wlActiveDrainRemainder_slot_tail_decrease_strict