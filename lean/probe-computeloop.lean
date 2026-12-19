import WalkPhase
import WalkLedger

open Turing StateTransition TM2 Stmt

/-!
# probe-computeloop — regression test for inc 4k compute-loop step-ties (roadmap step 6)

Post-splice conversion: `wlDepletionL_fusedStk`, the two FUSED some-case step-ties, and the RETAIN/COMPUTE
μ-neutrality ties now live in WalkLedger.lean; this probe imports them and re-pins their components as a
drift guard. The descent payload is conjunct `.2` of the FUSED ties — the strict drop of `wlDepletionL`
(= the cellWork `.depletion` component at labels 41–43) across the transition to RETAIN(42). Conjunct `.1`
is the landed machine step, re-projected to confirm the conjunctions survived splicing. The RETAIN/COMPUTE
ties pin μ-neutrality: `wlDepletionL` invariance across the two build steps that route back toward FUSED
(§5.1 caveat: no uniform per-step descent exists there; the nested WF argument rides FUSED's drop alone).

Safeguard honored: each tie's first conjunct IS the `walkPhaseTM.step` transition; the measure behavior is
computed on the exact stacks (a) produces — no abstract list-tail theorem stands in for the machine step.
-/

-- ===== descent component (.2): wlDepletionL drops at both reachable FUSED some-case patterns =====
example (v : CCReg) (x y z : Bool) (a b c : List Bool) (S : Fin 27 → List Bool) :
    wlDepletionL (wlFusedStk a b c S) < wlDepletionL (wlFusedStk (x::a) (y::b) (z::c) S) :=
  (wl_fused_some_step_tie v x y z a b c S).2

example (v : CCReg) (x : Bool) (a : List Bool) (S : Fin 27 → List Bool) :
    wlDepletionL (wlFusedStk a [] [] S) < wlDepletionL (wlFusedStk (x::a) [] [] S) :=
  (wl_fused_passthrough_ctr_step_tie v x a S).2

-- ===== step component (.1): the machine transitions survived splicing =====
example (v : CCReg) (x y z : Bool) (a b c : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (41 : Fin 168), v, wlFusedStk (x::a) (y::b) (z::c) S⟩ =
      some ⟨some (42 : Fin 168), (some x, some y, some z, v.2.2.2.1, v.2.2.2.2),
        wlFusedStk a b c S⟩ :=
  (wl_fused_some_step_tie v x y z a b c S).1

example (v : CCReg) (x : Bool) (a : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (41 : Fin 168), v, wlFusedStk (x::a) [] [] S⟩ =
      some ⟨some (42 : Fin 168), (some x, none, none, v.2.2.2.1, v.2.2.2.2),
        wlFusedStk a [] [] S⟩ :=
  (wl_fused_passthrough_ctr_step_tie v x a S).1

-- ===== μ-neutrality component (.2): RETAIN/COMPUTE leave wlDepletionL invariant =====
example (x y z c4 c5 : Bool) (S : Fin 27 → List Bool) :
    wlDepletionL (wlRetainStk x y z S) = wlDepletionL S :=
  (wl_retain_lockstep_neutral x y z c4 c5 S).2

example (v : CCReg) (S : Fin 27 → List Bool) :
    wlDepletionL (wlComputeStk v S) = wlDepletionL S :=
  (wl_compute_neutral v S).2

-- ===== evaluation pin re-check: the tie's measure IS the cellWork component at 41–43 =====
example (S : Fin 27 → List Bool) :
    wlCellWork ⟨41, by decide⟩ S = .depletion (wlDepletionL S) := rfl
example (S : Fin 27 → List Bool) :
    wlCellWork ⟨43, by decide⟩ S = .depletion (wlDepletionL S) := rfl

-- ===== helper drift guard: wlDepletionL reads the three operand slots =====
example (a b c : List Bool) (S : Fin 27 → List Bool) :
    wlDepletionL (wlFusedStk a b c S) = a.length + b.length + c.length :=
  wlDepletionL_fusedStk a b c S

#print axioms wl_fused_some_step_tie
#print axioms wl_fused_passthrough_ctr_step_tie
#print axioms wl_retain_lockstep_neutral
#print axioms wl_compute_neutral

-- ===== inc 4p sub-inc A — FUSED mirror-shape operand patterns: eight-pattern coverage complete =====
-- With wl_fused_allnone (all-empty → FIN 44), wl_fused_some (all-nonempty) and wl_fused_passthrough_ctr
-- (Ctr-only) already landed, these five step-equalities cover the remaining operand-emptiness patterns of
-- FUSED(41) across Ctr@17 / CONST@16 / STR@14; each advances to RETAIN(42) with all three operand stacks
-- tailed, so wlDepletionL strictly drops (the U-7 witness — formalized in the inc 4p nested WF assembly).
-- Pinned here as exact step-equalities against the built library.

example (v : CCReg) (y : Bool) (b : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (41 : Fin 168), v, wlFusedStk [] (y::b) [] S⟩ =
      some ⟨some (42 : Fin 168), (none, some y, none, v.2.2.2.1, v.2.2.2.2),
        wlFusedStk [] b [] S⟩ :=
  wl_fused_const_only v y b S

example (v : CCReg) (z : Bool) (b : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (41 : Fin 168), v, wlFusedStk [] [] (z::b) S⟩ =
      some ⟨some (42 : Fin 168), (none, none, some z, v.2.2.2.1, v.2.2.2.2),
        wlFusedStk [] [] b S⟩ :=
  wl_fused_str_only v z b S

example (v : CCReg) (x y : Bool) (a b : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (41 : Fin 168), v, wlFusedStk (x::a) (y::b) [] S⟩ =
      some ⟨some (42 : Fin 168), (some x, some y, none, v.2.2.2.1, v.2.2.2.2),
        wlFusedStk a b [] S⟩ :=
  wl_fused_ctr_const v x y a b S

example (v : CCReg) (x z : Bool) (a c : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (41 : Fin 168), v, wlFusedStk (x::a) [] (z::c) S⟩ =
      some ⟨some (42 : Fin 168), (some x, none, some z, v.2.2.2.1, v.2.2.2.2),
        wlFusedStk a [] c S⟩ :=
  wl_fused_ctr_str v x z a c S

example (v : CCReg) (y z : Bool) (b c : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (41 : Fin 168), v, wlFusedStk [] (y::b) (z::c) S⟩ =
      some ⟨some (42 : Fin 168), (none, some y, some z, v.2.2.2.1, v.2.2.2.2),
        wlFusedStk [] b c S⟩ :=
  wl_fused_const_str v y z b c S

#print axioms wl_fused_const_only
#print axioms wl_fused_str_only
#print axioms wl_fused_ctr_const
#print axioms wl_fused_ctr_str
#print axioms wl_fused_const_str