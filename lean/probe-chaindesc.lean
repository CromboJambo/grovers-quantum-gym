import WalkLedger

-- ================= probe-chaindesc — post-splice drift guard for inc 4m =================
-- Re-pins the reachability substrate, chain measure, and advance/branch descent lemma against the
-- BUILT WalkLedger library. Catches: definition drift (orbit monad, chain measure), lost WF instance,
-- or a silently weakened descent lemma. Run with `lake env lean probe-chaindesc.lean`.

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

-- 6. Axiom sweeps — no sorryAx, only the standard three.
#print axioms wl_orbit_succ
#print axioms wl_chain_lex_wf
#print axioms wl_chain_advance_descent