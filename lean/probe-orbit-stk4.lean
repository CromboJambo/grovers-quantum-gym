import WalkLedger

open Turing StateTransition TM2 Stmt

/-!
# Probe: orbit-level slot-4 invariance lift (B.4 route-composition tool)

Generalizes `wl_r_orbit_tmark2_const` (:11565) from the rDrain cell path to the machine-wide
writer set {26, 28, 130, 155}: any orbit whose configs all sit at non-writer labels carries
TMARK2@4 unchanged. Verbatim mirror of the r-version peel (wl_orbit_succ_bind + Option-bind
reduction); each step discharged by `wl_step_preserves_tmark2` fed from `m_touches_4_false`.
-/

/-- Non-writer label condition: a config whose label is not one of the machine-wide TMARK2@4
writer labels {26, 28, 130, 155} (`m_touches_4_false`). Every step FROM such a config preserves
TMARK2@4 via `wl_step_preserves_tmark2`. -/
def wlNonWriter4 (c : walkPhaseTM.Cfg) : Prop :=
  ∃ l', c.l = some l' ∧ l' ≠ (26 : Fin 168) ∧ l' ≠ (28 : Fin 168) ∧
    l' ≠ (130 : Fin 168) ∧ l' ≠ (155 : Fin 168)

/-- **Slot-4 invariance along any orbit avoiding the writer labels.** -/
theorem wl_orbit_tmark2_const_nonwriters {cfg : walkPhaseTM.Cfg} :
    ∀ N, (∀ j < N, ∃ c, wlOrbit j cfg = some c ∧ wlNonWriter4 c) →
      ∀ cN, wlOrbit N cfg = some cN → cN.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) := by
  intro N
  induction N with
  | zero =>
    intro _ cN horbit
    have h0 : wlOrbit 0 cfg = some cfg := rfl
    rw [h0] at horbit
    have hcN : cN = cfg := Option.some.inj horbit.symm
    subst hcN
    rfl
  | succ k ih =>
    intro hrange cN horbit
    obtain ⟨c, horbit_k, hw_c⟩ := hrange k (Nat.lt_succ_self k)
    have htmark_k : c.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) :=
      ih (fun j hj => hrange j (by omega)) c horbit_k
    have hseq : walkPhaseTM.step c = some cN := by
      have h1 := wl_orbit_succ_bind k cfg
      rw [horbit_k] at h1
      have h2 : (some c) >>= walkPhaseTM.step = walkPhaseTM.step c := rfl
      rw [h2] at h1
      rw [horbit] at h1
      exact h1.symm
    obtain ⟨l', hcL, hc26, hc28, hc130, hc155⟩ := hw_c
    have ht4 : touches4 (walkPhaseTM.m l') = false :=
      m_touches_4_false l' hc26 hc28 hc130 hc155
    have hp := wl_step_preserves_tmark2 (cfg := c) (cfg' := cN) hcL hseq ht4
    exact hp.trans htmark_k

#print axioms wlNonWriter4
#print axioms wl_orbit_tmark2_const_nonwriters