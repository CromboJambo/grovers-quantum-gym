import WalkLedger

open Turing StateTransition TM2 Stmt

/-!
# Probe: PSV loop range closure + J1 leg stitch (B.4 skeleton-stitch arc, increment 1)

The cells(R)=T+1 route stitch needs per-region range-closure lemmas (the L and rDrain regions have
them — `wl_cell_succ_label` / `wl_r_cell_succ_label`; PSV/MAT/A-entry do not). This probe lands the
first one: the PSV cycle (labels 32–35) has a single exit (LOOP-nil → MAT dispatch(36)), so the
cycle-successor audit is small and every branch has a landed generic step fact.

Successor-label audit (from the landed δ equations):
* 32 (LOOP):     @8 = b::rest → 33 (`wl_step32_cons`); @8 = [] → **36** (`wl_step32_nil`, exit)
* 33 (ADV_psv):  cons/cons, cons/nil, nil/cons → 33 (self-loops); both nil → 34
                 (`wl_adv_psv_{cons_cons,cons_nil,nil_cons,both_nil}_gen`)
* 34 (FIN):      c4 = true/false → 35 (`wl_step34_true` / `wl_step34_false`)
* 35 (FLIP):     @10 = b::rest → 35 (self-loop); @10 = [] → 32
                 (`wl_flip_psv_{some,none}_gen`)

Then `wl_psv_orbit_upto_mat` (mirror of `wl_r_orbit_cell_upto_first_driver`) and the J1 leg stitch
`wl_psv_leg_tmark2`: from LOOP(32), some orbit reaches MAT dispatch(36) carrying TMARK2@4 unchanged
— least-label + closure + `wl_orbit_tmark2_const_nonwriters`.
-/

/-- **PSV cycle range predicate.** Labels 32–35: the PSV loop body (LOOP / ADV_psv / FIN_psv /
FLIP_psv). The only exit is LOOP-nil → MAT dispatch(36); every successor of a cycle config is
again a cycle config or 36 (`wl_psv_cycle_succ`). -/
def wlPsvCycleLabel (c : walkPhaseTM.Cfg) : Prop :=
  c.l = some (32 : Fin 168) ∨ c.l = some (33 : Fin 168) ∨
    c.l = some (34 : Fin 168) ∨ c.l = some (35 : Fin 168)

/-- **PSV cycle successor audit (liveness + range closure, one case-split).** Every config at a
cycle label has an explicit some-successor whose label is again in the cycle or is the exit 36. -/
theorem wl_psv_cycle_succ {cfg : walkPhaseTM.Cfg} (hcycle : wlPsvCycleLabel cfg) :
    ∃ cfg', walkPhaseTM.step cfg = some cfg' ∧
      (wlPsvCycleLabel cfg' ∨ cfg'.l = some (36 : Fin 168)) := by
  rcases cfg with ⟨l0, v, S⟩
  rcases hcycle with h32 | h33 | h34 | h35
  · -- LOOP(32): @8 cons → ADV_psv(33); nil → MAT dispatch(36)
    have hl : l0 = some (32 : Fin 168) := h32
    subst hl
    cases hS8 : S (8 : Fin 27) with
    | nil =>
      refine ⟨_, wl_step32_nil v S hS8, Or.inr rfl⟩
    | cons b rest =>
      refine ⟨_, wl_step32_cons v b rest S hS8, Or.inl ?_⟩
      exact Or.inr (Or.inl rfl)
  · -- ADV_psv(33): both stacks nil → FIN(34); otherwise self-loop at 33
    have hl : l0 = some (33 : Fin 168) := h33
    subst hl
    cases hS15 : S (15 : Fin 27) with
    | nil =>
      cases hS9 : S (9 : Fin 27) with
      | nil =>
        refine ⟨_, wl_adv_psv_both_nil_gen v S hS15 hS9, Or.inl ?_⟩
        exact Or.inr (Or.inr (Or.inl rfl))
      | cons b rb =>
        refine ⟨_, wl_adv_psv_nil_cons_gen v b rb S hS15 hS9, Or.inl ?_⟩
        exact Or.inr (Or.inl rfl)
    | cons a ra =>
      cases hS9 : S (9 : Fin 27) with
      | nil =>
        refine ⟨_, wl_adv_psv_cons_nil_gen v a ra S hS15 hS9, Or.inl ?_⟩
        exact Or.inr (Or.inl rfl)
      | cons b rb =>
        refine ⟨_, wl_adv_psv_cons_cons_gen v a b ra rb S hS15 hS9, Or.inl ?_⟩
        exact Or.inr (Or.inl rfl)
  · -- FIN(34): carry-out push-or-not, both goto FLIP(35)
    have hl : l0 = some (34 : Fin 168) := h34
    subst hl
    rcases v with ⟨A, B, C, c4, E⟩
    cases c4 with
    | true =>
      refine ⟨_, wl_step34_true A B C E S, Or.inl ?_⟩
      exact Or.inr (Or.inr (Or.inr rfl))
    | false =>
      refine ⟨_, wl_step34_false A B C E S, Or.inl ?_⟩
      exact Or.inr (Or.inr (Or.inr rfl))
  · -- FLIP(35): @10 cons → self-loop (flip digit onto @15); nil → LOOP(32)
    have hl : l0 = some (35 : Fin 168) := h35
    subst hl
    cases hS10 : S (10 : Fin 27) with
    | nil =>
      refine ⟨_, wl_flip_psv_none_gen v S hS10, Or.inl ?_⟩
      exact Or.inl rfl
    | cons b rest =>
      refine ⟨_, wl_flip_psv_some_gen v b rest S hS10, Or.inl ?_⟩
      exact Or.inr (Or.inr (Or.inr rfl))

/-- Cycle labels are never TMARK2@4 writers: 32–35 ∉ {26, 28, 130, 155}. -/
theorem wlNonWriter4_of_psv_cycle {c : walkPhaseTM.Cfg} (hcycle : wlPsvCycleLabel c) :
    wlNonWriter4 c := by
  rcases hcycle with h32 | h33 | h34 | h35
  · exact ⟨(32 : Fin 168), h32,
      (by decide : (32 : Fin 168) ≠ (26 : Fin 168)),
      (by decide : (32 : Fin 168) ≠ (28 : Fin 168)),
      (by decide : (32 : Fin 168) ≠ (130 : Fin 168)),
      (by decide : (32 : Fin 168) ≠ (155 : Fin 168))⟩
  · exact ⟨(33 : Fin 168), h33,
      (by decide : (33 : Fin 168) ≠ (26 : Fin 168)),
      (by decide : (33 : Fin 168) ≠ (28 : Fin 168)),
      (by decide : (33 : Fin 168) ≠ (130 : Fin 168)),
      (by decide : (33 : Fin 168) ≠ (155 : Fin 168))⟩
  · exact ⟨(34 : Fin 168), h34,
      (by decide : (34 : Fin 168) ≠ (26 : Fin 168)),
      (by decide : (34 : Fin 168) ≠ (28 : Fin 168)),
      (by decide : (34 : Fin 168) ≠ (130 : Fin 168)),
      (by decide : (34 : Fin 168) ≠ (155 : Fin 168))⟩
  · exact ⟨(35 : Fin 168), h35,
      (by decide : (35 : Fin 168) ≠ (26 : Fin 168)),
      (by decide : (35 : Fin 168) ≠ (28 : Fin 168)),
      (by decide : (35 : Fin 168) ≠ (130 : Fin 168)),
      (by decide : (35 : Fin 168) ≠ (155 : Fin 168))⟩

/-- **PSV range closure up to first MAT dispatch.** Mirror of `wl_r_orbit_cell_upto_first_driver`:
from a cycle config, every orbit index up to the first 36-reach carries a config whose label is in
the cycle or is 36. -/
theorem wl_psv_orbit_upto_mat {cfg : walkPhaseTM.Cfg} (hcycle0 : wlPsvCycleLabel cfg)
    {N : ℕ} (hmin : ∀ m < N, wlOrbitLabel m cfg ≠ some (36 : Fin 168)) :
    ∀ j ≤ N, ∃ c, wlOrbit j cfg = some c ∧
      (wlPsvCycleLabel c ∨ c.l = some (36 : Fin 168)) := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨cfg, rfl, Or.inl hcycle0⟩
  | succ k ih =>
    intro hk1
    obtain ⟨c, horbit_k, hrange_k⟩ := ih (by omega)
    rcases hrange_k with hcycle_c | h36_c
    · -- cycle config: successor exists and stays in range
      obtain ⟨c', hseq, hrange'⟩ := wl_psv_cycle_succ hcycle_c
      have horbit_k1 : wlOrbit k.succ cfg = some c' := by
        have h1 := wl_orbit_succ_bind k cfg
        rw [horbit_k] at h1
        have h2 : (some c) >>= walkPhaseTM.step = walkPhaseTM.step c := rfl
        rw [h2, hseq] at h1
        exact h1
      exact ⟨c', horbit_k1, hrange'⟩
    · -- 36-reach before N contradicts first-reach minimality
      exfalso
      have hlabel : wlOrbitLabel k cfg = some (36 : Fin 168) := by
        show (wlOrbit k cfg).bind (fun x => x.l) = some (36 : Fin 168)
        rw [horbit_k]
        exact h36_c
      exact hmin k (by omega) hlabel

/-- **J1 leg stitch: LOOP(32) → MAT dispatch(36) carrying TMARK2@4.** From any config at LOOP(32),
some orbit reaches label 36 with slot 4 unchanged. Composition: `wl_psv_loop_reaches_36` witness +
least-label minimality (`wl_orbit_least_label`) + PSV range closure + `wl_orbit_tmark2_const_nonwriters`
(all cycle labels are non-writers). First leg of the cells(R)=T+1 skeleton stitch. -/
theorem wl_psv_leg_tmark2 {cfg : walkPhaseTM.Cfg} (h32 : cfg.l = some (32 : Fin 168)) :
    ∃ (N : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit N cfg = some c' ∧
      c'.l = some (36 : Fin 168) ∧ c'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) := by
  obtain ⟨k, c₃₆, horbit_k, hc'l⟩ :=
    wl_psv_loop_reaches_36 (cfg.stk (8 : Fin 27)) cfg h32 rfl
  have hreach : wlReachesLabel (36 : Fin 168) cfg := by
    refine ⟨k, ?_⟩
    show (wlOrbit k cfg).bind (fun x => x.l) = some (36 : Fin 168)
    rw [horbit_k]
    exact hc'l
  obtain ⟨N, hNreach, hNmin⟩ := wl_orbit_least_label hreach
  have hcycle0 : wlPsvCycleLabel cfg := Or.inl h32
  obtain ⟨c', hc'orbit, hrangeN⟩ := wl_psv_orbit_upto_mat hcycle0 hNmin N (Nat.le_refl N)
  rcases hrangeN with hcycleN | h36N
  · -- orbit at N sits in the cycle: contradicts first-reach of 36 at N
    exfalso
    have h1 : wlOrbitLabel N cfg = c'.l := by
      show (wlOrbit N cfg).bind (fun x => x.l) = c'.l
      rw [hc'orbit]
      rfl
    rw [hNreach] at h1
    have h2 : c'.l = some (36 : Fin 168) := h1.symm
    rcases hcycleN with h | h | h | h
    · exact (by decide : (32 : Fin 168) ≠ (36 : Fin 168))
        (Option.some.inj (h.symm.trans h2))
    · exact (by decide : (33 : Fin 168) ≠ (36 : Fin 168))
        (Option.some.inj (h.symm.trans h2))
    · exact (by decide : (34 : Fin 168) ≠ (36 : Fin 168))
        (Option.some.inj (h.symm.trans h2))
    · exact (by decide : (35 : Fin 168) ≠ (36 : Fin 168))
        (Option.some.inj (h.symm.trans h2))
  · refine ⟨N, c', hc'orbit, h36N, ?_⟩
    exact wl_orbit_tmark2_const_nonwriters N (by
      intro j hj
      obtain ⟨c, horbit_j, hrangaj⟩ := wl_psv_orbit_upto_mat hcycle0 hNmin j (by omega)
      rcases hrangaj with hcyclej | h36j
      · exact ⟨c, horbit_j, wlNonWriter4_of_psv_cycle hcyclej⟩
      · exfalso
        have hlabel : wlOrbitLabel j cfg = some (36 : Fin 168) := by
          show (wlOrbit j cfg).bind (fun x => x.l) = some (36 : Fin 168)
          rw [horbit_j]
          exact h36j
        exact hNmin j hj hlabel) c' hc'orbit

#print axioms wlPsvCycleLabel
#print axioms wl_psv_cycle_succ
#print axioms wlNonWriter4_of_psv_cycle
#print axioms wl_psv_orbit_upto_mat
#print axioms wl_psv_leg_tmark2