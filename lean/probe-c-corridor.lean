import WalkLedger

open Turing StateTransition TM2 Stmt

/-!
# Probe C — skeleton-stitch assembly (inc 6): CP→PSV→MAT→L→A corridor, 29 → 89 carrying TMARK2@4

Route (Update 3 skeleton, post-DUP segment): CP_A(29) → PUSH_ONE(31) → LOOP(32) → MAT(36) →
L-DRIVER(59) → A-ENTRY(79) → FUSED_S(92) → POST_S(89).

New machinery (minimal, all mirrors of landed patterns):
1. `wl_step_stk26_preserved` — per-step exact @26 preservation for labels outside {2, 36, 132}
   (generic-path pattern: hred + m_touches_26_false + stepAux_stk_26).
2. `wl_orbit_stk26_const` — orbit lift for exact @26 value (mirror of orbit_26_nonempty,
   with per-prefix label-exclusion supply instead of nonemptiness threading).
3. CP mini-package: wlCPLabel {29, 30} + non-writer + successor audit (exit at 31) +
   closure mirror + `wl_cp_leg_tmark2_p26` (carries @4 AND @26).
4. `wl_psv_leg_tmark2_p26` — psv_leg mirror with the @26 conjunct added.
5. `wl_A_corridor_tmark2` — the stitch: gate hypothesis cfg.stk 26 = blank :: rest26 at CP_A(29),
   threaded through both legs + the PUSH_ONE read-off into mat_leg's cons-shaped gate;
   @4 carried end-to-end through six segment legs.
-/

-- ================= slot-26 preservation machinery =================

/-- **Per-step exact @26 preservation.** Any step from a config whose label is outside
{2, 36, 132} preserves the @26 stack cell exactly (generic-path pattern: reduce to stepAux,
discharge touches26 per-label, apply the induction-on-Stmt preservation lemma). -/
theorem wl_step_stk26_preserved {cfg cfg' : walkPhaseTM.Cfg}
    (hstep : walkPhaseTM.step cfg = some cfg')
    (hne2 : cfg.l ≠ some (2 : Fin 168))
    (hne36 : cfg.l ≠ some (36 : Fin 168))
    (hne132 : cfg.l ≠ some (132 : Fin 168)) :
    cfg'.stk (26 : Fin 27) = cfg.stk (26 : Fin 27) := by
  rcases cfg with ⟨l, v, S⟩
  cases l with
  | none =>
    have hnone : walkPhaseTM.step ⟨none, v, S⟩ = none := rfl
    rw [hnone] at hstep
    injection hstep
  | some l' =>
    have h2 : l' ≠ (2 : Fin 168) := fun h => hne2 (by subst h; rfl)
    have h36 : l' ≠ (36 : Fin 168) := fun h => hne36 (by subst h; rfl)
    have h132 : l' ≠ (132 : Fin 168) := fun h => hne132 (by subst h; rfl)
    -- Clean-typed reduction helper (step_26_nonempty pattern: rcases'd S carries projections;
    -- the ∀-binder keeps elaboration clean and `rfl` checks the reduction at default transparency).
    have hred : ∀ (w : CCReg) (T : Fin 27 → List Bool),
        walkPhaseTM.step ⟨some l', w, T⟩ = some (stepAux (walkPhaseTM.m l') w T) := by
      intro w T
      rfl
    rw [hred v S] at hstep
    injection hstep with hc'
    subst hc'
    exact stepAux_stk_26 (walkPhaseTM.m l') v S (m_touches_26_false l' h2 h36 h132)

/-- **Orbit lift: exact @26 value.** If every prefix of an orbit sits at a label outside
{2, 36, 132}, the @26 cell is preserved exactly along the whole orbit. Mirror of
`orbit_26_nonempty` with per-prefix exclusions instead of nonemptiness threading. -/
theorem wl_orbit_stk26_const {cfg : walkPhaseTM.Cfg} :
    ∀ (N : ℕ) {c : walkPhaseTM.Cfg},
      (∀ j < N, ∃ d, wlOrbit j cfg = some d ∧ d.l ≠ some (2 : Fin 168) ∧
        d.l ≠ some (36 : Fin 168) ∧ d.l ≠ some (132 : Fin 168)) →
      wlOrbit N cfg = some c → c.stk (26 : Fin 27) = cfg.stk (26 : Fin 27) := by
  intro N
  induction N with
  | zero =>
    intro c _ hN
    have h0 : wlOrbit 0 cfg = some cfg := by simp [wlOrbit]
    rw [h0] at hN
    injection hN with hc
    subst hc
    rfl
  | succ k ih =>
    intro c hsup hN
    rw [wl_orbit_succ_bind] at hN
    have horb : ∃ d, wlOrbit k cfg = some d ∧ walkPhaseTM.step d = some c := by
      generalize hX : wlOrbit k cfg = X
      rw [hX] at hN
      cases X with
      | none =>
        have hred : (none : Option walkPhaseTM.Cfg) >>= walkPhaseTM.step = none := rfl
        rw [hred] at hN
        injection hN
      | some d =>
        refine ⟨d, rfl, ?_⟩
        exact hN
    obtain ⟨d, h₁, h₂⟩ := horb
    obtain ⟨e, heq, he2, he36, he132⟩ := hsup k (by omega)
    have hed : e = d := Option.some.inj (heq.symm.trans h₁)
    subst hed
    have hid := ih (fun j hj => hsup j (by omega)) h₁
    exact (wl_step_stk26_preserved h₂ he2 he36 he132).trans hid

-- ================= CP mini-package =================

/-- **CP range predicate.** Labels CP_A(29) and CP_B(30): the START/TMP window-restore pair. -/
def wlCPLabel (c : walkPhaseTM.Cfg) : Prop :=
  c.l = some (29 : Fin 168) ∨ c.l = some (30 : Fin 168)

/-- **Non-writer discharge for the CP range.** Labels 29 and 30 are outside {26, 28, 130, 155}. -/
theorem wlNonWriter4_of_cp_label {c : walkPhaseTM.Cfg} (hcp : wlCPLabel c) :
    wlNonWriter4 c := by
  rcases hcp with h29 | h30
  · exact ⟨(29 : Fin 168), h29,
      (by decide : (29 : Fin 168) ≠ (26 : Fin 168)),
      (by decide : (29 : Fin 168) ≠ (28 : Fin 168)),
      (by decide : (29 : Fin 168) ≠ (130 : Fin 168)),
      (by decide : (29 : Fin 168) ≠ (155 : Fin 168))⟩
  · exact ⟨(30 : Fin 168), h30,
      (by decide : (30 : Fin 168) ≠ (26 : Fin 168)),
      (by decide : (30 : Fin 168) ≠ (28 : Fin 168)),
      (by decide : (30 : Fin 168) ≠ (130 : Fin 168)),
      (by decide : (30 : Fin 168) ≠ (155 : Fin 168))⟩

/-- **@26 label exclusion for the CP range.** Labels 29 and 30 are outside {2, 36, 132}. -/
theorem wlCPLabel_excl26 {c : walkPhaseTM.Cfg} (hcp : wlCPLabel c) :
    c.l ≠ some (2 : Fin 168) ∧ c.l ≠ some (36 : Fin 168) ∧ c.l ≠ some (132 : Fin 168) := by
  rcases hcp with h29 | h30
  · exact ⟨fun h' => (by decide : (29 : Fin 168) ≠ (2 : Fin 168))
              (Option.some.inj (h29.symm.trans h')),
      fun h' => (by decide : (29 : Fin 168) ≠ (36 : Fin 168))
        (Option.some.inj (h29.symm.trans h')),
      fun h' => (by decide : (29 : Fin 168) ≠ (132 : Fin 168))
        (Option.some.inj (h29.symm.trans h'))⟩
  · exact ⟨fun h' => (by decide : (30 : Fin 168) ≠ (2 : Fin 168))
              (Option.some.inj (h30.symm.trans h')),
      fun h' => (by decide : (30 : Fin 168) ≠ (36 : Fin 168))
        (Option.some.inj (h30.symm.trans h')),
      fun h' => (by decide : (30 : Fin 168) ≠ (132 : Fin 168))
        (Option.some.inj (h30.symm.trans h'))⟩

/-- **@26 label exclusion for the PSV cycle range.** Labels 32–35 are outside {2, 36, 132}. -/
theorem wlPsvCycleLabel_excl26 {c : walkPhaseTM.Cfg} (hcycle : wlPsvCycleLabel c) :
    c.l ≠ some (2 : Fin 168) ∧ c.l ≠ some (36 : Fin 168) ∧ c.l ≠ some (132 : Fin 168) := by
  rcases hcycle with h32 | h33 | h34 | h35
  · exact ⟨fun h' => (by decide : (32 : Fin 168) ≠ (2 : Fin 168))
              (Option.some.inj (h32.symm.trans h')),
      fun h' => (by decide : (32 : Fin 168) ≠ (36 : Fin 168))
        (Option.some.inj (h32.symm.trans h')),
      fun h' => (by decide : (32 : Fin 168) ≠ (132 : Fin 168))
        (Option.some.inj (h32.symm.trans h'))⟩
  · exact ⟨fun h' => (by decide : (33 : Fin 168) ≠ (2 : Fin 168))
              (Option.some.inj (h33.symm.trans h')),
      fun h' => (by decide : (33 : Fin 168) ≠ (36 : Fin 168))
        (Option.some.inj (h33.symm.trans h')),
      fun h' => (by decide : (33 : Fin 168) ≠ (132 : Fin 168))
        (Option.some.inj (h33.symm.trans h'))⟩
  · exact ⟨fun h' => (by decide : (34 : Fin 168) ≠ (2 : Fin 168))
              (Option.some.inj (h34.symm.trans h')),
      fun h' => (by decide : (34 : Fin 168) ≠ (36 : Fin 168))
        (Option.some.inj (h34.symm.trans h')),
      fun h' => (by decide : (34 : Fin 168) ≠ (132 : Fin 168))
        (Option.some.inj (h34.symm.trans h'))⟩
  · exact ⟨fun h' => (by decide : (35 : Fin 168) ≠ (2 : Fin 168))
              (Option.some.inj (h35.symm.trans h')),
      fun h' => (by decide : (35 : Fin 168) ≠ (36 : Fin 168))
        (Option.some.inj (h35.symm.trans h')),
      fun h' => (by decide : (35 : Fin 168) ≠ (132 : Fin 168))
        (Option.some.inj (h35.symm.trans h'))⟩

/-- **CP successor audit.** From CP_A(29) or CP_B(30), a successor exists and stays in the
CP range, or exits at PUSH_ONE(31). Total: no halt edge, no conditional invariant needed. -/
theorem wl_cp_succ {cfg : walkPhaseTM.Cfg} (hcp : wlCPLabel cfg) :
    ∃ cfg', walkPhaseTM.step cfg = some cfg' ∧
      (wlCPLabel cfg' ∨ cfg'.l = some (31 : Fin 168)) := by
  rcases cfg with ⟨l0, v, S⟩
  rcases hcp with h29 | h30
  · -- CP_A(29): drain START@2 into TMP@11; cons → self-loop(29), nil → CP_B(30)
    have hl : l0 = some (29 : Fin 168) := h29
    subst hl
    cases hS2 : S (2 : Fin 27) with
    | cons b rest =>
      exact ⟨_, wl_cp_a_some_gen v b rest S hS2, Or.inl (by simp [wlCPLabel]; exact Or.inl rfl)⟩
    | nil =>
      exact ⟨_, wl_cp_a_none_gen v S hS2, Or.inl (by simp [wlCPLabel]; exact Or.inr rfl)⟩
  · -- CP_B(30): restore @2 from TMP@11; cons → self-loop(30), nil → PUSH_ONE(31)
    have hl : l0 = some (30 : Fin 168) := h30
    subst hl
    cases hS11 : S (11 : Fin 27) with
    | cons b rest =>
      exact ⟨_, wl_cp_b_some_gen v b rest S hS11, Or.inl (by simp [wlCPLabel]; exact Or.inr rfl)⟩
    | nil =>
      exact ⟨_, wl_cp_b_none_gen v S hS11, Or.inr rfl⟩

/-- **CP closure mirror.** Every prefix of an orbit from the CP range up to first reach of
PUSH_ONE(31) stays in {29, 30} or exits at 31. Mirror of `wl_psv_orbit_upto_mat`. -/
theorem wl_cp_orbit_upto_push_one {cfg : walkPhaseTM.Cfg} (hcp0 : wlCPLabel cfg)
    {N : ℕ} (hmin : ∀ m < N, wlOrbitLabel m cfg ≠ some (31 : Fin 168)) :
    ∀ j ≤ N, ∃ c, wlOrbit j cfg = some c ∧
      (wlCPLabel c ∨ c.l = some (31 : Fin 168)) := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨cfg, rfl, Or.inl hcp0⟩
  | succ k ih =>
    intro hk1
    obtain ⟨c, horbit_k, hrange_k⟩ := ih (by omega)
    rcases hrange_k with hcp_c | h31_c
    · -- CP-range config: successor exists via the audit
      obtain ⟨c', hseq, hrange'⟩ := wl_cp_succ hcp_c
      have horbit_k1 : wlOrbit k.succ cfg = some c' := by
        have h1 := wl_orbit_succ_bind k cfg
        rw [horbit_k] at h1
        have h2 : (some c) >>= walkPhaseTM.step = walkPhaseTM.step c := rfl
        rw [h2, hseq] at h1
        exact h1
      exact ⟨c', horbit_k1, hrange'⟩
    · -- 31-reach before N contradicts first-reach minimality
      exfalso
      have hlabel : wlOrbitLabel k cfg = some (31 : Fin 168) := by
        show (wlOrbit k cfg).bind (fun x => x.l) = some (31 : Fin 168)
        rw [horbit_k]
        exact h31_c
      exact hmin k (by omega) hlabel

/-- **CP leg stitch: CP_A(29) → PUSH_ONE(31) carrying TMARK2@4 and BLANK@26.** From any
config at CP_A(29), some orbit reaches PUSH_ONE(31) with both stack cells unchanged. -/
theorem wl_cp_leg_tmark2_p26 {cfg : walkPhaseTM.Cfg} (h29 : cfg.l = some (29 : Fin 168)) :
    ∃ (N : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit N cfg = some c' ∧
      c'.l = some (31 : Fin 168) ∧ c'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) ∧
      c'.stk (26 : Fin 27) = cfg.stk (26 : Fin 27) := by
  -- reachability: drain START@2 (CP_A), then restore window (CP_B)
  obtain ⟨k₁, c₃₀, horb₁, hc₃₀l⟩ := wl_cp_a_reaches_30 (cfg.stk (2 : Fin 27)) cfg h29 rfl
  obtain ⟨k₂, c₃₁, horb₂, hc₃₁l⟩ :=
    wl_cp_b_reaches_31 (c₃₀.stk (11 : Fin 27)) c₃₀ hc₃₀l rfl
  have hcomp : wlOrbit (k₁ + k₂) cfg = some c₃₁ := by
    rw [wl_orbit_add horb₁]
    exact horb₂
  have hreach : wlReachesLabel (31 : Fin 168) cfg := by
    refine ⟨k₁ + k₂, ?_⟩
    show (wlOrbit (k₁ + k₂) cfg).bind (fun x => x.l) = some (31 : Fin 168)
    rw [hcomp]
    exact hc₃₁l
  obtain ⟨N, hNreach, hNmin⟩ := wl_orbit_least_label hreach
  have hcp0 : wlCPLabel cfg := Or.inl h29
  obtain ⟨c', hc'orbit, hrangeN⟩ := wl_cp_orbit_upto_push_one hcp0 hNmin N (Nat.le_refl N)
  rcases hrangeN with hcpN | h31N
  · -- orbit at N sits in the CP range: contradicts first-reach of 31 at N
    exfalso
    have h1 : wlOrbitLabel N cfg = c'.l := by
      show (wlOrbit N cfg).bind (fun x => x.l) = c'.l
      rw [hc'orbit]
      rfl
    rw [hNreach] at h1
    have h2 : c'.l = some (31 : Fin 168) := h1.symm
    rcases hcpN with h | h
    · exact (by decide : (29 : Fin 168) ≠ (31 : Fin 168))
        (Option.some.inj (h.symm.trans h2))
    · exact (by decide : (30 : Fin 168) ≠ (31 : Fin 168))
        (Option.some.inj (h.symm.trans h2))
  · refine ⟨N, c', hc'orbit, h31N, ?_, ?_⟩
    · -- @4: tmark2 lift, prefixes supplied by the CP closure (all non-writers)
      exact wl_orbit_tmark2_const_nonwriters N (by
        intro j hj
        obtain ⟨c, horbit_j, hrangaj⟩ := wl_cp_orbit_upto_push_one hcp0 hNmin j (by omega)
        rcases hrangaj with hcpaj | h31j
        · exact ⟨c, horbit_j, wlNonWriter4_of_cp_label hcpaj⟩
        · exfalso
          have hlabel : wlOrbitLabel j cfg = some (31 : Fin 168) := by
            show (wlOrbit j cfg).bind (fun x => x.l) = some (31 : Fin 168)
            rw [horbit_j]
            exact h31j
          exact hNmin j hj hlabel) c' hc'orbit
    · -- @26: exact-value lift, prefixes supplied by the CP closure (labels ∉ {2, 36, 132})
      exact wl_orbit_stk26_const N (by
        intro j hj
        obtain ⟨c, horbit_j, hrangaj⟩ := wl_cp_orbit_upto_push_one hcp0 hNmin j (by omega)
        rcases hrangaj with hcpaj | h31j
        · exact ⟨c, horbit_j, wlCPLabel_excl26 hcpaj⟩
        · exfalso
          have hlabel : wlOrbitLabel j cfg = some (31 : Fin 168) := by
            show (wlOrbit j cfg).bind (fun x => x.l) = some (31 : Fin 168)
            rw [horbit_j]
            exact h31j
          exact hNmin j hj hlabel) hc'orbit

-- ================= PSV leg with @26 conjunct =================

/-- **PSV leg stitch, dual-carry: LOOP(32) → MAT dispatch(36) carrying TMARK2@4 and BLANK@26.**
Mirror of `wl_psv_leg_tmark2` with the exact-@26 conjunct added via `wl_orbit_stk26_const`. -/
theorem wl_psv_leg_tmark2_p26 {cfg : walkPhaseTM.Cfg} (h32 : cfg.l = some (32 : Fin 168)) :
    ∃ (N : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit N cfg = some c' ∧
      c'.l = some (36 : Fin 168) ∧ c'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) ∧
      c'.stk (26 : Fin 27) = cfg.stk (26 : Fin 27) := by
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
  · refine ⟨N, c', hc'orbit, h36N, ?_, ?_⟩
    · exact wl_orbit_tmark2_const_nonwriters N (by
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
    · exact wl_orbit_stk26_const N (by
        intro j hj
        obtain ⟨c, horbit_j, hrangaj⟩ := wl_psv_orbit_upto_mat hcycle0 hNmin j (by omega)
        rcases hrangaj with hcyclej | h36j
        · exact ⟨c, horbit_j, wlPsvCycleLabel_excl26 hcyclej⟩
        · exfalso
          have hlabel : wlOrbitLabel j cfg = some (36 : Fin 168) := by
            show (wlOrbit j cfg).bind (fun x => x.l) = some (36 : Fin 168)
            rw [horbit_j]
            exact h36j
          exact hNmin j hj hlabel) hc'orbit

-- ================= the stitch: CP_A(29) → POST_S(89) =================

/-- **A-corridor stitch (skeleton-stitch arc, inc 6).** From CP_A(29) with BLANK@26 seeded
cons-shaped (`blank :: rest26`), some orbit reaches POST_S(89) carrying TMARK2@4 unchanged.

Chains six landed legs over the Update-3 skeleton: CP leg (29→31, dual-carry) + PUSH_ONE step
+ PSV leg (32→36, dual-carry) + MAT leg (36→59, gate consumed at 36) + L leg (59→79) +
A-entry leg (79→92) + A-span leg (92→89). One disjunctive step from the B-driver seed:
the @4 value arriving at POST_S(89) is the TMARK2 list loaded by DUP_B in the prelude. -/
theorem wl_A_corridor_tmark2 {cfg : walkPhaseTM.Cfg} (h29 : cfg.l = some (29 : Fin 168))
    (blank : Bool) (rest26 : List Bool)
    (h26 : cfg.stk (26 : Fin 27) = blank :: rest26) :
    ∃ (N : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit N cfg = some c' ∧
      c'.l = some (89 : Fin 168) ∧ c'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) := by
  -- Segment 1: CP leg 29 → 31, carrying @4 and @26
  obtain ⟨N₁, c₃₁, horb₁, hc₃₁l, hc₃₁4, hc₃₁26⟩ := wl_cp_leg_tmark2_p26 h29
  -- PUSH_ONE glue: one step 31 → 32 (stack updated at @8 only; @4/@26 read-offs are defeq)
  rcases c₃₁ with ⟨l₃₁, v₃₁, S₃₁⟩
  have hl₃₁ : l₃₁ = some (31 : Fin 168) := hc₃₁l
  subst hl₃₁
  have hstep31 := wl_step31 v₃₁ S₃₁
  -- glued orbit: wlOrbit N₁.succ cfg = some c₃₂term (atomic-pattern rws + defeq exact;
  -- no rw through constructor-literal bind terms — Λ-transparency trap)
  have horb₁₂ : wlOrbit N₁.succ cfg =
      some ⟨some (32 : Fin 168), v₃₁, Function.update S₃₁ (8 : Fin 27) (true :: S₃₁ (8 : Fin 27))⟩ := by
    rw [wl_orbit_succ_bind, horb₁]
    exact hstep31
  -- Segment 2: PSV leg 32 → 36, carrying @4 and @26 (gate now reachable at c₃₆)
  obtain ⟨N₂, c₃₆, horb₂, hc₃₆l, hc₃₆4, hc₃₆26⟩ :=
    wl_psv_leg_tmark2_p26 (cfg := ⟨some (32 : Fin 168), v₃₁,
      Function.update S₃₁ (8 : Fin 27) (true :: S₃₁ (8 : Fin 27))⟩) rfl
  have horb_cp_psv : wlOrbit (N₁ + 1 + N₂) cfg = some c₃₆ := by
    have h3 : N₁ + 1 + N₂ = N₁.succ + N₂ := by omega
    rw [h3, wl_orbit_add horb₁₂]
    exact horb₂
  -- gate threading: c₃₆.stk 26 = cfg.stk 26 = blank :: rest26
  have h26thread : c₃₆.stk (26 : Fin 27) = blank :: rest26 := by
    have hstep26 : (⟨some (32 : Fin 168), v₃₁,
        Function.update S₃₁ (8 : Fin 27) (true :: S₃₁ (8 : Fin 27))⟩ :
        walkPhaseTM.Cfg).stk (26 : Fin 27) = S₃₁ (26 : Fin 27) := rfl
    exact hc₃₆26.trans (hstep26.trans (hc₃₁26.trans h26))
  -- Segment 3: MAT leg 36 → 59 (gate consumed), carrying @4
  obtain ⟨N₃, c₅₉, horb₃, hc₅₉l, hc₅₉4⟩ :=
    wl_mat_leg_tmark2 (cfg := c₃₆) hc₃₆l blank rest26 h26thread
  have horb₁₂₃ : wlOrbit (N₁ + 1 + N₂ + N₃) cfg = some c₅₉ := by
    have h3 : N₁ + 1 + N₂ + N₃ = (N₁ + 1 + N₂) + N₃ := by omega
    rw [h3, wl_orbit_add horb_cp_psv]
    exact horb₃
  -- Segment 4: L leg 59 → 79, carrying @4
  obtain ⟨N₄, c₇₉, horb₄, hc₇₉l, hc₇₉4⟩ := wl_L_leg_tmark2 hc₅₉l
  have horb₁₂₃₄ : wlOrbit (N₁ + 1 + N₂ + N₃ + N₄) cfg = some c₇₉ := by
    have h3 : N₁ + 1 + N₂ + N₃ + N₄ = (N₁ + 1 + N₂ + N₃) + N₄ := by omega
    rw [h3, wl_orbit_add horb₁₂₃]
    exact horb₄
  -- Segment 5: A-entry leg 79 → 92, carrying @4
  obtain ⟨N₅, c₉₂, horb₅, hc₉₂l, hc₉₂4⟩ := wl_A_entry_leg_tmark2 hc₇₉l
  have horb₁₂₃₄₅ : wlOrbit (N₁ + 1 + N₂ + N₃ + N₄ + N₅) cfg = some c₉₂ := by
    have h3 : N₁ + 1 + N₂ + N₃ + N₄ + N₅ = (N₁ + 1 + N₂ + N₃ + N₄) + N₅ := by omega
    rw [h3, wl_orbit_add horb₁₂₃₄]
    exact horb₅
  -- Segment 6: A-span leg 92 → 89, carrying @4
  obtain ⟨N₆, c₈₉, horb₆, hc₈₉l, hc₈₉4⟩ := wl_A_span_leg_tmark2 hc₉₂l
  have horbFinal : wlOrbit (N₁ + 1 + N₂ + N₃ + N₄ + N₅ + N₆) cfg = some c₈₉ := by
    have h3 : N₁ + 1 + N₂ + N₃ + N₄ + N₅ + N₆ = (N₁ + 1 + N₂ + N₃ + N₄ + N₅) + N₆ := by omega
    rw [h3, wl_orbit_add horb₁₂₃₄₅]
    exact horb₆
  -- @4 chain: c₈₉ = c₉₂ = c₇₉ = c₅₉ = c₃₆ = c₃₂term ≡ S₃₁ = cfg
  have h4chain : c₈₉.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) :=
    hc₈₉4.trans (hc₉₂4.trans (hc₇₉4.trans (hc₅₉4.trans (hc₃₆4.trans hc₃₁4))))
  exact ⟨N₁ + 1 + N₂ + N₃ + N₄ + N₅ + N₆, c₈₉, horbFinal, hc₈₉l, h4chain⟩

#print axioms wl_step_stk26_preserved
#print axioms wl_orbit_stk26_const
#print axioms wlCPLabel
#print axioms wlNonWriter4_of_cp_label
#print axioms wlCPLabel_excl26
#print axioms wlPsvCycleLabel_excl26
#print axioms wl_cp_succ
#print axioms wl_cp_orbit_upto_push_one
#print axioms wl_cp_leg_tmark2_p26
#print axioms wl_psv_leg_tmark2_p26
#print axioms wl_A_corridor_tmark2