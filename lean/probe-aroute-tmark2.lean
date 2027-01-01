import WalkLedger

open Turing StateTransition TM2 Stmt

/-!
# Probe: A-loop @4-carry mirror chain (M3′c-1 / B.4 route stitch)

STATUS (2027-01-01): all five stages green; spliced into WalkLedger as inc 12 (section after
inc 11c). Core deliverable `wl_A_cycle_iteration_tmark2` — see spec amendment in
docs/state/walkledger-spec-tmark2.md and design doc §9.38 Addendum 4.

The route-stitch remainder for cells(R)=T+1 is the TMARK2@4 carry along the region-A
dual-fuel segment POST_S(89) → A-loop iteration → DRIVER_B(130). The cycle machinery
(inc 11b stk10_reg battery + inc 11c `wl_A_cycle_iteration`) tracks @10 and pos-2 but
not @4. Every cycle label is off the writer set {26, 28, 130, 155} (intervals [61,116]
and [162,166] — writers lie strictly outside), so the carry is a per-waypoint conjunct
on the existing mirror chain: same shape as the inc 11b @10/pos-2 threading.

This probe builds the chain leaf-up:
  Stage 1 (this file): MAT_SEL dispatch mirrors, RESTORE_C/S drain aux+headlines,
    FIN→NEWCTR mirror — all with a trailing `stk 4 = cfg.stk 4` conjunct.
  Stage 2: GEN traverse mirrors (mf/mt sub-drains + skel leg).
  Stage 3: FUSED reg10 strong induction + NEWCTR SumC aux.
  Stage 4: E-chain mirror (+ e3/e5/e8/e10 drain mirrors).
  Stage 5: body + iteration restatements, then the route fact assembly.

Pattern notes (from inc 11b proofs):
- δ at cycle labels never updates slot 4 (m_touches_4_false, decide-exhaustive), so
  per-waypoint @4 conjuncts discharge by rfl / Function.update_of_ne / simp [wlFinStk],
  exactly mirroring the @10 conjunct discharges.
- Inductive aux lemmas thread the conjunct through the IH; shaped-stack bridges
  (wlRCStk/wlRSStk) make slot reads definitional where the shape is independent of the
  drained list head (as @10 already was).
-/

-- ================= Stage 1a: MAT_SEL dispatch mirrors + @4 =================

/-- **MAT_SEL false-branch mirror, @10 = false :: rest → GEN_MF_A(162), one step, @4 carried.** -/
theorem wl_mat_sel_mf_stk10_reg_tmark2 {cfg : walkPhaseTM.Cfg}
    (h116 : cfg.l = some (116 : Fin 168)) (rest : List Bool)
    (h10 : cfg.stk (10 : Fin 27) = false :: rest) :
    ∃ (c' : walkPhaseTM.Cfg), wlOrbit 1 cfg = some c' ∧
      c'.l = some (162 : Fin 168) ∧ c'.stk (10 : Fin 27) = rest ∧
      c'.var.2.1 = cfg.var.2.1 ∧ c'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) := by
  have hcfg : cfg = ⟨some (116 : Fin 168), cfg.var, cfg.stk⟩ :=
    Eq.trans (rfl : cfg = ⟨cfg.l, cfg.var, cfg.stk⟩)
      (congrArg (fun (l : Option (Fin 168)) => (⟨l, cfg.var, cfg.stk⟩ : walkPhaseTM.Cfg)) h116)
  have hstep := wl_mat_sel_gen_mf_gen cfg.var rest cfg.stk h10
  refine ⟨_, wl_orbit1_of_step_eq (Eq.trans (congrArg walkPhaseTM.step hcfg) hstep),
    rfl, rfl, rfl, rfl⟩

/-- **MAT_SEL true-branch mirror, @10 = true :: rest → GEN_MT_A(164), one step, @4 carried.** -/
theorem wl_mat_sel_mt_stk10_reg_tmark2 {cfg : walkPhaseTM.Cfg}
    (h116 : cfg.l = some (116 : Fin 168)) (rest : List Bool)
    (h10 : cfg.stk (10 : Fin 27) = true :: rest) :
    ∃ (c' : walkPhaseTM.Cfg), wlOrbit 1 cfg = some c' ∧
      c'.l = some (164 : Fin 168) ∧ c'.stk (10 : Fin 27) = rest ∧
      c'.var.2.1 = cfg.var.2.1 ∧ c'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) := by
  have hcfg : cfg = ⟨some (116 : Fin 168), cfg.var, cfg.stk⟩ :=
    Eq.trans (rfl : cfg = ⟨cfg.l, cfg.var, cfg.stk⟩)
      (congrArg (fun (l : Option (Fin 168)) => (⟨l, cfg.var, cfg.stk⟩ : walkPhaseTM.Cfg)) h116)
  have hstep := wl_mat_sel_gen_mt_gen cfg.var rest cfg.stk h10
  refine ⟨_, wl_orbit1_of_step_eq (Eq.trans (congrArg walkPhaseTM.step hcfg) hstep),
    rfl, rfl, rfl, rfl⟩

-- ================= Stage 1b: RESTORE_C drain aux + headline, @4 =================

/-- **RESTORE_C Rc-drain aux, @10 + pos-2 + @4.** Induction on the Rc@24 list. -/
theorem wl_A_restore_c_rc_empty_stk10_reg_aux_tmark2 : ∀ (rc : List Bool),
    ∀ (o : List Bool) (S : Fin 27 → List Bool) (cfg : walkPhaseTM.Cfg),
      cfg.l = some (66 : Fin 168) → cfg.stk = wlRCStk rc o S →
      ∃ (k : ℕ) (cfg' : walkPhaseTM.Cfg),
        wlOrbit k cfg = some cfg' ∧ cfg'.l = some (67 : Fin 168) ∧
        cfg'.stk (10 : Fin 27) = cfg.stk (10 : Fin 27) ∧
        cfg'.var.2.1 = cfg.var.2.1 ∧
        cfg'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) := by
  intro rc
  induction rc with
  | nil =>
    intro o S cfg h66 hstk
    rcases cfg with ⟨l0, v, S'⟩
    have hS' : S' = wlRCStk [] o S := by simpa using hstk
    subst hS'
    have hl0 : l0 = some (66 : Fin 168) := by simpa using h66
    subst hl0
    have horb := wl_orbit1_of_step_eq (wl_a_restore_c_none v o S)
    exact ⟨1, _, horb, rfl, rfl, rfl, rfl⟩
  | cons b rest ih =>
    intro o S cfg h66 hstk
    rcases cfg with ⟨l0, v, S'⟩
    have hS' : S' = wlRCStk (b :: rest) o S := by simpa using hstk
    subst hS'
    have hl0 : l0 = some (66 : Fin 168) := by simpa using h66
    subst hl0
    have horb1 := wl_orbit1_of_step_eq (wl_a_restore_c_some v b rest o S)
    obtain ⟨k', c'', horbit', hl'', h10, hreg, h4⟩ :=
      ih o S ⟨some (66 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlRCStk rest o S⟩ rfl rfl
    have hadd := wl_orbit_add (M := k') horb1
    refine ⟨1 + k', _, Eq.trans hadd horbit', hl'', ?_, ?_, ?_⟩
    · exact h10
    · exact hreg
    · -- @4: IH conjunct; slot 4 is shape-independent of the Rc head (as @10 was)
      exact h4

/-- **RESTORE_C Rc-drain headline, @10 + pos-2 + @4 mirror.** -/
theorem wl_A_restore_c_rc_empty_stk10_reg_tmark2 {cfg : walkPhaseTM.Cfg}
    (h66 : cfg.l = some (66 : Fin 168)) :
    ∃ (k : ℕ) (cfg' : walkPhaseTM.Cfg),
      wlOrbit k cfg = some cfg' ∧ cfg'.l = some (67 : Fin 168) ∧
      cfg'.stk (10 : Fin 27) = cfg.stk (10 : Fin 27) ∧
      cfg'.var.2.1 = cfg.var.2.1 ∧
      cfg'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) :=
  wl_A_restore_c_rc_empty_stk10_reg_aux_tmark2 (cfg.stk (24 : Fin 27)) (cfg.stk (16 : Fin 27))
    cfg.stk cfg h66 (wl_mirror_RCStk cfg.stk)

-- ================= Stage 1c: RESTORE_S drain aux + headline, @4 =================

/-- **RESTORE_S Rs-drain aux, @10 + pos-2 + @4.** Induction on the Rs@23 list. -/
theorem wl_A_restore_s_rs_empty_stk10_reg_aux_tmark2 : ∀ (rs : List Bool),
    ∀ (o : List Bool) (S : Fin 27 → List Bool) (cfg : walkPhaseTM.Cfg),
      cfg.l = some (67 : Fin 168) → cfg.stk = wlRSStk rs o S →
      ∃ (k : ℕ) (cfg' : walkPhaseTM.Cfg),
        wlOrbit k cfg = some cfg' ∧ cfg'.l = some (68 : Fin 168) ∧
        cfg'.stk (10 : Fin 27) = cfg.stk (10 : Fin 27) ∧
        cfg'.var.2.1 = cfg.var.2.1 ∧
        cfg'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) := by
  intro rs
  induction rs with
  | nil =>
    intro o S cfg h67 hstk
    rcases cfg with ⟨l0, v, S'⟩
    have hS' : S' = wlRSStk [] o S := by simpa using hstk
    subst hS'
    have hl0 : l0 = some (67 : Fin 168) := by simpa using h67
    subst hl0
    have horb := wl_orbit1_of_step_eq (wl_a_restore_s_none v o S)
    exact ⟨1, _, horb, rfl, rfl, rfl, rfl⟩
  | cons b rest ih =>
    intro o S cfg h67 hstk
    rcases cfg with ⟨l0, v, S'⟩
    have hS' : S' = wlRSStk (b :: rest) o S := by simpa using hstk
    subst hS'
    have hl0 : l0 = some (67 : Fin 168) := by simpa using h67
    subst hl0
    have horb1 := wl_orbit1_of_step_eq (wl_a_restore_s_some v b rest o S)
    obtain ⟨k', c'', horbit', hl'', h10, hreg, h4⟩ :=
      ih (b :: o) S ⟨some (67 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlRSStk rest (b :: o) S⟩ rfl rfl
    have hadd := wl_orbit_add (M := k') horb1
    refine ⟨1 + k', _, Eq.trans hadd horbit', hl'', ?_, ?_, ?_⟩
    · exact h10
    · exact hreg
    · -- @4: IH conjunct; slot 4 is shape-independent of the Rs head (as @10 was)
      exact h4

/-- **RESTORE_S Rs-drain headline, @10 + pos-2 + @4 mirror.** -/
theorem wl_A_restore_s_rs_empty_stk10_reg_tmark2 {cfg : walkPhaseTM.Cfg}
    (h67 : cfg.l = some (67 : Fin 168)) :
    ∃ (k : ℕ) (cfg' : walkPhaseTM.Cfg),
      wlOrbit k cfg = some cfg' ∧ cfg'.l = some (68 : Fin 168) ∧
      cfg'.stk (10 : Fin 27) = cfg.stk (10 : Fin 27) ∧
      cfg'.var.2.1 = cfg.var.2.1 ∧
      cfg'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) :=
  wl_A_restore_s_rs_empty_stk10_reg_aux_tmark2 (cfg.stk (25 : Fin 27)) (cfg.stk (14 : Fin 27))
    cfg.stk cfg h67 (wl_mirror_RSStk cfg.stk)

-- ================= Stage 1d: FIN → NEWCTR mirror, @4 =================

/-- **FIN → NEWCTR mirror, @10 invariant + pos-2 carried + @4 carried.** From any FIN(64)
config, some orbit reaches NEWCTR(68) preserving GENFUEL@10, the pos-2 register component,
and TMARK2@4 (labels 64–67 are off the slot-4 writer set). -/
theorem wl_a_fin_reaches_newctr_stk10_reg_tmark2 {cfg : walkPhaseTM.Cfg}
    (h64 : cfg.l = some (64 : Fin 168)) :
    ∃ (k : ℕ) (cfg' : walkPhaseTM.Cfg),
      wlOrbit k cfg = some cfg' ∧ cfg'.l = some (68 : Fin 168) ∧
      cfg'.stk (10 : Fin 27) = cfg.stk (10 : Fin 27) ∧
      cfg'.var.2.1 = cfg.var.2.1 ∧
      cfg'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (64 : Fin 168) := by simpa using h64
  subst hl0
  rcases v with ⟨A, B, C, D, E⟩
  -- FIN(64) step: case-split on the sym carry-out digit D; registers + @4 carried verbatim
  have hfin : ∃ (cfg₂ : walkPhaseTM.Cfg),
      wlOrbit 1 ⟨some (64 : Fin 168), (A, B, C, D, E), S⟩ = some cfg₂ ∧
      cfg₂.l = some (65 : Fin 168) ∧ cfg₂.stk (10 : Fin 27) = S (10 : Fin 27) ∧
      cfg₂.var.2.1 = (A, B, C, D, E).2.1 ∧
      cfg₂.stk (4 : Fin 27) = S (4 : Fin 27) := by
    cases D with
    | false => exact ⟨_, wl_orbit1_of_step_eq (wl_a_fin_false A B C E S), rfl, rfl, rfl, rfl⟩
    | true =>
      exact ⟨_, wl_orbit1_of_step_eq (wl_a_fin_true A B C E S), rfl,
        by simp [wlFinStk], rfl, by simp [wlFinStk]⟩
  obtain ⟨cfg₂, horb₂, hl₂, h10₂, hreg₂, h4₂⟩ := hfin
  rcases cfg₂ with ⟨l₂, v₂, S₂⟩
  have hl₂' : l₂ = some (65 : Fin 168) := by simpa using hl₂
  subst hl₂'
  rcases v₂ with ⟨A₂, B₂, C₂, D₂, E₂⟩
  -- FIN_C(65) step: case-split on the advance carry-out digit E₂
  have hfc : ∃ (cfg₃ : walkPhaseTM.Cfg),
      wlOrbit 1 ⟨some (65 : Fin 168), (A₂, B₂, C₂, D₂, E₂), S₂⟩ = some cfg₃ ∧
      cfg₃.l = some (66 : Fin 168) ∧ cfg₃.stk (10 : Fin 27) = S₂ (10 : Fin 27) ∧
      cfg₃.var.2.1 = (A₂, B₂, C₂, D₂, E₂).2.1 ∧
      cfg₃.stk (4 : Fin 27) = S₂ (4 : Fin 27) := by
    cases E₂ with
    | false => exact ⟨_, wl_orbit1_of_step_eq (wl_a_fin_c_false A₂ B₂ C₂ D₂ S₂), rfl, rfl, rfl, rfl⟩
    | true =>
      have hupd10 : (Function.update S₂ (21 : Fin 27) (true :: S₂ (21 : Fin 27)))
          (10 : Fin 27) = S₂ (10 : Fin 27) :=
        Function.update_of_ne (show (10 : Fin 27) ≠ (21 : Fin 27) by decide) _ _
      have hupd4 : (Function.update S₂ (21 : Fin 27) (true :: S₂ (21 : Fin 27)))
          (4 : Fin 27) = S₂ (4 : Fin 27) :=
        Function.update_of_ne (show (4 : Fin 27) ≠ (21 : Fin 27) by decide) _ _
      exact ⟨_, wl_orbit1_of_step_eq (wl_a_fin_c_true A₂ B₂ C₂ D₂ S₂), rfl, hupd10, rfl, hupd4⟩
  obtain ⟨cfg₃, horb₃, hl₃, h10₃, hreg₃, h4₃⟩ := hfc
  -- RESTORE_C drain → 67, RESTORE_S drain → 68 (@4 mirrors)
  obtain ⟨k₁, c₆₇, horb₁, hl₆₇, h10₁, hreg₁, h4₁⟩ :=
    wl_A_restore_c_rc_empty_stk10_reg_tmark2 hl₃
  obtain ⟨k₂, c₆₈, horb₂', hl₆₈, h10₂', hreg₂', h4₂'⟩ :=
    wl_A_restore_s_rs_empty_stk10_reg_tmark2 hl₆₇
  -- compose: 1 (FIN) + 1 (FIN_C) + k₁ (RC drain) + k₂ (RS drain)
  have hA := wl_orbit_add (M := 1 + (k₁ + k₂)) horb₂
  have hB := wl_orbit_add (M := k₁ + k₂) horb₃
  have hC := wl_orbit_add (M := k₂) horb₁
  refine ⟨1 + (1 + (k₁ + k₂)), _, Eq.trans hA (Eq.trans hB (Eq.trans hC horb₂')), hl₆₈, ?_, ?_, ?_⟩
  · exact h10₂'.trans (h10₁.trans (h10₃.trans h10₂))
  · exact hreg₂'.trans (hreg₁.trans (hreg₃.trans hreg₂))
  · exact h4₂'.trans (h4₁.trans (h4₃.trans h4₂))

-- ================= Stage 2: GEN traverse mirrors, @4 =================

/-- **GEN MF_A PF-drain aux, @10 + pos-2 + @4.** Induction on PF@12. -/
theorem wl_A_gen_mf_a_pf_empty_stk10_reg_aux_tmark2 : ∀ (pf : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (162 : Fin 168) → cfg.stk (12 : Fin 27) = pf →
      ∃ (k : ℕ) (cfg' : walkPhaseTM.Cfg),
        wlOrbit k cfg = some cfg' ∧ cfg'.l = some (163 : Fin 168) ∧
        cfg'.stk (12 : Fin 27) = [] ∧
        cfg'.stk (10 : Fin 27) = cfg.stk (10 : Fin 27) ∧
        cfg'.var.2.1 = cfg.var.2.1 ∧
        cfg'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) := by
  intro pf
  induction pf with
  | nil =>
    intro cfg h162 hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (162 : Fin 168) := by simpa using h162
    subst hl0
    obtain ⟨cfg₂, hstep, hc₂l, hc₂stk, hc₂₁₀, hc₂reg⟩ :=
      wl_a_gen_mf_a_exhaust_gen_stk10_reg v S hstk
    have hp4 : cfg₂.stk (4 : Fin 27) = S (4 : Fin 27) :=
      wl_step_preserves_tmark2_of_ne (cfg := ⟨some (162 : Fin 168), v, S⟩)
        (l' := (162 : Fin 168)) rfl hstep
        (by decide) (by decide) (by decide) (by decide)
    have horb : wlOrbit 1 ⟨some (162 : Fin 168), v, S⟩ = some cfg₂ := by
      have h1 := wl_orbit_succ hstep 0
      exact Eq.trans h1 (rfl : wlOrbit 0 cfg₂ = some cfg₂)
    exact ⟨1, cfg₂, horb, hc₂l, hc₂stk, hc₂₁₀, hc₂reg, hp4⟩
  | cons marker tRest ih =>
    intro cfg h162 hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (162 : Fin 168) := by simpa using h162
    subst hl0
    obtain ⟨cfg₂, hstep, hc₂l, hc₂stk, hc₂₁₀, hc₂reg⟩ :=
      wl_a_gen_mf_a_drain_step_gen_stk10_reg v marker tRest S hstk
    have hp4 : cfg₂.stk (4 : Fin 27) = S (4 : Fin 27) :=
      wl_step_preserves_tmark2_of_ne (cfg := ⟨some (162 : Fin 168), v, S⟩)
        (l' := (162 : Fin 168)) rfl hstep
        (by decide) (by decide) (by decide) (by decide)
    obtain ⟨k', c'', horbit', hc''l, hc''stk, hc''₁₀, hc''reg, hc''₄⟩ := ih cfg₂ hc₂l hc₂stk
    have horb1 : wlOrbit 1 ⟨some (162 : Fin 168), v, S⟩ = some cfg₂ := by
      have h1 := wl_orbit_succ hstep 0
      exact Eq.trans h1 (rfl : wlOrbit 0 cfg₂ = some cfg₂)
    refine ⟨1 + k', c'', ?_, hc''l, hc''stk, ?_, ?_, ?_⟩
    have hadd := wl_orbit_add (M := k') horb1
    exact Eq.trans hadd horbit'
    exact Eq.trans hc''₁₀ hc₂₁₀
    exact Eq.trans hc''reg hc₂reg
    exact Eq.trans hc''₄ hp4

/-- **GEN MF_A PF-emptying (config form), @10 + pos-2 + @4 mirror.** -/
theorem wl_A_gen_mf_a_pf_empty_stk10_reg_tmark2 {cfg : walkPhaseTM.Cfg}
    (h162 : cfg.l = some (162 : Fin 168)) :
    ∃ (k : ℕ) (cfg' : walkPhaseTM.Cfg),
      wlOrbit k cfg = some cfg' ∧ cfg'.l = some (163 : Fin 168) ∧
      cfg'.stk (12 : Fin 27) = [] ∧
      cfg'.stk (10 : Fin 27) = cfg.stk (10 : Fin 27) ∧
      cfg'.var.2.1 = cfg.var.2.1 ∧
      cfg'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) :=
  wl_A_gen_mf_a_pf_empty_stk10_reg_aux_tmark2 (cfg.stk (12 : Fin 27)) cfg h162 rfl

/-- **GEN MF_B SCR-drain aux, @10 + pos-2 + @4.** Induction on SCR@11. -/
theorem wl_A_gen_mf_b_scr_empty_stk10_reg_aux_tmark2 : ∀ (scr : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (163 : Fin 168) → cfg.stk (11 : Fin 27) = scr →
      ∃ (k : ℕ) (cfg' : walkPhaseTM.Cfg),
        wlOrbit k cfg = some cfg' ∧ cfg'.l = some (166 : Fin 168) ∧
        cfg'.stk (11 : Fin 27) = [] ∧
        cfg'.stk (10 : Fin 27) = cfg.stk (10 : Fin 27) ∧
        cfg'.var.2.1 = cfg.var.2.1 ∧
        cfg'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) := by
  intro scr
  induction scr with
  | nil =>
    intro cfg h163 hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (163 : Fin 168) := by simpa using h163
    subst hl0
    obtain ⟨cfg₂, hstep, hc₂l, hc₂stk, hc₂₁₀, hc₂reg⟩ :=
      wl_a_gen_mf_b_exhaust_gen_stk10_reg v S hstk
    have hp4 : cfg₂.stk (4 : Fin 27) = S (4 : Fin 27) :=
      wl_step_preserves_tmark2_of_ne (cfg := ⟨some (163 : Fin 168), v, S⟩)
        (l' := (163 : Fin 168)) rfl hstep
        (by decide) (by decide) (by decide) (by decide)
    have horb : wlOrbit 1 ⟨some (163 : Fin 168), v, S⟩ = some cfg₂ := by
      have h1 := wl_orbit_succ hstep 0
      exact Eq.trans h1 (rfl : wlOrbit 0 cfg₂ = some cfg₂)
    exact ⟨1, cfg₂, horb, hc₂l, hc₂stk, hc₂₁₀, hc₂reg, hp4⟩
  | cons marker tRest ih =>
    intro cfg h163 hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (163 : Fin 168) := by simpa using h163
    subst hl0
    obtain ⟨cfg₂, hstep, hc₂l, hc₂stk, hc₂₁₀, hc₂reg⟩ :=
      wl_a_gen_mf_b_drain_step_gen_stk10_reg v marker tRest S hstk
    have hp4 : cfg₂.stk (4 : Fin 27) = S (4 : Fin 27) :=
      wl_step_preserves_tmark2_of_ne (cfg := ⟨some (163 : Fin 168), v, S⟩)
        (l' := (163 : Fin 168)) rfl hstep
        (by decide) (by decide) (by decide) (by decide)
    obtain ⟨k', c'', horbit', hc''l, hc''stk, hc''₁₀, hc''reg, hc''₄⟩ := ih cfg₂ hc₂l hc₂stk
    have horb1 : wlOrbit 1 ⟨some (163 : Fin 168), v, S⟩ = some cfg₂ := by
      have h1 := wl_orbit_succ hstep 0
      exact Eq.trans h1 (rfl : wlOrbit 0 cfg₂ = some cfg₂)
    refine ⟨1 + k', c'', ?_, hc''l, hc''stk, ?_, ?_, ?_⟩
    have hadd := wl_orbit_add (M := k') horb1
    exact Eq.trans hadd horbit'
    exact Eq.trans hc''₁₀ hc₂₁₀
    exact Eq.trans hc''reg hc₂reg
    exact Eq.trans hc''₄ hp4

/-- **GEN MF_B SCR-emptying (config form), @10 + pos-2 + @4 mirror.** -/
theorem wl_A_gen_mf_b_scr_empty_stk10_reg_tmark2 {cfg : walkPhaseTM.Cfg}
    (h163 : cfg.l = some (163 : Fin 168)) :
    ∃ (k : ℕ) (cfg' : walkPhaseTM.Cfg),
      wlOrbit k cfg = some cfg' ∧ cfg'.l = some (166 : Fin 168) ∧
      cfg'.stk (11 : Fin 27) = [] ∧
      cfg'.stk (10 : Fin 27) = cfg.stk (10 : Fin 27) ∧
      cfg'.var.2.1 = cfg.var.2.1 ∧
      cfg'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) :=
  wl_A_gen_mf_b_scr_empty_stk10_reg_aux_tmark2 (cfg.stk (11 : Fin 27)) cfg h163 rfl

/-- **GEN MT_A PT-drain aux, @10 + pos-2 + @4.** Induction on PT@13. -/
theorem wl_A_gen_mt_a_pt_empty_stk10_reg_aux_tmark2 : ∀ (pt : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (164 : Fin 168) → cfg.stk (13 : Fin 27) = pt →
      ∃ (k : ℕ) (cfg' : walkPhaseTM.Cfg),
        wlOrbit k cfg = some cfg' ∧ cfg'.l = some (165 : Fin 168) ∧
        cfg'.stk (13 : Fin 27) = [] ∧
        cfg'.stk (10 : Fin 27) = cfg.stk (10 : Fin 27) ∧
        cfg'.var.2.1 = cfg.var.2.1 ∧
        cfg'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) := by
  intro pt
  induction pt with
  | nil =>
    intro cfg h164 hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (164 : Fin 168) := by simpa using h164
    subst hl0
    obtain ⟨cfg₂, hstep, hc₂l, hc₂stk, hc₂₁₀, hc₂reg⟩ :=
      wl_a_gen_mt_a_exhaust_gen_stk10_reg v S hstk
    have hp4 : cfg₂.stk (4 : Fin 27) = S (4 : Fin 27) :=
      wl_step_preserves_tmark2_of_ne (cfg := ⟨some (164 : Fin 168), v, S⟩)
        (l' := (164 : Fin 168)) rfl hstep
        (by decide) (by decide) (by decide) (by decide)
    have horb : wlOrbit 1 ⟨some (164 : Fin 168), v, S⟩ = some cfg₂ := by
      have h1 := wl_orbit_succ hstep 0
      exact Eq.trans h1 (rfl : wlOrbit 0 cfg₂ = some cfg₂)
    exact ⟨1, cfg₂, horb, hc₂l, hc₂stk, hc₂₁₀, hc₂reg, hp4⟩
  | cons marker tRest ih =>
    intro cfg h164 hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (164 : Fin 168) := by simpa using h164
    subst hl0
    obtain ⟨cfg₂, hstep, hc₂l, hc₂stk, hc₂₁₀, hc₂reg⟩ :=
      wl_a_gen_mt_a_drain_step_gen_stk10_reg v marker tRest S hstk
    have hp4 : cfg₂.stk (4 : Fin 27) = S (4 : Fin 27) :=
      wl_step_preserves_tmark2_of_ne (cfg := ⟨some (164 : Fin 168), v, S⟩)
        (l' := (164 : Fin 168)) rfl hstep
        (by decide) (by decide) (by decide) (by decide)
    obtain ⟨k', c'', horbit', hc''l, hc''stk, hc''₁₀, hc''reg, hc''₄⟩ := ih cfg₂ hc₂l hc₂stk
    have horb1 : wlOrbit 1 ⟨some (164 : Fin 168), v, S⟩ = some cfg₂ := by
      have h1 := wl_orbit_succ hstep 0
      exact Eq.trans h1 (rfl : wlOrbit 0 cfg₂ = some cfg₂)
    refine ⟨1 + k', c'', ?_, hc''l, hc''stk, ?_, ?_, ?_⟩
    have hadd := wl_orbit_add (M := k') horb1
    exact Eq.trans hadd horbit'
    exact Eq.trans hc''₁₀ hc₂₁₀
    exact Eq.trans hc''reg hc₂reg
    exact Eq.trans hc''₄ hp4

/-- **GEN MT_A PT-emptying (config form), @10 + pos-2 + @4 mirror.** -/
theorem wl_A_gen_mt_a_pt_empty_stk10_reg_tmark2 {cfg : walkPhaseTM.Cfg}
    (h164 : cfg.l = some (164 : Fin 168)) :
    ∃ (k : ℕ) (cfg' : walkPhaseTM.Cfg),
      wlOrbit k cfg = some cfg' ∧ cfg'.l = some (165 : Fin 168) ∧
      cfg'.stk (13 : Fin 27) = [] ∧
      cfg'.stk (10 : Fin 27) = cfg.stk (10 : Fin 27) ∧
      cfg'.var.2.1 = cfg.var.2.1 ∧
      cfg'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) :=
  wl_A_gen_mt_a_pt_empty_stk10_reg_aux_tmark2 (cfg.stk (13 : Fin 27)) cfg h164 rfl

/-- **GEN MT_B SCR-drain aux, @10 + pos-2 + @4.** Induction on SCR@11. -/
theorem wl_A_gen_mt_b_scr_empty_stk10_reg_aux_tmark2 : ∀ (scr : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (165 : Fin 168) → cfg.stk (11 : Fin 27) = scr →
      ∃ (k : ℕ) (cfg' : walkPhaseTM.Cfg),
        wlOrbit k cfg = some cfg' ∧ cfg'.l = some (166 : Fin 168) ∧
        cfg'.stk (11 : Fin 27) = [] ∧
        cfg'.stk (10 : Fin 27) = cfg.stk (10 : Fin 27) ∧
        cfg'.var.2.1 = cfg.var.2.1 ∧
        cfg'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) := by
  intro scr
  induction scr with
  | nil =>
    intro cfg h165 hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (165 : Fin 168) := by simpa using h165
    subst hl0
    obtain ⟨cfg₂, hstep, hc₂l, hc₂stk, hc₂₁₀, hc₂reg⟩ :=
      wl_a_gen_mt_b_exhaust_gen_stk10_reg v S hstk
    have hp4 : cfg₂.stk (4 : Fin 27) = S (4 : Fin 27) :=
      wl_step_preserves_tmark2_of_ne (cfg := ⟨some (165 : Fin 168), v, S⟩)
        (l' := (165 : Fin 168)) rfl hstep
        (by decide) (by decide) (by decide) (by decide)
    have horb : wlOrbit 1 ⟨some (165 : Fin 168), v, S⟩ = some cfg₂ := by
      have h1 := wl_orbit_succ hstep 0
      exact Eq.trans h1 (rfl : wlOrbit 0 cfg₂ = some cfg₂)
    exact ⟨1, cfg₂, horb, hc₂l, hc₂stk, hc₂₁₀, hc₂reg, hp4⟩
  | cons marker tRest ih =>
    intro cfg h165 hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (165 : Fin 168) := by simpa using h165
    subst hl0
    obtain ⟨cfg₂, hstep, hc₂l, hc₂stk, hc₂₁₀, hc₂reg⟩ :=
      wl_a_gen_mt_b_drain_step_gen_stk10_reg v marker tRest S hstk
    have hp4 : cfg₂.stk (4 : Fin 27) = S (4 : Fin 27) :=
      wl_step_preserves_tmark2_of_ne (cfg := ⟨some (165 : Fin 168), v, S⟩)
        (l' := (165 : Fin 168)) rfl hstep
        (by decide) (by decide) (by decide) (by decide)
    obtain ⟨k', c'', horbit', hc''l, hc''stk, hc''₁₀, hc''reg, hc''₄⟩ := ih cfg₂ hc₂l hc₂stk
    have horb1 : wlOrbit 1 ⟨some (165 : Fin 168), v, S⟩ = some cfg₂ := by
      have h1 := wl_orbit_succ hstep 0
      exact Eq.trans h1 (rfl : wlOrbit 0 cfg₂ = some cfg₂)
    refine ⟨1 + k', c'', ?_, hc''l, hc''stk, ?_, ?_, ?_⟩
    have hadd := wl_orbit_add (M := k') horb1
    exact Eq.trans hadd horbit'
    exact Eq.trans hc''₁₀ hc₂₁₀
    exact Eq.trans hc''reg hc₂reg
    exact Eq.trans hc''₄ hp4

/-- **GEN MT_B SCR-emptying (config form), @10 + pos-2 + @4 mirror.** -/
theorem wl_A_gen_mt_b_scr_empty_stk10_reg_tmark2 {cfg : walkPhaseTM.Cfg}
    (h165 : cfg.l = some (165 : Fin 168)) :
    ∃ (k : ℕ) (cfg' : walkPhaseTM.Cfg),
      wlOrbit k cfg = some cfg' ∧ cfg'.l = some (166 : Fin 168) ∧
      cfg'.stk (11 : Fin 27) = [] ∧
      cfg'.stk (10 : Fin 27) = cfg.stk (10 : Fin 27) ∧
      cfg'.var.2.1 = cfg.var.2.1 ∧
      cfg'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) :=
  wl_A_gen_mt_b_scr_empty_stk10_reg_aux_tmark2 (cfg.stk (11 : Fin 27)) cfg h165 rfl

/-- **GEN MF traversal, @10 + pos-2 + @4 mirror.** PF@12 drain → SCR@11 drain → skel step → 61. -/
theorem wl_a_gen_mf_traverse_stk10_reg_tmark2 {cfg : walkPhaseTM.Cfg}
    (h162 : cfg.l = some (162 : Fin 168)) :
    ∃ (k : ℕ) (cfg' : walkPhaseTM.Cfg),
      wlOrbit k cfg = some cfg' ∧ cfg'.l = some (61 : Fin 168) ∧
      cfg'.stk (10 : Fin 27) = cfg.stk (10 : Fin 27) ∧
      cfg'.var.2.1 = cfg.var.2.1 ∧
      cfg'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) := by
  obtain ⟨k₁₂, c₁₆₃, horb₁₂, hl₁₂, _, h10₁₂, hreg₁₂, h4₁₂⟩ :=
    wl_A_gen_mf_a_pf_empty_stk10_reg_tmark2 h162
  obtain ⟨k₁₁, c₁₆₆, horb₁₁, hl₁₁, _, h10₁₁, hreg₁₁, h4₁₁⟩ :=
    wl_A_gen_mf_b_scr_empty_stk10_reg_tmark2 hl₁₂
  -- skel leg with conjuncts: eta-bridge + congrArg transport + orbit-1 packaging
  have hcfg : c₁₆₆ = ⟨some (166 : Fin 168), c₁₆₆.var, c₁₆₆.stk⟩ :=
    Eq.trans (rfl : c₁₆₆ = ⟨c₁₆₆.l, c₁₆₆.var, c₁₆₆.stk⟩)
      (congrArg (fun (l : Option (Fin 168)) => (⟨l, c₁₆₆.var, c₁₆₆.stk⟩ : walkPhaseTM.Cfg)) hl₁₁)
  have hstep := wl_a_gen_skel_step c₁₆₆.var c₁₆₆.stk
  have horbS0 := wl_orbit1_of_step_eq (Eq.trans (congrArg walkPhaseTM.step hcfg) hstep)
  have h_add1 := wl_orbit_add (M := k₁₁ + 1) horb₁₂
  have h_add2 := wl_orbit_add (M := 1) horb₁₁
  have h4skel : (Function.update c₁₆₆.stk (18 : Fin 27)
      (false :: true :: false :: c₁₆₆.stk (18 : Fin 27))) (4 : Fin 27) =
      c₁₆₆.stk (4 : Fin 27) :=
    Function.update_of_ne (show (4 : Fin 27) ≠ (18 : Fin 27) by decide) _ _
  exact ⟨k₁₂ + (k₁₁ + 1),
    ⟨some (61 : Fin 168), c₁₆₆.var,
      Function.update c₁₆₆.stk (18 : Fin 27) (false :: true :: false :: c₁₆₆.stk (18 : Fin 27))⟩,
    Eq.trans h_add1 (Eq.trans h_add2 horbS0), rfl,
    (wl_upd18_stk10_single c₁₆₆.stk
      (false :: true :: false :: c₁₆₆.stk (18 : Fin 27))).trans (h10₁₁.trans h10₁₂),
    hreg₁₁.trans hreg₁₂,
    h4skel.trans (h4₁₁.trans h4₁₂)⟩

/-- **GEN MT traversal, @10 + pos-2 + @4 mirror.** PT@13 drain → SCR@11 drain → skel step → 61. -/
theorem wl_a_gen_mt_traverse_stk10_reg_tmark2 {cfg : walkPhaseTM.Cfg}
    (h164 : cfg.l = some (164 : Fin 168)) :
    ∃ (k : ℕ) (cfg' : walkPhaseTM.Cfg),
      wlOrbit k cfg = some cfg' ∧ cfg'.l = some (61 : Fin 168) ∧
      cfg'.stk (10 : Fin 27) = cfg.stk (10 : Fin 27) ∧
      cfg'.var.2.1 = cfg.var.2.1 ∧
      cfg'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) := by
  obtain ⟨k₁₃, c₁₆₅, horb₁₃, hl₁₃, _, h10₁₃, hreg₁₃, h4₁₃⟩ :=
    wl_A_gen_mt_a_pt_empty_stk10_reg_tmark2 h164
  obtain ⟨k₁₁, c₁₆₆, horb₁₁, hl₁₁, _, h10₁₁, hreg₁₁, h4₁₁⟩ :=
    wl_A_gen_mt_b_scr_empty_stk10_reg_tmark2 hl₁₃
  have hcfg : c₁₆₆ = ⟨some (166 : Fin 168), c₁₆₆.var, c₁₆₆.stk⟩ :=
    Eq.trans (rfl : c₁₆₆ = ⟨c₁₆₆.l, c₁₆₆.var, c₁₆₆.stk⟩)
      (congrArg (fun (l : Option (Fin 168)) => (⟨l, c₁₆₆.var, c₁₆₆.stk⟩ : walkPhaseTM.Cfg)) hl₁₁)
  have hstep := wl_a_gen_skel_step c₁₆₆.var c₁₆₆.stk
  have horbS0 := wl_orbit1_of_step_eq (Eq.trans (congrArg walkPhaseTM.step hcfg) hstep)
  have h_add1 := wl_orbit_add (M := k₁₁ + 1) horb₁₃
  have h_add2 := wl_orbit_add (M := 1) horb₁₁
  have h4skel : (Function.update c₁₆₆.stk (18 : Fin 27)
      (false :: true :: false :: c₁₆₆.stk (18 : Fin 27))) (4 : Fin 27) =
      c₁₆₆.stk (4 : Fin 27) :=
    Function.update_of_ne (show (4 : Fin 27) ≠ (18 : Fin 27) by decide) _ _
  exact ⟨k₁₃ + (k₁₁ + 1),
    ⟨some (61 : Fin 168), c₁₆₆.var,
      Function.update c₁₆₆.stk (18 : Fin 27) (false :: true :: false :: c₁₆₆.stk (18 : Fin 27))⟩,
    Eq.trans h_add1 (Eq.trans h_add2 horbS0), rfl,
    (wl_upd18_stk10_single c₁₆₆.stk
      (false :: true :: false :: c₁₆₆.stk (18 : Fin 27))).trans (h10₁₁.trans h10₁₃),
    hreg₁₁.trans hreg₁₃,
    h4skel.trans (h4₁₁.trans h4₁₃)⟩

-- ================= Stage 3: FUSED cluster + NEWCTR SumC, @4 =================

/-- **RETAIN routing (62 → 63), slot-10 neutral + slot-4 preserved.** -/
theorem wl_a_retain_routes_compute_stk10_reg_tmark2 (v : CCReg) (S : Fin 27 → List Bool) :
    ∃ (reg' : CCReg) (stk' : Fin 27 → List Bool),
      walkPhaseTM.step ⟨some (62 : Fin 168), v, S⟩ =
        some ⟨some (63 : Fin 168), reg', stk'⟩ ∧
      wlDepletionL stk' = wlDepletionL S ∧ stk' (10 : Fin 27) = S (10 : Fin 27) ∧
      stk' (4 : Fin 27) = S (4 : Fin 27) := by
  obtain ⟨reg', stk', hstep, hdep⟩ := wl_a_retain_routes_compute v S
  refine ⟨reg', stk', hstep, hdep, ?_, ?_⟩
  · have ht : touches10 (walkPhaseTM.m (62 : Fin 168)) = false := by decide
    have hred : walkPhaseTM.step ⟨some (62 : Fin 168), v, S⟩ =
        some (stepAux (walkPhaseTM.m (62 : Fin 168)) v S) := rfl
    have hEq : (⟨some (63 : Fin 168), reg', stk'⟩ : walkPhaseTM.Cfg) =
        stepAux (walkPhaseTM.m (62 : Fin 168)) v S :=
      Option.some.inj (Eq.trans hstep.symm hred)
    have hst : stk' = (stepAux (walkPhaseTM.m (62 : Fin 168)) v S).stk :=
      congrArg (fun (c : walkPhaseTM.Cfg) => c.stk) hEq
    rw [hst]
    exact stepAux_stk_10 _ v S ht
  · have ht4 : touches4 (walkPhaseTM.m (62 : Fin 168)) = false :=
      m_touches_4_false (62 : Fin 168) (by decide) (by decide) (by decide) (by decide)
    have hred : walkPhaseTM.step ⟨some (62 : Fin 168), v, S⟩ =
        some (stepAux (walkPhaseTM.m (62 : Fin 168)) v S) := rfl
    have hEq : (⟨some (63 : Fin 168), reg', stk'⟩ : walkPhaseTM.Cfg) =
        stepAux (walkPhaseTM.m (62 : Fin 168)) v S :=
      Option.some.inj (Eq.trans hstep.symm hred)
    have hst : stk' = (stepAux (walkPhaseTM.m (62 : Fin 168)) v S).stk :=
      congrArg (fun (c : walkPhaseTM.Cfg) => c.stk) hEq
    rw [hst]
    exact stepAux_stk4_preserved _ v S ht4

/-- **COMPUTE routing (63 → 61), slot-10 neutral + slot-4 preserved.** -/
theorem wl_a_compute_routes_fused_stk10_reg_tmark2 (v : CCReg) (S : Fin 27 → List Bool) :
    ∃ (reg' : CCReg) (stk' : Fin 27 → List Bool),
      walkPhaseTM.step ⟨some (63 : Fin 168), v, S⟩ =
        some ⟨some (61 : Fin 168), reg', stk'⟩ ∧
      wlDepletionL stk' = wlDepletionL S ∧ stk' (10 : Fin 27) = S (10 : Fin 27) ∧
      stk' (4 : Fin 27) = S (4 : Fin 27) := by
  obtain ⟨reg', stk', hstep, hdep⟩ := wl_a_compute_routes_fused v S
  refine ⟨reg', stk', hstep, hdep, ?_, ?_⟩
  · have ht : touches10 (walkPhaseTM.m (63 : Fin 168)) = false := by decide
    have hred : walkPhaseTM.step ⟨some (63 : Fin 168), v, S⟩ =
        some (stepAux (walkPhaseTM.m (63 : Fin 168)) v S) := rfl
    have hEq : (⟨some (61 : Fin 168), reg', stk'⟩ : walkPhaseTM.Cfg) =
        stepAux (walkPhaseTM.m (63 : Fin 168)) v S :=
      Option.some.inj (Eq.trans hstep.symm hred)
    have hst : stk' = (stepAux (walkPhaseTM.m (63 : Fin 168)) v S).stk :=
      congrArg (fun (c : walkPhaseTM.Cfg) => c.stk) hEq
    rw [hst]
    exact stepAux_stk_10 _ v S ht
  · have ht4 : touches4 (walkPhaseTM.m (63 : Fin 168)) = false :=
      m_touches_4_false (63 : Fin 168) (by decide) (by decide) (by decide) (by decide)
    have hred : walkPhaseTM.step ⟨some (63 : Fin 168), v, S⟩ =
        some (stepAux (walkPhaseTM.m (63 : Fin 168)) v S) := rfl
    have hEq : (⟨some (61 : Fin 168), reg', stk'⟩ : walkPhaseTM.Cfg) =
        stepAux (walkPhaseTM.m (63 : Fin 168)) v S :=
      Option.some.inj (Eq.trans hstep.symm hred)
    have hst : stk' = (stepAux (walkPhaseTM.m (63 : Fin 168)) v S).stk :=
      congrArg (fun (c : walkPhaseTM.Cfg) => c.stk) hEq
    rw [hst]
    exact stepAux_stk4_preserved _ v S ht4

/-- **FUSED continuation helper, @10 + pos-2 cleared + @4 carried.** One self-loop iteration
(61 → 62 → 63 → 61, depletion strictly decreases) then the IH at the smaller level. -/
theorem wl_a_fused_cont_reaches_fin_reg10_tmark2
    {d : ℕ}
    (ih : ∀ (m : ℕ), m < d → ∀ (v' : CCReg) (S' : Fin 27 → List Bool),
      wlDepletionL S' < m →
      ∃ N c', wlOrbit N ⟨some (61 : Fin 168), v', S'⟩ = some c' ∧
        c'.l = some (64 : Fin 168) ∧ c'.var.2.1 = none ∧
        c'.stk (10 : Fin 27) = S' (10 : Fin 27) ∧
        c'.stk (4 : Fin 27) = S' (4 : Fin 27))
    {v : CCReg} {stk_cur stk_e : Fin 27 → List Bool} {reg_e : CCReg}
    (hstep : walkPhaseTM.step ⟨some (61 : Fin 168), v, stk_cur⟩ =
      some ⟨some (62 : Fin 168), reg_e, stk_e⟩)
    (hdep : wlDepletionL stk_cur < d)
    (hdec : wlDepletionL stk_e < wlDepletionL stk_cur) :
    ∃ N c', wlOrbit N ⟨some (61 : Fin 168), v, stk_cur⟩ = some c' ∧
      c'.l = some (64 : Fin 168) ∧ c'.var.2.1 = none ∧
      c'.stk (10 : Fin 27) = stk_cur (10 : Fin 27) ∧
      c'.stk (4 : Fin 27) = stk_cur (4 : Fin 27) := by
  obtain ⟨reg₂, stk₂, hr₁, hdep₁, h10₁, h4₁⟩ :=
    wl_a_retain_routes_compute_stk10_reg_tmark2 reg_e stk_e
  obtain ⟨reg₃, stk₃, hr₂, hdep₂, h10₂, h4₂⟩ :=
    wl_a_compute_routes_fused_stk10_reg_tmark2 reg₂ stk₂
  have hlt : wlDepletionL stk₃ < wlDepletionL stk_cur := by
    rw [hdep₂, hdep₁]
    exact hdec
  obtain ⟨N, c'', horb, hl'', hreg, h10ih, h4ih⟩ :=
    ih (wlDepletionL stk_cur) hdep reg₃ stk₃ hlt
  -- @10 chain: stk_e 10 = stk_cur 10 via determinism at label 61 (no @10 touch)
  have ht61 : touches10 (walkPhaseTM.m (61 : Fin 168)) = false := by decide
  have hred61 : walkPhaseTM.step ⟨some (61 : Fin 168), v, stk_cur⟩ =
      some (stepAux (walkPhaseTM.m (61 : Fin 168)) v stk_cur) := rfl
  have hEq61 : (⟨some (62 : Fin 168), reg_e, stk_e⟩ : walkPhaseTM.Cfg) =
      stepAux (walkPhaseTM.m (61 : Fin 168)) v stk_cur :=
    Option.some.inj (Eq.trans hstep.symm hred61)
  have hst61 : stk_e = (stepAux (walkPhaseTM.m (61 : Fin 168)) v stk_cur).stk :=
    congrArg (fun (c : walkPhaseTM.Cfg) => c.stk) hEq61
  have h10e : stk_e (10 : Fin 27) = stk_cur (10 : Fin 27) := by
    rw [hst61]
    exact stepAux_stk_10 _ v stk_cur ht61
  -- @4 chain: same reduction, slot-4 preservation at label 61
  have ht61_4 : touches4 (walkPhaseTM.m (61 : Fin 168)) = false :=
    m_touches_4_false (61 : Fin 168) (by decide) (by decide) (by decide) (by decide)
  have h4e : stk_e (4 : Fin 27) = stk_cur (4 : Fin 27) := by
    rw [hst61]
    exact stepAux_stk4_preserved _ v stk_cur ht61_4
  have h10chain : c''.stk (10 : Fin 27) = stk_cur (10 : Fin 27) := by
    rw [h10ih, h10₂, h10₁, h10e]
  have h4chain : c''.stk (4 : Fin 27) = stk_cur (4 : Fin 27) := by
    rw [h4ih, h4₂, h4₁, h4e]
  have A := wl_orbit1_of_step_eq hstep
  have B := wl_orbit1_of_step_eq hr₁
  have C := wl_orbit1_of_step_eq hr₂
  have e₁ := wl_orbit_add (M := 2 + N) A
  rw [show (1 : ℕ) + (2 + N) = 3 + N by omega] at e₁
  have e₂ := wl_orbit_add (M := 1 + N) B
  rw [show (1 : ℕ) + (1 + N) = 2 + N by omega] at e₂
  have e₃ := wl_orbit_add (M := N) C
  exact ⟨3 + N, c'', e₁.trans (e₂.trans (e₃.trans horb)), hl'', hreg, h10chain, h4chain⟩

/-- **FUSED-loop register+fuel+@4 twin (region A).** From any FUSED(61) config, some orbit
reaches FIN(64) with pos-2 cleared to `none`, @10 preserved, AND TMARK2@4 preserved. -/
theorem wl_a_fused_reaches_fin_reg10_tmark2 {cfg : walkPhaseTM.Cfg}
    (h41 : cfg.l = some (61 : Fin 168)) :
    ∃ N c', wlOrbit N cfg = some c' ∧ c'.l = some (64 : Fin 168) ∧
      c'.var.2.1 = none ∧ c'.stk (10 : Fin 27) = cfg.stk (10 : Fin 27) ∧
      c'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (61 : Fin 168) := by simpa using h41
  subst hl0
  have key : ∀ (d : ℕ), ∀ (v' : CCReg) (S' : Fin 27 → List Bool), wlDepletionL S' < d →
      ∃ N c', wlOrbit N ⟨some (61 : Fin 168), v', S'⟩ = some c' ∧
        c'.l = some (64 : Fin 168) ∧ c'.var.2.1 = none ∧
        c'.stk (10 : Fin 27) = S' (10 : Fin 27) ∧
        c'.stk (4 : Fin 27) = S' (4 : Fin 27) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro v' S' hdep
      have hshape : S' = wlFusedStk (S' (17 : Fin 27)) (S' (16 : Fin 27)) (S' (14 : Fin 27)) S' := by
        funext k
        by_cases h17 : k = (17 : Fin 27)
        · subst h17; simp [wlFusedStk]
        · by_cases h16 : k = (16 : Fin 27)
          · subst h16; simp [wlFusedStk, h17]
          · by_cases h14 : k = (14 : Fin 27)
            · subst h14; simp [wlFusedStk, h17, h16]
            · simp [wlFusedStk, h17, h16, h14]
      rw [hshape] at hdep ⊢
      generalize ha17 : S' (17 : Fin 27) = A17
      generalize ha16 : S' (16 : Fin 27) = A16
      generalize ha14 : S' (14 : Fin 27) = A14
      rw [ha17, ha16, ha14] at hdep
      rcases A17 with _ | ⟨x, a⟩ <;> rcases A16 with _ | ⟨y, b⟩ <;> rcases A14 with _ | ⟨z, c⟩
      · -- (nil, nil, nil): all-none exit — explicit FIN(64) successor; @10/@4 untouched by wlFusedStk
        exact ⟨1, _, wl_orbit1_of_step_eq (wl_a_fused_allnone v' S'), rfl, rfl,
          by simp [wlFusedStk] <;> rfl, by simp [wlFusedStk] <;> rfl⟩
      · exact wl_a_fused_cont_reaches_fin_reg10_tmark2 ih (wl_a_fused_str_only v' z c S') hdep
          (by simp [wlDepletionL_fusedStk] <;> omega)
      · exact wl_a_fused_cont_reaches_fin_reg10_tmark2 ih (wl_a_fused_const_only v' y b S') hdep
          (by simp [wlDepletionL_fusedStk] <;> omega)
      · exact wl_a_fused_cont_reaches_fin_reg10_tmark2 ih (wl_a_fused_const_str v' y z b c S') hdep
          (by simp [wlDepletionL_fusedStk] <;> omega)
      · exact wl_a_fused_cont_reaches_fin_reg10_tmark2 ih (wl_a_fused_passthrough_ctr v' x a S') hdep
          (by simp [wlDepletionL_fusedStk] <;> omega)
      · exact wl_a_fused_cont_reaches_fin_reg10_tmark2 ih (wl_a_fused_ctr_str v' x z a c S') hdep
          (by simp [wlDepletionL_fusedStk] <;> omega)
      · exact wl_a_fused_cont_reaches_fin_reg10_tmark2 ih (wl_a_fused_ctr_const v' x y a b S') hdep
          (by simp [wlDepletionL_fusedStk] <;> omega)
      · exact wl_a_fused_cont_reaches_fin_reg10_tmark2 ih (wl_a_fused_some v' x y z a b c S') hdep
          (by simp [wlDepletionL_fusedStk] <;> omega)
  exact key (wlDepletionL S + 1) v S (Nat.lt_succ_self _)

/-- **NEWCTR SumC-drain aux, @10 + pos-2 + @4.** Induction on SumC@21. -/
theorem wl_A_newctr_sumc_empty_stk10_reg_aux_tmark2 : ∀ (sc : List Bool),
    ∀ (o : List Bool) (S : Fin 27 → List Bool) (cfg : walkPhaseTM.Cfg),
      cfg.l = some (68 : Fin 168) → cfg.stk = wlNCStk sc o S →
      ∃ (k : ℕ) (cfg' : walkPhaseTM.Cfg),
        wlOrbit k cfg = some cfg' ∧ cfg'.l = some (69 : Fin 168) ∧
        cfg'.stk (10 : Fin 27) = cfg.stk (10 : Fin 27) ∧
        cfg'.var.2.1 = cfg.var.2.1 ∧
        cfg'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) := by
  intro sc
  induction sc with
  | nil =>
    intro o S cfg h68 hstk
    rcases cfg with ⟨l0, v, S'⟩
    have hS' : S' = wlNCStk [] o S := by simpa using hstk
    subst hS'
    have hl0 : l0 = some (68 : Fin 168) := by simpa using h68
    subst hl0
    have horb := wl_orbit1_of_step_eq (wl_a_newctr_none v o S)
    exact ⟨1, _, horb, rfl, rfl, rfl, rfl⟩
  | cons b rest ih =>
    intro o S cfg h68 hstk
    rcases cfg with ⟨l0, v, S'⟩
    have hS' : S' = wlNCStk (b :: rest) o S := by simpa using hstk
    subst hS'
    have hl0 : l0 = some (68 : Fin 168) := by simpa using h68
    subst hl0
    have horb1 := wl_orbit1_of_step_eq (wl_a_newctr_some v b rest o S)
    obtain ⟨k', c'', horbit', hl'', h10, hreg, h4⟩ :=
      ih (b :: o) S ⟨some (68 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlNCStk rest (b :: o) S⟩ rfl rfl
    have hadd := wl_orbit_add (M := k') horb1
    refine ⟨1 + k', _, Eq.trans hadd horbit', hl'', ?_, ?_, ?_⟩
    · exact h10
    · exact hreg
    · -- @4: IH conjunct; slot 4 is shape-independent of the SumC head (as @10 was)
      exact h4

/-- **NEWCTR SumC-drain headline, @10 + pos-2 + @4 mirror.** -/
theorem wl_A_newctr_sumc_empty_stk10_reg_tmark2 {cfg : walkPhaseTM.Cfg}
    (h68 : cfg.l = some (68 : Fin 168)) :
    ∃ (k : ℕ) (cfg' : walkPhaseTM.Cfg),
      wlOrbit k cfg = some cfg' ∧ cfg'.l = some (69 : Fin 168) ∧
      cfg'.stk (10 : Fin 27) = cfg.stk (10 : Fin 27) ∧
      cfg'.var.2.1 = cfg.var.2.1 ∧
      cfg'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) :=
  wl_A_newctr_sumc_empty_stk10_reg_aux_tmark2 (cfg.stk (21 : Fin 27)) (cfg.stk (17 : Fin 27))
    cfg.stk cfg h68 (wl_mirror_NCStk cfg.stk)

-- ================= Stage 4: E-chain drains + chain mirror, @4 =================

/-- **E3 lenS-drain aux, @10 + pos-2 + @4.** Induction on lenS@23. -/
theorem wl_A_e3_lenS_empty_stk10_reg_aux_tmark2 : ∀ (lenS : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (71 : Fin 168) → cfg.stk (23 : Fin 27) = lenS →
      ∃ (k : ℕ) (cfg' : walkPhaseTM.Cfg),
        wlOrbit k cfg = some cfg' ∧ cfg'.l = some (72 : Fin 168) ∧
        cfg'.stk (23 : Fin 27) = [] ∧
        cfg'.stk (10 : Fin 27) = cfg.stk (10 : Fin 27) ∧
        cfg'.var.2.1 = cfg.var.2.1 ∧
        cfg'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) := by
  intro lenS
  induction lenS with
  | nil =>
    intro cfg h71 hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (71 : Fin 168) := by simpa using h71
    subst hl0
    obtain ⟨cfg₂, hstep, hc₂l, hc₂stk, hc₂10, hc₂reg⟩ := wl_a_e3_exhaust_gen_stk10_reg v S hstk
    have hp4 : cfg₂.stk (4 : Fin 27) = S (4 : Fin 27) :=
      wl_step_preserves_tmark2_of_ne (cfg := ⟨some (71 : Fin 168), v, S⟩)
        (l' := (71 : Fin 168)) rfl hstep (by decide) (by decide) (by decide) (by decide)
    have horb : wlOrbit 1 ⟨some (71 : Fin 168), v, S⟩ = some cfg₂ := by
      have h1 := wl_orbit_succ hstep 0
      exact Eq.trans h1 (rfl : wlOrbit 0 cfg₂ = some cfg₂)
    exact ⟨1, cfg₂, horb, hc₂l, hc₂stk, hc₂10, hc₂reg, hp4⟩
  | cons marker tRest ih =>
    intro cfg h71 hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (71 : Fin 168) := by simpa using h71
    subst hl0
    obtain ⟨cfg₂, hstep, hc₂l, hc₂stk, hc₂10, hc₂reg⟩ :=
      wl_a_e3_drain_step_gen_stk10_reg v marker tRest S hstk
    have hp4 : cfg₂.stk (4 : Fin 27) = S (4 : Fin 27) :=
      wl_step_preserves_tmark2_of_ne (cfg := ⟨some (71 : Fin 168), v, S⟩)
        (l' := (71 : Fin 168)) rfl hstep (by decide) (by decide) (by decide) (by decide)
    obtain ⟨k', c'', horbit', hc''l, hc''stk, hc''10, hc''reg, hc''₄⟩ := ih cfg₂ hc₂l hc₂stk
    have horb1 : wlOrbit 1 ⟨some (71 : Fin 168), v, S⟩ = some cfg₂ := by
      have h1 := wl_orbit_succ hstep 0
      exact Eq.trans h1 (rfl : wlOrbit 0 cfg₂ = some cfg₂)
    refine ⟨1 + k', c'', ?_, hc''l, hc''stk, ?_, ?_, ?_⟩
    · have hadd := wl_orbit_add (M := k') horb1
      exact Eq.trans hadd horbit'
    · exact hc''10.trans hc₂10
    · exact hc''reg.trans hc₂reg
    · exact hc''₄.trans hp4

/-- **E3 lenS-drain headline, @10 + pos-2 + @4 mirror.** -/
theorem wl_A_e3_lenS_empty_stk10_reg_tmark2 {cfg : walkPhaseTM.Cfg} (h71 : cfg.l = some (71 : Fin 168)) :
    ∃ (k : ℕ) (cfg' : walkPhaseTM.Cfg),
      wlOrbit k cfg = some cfg' ∧ cfg'.l = some (72 : Fin 168) ∧
      cfg'.stk (23 : Fin 27) = [] ∧
      cfg'.stk (10 : Fin 27) = cfg.stk (10 : Fin 27) ∧
      cfg'.var.2.1 = cfg.var.2.1 ∧
      cfg'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) :=
  wl_A_e3_lenS_empty_stk10_reg_aux_tmark2 (cfg.stk (23 : Fin 27)) cfg h71 rfl

/-- **E5 sumS-drain aux, @10 + pos-2 + @4.** Induction on sumS@20. -/
theorem wl_A_e5_sumS_empty_stk10_reg_aux_tmark2 : ∀ (sumS : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (73 : Fin 168) → cfg.stk (20 : Fin 27) = sumS →
      ∃ (k : ℕ) (cfg' : walkPhaseTM.Cfg),
        wlOrbit k cfg = some cfg' ∧ cfg'.l = some (74 : Fin 168) ∧
        cfg'.stk (20 : Fin 27) = [] ∧
        cfg'.stk (10 : Fin 27) = cfg.stk (10 : Fin 27) ∧
        cfg'.var.2.1 = cfg.var.2.1 ∧
        cfg'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) := by
  intro sumS
  induction sumS with
  | nil =>
    intro cfg h73 hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (73 : Fin 168) := by simpa using h73
    subst hl0
    obtain ⟨cfg₂, hstep, hc₂l, hc₂stk, hc₂10, hc₂reg⟩ := wl_a_e5_exhaust_gen_stk10_reg v S hstk
    have hp4 : cfg₂.stk (4 : Fin 27) = S (4 : Fin 27) :=
      wl_step_preserves_tmark2_of_ne (cfg := ⟨some (73 : Fin 168), v, S⟩)
        (l' := (73 : Fin 168)) rfl hstep (by decide) (by decide) (by decide) (by decide)
    have horb : wlOrbit 1 ⟨some (73 : Fin 168), v, S⟩ = some cfg₂ := by
      have h1 := wl_orbit_succ hstep 0
      exact Eq.trans h1 (rfl : wlOrbit 0 cfg₂ = some cfg₂)
    exact ⟨1, cfg₂, horb, hc₂l, hc₂stk, hc₂10, hc₂reg, hp4⟩
  | cons marker tRest ih =>
    intro cfg h73 hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (73 : Fin 168) := by simpa using h73
    subst hl0
    obtain ⟨cfg₂, hstep, hc₂l, hc₂stk, hc₂10, hc₂reg⟩ :=
      wl_a_e5_drain_step_gen_stk10_reg v marker tRest S hstk
    have hp4 : cfg₂.stk (4 : Fin 27) = S (4 : Fin 27) :=
      wl_step_preserves_tmark2_of_ne (cfg := ⟨some (73 : Fin 168), v, S⟩)
        (l' := (73 : Fin 168)) rfl hstep (by decide) (by decide) (by decide) (by decide)
    obtain ⟨k', c'', horbit', hc''l, hc''stk, hc''10, hc''reg, hc''₄⟩ := ih cfg₂ hc₂l hc₂stk
    have horb1 : wlOrbit 1 ⟨some (73 : Fin 168), v, S⟩ = some cfg₂ := by
      have h1 := wl_orbit_succ hstep 0
      exact Eq.trans h1 (rfl : wlOrbit 0 cfg₂ = some cfg₂)
    refine ⟨1 + k', c'', ?_, hc''l, hc''stk, ?_, ?_, ?_⟩
    · have hadd := wl_orbit_add (M := k') horb1
      exact Eq.trans hadd horbit'
    · exact hc''10.trans hc₂10
    · exact hc''reg.trans hc₂reg
    · exact hc''₄.trans hp4

/-- **E5 sumS-drain headline, @10 + pos-2 + @4 mirror.** -/
theorem wl_A_e5_sumS_empty_stk10_reg_tmark2 {cfg : walkPhaseTM.Cfg} (h73 : cfg.l = some (73 : Fin 168)) :
    ∃ (k : ℕ) (cfg' : walkPhaseTM.Cfg),
      wlOrbit k cfg = some cfg' ∧ cfg'.l = some (74 : Fin 168) ∧
      cfg'.stk (20 : Fin 27) = [] ∧
      cfg'.stk (10 : Fin 27) = cfg.stk (10 : Fin 27) ∧
      cfg'.var.2.1 = cfg.var.2.1 ∧
      cfg'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) :=
  wl_A_e5_sumS_empty_stk10_reg_aux_tmark2 (cfg.stk (20 : Fin 27)) cfg h73 rfl

/-- **E8 lenH-drain aux, @10 + pos-2 + @4.** Induction on lenH@22. -/
theorem wl_A_e8_lenH_empty_stk10_reg_aux_tmark2 : ∀ (lenH : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (76 : Fin 168) → cfg.stk (22 : Fin 27) = lenH →
      ∃ (k : ℕ) (cfg' : walkPhaseTM.Cfg),
        wlOrbit k cfg = some cfg' ∧ cfg'.l = some (77 : Fin 168) ∧
        cfg'.stk (22 : Fin 27) = [] ∧
        cfg'.stk (10 : Fin 27) = cfg.stk (10 : Fin 27) ∧
        cfg'.var.2.1 = cfg.var.2.1 ∧
        cfg'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) := by
  intro lenH
  induction lenH with
  | nil =>
    intro cfg h76 hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (76 : Fin 168) := by simpa using h76
    subst hl0
    obtain ⟨cfg₂, hstep, hc₂l, hc₂stk, hc₂10, hc₂reg⟩ := wl_a_e8_exhaust_gen_stk10_reg v S hstk
    have hp4 : cfg₂.stk (4 : Fin 27) = S (4 : Fin 27) :=
      wl_step_preserves_tmark2_of_ne (cfg := ⟨some (76 : Fin 168), v, S⟩)
        (l' := (76 : Fin 168)) rfl hstep (by decide) (by decide) (by decide) (by decide)
    have horb : wlOrbit 1 ⟨some (76 : Fin 168), v, S⟩ = some cfg₂ := by
      have h1 := wl_orbit_succ hstep 0
      exact Eq.trans h1 (rfl : wlOrbit 0 cfg₂ = some cfg₂)
    exact ⟨1, cfg₂, horb, hc₂l, hc₂stk, hc₂10, hc₂reg, hp4⟩
  | cons marker tRest ih =>
    intro cfg h76 hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (76 : Fin 168) := by simpa using h76
    subst hl0
    obtain ⟨cfg₂, hstep, hc₂l, hc₂stk, hc₂10, hc₂reg⟩ :=
      wl_a_e8_drain_step_gen_stk10_reg v marker tRest S hstk
    have hp4 : cfg₂.stk (4 : Fin 27) = S (4 : Fin 27) :=
      wl_step_preserves_tmark2_of_ne (cfg := ⟨some (76 : Fin 168), v, S⟩)
        (l' := (76 : Fin 168)) rfl hstep (by decide) (by decide) (by decide) (by decide)
    obtain ⟨k', c'', horbit', hc''l, hc''stk, hc''10, hc''reg, hc''₄⟩ := ih cfg₂ hc₂l hc₂stk
    have horb1 : wlOrbit 1 ⟨some (76 : Fin 168), v, S⟩ = some cfg₂ := by
      have h1 := wl_orbit_succ hstep 0
      exact Eq.trans h1 (rfl : wlOrbit 0 cfg₂ = some cfg₂)
    refine ⟨1 + k', c'', ?_, hc''l, hc''stk, ?_, ?_, ?_⟩
    · have hadd := wl_orbit_add (M := k') horb1
      exact Eq.trans hadd horbit'
    · exact hc''10.trans hc₂10
    · exact hc''reg.trans hc₂reg
    · exact hc''₄.trans hp4

/-- **E8 lenH-drain headline, @10 + pos-2 + @4 mirror.** -/
theorem wl_A_e8_lenH_empty_stk10_reg_tmark2 {cfg : walkPhaseTM.Cfg} (h76 : cfg.l = some (76 : Fin 168)) :
    ∃ (k : ℕ) (cfg' : walkPhaseTM.Cfg),
      wlOrbit k cfg = some cfg' ∧ cfg'.l = some (77 : Fin 168) ∧
      cfg'.stk (22 : Fin 27) = [] ∧
      cfg'.stk (10 : Fin 27) = cfg.stk (10 : Fin 27) ∧
      cfg'.var.2.1 = cfg.var.2.1 ∧
      cfg'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) :=
  wl_A_e8_lenH_empty_stk10_reg_aux_tmark2 (cfg.stk (22 : Fin 27)) cfg h76 rfl

/-- **E10 head-drain aux, @10 + pos-2 + @4.** Induction on head@19. -/
theorem wl_A_e10_head_empty_stk10_reg_aux_tmark2 : ∀ (head : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (78 : Fin 168) → cfg.stk (19 : Fin 27) = head →
      ∃ (k : ℕ) (cfg' : walkPhaseTM.Cfg),
        wlOrbit k cfg = some cfg' ∧ cfg'.l = some (116 : Fin 168) ∧
        cfg'.stk (19 : Fin 27) = [] ∧
        cfg'.stk (10 : Fin 27) = cfg.stk (10 : Fin 27) ∧
        cfg'.var.2.1 = cfg.var.2.1 ∧
        cfg'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) := by
  intro head
  induction head with
  | nil =>
    intro cfg h78 hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (78 : Fin 168) := by simpa using h78
    subst hl0
    obtain ⟨cfg₂, hstep, hc₂l, hc₂stk, hc₂10, hc₂reg⟩ := wl_a_e10_exhaust_gen_stk10_reg v S hstk
    have hp4 : cfg₂.stk (4 : Fin 27) = S (4 : Fin 27) :=
      wl_step_preserves_tmark2_of_ne (cfg := ⟨some (78 : Fin 168), v, S⟩)
        (l' := (78 : Fin 168)) rfl hstep (by decide) (by decide) (by decide) (by decide)
    have horb : wlOrbit 1 ⟨some (78 : Fin 168), v, S⟩ = some cfg₂ := by
      have h1 := wl_orbit_succ hstep 0
      exact Eq.trans h1 (rfl : wlOrbit 0 cfg₂ = some cfg₂)
    exact ⟨1, cfg₂, horb, hc₂l, hc₂stk, hc₂10, hc₂reg, hp4⟩
  | cons marker tRest ih =>
    intro cfg h78 hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (78 : Fin 168) := by simpa using h78
    subst hl0
    obtain ⟨cfg₂, hstep, hc₂l, hc₂stk, hc₂10, hc₂reg⟩ :=
      wl_a_e10_drain_step_gen_stk10_reg v marker tRest S hstk
    have hp4 : cfg₂.stk (4 : Fin 27) = S (4 : Fin 27) :=
      wl_step_preserves_tmark2_of_ne (cfg := ⟨some (78 : Fin 168), v, S⟩)
        (l' := (78 : Fin 168)) rfl hstep (by decide) (by decide) (by decide) (by decide)
    obtain ⟨k', c'', horbit', hc''l, hc''stk, hc''10, hc''reg, hc''₄⟩ := ih cfg₂ hc₂l hc₂stk
    have horb1 : wlOrbit 1 ⟨some (78 : Fin 168), v, S⟩ = some cfg₂ := by
      have h1 := wl_orbit_succ hstep 0
      exact Eq.trans h1 (rfl : wlOrbit 0 cfg₂ = some cfg₂)
    refine ⟨1 + k', c'', ?_, hc''l, hc''stk, ?_, ?_, ?_⟩
    · have hadd := wl_orbit_add (M := k') horb1
      exact Eq.trans hadd horbit'
    · exact hc''10.trans hc₂10
    · exact hc''reg.trans hc₂reg
    · exact hc''₄.trans hp4

/-- **E10 head-drain headline, @10 + pos-2 + @4 mirror.** -/
theorem wl_A_e10_head_empty_stk10_reg_tmark2 {cfg : walkPhaseTM.Cfg} (h78 : cfg.l = some (78 : Fin 168)) :
    ∃ (k : ℕ) (cfg' : walkPhaseTM.Cfg),
      wlOrbit k cfg = some cfg' ∧ cfg'.l = some (116 : Fin 168) ∧
      cfg'.stk (19 : Fin 27) = [] ∧
      cfg'.stk (10 : Fin 27) = cfg.stk (10 : Fin 27) ∧
      cfg'.var.2.1 = cfg.var.2.1 ∧
      cfg'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) :=
  wl_A_e10_head_empty_stk10_reg_aux_tmark2 (cfg.stk (19 : Fin 27)) cfg h78 rfl

/-- **E-chain 69 → MAT_SEL(116), @10 + pos-2 + @4 mirror.** Full segment composition
(e1/e2 explicit, e3/e5/e8/e10 drains, e4/e6/e7/e9 explicit) with TMARK2@4 carried at
every waypoint: explicit segments preserve @4 (non-writer labels 69–78), slot-18 updates
bridge via `update_of_ne`, drains carry @4 through their mirrors. -/
theorem wl_a_e_chain_reaches_mat_sel_stk10_reg_tmark2 {cfg : walkPhaseTM.Cfg}
    (h69 : cfg.l = some (69 : Fin 168)) :
    ∃ (k : ℕ) (cfg' : walkPhaseTM.Cfg),
      wlOrbit k cfg = some cfg' ∧ cfg'.l = some (116 : Fin 168) ∧
      cfg'.stk (10 : Fin 27) = cfg.stk (10 : Fin 27) ∧
      cfg'.var.2.1 = cfg.var.2.1 ∧
      cfg'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) := by
  -- Concrete shape of cfg via structure eta + the label equality h69 (A-4d repair pattern)
  have hcfg : cfg = ⟨some (69 : Fin 168), cfg.var, cfg.stk⟩ :=
    Eq.trans (rfl : cfg = ⟨cfg.l, cfg.var, cfg.stk⟩)
      (congrArg (fun (l : Option (Fin 168)) => (⟨l, cfg.var, cfg.stk⟩ : walkPhaseTM.Cfg)) h69)
  rw [hcfg]
  -- Segment e1: 69 → 70
  obtain ⟨c₇₀, hstep₁, hc₇₀⟩ := wl_a_e1_step_explicit cfg.var cfg.stk
  have horb₁ := wl_orbit1_of_step_eq hstep₁
  rw [hc₇₀] at horb₁
  -- Segment e2: 70 → 71 (stack argument = e1's explicit successor stack)
  obtain ⟨c₇₁, hstep₂, hc₇₁⟩ :=
    wl_a_e2_step_explicit cfg.var
      (Function.update cfg.stk (18 : Fin 27) (false :: true :: false :: cfg.stk (18 : Fin 27)))
  have horb₂ := wl_orbit1_of_step_eq hstep₂
  have horb₁₂ := Eq.trans (wl_orbit_add (M := 1) horb₁) horb₂
  -- Conjunct links at c₇₁ (term-mode; iota defeq closes the ascriptions)
  have hc₇₁₁₀ : c₇₁.stk (10 : Fin 27) = cfg.stk (10 : Fin 27) :=
    (congrArg (fun (c : walkPhaseTM.Cfg) => c.stk (10 : Fin 27)) hc₇₁).trans
      (wl_upd18_stk10 cfg.stk
        (false :: true :: false :: cfg.stk (18 : Fin 27))
        (false :: false :: false ::
          (Function.update cfg.stk (18 : Fin 27) (false :: true :: false :: cfg.stk (18 : Fin 27)))
            (18 : Fin 27)))
  have hc₇₁reg : c₇₁.var.2.1 = cfg.var.2.1 := by
    rw [hc₇₁] <;> rfl
  -- @4 link at c₇₁: preservation at label 70 + slot-18 update bridge
  have hc₇₁₄ : c₇₁.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) := by
    have hp := wl_step_preserves_tmark2_of_ne
      (cfg := ⟨some (70 : Fin 168), cfg.var,
        Function.update cfg.stk (18 : Fin 27) (false :: true :: false :: cfg.stk (18 : Fin 27))⟩)
      (l' := (70 : Fin 168)) rfl hstep₂ (by decide) (by decide) (by decide) (by decide)
    have hupd : (Function.update cfg.stk (18 : Fin 27)
        (false :: true :: false :: cfg.stk (18 : Fin 27))) (4 : Fin 27) = cfg.stk (4 : Fin 27) :=
      Function.update_of_ne (show (4 : Fin 27) ≠ (18 : Fin 27) by decide) _ _
    exact hp.trans hupd
  -- e3 drain at c₇₁
  have hl₂ : c₇₁.l = some (71 : Fin 168) :=
    congrArg (fun (c : walkPhaseTM.Cfg) => c.l) hc₇₁
  obtain ⟨k₃, c₇₂, horb₃, hl₃, hstk₃, h10₃, hreg₃, h4₃⟩ := wl_A_e3_lenS_empty_stk10_reg_tmark2 hl₂
  -- Segment e4: 72 → 73 (eta-bridge transport at c₇₂)
  have hcfg₄ : c₇₂ = ⟨some (72 : Fin 168), c₇₂.var, c₇₂.stk⟩ :=
    Eq.trans (rfl : c₇₂ = ⟨c₇₂.l, c₇₂.var, c₇₂.stk⟩)
      (congrArg (fun (l : Option (Fin 168)) => (⟨l, c₇₂.var, c₇₂.stk⟩ : walkPhaseTM.Cfg)) hl₃)
  obtain ⟨c₇₃, hstep₄, hc₇₃⟩ := wl_a_e4_step_explicit c₇₂.var c₇₂.stk
  have horb₄ : wlOrbit 1 c₇₂ = some c₇₃ :=
    wl_orbit1_of_step_eq (Eq.trans (congrArg walkPhaseTM.step hcfg₄) hstep₄)
  -- Conjunct links at c₇₃
  have hc₇₃₁₀ : c₇₃.stk (10 : Fin 27) = cfg.stk (10 : Fin 27) :=
    (congrArg (fun (c : walkPhaseTM.Cfg) => c.stk (10 : Fin 27)) hc₇₃).trans
      ((wl_upd18_stk10_single c₇₂.stk (true :: c₇₂.stk (18 : Fin 27))).trans
        (h10₃.trans hc₇₁₁₀))
  have hc₇₃reg : c₇₃.var.2.1 = cfg.var.2.1 :=
    (congrArg (fun (c : walkPhaseTM.Cfg) => c.var.2.1) hc₇₃).trans (hreg₃.trans hc₇₁reg)
  -- @4 link at c₇₃: preservation at label 72
  have hc₇₃₄ : c₇₃.stk (4 : Fin 27) = c₇₂.stk (4 : Fin 27) :=
    wl_step_preserves_tmark2_of_ne (cfg := ⟨some (72 : Fin 168), c₇₂.var, c₇₂.stk⟩)
      (l' := (72 : Fin 168)) rfl hstep₄ (by decide) (by decide) (by decide) (by decide)
  -- e5 drain at c₇₃
  have hl₄ : c₇₃.l = some (73 : Fin 168) :=
    congrArg (fun (c : walkPhaseTM.Cfg) => c.l) hc₇₃
  obtain ⟨k₅, c₇₄, horb₅, hl₅, hstk₅, h10₅, hreg₅, h4₅⟩ := wl_A_e5_sumS_empty_stk10_reg_tmark2 hl₄
  -- Segments e6/e7: 74 → 75 → 76
  have hcfg₆ : c₇₄ = ⟨some (74 : Fin 168), c₇₄.var, c₇₄.stk⟩ :=
    Eq.trans (rfl : c₇₄ = ⟨c₇₄.l, c₇₄.var, c₇₄.stk⟩)
      (congrArg (fun (l : Option (Fin 168)) => (⟨l, c₇₄.var, c₇₄.stk⟩ : walkPhaseTM.Cfg)) hl₅)
  obtain ⟨c₇₅, hstep₆, hc₇₅⟩ := wl_a_e6_step_explicit c₇₄.var c₇₄.stk
  have horb₆ : wlOrbit 1 c₇₄ = some c₇₅ :=
    wl_orbit1_of_step_eq (Eq.trans (congrArg walkPhaseTM.step hcfg₆) hstep₆)
  have hc₇₅l : c₇₅.l = some (75 : Fin 168) :=
    congrArg (fun (c : walkPhaseTM.Cfg) => c.l) hc₇₅
  have hcfg₇ : c₇₅ = ⟨some (75 : Fin 168), c₇₅.var, c₇₅.stk⟩ :=
    Eq.trans (rfl : c₇₅ = ⟨c₇₅.l, c₇₅.var, c₇₅.stk⟩)
      (congrArg (fun (l : Option (Fin 168)) => (⟨l, c₇₅.var, c₇₅.stk⟩ : walkPhaseTM.Cfg)) hc₇₅l)
  obtain ⟨c₇₆, hstep₇, hc₇₆⟩ := wl_a_e7_step_explicit c₇₅.var c₇₅.stk
  have horb₇ : wlOrbit 1 c₇₅ = some c₇₆ :=
    wl_orbit1_of_step_eq (Eq.trans (congrArg walkPhaseTM.step hcfg₇) hstep₇)
  -- Conjunct links at c₇₆
  have hc₇₆₁₀ : c₇₆.stk (10 : Fin 27) = cfg.stk (10 : Fin 27) :=
    (congrArg (fun (c : walkPhaseTM.Cfg) => c.stk (10 : Fin 27)) hc₇₆).trans
      ((wl_upd18_stk10_single c₇₅.stk
          (false :: false :: false :: c₇₅.stk (18 : Fin 27))).trans
        ((congrArg (fun (c : walkPhaseTM.Cfg) => c.stk (10 : Fin 27)) hc₇₅).trans
          ((wl_upd18_stk10_single c₇₄.stk
              (true :: false :: false :: c₇₄.stk (18 : Fin 27))).trans
            (h10₅.trans hc₇₃₁₀))))
  have hc₇₆reg : c₇₆.var.2.1 = cfg.var.2.1 :=
    (congrArg (fun (c : walkPhaseTM.Cfg) => c.var.2.1) hc₇₆).trans
      ((congrArg (fun (c : walkPhaseTM.Cfg) => c.var.2.1) hc₇₅).trans
        (hreg₅.trans hc₇₃reg))
  -- @4 links at c₇₅/c₇₆: preservation at labels 74/75
  have hc₇₅₄ : c₇₅.stk (4 : Fin 27) = c₇₄.stk (4 : Fin 27) :=
    wl_step_preserves_tmark2_of_ne (cfg := ⟨some (74 : Fin 168), c₇₄.var, c₇₄.stk⟩)
      (l' := (74 : Fin 168)) rfl hstep₆ (by decide) (by decide) (by decide) (by decide)
  have hc₇₆₄ : c₇₆.stk (4 : Fin 27) = c₇₅.stk (4 : Fin 27) :=
    wl_step_preserves_tmark2_of_ne (cfg := ⟨some (75 : Fin 168), c₇₅.var, c₇₅.stk⟩)
      (l' := (75 : Fin 168)) rfl hstep₇ (by decide) (by decide) (by decide) (by decide)
  -- e8 drain at c₇₆
  have hl₆ : c₇₆.l = some (76 : Fin 168) :=
    congrArg (fun (c : walkPhaseTM.Cfg) => c.l) hc₇₆
  obtain ⟨k₈, c₇₇, horb₈, hl₇, hstk₈, h10₈, hreg₈, h4₈⟩ := wl_A_e8_lenH_empty_stk10_reg_tmark2 hl₆
  -- Segment e9: 77 → 78
  have hcfg₉ : c₇₇ = ⟨some (77 : Fin 168), c₇₇.var, c₇₇.stk⟩ :=
    Eq.trans (rfl : c₇₇ = ⟨c₇₇.l, c₇₇.var, c₇₇.stk⟩)
      (congrArg (fun (l : Option (Fin 168)) => (⟨l, c₇₇.var, c₇₇.stk⟩ : walkPhaseTM.Cfg)) hl₇)
  obtain ⟨c₇₈, hstep₉, hc₇₈⟩ := wl_a_e9_step_explicit c₇₇.var c₇₇.stk
  have horb₉ : wlOrbit 1 c₇₇ = some c₇₈ :=
    wl_orbit1_of_step_eq (Eq.trans (congrArg walkPhaseTM.step hcfg₉) hstep₉)
  -- Conjunct links at c₇₈
  have hc₇₈₁₀ : c₇₈.stk (10 : Fin 27) = cfg.stk (10 : Fin 27) :=
    (congrArg (fun (c : walkPhaseTM.Cfg) => c.stk (10 : Fin 27)) hc₇₈).trans
      ((wl_upd18_stk10_single c₇₇.stk (true :: c₇₇.stk (18 : Fin 27))).trans
        (h10₈.trans hc₇₆₁₀))
  have hc₇₈reg : c₇₈.var.2.1 = cfg.var.2.1 :=
    (congrArg (fun (c : walkPhaseTM.Cfg) => c.var.2.1) hc₇₈).trans (hreg₈.trans hc₇₆reg)
  -- @4 link at c₇₈: preservation at label 77
  have hc₇₈₄ : c₇₈.stk (4 : Fin 27) = c₇₇.stk (4 : Fin 27) :=
    wl_step_preserves_tmark2_of_ne (cfg := ⟨some (77 : Fin 168), c₇₇.var, c₇₇.stk⟩)
      (l' := (77 : Fin 168)) rfl hstep₉ (by decide) (by decide) (by decide) (by decide)
  -- e10 drain at c₇₈ → MAT_SEL(116)
  have hl₉ : c₇₈.l = some (78 : Fin 168) :=
    congrArg (fun (c : walkPhaseTM.Cfg) => c.l) hc₇₈
  obtain ⟨k₁₀, c₁₁₆, horb₁₀, hl₁₀, hstk₁₀, h10₁₀, hreg₁₀, h4₁₀⟩ :=
    wl_A_e10_head_empty_stk10_reg_tmark2 hl₉
  -- Final conjuncts
  have h10fin : c₁₁₆.stk (10 : Fin 27) = cfg.stk (10 : Fin 27) :=
    h10₁₀.trans hc₇₈₁₀
  have hregfin : c₁₁₆.var.2.1 = cfg.var.2.1 :=
    hreg₁₀.trans hc₇₈reg
  have h4fin : c₁₁₆.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) :=
    h4₁₀.trans (hc₇₈₄.trans (h4₈.trans (hc₇₆₄.trans (hc₇₅₄.trans
      (h4₅.trans (hc₇₃₄.trans (h4₃.trans hc₇₁₄)))))))
  -- Peel chain: right-associated total
  refine ⟨(1 + 1) + (k₃ + (1 + (k₅ + (1 + (1 + (k₈ + (1 + k₁₀))))))), c₁₁₆, ?_, hl₁₀, h10fin, hregfin, h4fin⟩
  have h_add1 := wl_orbit_add (M := k₃ + (1 + (k₅ + (1 + (1 + (k₈ + (1 + k₁₀))))))) horb₁₂
  have h_add2 := wl_orbit_add (M := 1 + (k₅ + (1 + (1 + (k₈ + (1 + k₁₀)))))) horb₃
  have h_add3 := wl_orbit_add (M := k₅ + (1 + (1 + (k₈ + (1 + k₁₀))))) horb₄
  have h_add4 := wl_orbit_add (M := 1 + (1 + (k₈ + (1 + k₁₀)))) horb₅
  have h_add5 := wl_orbit_add (M := 1 + (k₈ + (1 + k₁₀))) horb₆
  have h_add6 := wl_orbit_add (M := k₈ + (1 + k₁₀)) horb₇
  have h_add7 := wl_orbit_add (M := 1 + k₁₀) horb₈
  have h_add8 := wl_orbit_add (M := k₁₀) horb₉
  rw [h_add1, h_add2, h_add3, h_add4, h_add5, h_add6, h_add7, h_add8]
  exact horb₁₀

#print axioms wl_mat_sel_mf_stk10_reg_tmark2
#print axioms wl_mat_sel_mt_stk10_reg_tmark2
#print axioms wl_A_restore_c_rc_empty_stk10_reg_aux_tmark2
#print axioms wl_A_restore_c_rc_empty_stk10_reg_tmark2
#print axioms wl_A_restore_s_rs_empty_stk10_reg_aux_tmark2
#print axioms wl_A_restore_s_rs_empty_stk10_reg_tmark2
#print axioms wl_a_fin_reaches_newctr_stk10_reg_tmark2
#print axioms wl_A_gen_mf_a_pf_empty_stk10_reg_aux_tmark2
#print axioms wl_A_gen_mf_a_pf_empty_stk10_reg_tmark2
#print axioms wl_A_gen_mf_b_scr_empty_stk10_reg_aux_tmark2
#print axioms wl_A_gen_mf_b_scr_empty_stk10_reg_tmark2
#print axioms wl_A_gen_mt_a_pt_empty_stk10_reg_aux_tmark2
#print axioms wl_A_gen_mt_a_pt_empty_stk10_reg_tmark2
#print axioms wl_A_gen_mt_b_scr_empty_stk10_reg_aux_tmark2
#print axioms wl_A_gen_mt_b_scr_empty_stk10_reg_tmark2
#print axioms wl_a_gen_mf_traverse_stk10_reg_tmark2
#print axioms wl_a_gen_mt_traverse_stk10_reg_tmark2
#print axioms wl_a_retain_routes_compute_stk10_reg_tmark2
#print axioms wl_a_compute_routes_fused_stk10_reg_tmark2
#print axioms wl_a_fused_cont_reaches_fin_reg10_tmark2
#print axioms wl_a_fused_reaches_fin_reg10_tmark2
#print axioms wl_A_newctr_sumc_empty_stk10_reg_aux_tmark2
#print axioms wl_A_newctr_sumc_empty_stk10_reg_tmark2
#print axioms wl_A_e3_lenS_empty_stk10_reg_aux_tmark2
#print axioms wl_A_e3_lenS_empty_stk10_reg_tmark2
#print axioms wl_A_e5_sumS_empty_stk10_reg_aux_tmark2
#print axioms wl_A_e5_sumS_empty_stk10_reg_tmark2
#print axioms wl_A_e8_lenH_empty_stk10_reg_aux_tmark2
#print axioms wl_A_e8_lenH_empty_stk10_reg_tmark2
#print axioms wl_A_e10_head_empty_stk10_reg_aux_tmark2
#print axioms wl_A_e10_head_empty_stk10_reg_tmark2
#print axioms wl_a_e_chain_reaches_mat_sel_stk10_reg_tmark2

-- ================= Stage 5: cycle body + A-loop iteration theorem, @4 =================

/-- **MAT_SEL exit mirror (116 → DRIVER_B(130)), @10 = [] + pos-2 + @4 carried.** The step
happens at non-writer label 116; the TMARK2 write at 130 occurs on a later step. -/
theorem wl_mat_sel_exit_stk10_reg_tmark2 {cfg : walkPhaseTM.Cfg}
    (h116 : cfg.l = some (116 : Fin 168)) (h10 : cfg.stk (10 : Fin 27) = []) :
    ∃ (c' : walkPhaseTM.Cfg), wlOrbit 1 cfg = some c' ∧
      c'.l = some (130 : Fin 168) ∧ c'.stk (10 : Fin 27) = [] ∧
      c'.var.2.1 = cfg.var.2.1 ∧ c'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) := by
  have hcfg : cfg = ⟨some (116 : Fin 168), cfg.var, cfg.stk⟩ :=
    Eq.trans (rfl : cfg = ⟨cfg.l, cfg.var, cfg.stk⟩)
      (congrArg (fun (l : Option (Fin 168)) => (⟨l, cfg.var, cfg.stk⟩ : walkPhaseTM.Cfg)) h116)
  have hstep := wl_mat_sel_exit_bdriver_gen cfg.var cfg.stk h10
  refine ⟨_, wl_orbit1_of_step_eq (Eq.trans (congrArg walkPhaseTM.step hcfg) hstep),
    rfl, rfl, rfl, rfl⟩

/-- **Cycle body, @10 + pos-2 cleared + @4 mirror.** FUSED(61) → FIN(64) → NEWCTR(68) →
SumC drain → E-chain → MAT_SEL(116), TMARK2@4 carried throughout. -/
theorem wl_A_cycle_body_reaches_mat_sel_tmark2 {cfg : walkPhaseTM.Cfg}
    (h61 : cfg.l = some (61 : Fin 168)) :
    ∃ (N : ℕ) (c' : walkPhaseTM.Cfg),
      wlOrbit N cfg = some c' ∧ c'.l = some (116 : Fin 168) ∧
      c'.stk (10 : Fin 27) = cfg.stk (10 : Fin 27) ∧ c'.var.2.1 = none ∧
      c'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) := by
  obtain ⟨N₃, c₆₄, horb₃, hl₃, hreg₃, h10₃, h4₃⟩ := wl_a_fused_reaches_fin_reg10_tmark2 h61
  obtain ⟨k₄, c₆₈, horb₄, hl₄, h10₄, hreg₄, h4₄⟩ :=
    wl_a_fin_reaches_newctr_stk10_reg_tmark2 hl₃
  obtain ⟨k₅, c₆₉, horb₅, hl₅, h10₅, hreg₅, h4₅⟩ :=
    wl_A_newctr_sumc_empty_stk10_reg_tmark2 hl₄
  obtain ⟨k₆, c₁₁₆, horb₆, hl₆, h10₆, hreg₆, h4₆⟩ :=
    wl_a_e_chain_reaches_mat_sel_stk10_reg_tmark2 hl₅
  have hregfin : c₁₁₆.var.2.1 = none := hreg₆.trans (hreg₅.trans (hreg₄.trans hreg₃))
  have h10fin : c₁₁₆.stk (10 : Fin 27) = cfg.stk (10 : Fin 27) :=
    h10₆.trans (h10₅.trans (h10₄.trans h10₃))
  have h4fin : c₁₁₆.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) :=
    h4₆.trans (h4₅.trans (h4₄.trans h4₃))
  refine ⟨N₃ + (k₄ + (k₅ + k₆)), c₁₁₆, ?_, hl₆, h10fin, hregfin, h4fin⟩
  have h_add1 := wl_orbit_add (M := k₄ + (k₅ + k₆)) horb₃
  have h_add2 := wl_orbit_add (M := k₅ + k₆) horb₄
  have h_add3 := wl_orbit_add (M := k₆) horb₅
  rw [h_add1, h_add2, h_add3]
  exact horb₆

/-- **A-loop iteration theorem with TMARK2@4 carry (route-stitch core).** From MAT_SEL(116)
with @10 = fuel, pos-2 = none, and TMARK2@4 = tmark2, some orbit reaches DRIVER_B(130) with
@10 = [], pos-2 = none, AND TMARK2@4 = tmark2. Induction on |fuel|: each iteration pops one
GENFUEL bit at MAT_SEL (non-writer), traverses GEN (drains + skel leg), runs the cycle body
(FUSED depletion + FIN/NEWCTR + E-chain) — every label in [61,116] ∪ [162,166] is off the
slot-4 writer set {26, 28, 130, 155}. -/
theorem wl_A_cycle_iteration_tmark2 : ∀ (fuel : List Bool) (tmark2 : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg),
      cfg.l = some (116 : Fin 168) → cfg.stk (10 : Fin 27) = fuel → cfg.var.2.1 = none →
      cfg.stk (4 : Fin 27) = tmark2 →
      ∃ (N : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit N cfg = some c' ∧
        c'.l = some (130 : Fin 168) ∧ c'.stk (10 : Fin 27) = [] ∧ c'.var.2.1 = none ∧
        c'.stk (4 : Fin 27) = tmark2 := by
  intro fuel
  induction fuel with
  | nil =>
    intro tmark2 cfg h116 hstk hreg h4
    obtain ⟨c', horb, hl, h10, hreg', h4'⟩ := wl_mat_sel_exit_stk10_reg_tmark2 h116 hstk
    exact ⟨1, c', horb, hl, h10, hreg'.trans hreg, h4'.trans h4⟩
  | cons b t ih =>
    intro tmark2 cfg h116 hstk hreg h4
    cases b with
    | false =>
      obtain ⟨c₁₆₂, horb₁, hl₁, h10₁, hreg₁, h4₁⟩ := wl_mat_sel_mf_stk10_reg_tmark2 h116 t hstk
      obtain ⟨k₂, c₆₁, horb₂, hl₂, h10₂, hreg₂, h4₂⟩ :=
        wl_a_gen_mf_traverse_stk10_reg_tmark2 hl₁
      obtain ⟨N₃, c₁₁₆, horbB, hlB, h10B, hregB, h4B⟩ :=
        wl_A_cycle_body_reaches_mat_sel_tmark2 hl₂
      have h10c : c₁₁₆.stk (10 : Fin 27) = t := h10B.trans (h10₂.trans h10₁)
      obtain ⟨N₇, c', horb₇, hl₇, h10₇, hreg₇, h4₇⟩ :=
        ih tmark2 c₁₁₆ hlB h10c hregB (h4B.trans (h4₂.trans (h4₁.trans h4)))
      refine ⟨1 + (k₂ + (N₃ + N₇)), c', ?_, hl₇, h10₇, hreg₇, h4₇⟩
      have h_add1 := wl_orbit_add (M := k₂ + (N₃ + N₇)) horb₁
      have h_add2 := wl_orbit_add (M := N₃ + N₇) horb₂
      have h_add3 := wl_orbit_add (M := N₇) horbB
      rw [h_add1, h_add2, h_add3]
      exact horb₇
    | true =>
      obtain ⟨c₁₆₄, horb₁, hl₁, h10₁, hreg₁, h4₁⟩ := wl_mat_sel_mt_stk10_reg_tmark2 h116 t hstk
      obtain ⟨k₂, c₆₁, horb₂, hl₂, h10₂, hreg₂, h4₂⟩ :=
        wl_a_gen_mt_traverse_stk10_reg_tmark2 hl₁
      obtain ⟨N₃, c₁₁₆, horbB, hlB, h10B, hregB, h4B⟩ :=
        wl_A_cycle_body_reaches_mat_sel_tmark2 hl₂
      have h10c : c₁₁₆.stk (10 : Fin 27) = t := h10B.trans (h10₂.trans h10₁)
      obtain ⟨N₇, c', horb₇, hl₇, h10₇, hreg₇, h4₇⟩ :=
        ih tmark2 c₁₁₆ hlB h10c hregB (h4B.trans (h4₂.trans (h4₁.trans h4)))
      refine ⟨1 + (k₂ + (N₃ + N₇)), c', ?_, hl₇, h10₇, hreg₇, h4₇⟩
      have h_add1 := wl_orbit_add (M := k₂ + (N₃ + N₇)) horb₁
      have h_add2 := wl_orbit_add (M := N₃ + N₇) horb₂
      have h_add3 := wl_orbit_add (M := N₇) horbB
      rw [h_add1, h_add2, h_add3]
      exact horb₇

#print axioms wl_mat_sel_exit_stk10_reg_tmark2
#print axioms wl_A_cycle_body_reaches_mat_sel_tmark2
#print axioms wl_A_cycle_iteration_tmark2