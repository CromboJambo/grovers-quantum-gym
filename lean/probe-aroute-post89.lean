import WalkLedger

open Turing StateTransition TM2 Stmt

/-!
# Probe: POST_S(89) route fact with TMARK2@4 carry (M3′c-1 / B.4 inc 13a)

STATUS (2027-01-01): all four stages green; spliced into WalkLedger as inc 13 (section after
inc 12). Headline `wl_A_post_89_route_tmark2` + B-side seed `wl_B_fuel_iterate_tmark2` — see
spec amendment in docs/state/walkledger-spec-tmark2.md and design doc §9.38 Addendum 5.

The inc-13 route-fact assembly: from any POST_S(89) config with reg.B = none and
TMARK2@4 = tmark2, some orbit reaches DRIVER_B(130) with reg.B = none and
TMARK2@4 = tmark2 preserved. Composes:

- POST_S disjunction (inc 11g-i shape): zero-width branches (nil/true head) exit in one
  step via wl_post_s_none_gen / wl_post_s_true_gen; the dual-fuel branch (false head)
  steps to AW_A(87).
- Drain pipeline @4 twin: rfwd(87→88) / scr(88→86) / BF_B push(86→85) / runw(85→116),
  extending the inc 11g-i `_reg` variants (pos-2 carried) with a trailing @4 conjunct.
  All drain labels {85, 86, 87, 88} are off the writer set {26, 28, 130, 155}; the @4
  conjuncts discharge by kernel computation on the update towers (slot-4 read-offs at
  ≠ indices reduce definitionally) — no preservation lemma needed inside the drains.
- A-loop iteration with @4 carry: wl_A_cycle_iteration_tmark2 (inc 12).

Design note: the conclusion carries NO @10 conjunct — the dual-fuel path arrives with
@10 = [] (A-loop consumption law, free from cycle_iteration_tmark2) but the zero-width
branches arrive with @10 = rest, and nothing downstream of DRIVER_B reads @10 (B's fuel
iteration keys on BRUN@7; the none-step handoff to R-BRANCH(132) pushes TMARK2@4). The
uniform conclusion (l=130 ∧ pos-2=none ∧ @4=tmark2) covers all three branches ungated.

Pattern notes (inc 12 mechanics, applied):
- `_reg` aux drains thread the @4 conjunct through the IH; cons-case successor stacks are
  explicit update towers whose slot-4 read-offs reduce to the source stack by kernel
  computation, so `exact h4'` closes by defeq on both sides.
- nil cases discharge all conjuncts by rfl (update at own index / off-index read-off).
-/

-- ================= Stage 1: drain-pipeline _reg drains with @4 =================

/-- **RFWD-emptying aux, pos-2 + @4 mirror.** List induction over the RFWD@6 stack; each
drain step at AW_A(87) (non-writer) preserves TMARK2@4 — the successor update towers touch
slots {6, 11} only, so slot-4 read-offs reduce definitionally. -/
theorem wl_A_rfwd_empty_aux_reg_tmark2 : ∀ (rfwd : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (87 : Fin 168) → cfg.stk (6 : Fin 27) = rfwd →
      ∃ (k : ℕ) (cfg' : walkPhaseTM.Cfg),
        wlOrbit k cfg = some cfg' ∧ cfg'.l = some (88 : Fin 168) ∧
        cfg'.stk (6 : Fin 27) = [] ∧ cfg'.var.2.1 = cfg.var.2.1 ∧
        cfg'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) := by
  intro rfwd
  induction rfwd with
  | nil =>
    intro cfg h87 hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (87 : Fin 168) := by simpa using h87
    subst hl0
    have horb : wlOrbit 1 ⟨some (87 : Fin 168), v, S⟩ =
        some ⟨some (88 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
          Function.update S (6 : Fin 27) []⟩ :=
      wl_orbit1_of_step_eq (wl_aw_a_none_gen v S hstk)
    exact ⟨1, _, horb, rfl, rfl, rfl, rfl⟩
  | cons marker tRest ih =>
    intro cfg h87 hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (87 : Fin 168) := by simpa using h87
    subst hl0
    have horb1 : wlOrbit 1 ⟨some (87 : Fin 168), v, S⟩ =
        some ⟨some (87 : Fin 168), (some marker, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
          Function.update (Function.update S (6 : Fin 27) tRest)
            (11 : Fin 27) (marker :: S (11 : Fin 27))⟩ :=
      wl_orbit1_of_step_eq (wl_aw_a_some_gen v marker tRest S hstk)
    obtain ⟨k', c'', horb', hl', hs', hreg', h4'⟩ :=
      ih ⟨some (87 : Fin 168), (some marker, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
          Function.update (Function.update S (6 : Fin 27) tRest)
            (11 : Fin 27) (marker :: S (11 : Fin 27))⟩ rfl rfl
    refine ⟨1 + k', c'', ?_, hl', hs', hreg', h4'⟩
    have hadd := wl_orbit_add (M := k') horb1
    exact Eq.trans hadd horb'

/-- **RFWD-emptying, pos-2 + @4 corollary.** -/
theorem wl_A_rfwd_empty_reg_tmark2 {cfg : walkPhaseTM.Cfg} (h87 : cfg.l = some (87 : Fin 168)) :
    ∃ (k : ℕ) (cfg' : walkPhaseTM.Cfg),
      wlOrbit k cfg = some cfg' ∧ cfg'.l = some (88 : Fin 168) ∧
        cfg'.stk (6 : Fin 27) = [] ∧ cfg'.var.2.1 = cfg.var.2.1 ∧
        cfg'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) :=
  wl_A_rfwd_empty_aux_reg_tmark2 (cfg.stk (6 : Fin 27)) cfg h87 rfl

/-- **SCR-emptying aux, pos-2 + @4 mirror.** List induction over SCR@11 at AW_B(88);
successor update towers touch slots {11, 10} only. -/
theorem wl_A_scr_empty_aux_reg_tmark2 : ∀ (scr : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (88 : Fin 168) → cfg.stk (11 : Fin 27) = scr →
      ∃ (k : ℕ) (cfg' : walkPhaseTM.Cfg),
        wlOrbit k cfg = some cfg' ∧ cfg'.l = some (86 : Fin 168) ∧
        cfg'.stk (11 : Fin 27) = [] ∧ cfg'.var.2.1 = cfg.var.2.1 ∧
        cfg'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) := by
  intro scr
  induction scr with
  | nil =>
    intro cfg h88 hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (88 : Fin 168) := by simpa using h88
    subst hl0
    have horb : wlOrbit 1 ⟨some (88 : Fin 168), v, S⟩ =
        some ⟨some (86 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
          Function.update S (11 : Fin 27) []⟩ :=
      wl_orbit1_of_step_eq (wl_aw_b_none_gen v S hstk)
    exact ⟨1, _, horb, rfl, rfl, rfl, rfl⟩
  | cons marker tRest ih =>
    intro cfg h88 hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (88 : Fin 168) := by simpa using h88
    subst hl0
    have horb1 : wlOrbit 1 ⟨some (88 : Fin 168), v, S⟩ =
        some ⟨some (88 : Fin 168), (some marker, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
          Function.update (Function.update S (11 : Fin 27) tRest)
            (10 : Fin 27) (marker :: S (10 : Fin 27))⟩ :=
      wl_orbit1_of_step_eq (wl_aw_b_some_gen v marker tRest S hstk)
    obtain ⟨k', c'', horb', hl', hs', hreg', h4'⟩ :=
      ih ⟨some (88 : Fin 168), (some marker, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
          Function.update (Function.update S (11 : Fin 27) tRest)
            (10 : Fin 27) (marker :: S (10 : Fin 27))⟩ rfl rfl
    refine ⟨1 + k', c'', ?_, hl', hs', hreg', h4'⟩
    have hadd := wl_orbit_add (M := k') horb1
    exact Eq.trans hadd horb'

/-- **SCR-emptying, pos-2 + @4 corollary.** -/
theorem wl_A_scr_empty_reg_tmark2 {cfg : walkPhaseTM.Cfg} (h88 : cfg.l = some (88 : Fin 168)) :
    ∃ (k : ℕ) (cfg' : walkPhaseTM.Cfg),
      wlOrbit k cfg = some cfg' ∧ cfg'.l = some (86 : Fin 168) ∧
        cfg'.stk (11 : Fin 27) = [] ∧ cfg'.var.2.1 = cfg.var.2.1 ∧
        cfg'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) :=
  wl_A_scr_empty_aux_reg_tmark2 (cfg.stk (11 : Fin 27)) cfg h88 rfl

/-- **RUNW-emptying aux, pos-2 + @4 mirror.** List induction over RUNW@1 at BF_A(85);
successor update towers touch slots {1, 10} only. -/
theorem wl_A_runw_empty_aux_reg_tmark2 : ∀ (runw : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (85 : Fin 168) → cfg.stk (1 : Fin 27) = runw →
      ∃ (k : ℕ) (cfg' : walkPhaseTM.Cfg),
        wlOrbit k cfg = some cfg' ∧ cfg'.l = some (116 : Fin 168) ∧
        cfg'.stk (1 : Fin 27) = [] ∧ cfg'.var.2.1 = cfg.var.2.1 ∧
        cfg'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) := by
  intro runw
  induction runw with
  | nil =>
    intro cfg h85 hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (85 : Fin 168) := by simpa using h85
    subst hl0
    have horb : wlOrbit 1 ⟨some (85 : Fin 168), v, S⟩ =
        some ⟨some (116 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
          Function.update S (1 : Fin 27) []⟩ :=
      wl_orbit1_of_step_eq (wl_bf_a_none_gen v S hstk)
    exact ⟨1, _, horb, rfl, rfl, rfl, rfl⟩
  | cons marker tRest ih =>
    intro cfg h85 hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (85 : Fin 168) := by simpa using h85
    subst hl0
    have horb1 : wlOrbit 1 ⟨some (85 : Fin 168), v, S⟩ =
        some ⟨some (85 : Fin 168), (some marker, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
          Function.update (Function.update S (1 : Fin 27) tRest)
            (10 : Fin 27) (false :: S (10 : Fin 27))⟩ :=
      wl_orbit1_of_step_eq (wl_bf_a_some_gen v marker tRest S hstk)
    obtain ⟨k', c'', horb', hl', hs', hreg', h4'⟩ :=
      ih ⟨some (85 : Fin 168), (some marker, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
          Function.update (Function.update S (1 : Fin 27) tRest)
            (10 : Fin 27) (false :: S (10 : Fin 27))⟩ rfl rfl
    refine ⟨1 + k', c'', ?_, hl', hs', hreg', h4'⟩
    have hadd := wl_orbit_add (M := k') horb1
    exact Eq.trans hadd horb'

/-- **RUNW-emptying, pos-2 + @4 corollary.** -/
theorem wl_A_runw_empty_reg_tmark2 {cfg : walkPhaseTM.Cfg} (h85 : cfg.l = some (85 : Fin 168)) :
    ∃ (k : ℕ) (cfg' : walkPhaseTM.Cfg),
      wlOrbit k cfg = some cfg' ∧ cfg'.l = some (116 : Fin 168) ∧
        cfg'.stk (1 : Fin 27) = [] ∧ cfg'.var.2.1 = cfg.var.2.1 ∧
        cfg'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) :=
  wl_A_runw_empty_aux_reg_tmark2 (cfg.stk (1 : Fin 27)) cfg h85 rfl

-- ================= Stage 2: drain pipeline exit with pos-2 + @4 =================

/-- **A-region drain pipeline exit, pos-2 + @4 mirror.** From any AW_A(87) config, some
orbit reaches MAT_SEL(116) with pos-2 and TMARK2@4 both carried. Composes the four phases
(rfwd/scr/BF_B-push/runw); phase 3's explicit successor updates @10 only, so its slot-4
read-off is definitionally the source. -/
theorem wl_A_drain_pipeline_exit_reg_tmark2 {cfg : walkPhaseTM.Cfg}
    (h87 : cfg.l = some (87 : Fin 168)) :
    ∃ (k : ℕ) (cfg' : walkPhaseTM.Cfg),
      wlOrbit k cfg = some cfg' ∧ cfg'.l = some (116 : Fin 168) ∧
        cfg'.var.2.1 = cfg.var.2.1 ∧ cfg'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) := by
  -- Phase 1: RFWD drain (AW_A 87 → AW_B 88)
  obtain ⟨k₁, cfg₁, horb₁, hl₁, hs₁, hreg₁, h4₁⟩ := wl_A_rfwd_empty_reg_tmark2 h87
  -- Phase 2: SCR drain (AW_B 88 → BF_B 86)
  obtain ⟨k₂, cfg₂, horb₂, hl₂, hs₂, hreg₂, h4₂⟩ :=
    wl_A_scr_empty_reg_tmark2 (cfg := cfg₁) hl₁
  -- Phase 3: BF_B single push step (BF_B 86 → BF_A 85); register + @4 carried verbatim
  have hcfg₂ : cfg₂ = ⟨some (86 : Fin 168), cfg₂.var, cfg₂.stk⟩ :=
    Eq.trans (rfl : cfg₂ = ⟨cfg₂.l, cfg₂.var, cfg₂.stk⟩)
      (congrArg (fun (l : Option (Fin 168)) => (⟨l, cfg₂.var, cfg₂.stk⟩ : walkPhaseTM.Cfg)) hl₂)
  have hstep₃ : walkPhaseTM.step cfg₂ =
      some ⟨some (85 : Fin 168), cfg₂.var,
        Function.update cfg₂.stk (10 : Fin 27) (true :: cfg₂.stk (10 : Fin 27))⟩ :=
    Eq.trans (congrArg walkPhaseTM.step hcfg₂) (wl_bf_b_step cfg₂.var cfg₂.stk)
  have horb₃ : wlOrbit 1 cfg₂ =
      some ⟨some (85 : Fin 168), cfg₂.var,
        Function.update cfg₂.stk (10 : Fin 27) (true :: cfg₂.stk (10 : Fin 27))⟩ :=
    wl_orbit1_of_step_eq hstep₃
  -- Phase 4: RUNW drain (BF_A 85 → MAT_SEL 116) at the reached config
  have h85 : (⟨some (85 : Fin 168), cfg₂.var,
      Function.update cfg₂.stk (10 : Fin 27) (true :: cfg₂.stk (10 : Fin 27))⟩ :
      walkPhaseTM.Cfg).l = some (85 : Fin 168) := rfl
  obtain ⟨k₄, cfg₄, horb₄, hl₄, hs₄, hreg₄, h4₄⟩ := wl_A_runw_empty_reg_tmark2 h85
  -- Conjunct chains: phase-3 successor reads are definitionally the source (update at @10)
  have hregchain : cfg₄.var.2.1 = cfg.var.2.1 :=
    hreg₄.trans (hreg₂.trans hreg₁)
  have h4chain : cfg₄.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) :=
    h4₄.trans (h4₂.trans h4₁)
  refine ⟨k₁ + (k₂ + (1 + k₄)), cfg₄, ?_, hl₄, hregchain, h4chain⟩
  have h_add1 := wl_orbit_add (M := k₂ + (1 + k₄)) horb₁
  have h_add2 := wl_orbit_add (M := 1 + k₄) horb₂
  have h_add3 := wl_orbit_add (M := k₄) horb₃
  rw [h_add1, h_add2, h_add3]
  exact horb₄

-- ================= Stage 3: the route fact =================

/-- **POST_S(89) route fact with TMARK2@4 carry — inc 13a headline.** From any POST_S(89)
config with reg.B = none and TMARK2@4 = tmark2, some orbit reaches DRIVER_B(130) with
reg.B = none and TMARK2@4 = tmark2. All three POST_S branches covered ungated: zero-width
(nil/true head) exits in one step; dual-fuel (false head) runs the drain pipeline + A-loop
iteration, both @4-carrying. No @10 conjunct — nothing downstream of DRIVER_B reads it. -/
theorem wl_A_post_89_route_tmark2 : ∀ (tmark2 : List Bool), ∀ (cfg : walkPhaseTM.Cfg),
    cfg.l = some (89 : Fin 168) → cfg.var.2.1 = none → cfg.stk (4 : Fin 27) = tmark2 →
    ∃ (N : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit N cfg = some c' ∧
      c'.l = some (130 : Fin 168) ∧ c'.var.2.1 = none ∧
      c'.stk (4 : Fin 27) = tmark2 := by
  intro tmark2 cfg h89 hnone h4
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (89 : Fin 168) := by simpa using h89
  subst hl0
  cases hS : S (10 : Fin 27) with
  | nil =>
    -- Zero-width (no fuel): one step to DRIVER_B(130); @4 + pos-2 carried definitionally
    have horb := wl_orbit1_of_step_eq (wl_post_s_none_gen v S hS)
    refine ⟨1, _, horb, rfl, ?_, ?_⟩
    · exact hnone
    · exact h4
  | cons b rest =>
    cases b with
    | true =>
      -- Zero-width (mode bit): one step to DRIVER_B(130)
      have horb := wl_orbit1_of_step_eq (wl_post_s_true_gen rest v S hS)
      refine ⟨1, _, horb, rfl, ?_, ?_⟩
      · exact hnone
      · exact h4
    | false =>
      -- Dual-fuel: POST_S → AW_A(87), drain pipeline → MAT_SEL(116), A-loop iteration → 130
      have horb₁ := wl_orbit1_of_step_eq (wl_post_s_false_gen rest v S hS)
      obtain ⟨k, c₁₁₆, horb₂, hl₂, hreg₂, h4₂⟩ :=
        wl_A_drain_pipeline_exit_reg_tmark2
          (cfg := ⟨some (87 : Fin 168), (some false, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
            Function.update S (10 : Fin 27) rest⟩) rfl
      have hreg₈₇ : c₁₁₆.var.2.1 = none := Eq.trans hreg₂ hnone
      -- @4 at c₁₁₆: pipeline conjunct + step-89 update-tower read-off (slot 4 ≠ 10) + h4
      have h4c₁₁₆ : c₁₁₆.stk (4 : Fin 27) = tmark2 := Eq.trans h4₂ h4
      obtain ⟨N, c₁₃₀, horb₃, hl₃, _, hreg₃, h4₃⟩ :=
        wl_A_cycle_iteration_tmark2 (c₁₁₆.stk (10 : Fin 27)) tmark2 c₁₁₆ hl₂ rfl hreg₈₇ h4c₁₁₆
      have p₁ := wl_orbit_add (M := k + N) horb₁
      have p₂ := wl_orbit_add (M := N) horb₂
      refine ⟨1 + (k + N), c₁₃₀, Eq.trans p₁ (Eq.trans p₂ horb₃), hl₃, hreg₃, h4₃⟩

-- ================= Stage 4: B-side — visit-consume + fuel iteration with @4 =================

/-- **B cell-path non-writer bridge.** Every config on a B cell path (compute labels
{117,118,119}, chain labels [120,129], or the 131 dispatch) is off the slot-4 writer set
{26, 28, 130, 155}. Mirror of `wlNonWriter4_of_span_label` (A-span); omega read-offs on
`congrArg Fin.val`. -/
theorem wl_b_cellpath_nonwriter4 {cfg : walkPhaseTM.Cfg} (hcell : wlBCellPathLabel cfg) :
    wlNonWriter4 cfg := by
  rcases hcell with ⟨l, hl, hv⟩ | ⟨l, hl, hlo, hhi⟩ | hl
  · refine ⟨l, hl, ?_, ?_, ?_, ?_⟩ <;>
      intro h <;> have hv' := congrArg Fin.val h <;>
      rcases hv with h1 | h2 | h3 <;> omega
  · refine ⟨l, hl, ?_, ?_, ?_, ?_⟩ <;>
      intro h <;> have hv' := congrArg Fin.val h <;> omega
  · exact ⟨(131 : Fin 168), hl,
      (by decide : (131 : Fin 168) ≠ (26 : Fin 168)),
      (by decide : (131 : Fin 168) ≠ (28 : Fin 168)),
      (by decide : (131 : Fin 168) ≠ (130 : Fin 168)),
      (by decide : (131 : Fin 168) ≠ (155 : Fin 168))⟩

/-- **B-driver visit-consume with TMARK2@4 carry.** One B visit (130 → cell path → 130)
consumes one BRUN marker and carries reg.B = none AND TMARK2@4. The first step updates @7
only (slot-4 read-off definitional); the tail orbit stays on cell-path labels, so
`wl_orbit_tmark2_const_nonwriters` + the bridge lemma carry @4 across it. -/
theorem wl_bdriver_visit_consume_gen_tmark2 (v : CCReg) (marker : Bool) (bRest : List Bool)
    (stk : Fin 27 → List Bool) (h7 : stk (7 : Fin 27) = marker :: bRest)
    (hb : v.2.1 = none) :
    ∃ (N : ℕ) (cfg₂ : walkPhaseTM.Cfg),
      wlOrbit N.succ ⟨some (130 : Fin 168), v, stk⟩ = some cfg₂ ∧
      cfg₂.l = some (130 : Fin 168) ∧
      cfg₂.stk (7 : Fin 27) = bRest ∧
      cfg₂.var.2.1 = none ∧
      cfg₂.stk (4 : Fin 27) = stk (4 : Fin 27) := by
  have hstep₀ := wl_bdriver_some_gen v marker bRest stk h7
  let cfg₁ : walkPhaseTM.Cfg := ⟨some (131 : Fin 168),
    (some marker, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), Function.update stk (7 : Fin 27) bRest⟩
  have hcell₁ : wlBCellPathLabel cfg₁ := Or.inr (Or.inr rfl)
  have hb₁ : cfg₁.var.2.1 = none := hb
  have hreach : wlReachesLabel (130 : Fin 168) cfg₁ := wl_b_cell_reaches_driver hcell₁ hb₁
  obtain ⟨N, hreach_N, hmin_N⟩ := wl_orbit_least_label hreach
  have hrangecfg₁ : ∀ j < N, ∃ c, wlOrbit j cfg₁ = some c ∧ wlBCellPathLabel c := by
    intro j hj
    obtain ⟨c, horbit_j, hrange_j, _⟩ :=
      wl_b_orbit_cell_upto_first_driver hcell₁ hb₁ hmin_N j (by omega)
    rcases hrange_j with hcell_c | h130_c
    · exact ⟨c, horbit_j, hcell_c⟩
    · exfalso
      have hlabel : wlOrbitLabel j cfg₁ = some (130 : Fin 168) := by
        show (wlOrbit j cfg₁).bind (fun x => x.l) = some (130 : Fin 168)
        rw [horbit_j]
        exact h130_c
      exact hmin_N j hj hlabel
  -- @4 range hypothesis: bridge cell-path membership to the writer-set complement
  have hrangecfg₁' : ∀ j < N, ∃ c, wlOrbit j cfg₁ = some c ∧ wlNonWriter4 c := by
    intro j hj
    obtain ⟨c, horbit_j, hcell_j⟩ := hrangecfg₁ j hj
    exact ⟨c, horbit_j, wl_b_cellpath_nonwriter4 hcell_j⟩
  obtain ⟨c₂, horbit_N, hc₂l⟩ := wl_orbit_label_eq_some hreach_N
  have htmark : c₂.stk (7 : Fin 27) = cfg₁.stk (7 : Fin 27) :=
    wl_b_orbit_brun_const N hrangecfg₁ c₂ horbit_N
  have hc₁stk7 : cfg₁.stk (7 : Fin 27) = bRest := rfl
  -- @4 carry across the tail orbit (cfg₁ is at label 131; all prefixes j < N are cell-path)
  have htmark4 : c₂.stk (4 : Fin 27) = cfg₁.stk (4 : Fin 27) :=
    wl_orbit_tmark2_const_nonwriters N hrangecfg₁' c₂ horbit_N
  -- reg.B conjunct: the closure's index-N config IS c₂ (same orbit equation), conjunct transfers
  obtain ⟨cN, horbitN', _, hbcN⟩ :=
    wl_b_orbit_cell_upto_first_driver hcell₁ hb₁ hmin_N N (by omega)
  have hcN : c₂ = cN := Option.some.inj (Eq.trans horbit_N.symm horbitN')
  have hbc₂ : c₂.var.2.1 = none := by rw [hcN]; exact hbcN
  refine ⟨N, c₂, ?_, hc₂l, htmark.trans hc₁stk7, hbc₂, htmark4⟩
  have hcomp := wl_orbit_succ hstep₀ N
  rw [hcomp]
  exact horbit_N

/-- **B fuel iteration with TMARK2@4 carry.** For every BRUN list and every TMARK2 value, any
DRIVER_B(130) config with reg.B = none and @4 = tmark2 has an orbit reaching a label-130
config with @7 = [], reg.B = none, AND @4 = tmark2. The visit-consume step preserves @4 (first
step updates @7 only; tail stays on cell-path labels), so the induction threads the value form. -/
theorem wl_B_fuel_iterate_aux_tmark2 : ∀ (brest : List Bool) (tmark2 : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (130 : Fin 168) → cfg.stk (7 : Fin 27) = brest →
      cfg.var.2.1 = none → cfg.stk (4 : Fin 27) = tmark2 →
      ∃ (k : ℕ) (cfg' : walkPhaseTM.Cfg),
        wlOrbit k cfg = some cfg' ∧ cfg'.l = some (130 : Fin 168) ∧
        cfg'.stk (7 : Fin 27) = [] ∧ cfg'.var.2.1 = none ∧
        cfg'.stk (4 : Fin 27) = tmark2 := by
  intro brest
  induction brest with
  | nil =>
    intro tmark2 cfg h130 hstk hb h4
    refine ⟨0, cfg, ?_, h130, hstk, hb, h4⟩
    show wlOrbit 0 cfg = some cfg
    rfl
  | cons marker bRest ih =>
    intro tmark2 cfg h130 hstk hb h4
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (130 : Fin 168) := by simpa using h130
    subst hl0
    obtain ⟨N, cfg₂, horbit, hc₂l, hc₂stk, hc₂b, hc₂4⟩ :=
      wl_bdriver_visit_consume_gen_tmark2 v marker bRest S hstk hb
    obtain ⟨k', c'', horbit', hc''l, hc''stk, hc''b, hc''4⟩ :=
      ih tmark2 cfg₂ hc₂l hc₂stk hc₂b (hc₂4.trans h4)
    -- Orbit composition WITHOUT rw on horbit (Λ/Fin 168 transparency boundary — same chain
    -- as wl_B_fuel_iterate_aux): type-directed Eq.trans/congrArg + iterate_add/comp_apply.
    have hcomp : wlOrbit (k' + N.succ) ⟨some (130 : Fin 168), v, S⟩ = some c'' := by
      have h2 : (flip bind walkPhaseTM.step)^[N.succ]
          (some ⟨some (130 : Fin 168), v, S⟩) = some cfg₂ := horbit
      have h3 : (flip bind walkPhaseTM.step)^[k'] (some cfg₂) = some c'' := horbit'
      have h4' : (flip bind walkPhaseTM.step)^[k']
          ((flip bind walkPhaseTM.step)^[N.succ]
            (some ⟨some (130 : Fin 168), v, S⟩)) = some c'' :=
        Eq.trans (congrArg _ h2) h3
      have h1 : (flip bind walkPhaseTM.step)^[k' + N.succ]
          (some ⟨some (130 : Fin 168), v, S⟩) =
        (flip bind walkPhaseTM.step)^[k']
          ((flip bind walkPhaseTM.step)^[N.succ]
            (some ⟨some (130 : Fin 168), v, S⟩)) := by
        rw [Function.iterate_add, Function.comp_apply]
      exact Eq.trans h1 h4'
    refine ⟨k' + N.succ, c'', hcomp, hc''l, hc''stk, hc''b, hc''4⟩

/-- **B fuel iteration (config form), TMARK2@4 carry.** From any DRIVER_B(130) config with
reg.B = none and TMARK2@4 = tmark2, some orbit reaches a label-130 config with BRUN@7 = [],
reg.B = none, AND TMARK2@4 = tmark2. This is the seed conjunct B.3 correspondence needs:
the @4 value arriving from region A survives B's fuel consumption untouched, so the none-step
handoff (`wl_bdriver_none_step`, +1 for cells(R)) seeds R with exactly T+1 markers. -/
theorem wl_B_fuel_iterate_tmark2 {cfg : walkPhaseTM.Cfg} (h130 : cfg.l = some (130 : Fin 168))
    (hb : cfg.var.2.1 = none) (tmark2 : List Bool) (h4 : cfg.stk (4 : Fin 27) = tmark2) :
    ∃ (k : ℕ) (cfg' : walkPhaseTM.Cfg),
      wlOrbit k cfg = some cfg' ∧ cfg'.l = some (130 : Fin 168) ∧
      cfg'.stk (7 : Fin 27) = [] ∧ cfg'.var.2.1 = none ∧
      cfg'.stk (4 : Fin 27) = tmark2 :=
  wl_B_fuel_iterate_aux_tmark2 (cfg.stk (7 : Fin 27)) tmark2 cfg h130 rfl hb h4

#print axioms wl_A_rfwd_empty_aux_reg_tmark2
#print axioms wl_A_rfwd_empty_reg_tmark2
#print axioms wl_A_scr_empty_aux_reg_tmark2
#print axioms wl_A_scr_empty_reg_tmark2
#print axioms wl_A_runw_empty_aux_reg_tmark2
#print axioms wl_A_runw_empty_reg_tmark2
#print axioms wl_A_drain_pipeline_exit_reg_tmark2
#print axioms wl_A_post_89_route_tmark2
#print axioms wl_b_cellpath_nonwriter4
#print axioms wl_bdriver_visit_consume_gen_tmark2
#print axioms wl_B_fuel_iterate_aux_tmark2
#print axioms wl_B_fuel_iterate_tmark2
