import WalkLedger

open Turing StateTransition TM2 Stmt

/-!
# Probe: MAT cluster range closure + J2a leg stitch (B.4 skeleton-stitch arc, inc 2)

Second missing range-closure region: the MAT cluster + CTR_SEED path from MAT_L_BRANCH(36) to
L-DRIVER(59). Label path (from `wl_mat_cluster_reaches_159`'s structure):
* PF branch (BLANK head false): 36 → 37 →[drain PF@12]→ 38 →[drain SCR@11]→ 159
* PT branch (BLANK head true):  36 → 39 →[drain PT@13]→ 40 →[drain SCR@11]→ 159
* CTR_SEED: 159 →[drain STR@14 → SCR@11]→ 159* →(empty)→ 160 →[drain SCR@11]→ 160* →(empty)→ **59**

Successor audit (every branch from a landed generic δ fact; all drains are pure self-loops):
* 37 (MAT_PF_A):  @12 cons → 37; nil → 38   (`wl_mat_pf_a_{some,none}_gen`)
* 38 (MAT_PF_B):  @11 cons → 38; nil → 159  (`wl_mat_pf_b_{some,none}_gen`)
* 39 (MAT_PT_A):  @13 cons → 39; nil → 40   (`wl_mat_pt_a_{some,none}_gen`)
* 40 (MAT_PT_B):  @11 cons → 40; nil → 159  (`wl_mat_pt_b_{some,none}_gen`)
* 159 (CTR_P1):   @14 cons → 159; nil → 160 (`wl_ctr_seed_p1_{some,none}_gen`)
* 160 (CTR_P2):   @11 cons → 160; nil → **59** (`wl_ctr_seed_p2_{some,none}_gen`, exit)

Design note: label 36 is EXCLUDED from the closure range — its δ empty-@26 branch halts
(no some-successor), so the dispatch step is peeled separately in the leg stitch under the
@26 = b::rest gate. The closure covers the post-dispatch labels {37, 38, 39, 40, 159, 160},
all unconditional-successor and all non-writers (∉ {26, 28, 130, 155}).
-/

/-- **MAT drain range predicate.** Post-dispatch labels of the MAT cluster + CTR_SEED path:
PF branch {37, 38}, PT branch {39, 40}, seed passes {159, 160}. Label 36 (dispatch) is excluded —
its empty-@26 δ branch halts; the stitch peels it separately under the BLANK gate. -/
def wlMatDrainLabel (c : walkPhaseTM.Cfg) : Prop :=
  c.l = some (37 : Fin 168) ∨ c.l = some (38 : Fin 168) ∨ c.l = some (39 : Fin 168) ∨
    c.l = some (40 : Fin 168) ∨ c.l = some (159 : Fin 168) ∨ c.l = some (160 : Fin 168)

/-- **MAT drain successor audit (liveness + range closure, one case-split).** Every config at a
post-dispatch label has an explicit some-successor whose label is again in the range or is the
exit 59. -/
theorem wl_mat_drain_succ {cfg : walkPhaseTM.Cfg} (hdrain : wlMatDrainLabel cfg) :
    ∃ cfg', walkPhaseTM.step cfg = some cfg' ∧
      (wlMatDrainLabel cfg' ∨ cfg'.l = some (59 : Fin 168)) := by
  rcases cfg with ⟨l0, v, S⟩
  rcases hdrain with h37 | h38 | h39 | h40 | h159 | h160
  · -- MAT_PF_A(37): @12 cons → self-loop; nil → MAT_PF_B(38)
    have hl : l0 = some (37 : Fin 168) := h37
    subst hl
    cases hS12 : S (12 : Fin 27) with
    | nil =>
      refine ⟨_, wl_mat_pf_a_none_gen v S hS12, Or.inl ?_⟩
      exact Or.inr (Or.inl rfl)
    | cons b rest =>
      refine ⟨_, wl_mat_pf_a_some_gen v b rest S hS12, Or.inl ?_⟩
      exact Or.inl rfl
  · -- MAT_PF_B(38): @11 cons → self-loop; nil → CTR_SEED(159)
    have hl : l0 = some (38 : Fin 168) := h38
    subst hl
    cases hS11 : S (11 : Fin 27) with
    | nil =>
      refine ⟨_, wl_mat_pf_b_none_gen v S hS11, Or.inl ?_⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    | cons b rest =>
      refine ⟨_, wl_mat_pf_b_some_gen v b rest S hS11, Or.inl ?_⟩
      exact Or.inr (Or.inl rfl)
  · -- MAT_PT_A(39): @13 cons → self-loop; nil → MAT_PT_B(40)
    have hl : l0 = some (39 : Fin 168) := h39
    subst hl
    cases hS13 : S (13 : Fin 27) with
    | nil =>
      refine ⟨_, wl_mat_pt_a_none_gen v S hS13, Or.inl ?_⟩
      exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | cons b rest =>
      refine ⟨_, wl_mat_pt_a_some_gen v b rest S hS13, Or.inl ?_⟩
      exact Or.inr (Or.inr (Or.inl rfl))
  · -- MAT_PT_B(40): @11 cons → self-loop; nil → CTR_SEED(159)
    have hl : l0 = some (40 : Fin 168) := h40
    subst hl
    cases hS11 : S (11 : Fin 27) with
    | nil =>
      refine ⟨_, wl_mat_pt_b_none_gen v S hS11, Or.inl ?_⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    | cons b rest =>
      refine ⟨_, wl_mat_pt_b_some_gen v b rest S hS11, Or.inl ?_⟩
      exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · -- CTR_SEED P1(159): @14 cons → self-loop; nil → P2(160)
    have hl : l0 = some (159 : Fin 168) := h159
    subst hl
    cases hS14 : S (14 : Fin 27) with
    | nil =>
      refine ⟨_, wl_ctr_seed_p1_none_gen v S hS14, Or.inl ?_⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    | cons b rest =>
      refine ⟨_, wl_ctr_seed_p1_some_gen v b rest S hS14, Or.inl ?_⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · -- CTR_SEED P2(160): @11 cons → self-loop; nil → L-DRIVER(59) — the exit
    have hl : l0 = some (160 : Fin 168) := h160
    subst hl
    cases hS11 : S (11 : Fin 27) with
    | nil =>
      refine ⟨_, wl_ctr_seed_p2_none_gen v S hS11, Or.inr rfl⟩
    | cons b rest =>
      refine ⟨_, wl_ctr_seed_p2_some_gen v b rest S hS11, Or.inl ?_⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

/-- MAT drain labels are never TMARK2@4 writers: 37–40, 159, 160 ∉ {26, 28, 130, 155}. -/
theorem wlNonWriter4_of_mat_drain {c : walkPhaseTM.Cfg} (hdrain : wlMatDrainLabel c) :
    wlNonWriter4 c := by
  rcases hdrain with h37 | h38 | h39 | h40 | h159 | h160
  · exact ⟨(37 : Fin 168), h37,
      (by decide : (37 : Fin 168) ≠ (26 : Fin 168)),
      (by decide : (37 : Fin 168) ≠ (28 : Fin 168)),
      (by decide : (37 : Fin 168) ≠ (130 : Fin 168)),
      (by decide : (37 : Fin 168) ≠ (155 : Fin 168))⟩
  · exact ⟨(38 : Fin 168), h38,
      (by decide : (38 : Fin 168) ≠ (26 : Fin 168)),
      (by decide : (38 : Fin 168) ≠ (28 : Fin 168)),
      (by decide : (38 : Fin 168) ≠ (130 : Fin 168)),
      (by decide : (38 : Fin 168) ≠ (155 : Fin 168))⟩
  · exact ⟨(39 : Fin 168), h39,
      (by decide : (39 : Fin 168) ≠ (26 : Fin 168)),
      (by decide : (39 : Fin 168) ≠ (28 : Fin 168)),
      (by decide : (39 : Fin 168) ≠ (130 : Fin 168)),
      (by decide : (39 : Fin 168) ≠ (155 : Fin 168))⟩
  · exact ⟨(40 : Fin 168), h40,
      (by decide : (40 : Fin 168) ≠ (26 : Fin 168)),
      (by decide : (40 : Fin 168) ≠ (28 : Fin 168)),
      (by decide : (40 : Fin 168) ≠ (130 : Fin 168)),
      (by decide : (40 : Fin 168) ≠ (155 : Fin 168))⟩
  · exact ⟨(159 : Fin 168), h159,
      (by decide : (159 : Fin 168) ≠ (26 : Fin 168)),
      (by decide : (159 : Fin 168) ≠ (28 : Fin 168)),
      (by decide : (159 : Fin 168) ≠ (130 : Fin 168)),
      (by decide : (159 : Fin 168) ≠ (155 : Fin 168))⟩
  · exact ⟨(160 : Fin 168), h160,
      (by decide : (160 : Fin 168) ≠ (26 : Fin 168)),
      (by decide : (160 : Fin 168) ≠ (28 : Fin 168)),
      (by decide : (160 : Fin 168) ≠ (130 : Fin 168)),
      (by decide : (160 : Fin 168) ≠ (155 : Fin 168))⟩

/-- **MAT drain range closure up to first L-DRIVER.** Mirror of `wl_psv_orbit_upto_mat`: from a
post-dispatch config, every orbit index up to the first 59-reach carries a config whose label is in
the drain range or is 59. -/
theorem wl_mat_orbit_upto_driver {cfg : walkPhaseTM.Cfg} (hdrain0 : wlMatDrainLabel cfg)
    {N : ℕ} (hmin : ∀ m < N, wlOrbitLabel m cfg ≠ some (59 : Fin 168)) :
    ∀ j ≤ N, ∃ c, wlOrbit j cfg = some c ∧
      (wlMatDrainLabel c ∨ c.l = some (59 : Fin 168)) := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨cfg, rfl, Or.inl hdrain0⟩
  | succ k ih =>
    intro hk1
    obtain ⟨c, horbit_k, hrange_k⟩ := ih (by omega)
    rcases hrange_k with hdrain_c | h59_c
    · -- drain config: successor exists and stays in range
      obtain ⟨c', hseq, hrange'⟩ := wl_mat_drain_succ hdrain_c
      have horbit_k1 : wlOrbit k.succ cfg = some c' := by
        have h1 := wl_orbit_succ_bind k cfg
        rw [horbit_k] at h1
        have h2 : (some c) >>= walkPhaseTM.step = walkPhaseTM.step c := rfl
        rw [h2, hseq] at h1
        exact h1
      exact ⟨c', horbit_k1, hrange'⟩
    · -- 59-reach before N contradicts first-reach minimality
      exfalso
      have hlabel : wlOrbitLabel k cfg = some (59 : Fin 168) := by
        show (wlOrbit k cfg).bind (fun x => x.l) = some (59 : Fin 168)
        rw [horbit_k]
        exact h59_c
      exact hmin k (by omega) hlabel

/-- **J2a leg stitch: MAT_L_BRANCH(36) → L-DRIVER(59) carrying TMARK2@4.** From any config at
MAT dispatch(36) with BLANK@26 = b :: rest, some orbit reaches label 59 with slot 4 unchanged.
Composition: dispatch step peeled under the gate (branch false → PF drain 37 → 38; true → PT drain
39 → 40), cluster + CTR_SEED reachability (`wl_mat_pf_a_reaches_38` / `wl_mat_pf_b_reaches_159` /
`wl_ctr_seed_reaches_59`, PT twins) for the least-label witness, MAT drain closure +
`wl_orbit_tmark2_const_nonwriters` for the invariance, and the structural lift for the dispatch
step's own @4 preservation. Second leg of the cells(R)=T+1 skeleton stitch. -/
theorem wl_mat_leg_tmark2 {cfg : walkPhaseTM.Cfg} (h36 : cfg.l = some (36 : Fin 168))
    (b : Bool) (rest : List Bool) (h26 : cfg.stk (26 : Fin 27) = b :: rest) :
    ∃ (N : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit N cfg = some c' ∧
      c'.l = some (59 : Fin 168) ∧ c'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (36 : Fin 168) := h36
  subst hl0
  cases b with
  | false =>
    -- PF path: dispatch → 37, drain PF@12 → 38, drain SCR@11 → 159, CTR seed → 59
    have hstep₀ := wl_mat_l_branch_false_gen v rest S h26
    let cfg₁ : walkPhaseTM.Cfg := ⟨some (37 : Fin 168),
      (some false, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update (Function.update S (26 : Fin 27) rest)
        (26 : Fin 27) (false :: rest)⟩
    have hc₁l : cfg₁.l = some (37 : Fin 168) := rfl
    obtain ⟨k₁, c₂, horbit₁, hc₂l⟩ :=
      wl_mat_pf_a_reaches_38 (cfg₁.stk (12 : Fin 27)) cfg₁ hc₁l rfl
    obtain ⟨k₂, c₃, horbit₂, hc₃l⟩ :=
      wl_mat_pf_b_reaches_159 (c₂.stk (11 : Fin 27)) c₂ hc₂l rfl
    obtain ⟨k₃, c₄, horbit₃, hc₄l⟩ := wl_ctr_seed_reaches_59 hc₃l
    have hcomp₁₂ : wlOrbit (k₁ + k₂) cfg₁ = some c₃ := by
      rw [wl_orbit_add horbit₁]
      exact horbit₂
    have hcomp₁₂₃ : wlOrbit (k₁ + k₂ + k₃) cfg₁ = some c₄ := by
      rw [wl_orbit_add hcomp₁₂]
      exact horbit₃
    have hreach₁ : wlReachesLabel (59 : Fin 168) cfg₁ := by
      refine ⟨k₁ + k₂ + k₃, ?_⟩
      show (wlOrbit (k₁ + k₂ + k₃) cfg₁).bind (fun x => x.l) = some (59 : Fin 168)
      rw [hcomp₁₂₃]
      exact hc₄l
    obtain ⟨N₁, hN1reach, hN1min⟩ := wl_orbit_least_label hreach₁
    have hdrain₀ : wlMatDrainLabel cfg₁ := Or.inl hc₁l
    obtain ⟨c', hc'orbit, hrangeN⟩ :=
      wl_mat_orbit_upto_driver hdrain₀ hN1min N₁ (Nat.le_refl N₁)
    rcases hrangeN with hdrainN | h59N
    · -- drain config at N₁ contradicts first-reach of 59 at N₁
      exfalso
      have h1 : wlOrbitLabel N₁ cfg₁ = c'.l := by
        show (wlOrbit N₁ cfg₁).bind (fun x => x.l) = c'.l
        rw [hc'orbit]
        rfl
      rw [hN1reach] at h1
      have h2 : c'.l = some (59 : Fin 168) := h1.symm
      rcases hdrainN with h | h | h | h | h | h
      · exact (by decide : (37 : Fin 168) ≠ (59 : Fin 168))
          (Option.some.inj (h.symm.trans h2))
      · exact (by decide : (38 : Fin 168) ≠ (59 : Fin 168))
          (Option.some.inj (h.symm.trans h2))
      · exact (by decide : (39 : Fin 168) ≠ (59 : Fin 168))
          (Option.some.inj (h.symm.trans h2))
      · exact (by decide : (40 : Fin 168) ≠ (59 : Fin 168))
          (Option.some.inj (h.symm.trans h2))
      · exact (by decide : (159 : Fin 168) ≠ (59 : Fin 168))
          (Option.some.inj (h.symm.trans h2))
      · exact (by decide : (160 : Fin 168) ≠ (59 : Fin 168))
          (Option.some.inj (h.symm.trans h2))
    · -- lift @4 along the drain orbit, peel the dispatch step, compose
      have hlift := wl_orbit_tmark2_const_nonwriters N₁ (by
        intro j hj
        obtain ⟨c, horbit_j, hrangaj⟩ := wl_mat_orbit_upto_driver hdrain₀ hN1min j (by omega)
        rcases hrangaj with hcyclej | h59j
        · exact ⟨c, horbit_j, wlNonWriter4_of_mat_drain hcyclej⟩
        · exfalso
          have hlabel : wlOrbitLabel j cfg₁ = some (59 : Fin 168) := by
            show (wlOrbit j cfg₁).bind (fun x => x.l) = some (59 : Fin 168)
            rw [horbit_j]
            exact h59j
          exact hN1min j hj hlabel) c' hc'orbit
      have ht4 : touches4 (walkPhaseTM.m (36 : Fin 168)) = false :=
        m_touches_4_false (36 : Fin 168)
          (by decide : (36 : Fin 168) ≠ (26 : Fin 168))
          (by decide : (36 : Fin 168) ≠ (28 : Fin 168))
          (by decide : (36 : Fin 168) ≠ (130 : Fin 168))
          (by decide : (36 : Fin 168) ≠ (155 : Fin 168))
      have h4peel : cfg₁.stk (4 : Fin 27) =
          (⟨some (36 : Fin 168), v, S⟩ : walkPhaseTM.Cfg).stk (4 : Fin 27) :=
        wl_step_preserves_tmark2 (cfg := ⟨some (36 : Fin 168), v, S⟩) (cfg' := cfg₁)
          rfl hstep₀ ht4
      have hpeel : (flip bind walkPhaseTM.step)^[1]
          (some ⟨some (36 : Fin 168), v, S⟩) =
        walkPhaseTM.step ⟨some (36 : Fin 168), v, S⟩ := rfl
      have h1 : wlOrbit 1 ⟨some (36 : Fin 168), v, S⟩ = some cfg₁ := by
        show (flip bind walkPhaseTM.step)^[1]
            (some ⟨some (36 : Fin 168), v, S⟩) = some cfg₁
        rw [hpeel, hstep₀]
      have horb : wlOrbit (1 + N₁) ⟨some (36 : Fin 168), v, S⟩ = some c' :=
        (wl_orbit_add (M := N₁) h1).trans hc'orbit
      refine ⟨1 + N₁, c', horb, h59N, ?_⟩
      · exact hlift.trans h4peel
  | true =>
    -- PT path: dispatch → 39, drain PT@13 → 40, drain SCR@11 → 159, CTR seed → 59
    have hstep₀ := wl_mat_l_branch_true_gen v rest S h26
    let cfg₁ : walkPhaseTM.Cfg := ⟨some (39 : Fin 168),
      (some true, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update (Function.update S (26 : Fin 27) rest)
        (26 : Fin 27) (true :: rest)⟩
    have hc₁l : cfg₁.l = some (39 : Fin 168) := rfl
    obtain ⟨k₁, c₂, horbit₁, hc₂l⟩ :=
      wl_mat_pt_a_reaches_40 (cfg₁.stk (13 : Fin 27)) cfg₁ hc₁l rfl
    obtain ⟨k₂, c₃, horbit₂, hc₃l⟩ :=
      wl_mat_pt_b_reaches_159 (c₂.stk (11 : Fin 27)) c₂ hc₂l rfl
    obtain ⟨k₃, c₄, horbit₃, hc₄l⟩ := wl_ctr_seed_reaches_59 hc₃l
    have hcomp₁₂ : wlOrbit (k₁ + k₂) cfg₁ = some c₃ := by
      rw [wl_orbit_add horbit₁]
      exact horbit₂
    have hcomp₁₂₃ : wlOrbit (k₁ + k₂ + k₃) cfg₁ = some c₄ := by
      rw [wl_orbit_add hcomp₁₂]
      exact horbit₃
    have hreach₁ : wlReachesLabel (59 : Fin 168) cfg₁ := by
      refine ⟨k₁ + k₂ + k₃, ?_⟩
      show (wlOrbit (k₁ + k₂ + k₃) cfg₁).bind (fun x => x.l) = some (59 : Fin 168)
      rw [hcomp₁₂₃]
      exact hc₄l
    obtain ⟨N₁, hN1reach, hN1min⟩ := wl_orbit_least_label hreach₁
    have hdrain₀ : wlMatDrainLabel cfg₁ := Or.inr (Or.inr (Or.inl hc₁l))
    obtain ⟨c', hc'orbit, hrangeN⟩ :=
      wl_mat_orbit_upto_driver hdrain₀ hN1min N₁ (Nat.le_refl N₁)
    rcases hrangeN with hdrainN | h59N
    · exfalso
      have h1 : wlOrbitLabel N₁ cfg₁ = c'.l := by
        show (wlOrbit N₁ cfg₁).bind (fun x => x.l) = c'.l
        rw [hc'orbit]
        rfl
      rw [hN1reach] at h1
      have h2 : c'.l = some (59 : Fin 168) := h1.symm
      rcases hdrainN with h | h | h | h | h | h
      · exact (by decide : (37 : Fin 168) ≠ (59 : Fin 168))
          (Option.some.inj (h.symm.trans h2))
      · exact (by decide : (38 : Fin 168) ≠ (59 : Fin 168))
          (Option.some.inj (h.symm.trans h2))
      · exact (by decide : (39 : Fin 168) ≠ (59 : Fin 168))
          (Option.some.inj (h.symm.trans h2))
      · exact (by decide : (40 : Fin 168) ≠ (59 : Fin 168))
          (Option.some.inj (h.symm.trans h2))
      · exact (by decide : (159 : Fin 168) ≠ (59 : Fin 168))
          (Option.some.inj (h.symm.trans h2))
      · exact (by decide : (160 : Fin 168) ≠ (59 : Fin 168))
          (Option.some.inj (h.symm.trans h2))
    · have hlift := wl_orbit_tmark2_const_nonwriters N₁ (by
        intro j hj
        obtain ⟨c, horbit_j, hrangaj⟩ := wl_mat_orbit_upto_driver hdrain₀ hN1min j (by omega)
        rcases hrangaj with hcyclej | h59j
        · exact ⟨c, horbit_j, wlNonWriter4_of_mat_drain hcyclej⟩
        · exfalso
          have hlabel : wlOrbitLabel j cfg₁ = some (59 : Fin 168) := by
            show (wlOrbit j cfg₁).bind (fun x => x.l) = some (59 : Fin 168)
            rw [horbit_j]
            exact h59j
          exact hN1min j hj hlabel) c' hc'orbit
      have ht4 : touches4 (walkPhaseTM.m (36 : Fin 168)) = false :=
        m_touches_4_false (36 : Fin 168)
          (by decide : (36 : Fin 168) ≠ (26 : Fin 168))
          (by decide : (36 : Fin 168) ≠ (28 : Fin 168))
          (by decide : (36 : Fin 168) ≠ (130 : Fin 168))
          (by decide : (36 : Fin 168) ≠ (155 : Fin 168))
      have h4peel : cfg₁.stk (4 : Fin 27) =
          (⟨some (36 : Fin 168), v, S⟩ : walkPhaseTM.Cfg).stk (4 : Fin 27) :=
        wl_step_preserves_tmark2 (cfg := ⟨some (36 : Fin 168), v, S⟩) (cfg' := cfg₁)
          rfl hstep₀ ht4
      have hpeel : (flip bind walkPhaseTM.step)^[1]
          (some ⟨some (36 : Fin 168), v, S⟩) =
        walkPhaseTM.step ⟨some (36 : Fin 168), v, S⟩ := rfl
      have h1 : wlOrbit 1 ⟨some (36 : Fin 168), v, S⟩ = some cfg₁ := by
        show (flip bind walkPhaseTM.step)^[1]
            (some ⟨some (36 : Fin 168), v, S⟩) = some cfg₁
        rw [hpeel, hstep₀]
      have horb : wlOrbit (1 + N₁) ⟨some (36 : Fin 168), v, S⟩ = some c' :=
        (wl_orbit_add (M := N₁) h1).trans hc'orbit
      refine ⟨1 + N₁, c', horb, h59N, ?_⟩
      · exact hlift.trans h4peel

#print axioms wlMatDrainLabel
#print axioms wl_mat_drain_succ
#print axioms wlNonWriter4_of_mat_drain
#print axioms wl_mat_orbit_upto_driver
#print axioms wl_mat_leg_tmark2