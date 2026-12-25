import WalkLedger

open Turing StateTransition TM2 Stmt

/-!
# Probe: L-region range closure + J2b leg stitch (B.4 skeleton-stitch arc, inc 3)

Third range-closure region: the L fuel iterate from L-DRIVER(59) to A-ENTRY(79). Label path
(from `wl_L_fuel_iterate` + `wl_L_exit_reaches_79` structure):
* DRIVER(59) with TMARK@5 = marker :: tRest → SKELETON(60), pops @5 (`wl_ldriver_some_gen`)
* cell path (compute 41–43 ∨ chain 44–58 ∨ skeleton 60) → cell path ∨ 59
  (`wl_cell_succ_label` / `wl_cell_succ_exists` — landed closure machinery, reused as-is)
* DRIVER(59) with TMARK@5 = [] → CONST_DRAIN_A(161) (`wl_ldriver_none_step`)
* 161 with CONST@16 = b :: rest → self-loop at 161 (`wl_const_drain_a_some_gen`)
* 161 with CONST@16 = [] → A-ENTRY(79) — the exit (`wl_const_drain_a_none_gen`)

The fuel iterate cycles 59 → cell path → 59 consuming one marker per visit until @5 = [], then
exits via 161. Range predicate `wlLRegionLabel` = wlCellPathLabel ∨ 59 ∨ 161; every label is a
non-writer (chain interval 44–58 and compute values 41–43 sit strictly between the low writers
{26, 28} and high writers {130, 155}; 59/60/161 by decide).

Unlike the MAT leg, no step is peeled here: the leg starts at 59, which is inside the range, so
the orbit lift applies directly with no dispatch gate.
-/

/-- **L-region label predicate.** Cell path (compute 41–43 ∨ chain 44–58 ∨ skeleton 60), L-DRIVER(59),
or CONST_DRAIN_A(161) — every label on the fuel-iterate-to-exit orbit. Exit target A-ENTRY(79) is
outside the range (reached only from 161-nil). -/
def wlLRegionLabel (c : walkPhaseTM.Cfg) : Prop :=
  wlCellPathLabel c ∨ c.l = some (59 : Fin 168) ∨ c.l = some (161 : Fin 168)

/-- **No L-region label is A-ENTRY(79).** The exit is reachable only from the 161-nil step, so a
region config never carries label 79 — used to contradict first-reach minimality. -/
theorem wl_l_region_ne_79 {c : walkPhaseTM.Cfg} (hL : wlLRegionLabel c) :
    c.l ≠ some (79 : Fin 168) := by
  intro h79
  rcases hL with hcell | h59 | h161
  · rcases hcell with hcomp | hchain | h60
    · obtain ⟨l, hl, hlo⟩ := hcomp
      have hl79 : l = (79 : Fin 168) := Option.some.inj (hl.symm.trans h79)
      subst hl79
      rcases hlo with h41 | h42 | h43
      · exact absurd h41 (by decide)
      · exact absurd h42 (by decide)
      · exact absurd h43 (by decide)
    · obtain ⟨l, hl, hlo1, hlo2⟩ := hchain
      have hl79 : l = (79 : Fin 168) := Option.some.inj (hl.symm.trans h79)
      subst hl79
      exact absurd hlo2 (by decide)
    · have h6079 : (60 : Fin 168) = (79 : Fin 168) :=
        Option.some.inj (h60.symm.trans h79)
      exact absurd h6079 (by decide)
  · have h5979 : (59 : Fin 168) = (79 : Fin 168) :=
      Option.some.inj (h59.symm.trans h79)
    exact absurd h5979 (by decide)
  · have h16179 : (161 : Fin 168) = (79 : Fin 168) :=
      Option.some.inj (h161.symm.trans h79)
    exact absurd h16179 (by decide)

/-- **L-region successor audit (liveness + range closure, one case-split).** Every L-region config
has an explicit some-successor whose label is again in the range or is the exit 79. -/
theorem wl_l_region_succ {cfg : walkPhaseTM.Cfg} (hL : wlLRegionLabel cfg) :
    ∃ cfg', walkPhaseTM.step cfg = some cfg' ∧
      (wlLRegionLabel cfg' ∨ cfg'.l = some (79 : Fin 168)) := by
  rcases hL with hcell | h59 | h161
  · -- cell path: landed successor machinery, labels stay in cell path or return to 59
    obtain ⟨c', hseq⟩ := wl_cell_succ_exists hcell
    refine ⟨c', hseq, ?_⟩
    have hsucc := wl_cell_succ_label hcell hseq
    rcases hsucc with hcell' | h59'
    · exact Or.inl (Or.inl hcell')
    · exact Or.inl (Or.inr (Or.inl h59'))
  · -- DRIVER(59): split on TMARK@5
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (59 : Fin 168) := by simpa using h59
    subst hl0
    cases hS5 : S (5 : Fin 27) with
    | cons marker tRest =>
      -- consume one marker → SKELETON(60), inside the cell path
      refine ⟨_, wl_ldriver_some_gen v marker tRest S hS5, ?_⟩
      exact Or.inl (Or.inl (Or.inr (Or.inr rfl)))
    | nil =>
      -- exit step → CONST_DRAIN_A(161)
      obtain ⟨c', hseq, hc'l⟩ :=
        wl_ldriver_none_step (cfg := ⟨some (59 : Fin 168), v, S⟩) rfl hS5
      refine ⟨c', hseq, ?_⟩
      exact Or.inl (Or.inr (Or.inr hc'l))
  · -- CONST_DRAIN_A(161): split on CONST@16
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (161 : Fin 168) := by simpa using h161
    subst hl0
    cases hS16 : S (16 : Fin 27) with
    | cons b rest =>
      -- discard step: self-loop at 161
      refine ⟨_, wl_const_drain_a_some_gen v b rest S hS16, ?_⟩
      exact Or.inl (Or.inr (Or.inr rfl))
    | nil =>
      -- drain exhausted → A-ENTRY(79): the exit
      refine ⟨_, wl_const_drain_a_none_gen v S hS16, ?_⟩
      exact Or.inr rfl

/-- Every L-region label is a TMARK2@4 non-writer: compute 41–43 and chain 44–58 sit strictly
between the low writers {26, 28} and high writers {130, 155}; skeleton 60, driver 59 and
CONST_DRAIN_A 161 by decide. -/
theorem wlNonWriter4_of_l_region {c : walkPhaseTM.Cfg} (hL : wlLRegionLabel c) :
    wlNonWriter4 c := by
  rcases hL with hcell | h59 | h161
  · rcases hcell with hcomp | hchain | h60
    · obtain ⟨l, hl, hlo⟩ := hcomp
      rcases hlo with h41 | h42 | h43 <;>
        refine ⟨l, hl, ?_, ?_, ?_, ?_⟩ <;>
        (intro h; have hv := congrArg Fin.val h; omega)
    · obtain ⟨l, hl, hlo1, hlo2⟩ := hchain
      refine ⟨l, hl, ?_, ?_, ?_, ?_⟩ <;>
        (intro h; have hv := congrArg Fin.val h; omega)
    · exact ⟨(60 : Fin 168), h60,
        (by decide : (60 : Fin 168) ≠ (26 : Fin 168)),
        (by decide : (60 : Fin 168) ≠ (28 : Fin 168)),
        (by decide : (60 : Fin 168) ≠ (130 : Fin 168)),
        (by decide : (60 : Fin 168) ≠ (155 : Fin 168))⟩
  · exact ⟨(59 : Fin 168), h59,
      (by decide : (59 : Fin 168) ≠ (26 : Fin 168)),
      (by decide : (59 : Fin 168) ≠ (28 : Fin 168)),
      (by decide : (59 : Fin 168) ≠ (130 : Fin 168)),
      (by decide : (59 : Fin 168) ≠ (155 : Fin 168))⟩
  · exact ⟨(161 : Fin 168), h161,
      (by decide : (161 : Fin 168) ≠ (26 : Fin 168)),
      (by decide : (161 : Fin 168) ≠ (28 : Fin 168)),
      (by decide : (161 : Fin 168) ≠ (130 : Fin 168)),
      (by decide : (161 : Fin 168) ≠ (155 : Fin 168))⟩

/-- **L-region range closure up to first A-ENTRY.** Mirror of `wl_mat_orbit_upto_driver`: from an
L-region config, every orbit index up to the first 79-reach carries a config whose label is in the
L region or is 79. -/
theorem wl_l_orbit_upto_aentry {cfg : walkPhaseTM.Cfg} (hL0 : wlLRegionLabel cfg)
    {N : ℕ} (hmin : ∀ m < N, wlOrbitLabel m cfg ≠ some (79 : Fin 168)) :
    ∀ j ≤ N, ∃ c, wlOrbit j cfg = some c ∧
      (wlLRegionLabel c ∨ c.l = some (79 : Fin 168)) := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨cfg, rfl, Or.inl hL0⟩
  | succ k ih =>
    intro hk1
    obtain ⟨c, horbit_k, hrange_k⟩ := ih (by omega)
    rcases hrange_k with hreg_k | h79_k
    · -- region config: successor exists and stays in range or exits at 79
      obtain ⟨c', hseq, hrange'⟩ := wl_l_region_succ hreg_k
      have horbit_k1 : wlOrbit k.succ cfg = some c' := by
        have h1 := wl_orbit_succ_bind k cfg
        rw [horbit_k] at h1
        have h2 : (some c) >>= walkPhaseTM.step = walkPhaseTM.step c := rfl
        rw [h2, hseq] at h1
        exact h1
      exact ⟨c', horbit_k1, hrange'⟩
    · -- 79-reach before N contradicts first-reach minimality
      exfalso
      have hlabel : wlOrbitLabel k cfg = some (79 : Fin 168) := by
        show (wlOrbit k cfg).bind (fun x => x.l) = some (79 : Fin 168)
        rw [horbit_k]
        exact h79_k
      exact hmin k (by omega) hlabel

/-- **J2b leg stitch: L-DRIVER(59) → A-ENTRY(79) carrying TMARK2@4.** From any config at L
DRIVER(59), some orbit reaches label 79 with slot 4 unchanged. Composition: `wl_L_fuel_iterate`
consumes TMARK@5 down to [] (cycling 59 → cell path → 59), `wl_L_exit_reaches_79` takes the exit
(59 → 161 → drain → 79); least-label + L-region closure + `wl_orbit_tmark2_const_nonwriters` give
the invariance. No step peeled: the leg starts inside the range (unlike the MAT leg's dispatch
gate). Third leg of the cells(R)=T+1 skeleton stitch. -/
theorem wl_L_leg_tmark2 {cfg : walkPhaseTM.Cfg} (h59 : cfg.l = some (59 : Fin 168)) :
    ∃ (N : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit N cfg = some c' ∧
      c'.l = some (79 : Fin 168) ∧ c'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) := by
  -- reachability witness: fuel iterate to TMARK@5 = [], then the exit leg
  obtain ⟨k, cfg₁, horbit_k, hc₁l, hc₁5⟩ := wl_L_fuel_iterate h59
  obtain ⟨k₂, c₄, horbit₂, hc₄l⟩ := wl_L_exit_reaches_79 hc₁l hc₁5
  have hcomp : wlOrbit (k + k₂) cfg = some c₄ := by
    rw [wl_orbit_add horbit_k]
    exact horbit₂
  have hreach : wlReachesLabel (79 : Fin 168) cfg := by
    refine ⟨k + k₂, ?_⟩
    show (wlOrbit (k + k₂) cfg).bind (fun x => x.l) = some (79 : Fin 168)
    rw [hcomp]
    exact hc₄l
  obtain ⟨N₁, hN1reach, hN1min⟩ := wl_orbit_least_label hreach
  have hL0 : wlLRegionLabel cfg := Or.inr (Or.inl h59)
  obtain ⟨c', hc'orbit, hrangeN⟩ := wl_l_orbit_upto_aentry hL0 hN1min N₁ (Nat.le_refl N₁)
  rcases hrangeN with hregN | h79N
  · -- region config at N₁ contradicts first-reach of 79 at N₁
    exfalso
    have h1 : wlOrbitLabel N₁ cfg = c'.l := by
      show (wlOrbit N₁ cfg).bind (fun x => x.l) = c'.l
      rw [hc'orbit]
      rfl
    rw [hN1reach] at h1
    have h2 : c'.l = some (79 : Fin 168) := h1.symm
    exact wl_l_region_ne_79 hregN h2
  · -- lift @4 along the orbit: every intermediate label is an L-region non-writer
    have hlift := wl_orbit_tmark2_const_nonwriters N₁ (by
      intro j hj
      obtain ⟨c, horbit_j, hrangaj⟩ := wl_l_orbit_upto_aentry hL0 hN1min j (by omega)
      rcases hrangaj with hregj | h79j
      · exact ⟨c, horbit_j, wlNonWriter4_of_l_region hregj⟩
      · exfalso
        have hlabel : wlOrbitLabel j cfg = some (79 : Fin 168) := by
          show (wlOrbit j cfg).bind (fun x => x.l) = some (79 : Fin 168)
          rw [horbit_j]
          exact h79j
        exact hN1min j hj hlabel) c' hc'orbit
    exact ⟨N₁, c', hc'orbit, h79N, hlift⟩

#print axioms wlLRegionLabel
#print axioms wl_l_region_ne_79
#print axioms wl_l_region_succ
#print axioms wlNonWriter4_of_l_region
#print axioms wl_l_orbit_upto_aentry
#print axioms wl_L_leg_tmark2