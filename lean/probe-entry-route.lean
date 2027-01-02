import WalkLedger

open Turing StateTransition TM2 Stmt

/-!
# Probe: entry-anchor lifecycle route — inc 17

Completes the TMARK2@4 lifecycle from the walk's ENTRY: entry census (label 0, wlRunStk shape)
⇒ orbit passes ACC_DRAIN(25) ⇒ DUP-chain loads @4 := TMARK content ⇒ corridor carries it to
POST_S(89) with reg.B = none ⇒ B-driver seeds +1 ⇒ R_DRIVER(155) with @4 = true :: c₂₅.stk 5.

Structure:
1. `wl_conv_trunc_reaches_25` — truncation of the landed wl_conv_chain_reaches_32_fuel composition
   (segs 1–15 verbatim; seg 15 lands exactly at ACC_DRAIN(25) via wl_park_str_b_reaches_25_p26),
   with the @26 threading tower truncated to match.
2. `wl_entry_route_reaches_25` — peel (0→3) + QLOOP (3→7) + truncation (7→25); @26 = b :: S 26
   cons-shaped at the endpoint (PEEL_BLANK seed threaded).
3. `wl_entry_route_seeds_rdriver` — full lifecycle: entry→25 + dup_loading (25→29) + corridor_reg
   (29→89, inc 16a reg endpoint) + seeding end-to-end (89→155, inc 15). @26 nonemptiness threads
   by orbit_26_nonempty (inc 7 gate pattern); cons-shape for the corridor gate comes from
   decomposing the threaded nonemptiness at c₂₉.

This is the last route-stitch gap: with it, every lifecycle stage of the spec's end-to-end goal
(entry census → prelude repair drain → mid-walk load → B-driver seed → R consumption → halt) has
an orbit-level machine fact, and the seed side needs no intermediate gates from entry.
-/

-- ---------------------------------------------------------------------------
-- Part 1: conv-chain truncation at ACC_DRAIN(25)
-- ---------------------------------------------------------------------------

/-- **wl_conv_trunc_reaches_25** — conversion-chain truncation: from any config at QLOOP-adjacent
INC1(7), some orbit reaches ACC_DRAIN(25) with @26 threaded. Prefix of the landed
wl_conv_chain_reaches_32_fuel composition (segs 1–15 verbatim; seg 15 lands exactly at 25 via
wl_park_str_b_reaches_25_p26), stopping before the ACC_DRAIN/repair/DUP segments. This is the
entry-anchor truncation: composed with wl_entry_peel + wl_qloop it gives the entry → 25 route,
whose @26 cons-shape feeds the DUP-chain loading and corridor gates. -/
theorem wl_conv_trunc_reaches_25 : ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (7 : Fin 168) →
    ∃ (k : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit k cfg = some c' ∧ c'.l = some (25 : Fin 168) ∧
      c'.stk (26 : Fin 27) = cfg.stk (26 : Fin 27) := by
  intro cfg hL
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (7 : Fin 168) := by simpa using hL
  subst hl0
  -- seg 1: INC1(7) → ADV_1(8)
  have hstep₁ := wl_step7 v S
  let cfg₁ : walkPhaseTM.Cfg := ⟨some (8 : Fin 168), (v.1, v.2.1, v.2.2.1, false, v.2.2.2.2),
      Function.update S (11 : Fin 27) (true :: S (11 : Fin 27))⟩
  have hc₁l : cfg₁.l = some (8 : Fin 168) := rfl
  have hN₁ : wlOrbit 1 ⟨some (7 : Fin 168), v, S⟩ = some cfg₁ := by
    have hp' := wl_orbit_succ hstep₁ 0
    simpa [wlOrbit] using hp'
  -- seg 2: ADV_1 drain → FIN_1(9)
  obtain ⟨k₂, c₂, h₂, hc₂l, hp₂⟩ :=
    wl_adv_1_reaches_9_p26 (cfg₁.stk (9 : Fin 27)) (cfg₁.stk (11 : Fin 27)) cfg₁ hc₁l rfl rfl
  have hN₂ : wlOrbit (1 + k₂) ⟨some (7 : Fin 168), v, S⟩ = some c₂ := by
    rw [wl_orbit_add hN₁, h₂]
  -- seg 3: FIN_1+FLIP_1 → PARK_PF_A(11)
  obtain ⟨k₃, c₃, h₃, hc₃l, hp₃⟩ := wl_fin_flip_1_reaches_11_p26 c₂ hc₂l
  have hN₃ : wlOrbit (1 + k₂ + k₃) ⟨some (7 : Fin 168), v, S⟩ = some c₃ := by
    rw [wl_orbit_add hN₂, h₃]
  -- seg 4: PARK_PF_A drain → PARK_PF_B(12)
  obtain ⟨k₄, c₄, h₄, hc₄l, hp₄⟩ := wl_park_pf_a_reaches_12_p26 (c₃.stk (9 : Fin 27)) c₃ hc₃l rfl
  have hN₄ : wlOrbit (1 + k₂ + k₃ + k₄) ⟨some (7 : Fin 168), v, S⟩ = some c₄ := by
    rw [wl_orbit_add hN₃, h₄]
  -- seg 5: PARK_PF_B drain → INC2(13)
  obtain ⟨k₅, c₅, h₅, hc₅l, hp₅⟩ := wl_park_pf_b_reaches_13_p26 (c₄.stk (10 : Fin 27)) c₄ hc₄l rfl
  have hN₅ : wlOrbit (1 + k₂ + k₃ + k₄ + k₅) ⟨some (7 : Fin 168), v, S⟩ = some c₅ := by
    rw [wl_orbit_add hN₄, h₅]
  -- seg 6: INC2(13) → ADV_2(14)
  rcases c₅ with ⟨l₅, v₅, S₅⟩
  have hl₅ : l₅ = some (13 : Fin 168) := by simpa using hc₅l
  subst hl₅
  have hstep₆ := wl_step13 v₅ S₅
  let cfg₆ : walkPhaseTM.Cfg := ⟨some (14 : Fin 168),
      (v₅.1, v₅.2.1, v₅.2.2.1, false, v₅.2.2.2.2),
      Function.update S₅ (11 : Fin 27) (true :: S₅ (11 : Fin 27))⟩
  have hc₆l : cfg₆.l = some (14 : Fin 168) := rfl
  have hN₆ : wlOrbit (1 + k₂ + k₃ + k₄ + k₅ + 1) ⟨some (7 : Fin 168), v, S⟩ = some cfg₆ := by
    rw [wl_orbit_add hN₅]
    exact hstep₆
  -- seg 7: ADV_2 drain → FIN_2(15)
  obtain ⟨k₇, c₇, h₇, hc₇l, hp₇⟩ :=
    wl_adv_2_reaches_15_p26 (cfg₆.stk (9 : Fin 27)) (cfg₆.stk (11 : Fin 27)) cfg₆ hc₆l rfl rfl
  have hN₇ : wlOrbit (1 + k₂ + k₃ + k₄ + k₅ + 1 + k₇) ⟨some (7 : Fin 168), v, S⟩ = some c₇ := by
    rw [wl_orbit_add hN₆, h₇]
  -- seg 8: FIN_2+FLIP_2 → PARK_PT_A(17)
  obtain ⟨k₈, c₈, h₈, hc₈l, hp₈⟩ := wl_fin_flip_2_reaches_17_p26 c₇ hc₇l
  have hN₈ : wlOrbit (1 + k₂ + k₃ + k₄ + k₅ + 1 + k₇ + k₈) ⟨some (7 : Fin 168), v, S⟩ = some c₈ := by
    rw [wl_orbit_add hN₇, h₈]
  -- seg 9: PARK_PT_A drain → PARK_PT_B(18)
  obtain ⟨k₉, c₉, h₉, hc₉l, hp₉⟩ := wl_park_pt_a_reaches_18_p26 (c₈.stk (9 : Fin 27)) c₈ hc₈l rfl
  have hN₉ : wlOrbit (1 + k₂ + k₃ + k₄ + k₅ + 1 + k₇ + k₈ + k₉) ⟨some (7 : Fin 168), v, S⟩ = some c₉ := by
    rw [wl_orbit_add hN₈, h₉]
  -- seg 10: PARK_PT_B drain → INC3(19)
  obtain ⟨k₁₀, c₁₀, h₁₀, hc₁₀l, hp₁₀⟩ := wl_park_pt_b_reaches_19_p26 (c₉.stk (10 : Fin 27)) c₉ hc₉l rfl
  have hN₁₀ : wlOrbit (1 + k₂ + k₃ + k₄ + k₅ + 1 + k₇ + k₈ + k₉ + k₁₀) ⟨some (7 : Fin 168), v, S⟩ = some c₁₀ := by
    rw [wl_orbit_add hN₉, h₁₀]
  -- seg 11: INC3(19) → ADV_3(20)
  rcases c₁₀ with ⟨l₁₀, v₁₀, S₁₀⟩
  have hl₁₀ : l₁₀ = some (19 : Fin 168) := by simpa using hc₁₀l
  subst hl₁₀
  have hstep₁₁ := wl_step19 v₁₀ S₁₀
  let cfg₁₁ : walkPhaseTM.Cfg := ⟨some (20 : Fin 168),
      (v₁₀.1, v₁₀.2.1, v₁₀.2.2.1, false, v₁₀.2.2.2.2),
      Function.update S₁₀ (11 : Fin 27) (true :: S₁₀ (11 : Fin 27))⟩
  have hc₁₁l : cfg₁₁.l = some (20 : Fin 168) := rfl
  have hN₁₁ : wlOrbit (1 + k₂ + k₃ + k₄ + k₅ + 1 + k₇ + k₈ + k₉ + k₁₀ + 1) ⟨some (7 : Fin 168), v, S⟩ = some cfg₁₁ := by
    rw [wl_orbit_add hN₁₀]
    exact hstep₁₁
  -- seg 12: ADV_3 drain → FIN_3(21)
  obtain ⟨k₁₂, c₁₂, h₁₂, hc₁₂l, hp₁₂⟩ :=
    wl_adv_3_reaches_21_p26 (cfg₁₁.stk (9 : Fin 27)) (cfg₁₁.stk (11 : Fin 27)) cfg₁₁ hc₁₁l rfl rfl
  have hN₁₂ : wlOrbit (1 + k₂ + k₃ + k₄ + k₅ + 1 + k₇ + k₈ + k₉ + k₁₀ + 1 + k₁₂) ⟨some (7 : Fin 168), v, S⟩ = some c₁₂ := by
    rw [wl_orbit_add hN₁₁, h₁₂]
  -- seg 13: FIN_3+FLIP_3 → PARK_STR_A(23)
  obtain ⟨k₁₃, c₁₃, h₁₃, hc₁₃l, hp₁₃⟩ := wl_fin_flip_3_reaches_23_p26 c₁₂ hc₁₂l
  have hN₁₃ : wlOrbit (1 + k₂ + k₃ + k₄ + k₅ + 1 + k₇ + k₈ + k₉ + k₁₀ + 1 + k₁₂ + k₁₃) ⟨some (7 : Fin 168), v, S⟩ = some c₁₃ := by
    rw [wl_orbit_add hN₁₂, h₁₃]
  -- seg 14: PARK_STR_A drain → PARK_STR_B(24)
  obtain ⟨k₁₄, c₁₄, h₁₄, hc₁₄l, hp₁₄⟩ := wl_park_str_a_reaches_24_p26 (c₁₃.stk (9 : Fin 27)) c₁₃ hc₁₃l rfl
  have hN₁₄ : wlOrbit (1 + k₂ + k₃ + k₄ + k₅ + 1 + k₇ + k₈ + k₉ + k₁₀ + 1 + k₁₂ + k₁₃ + k₁₄) ⟨some (7 : Fin 168), v, S⟩ = some c₁₄ := by
    rw [wl_orbit_add hN₁₃, h₁₄]
  -- seg 15: PARK_STR_B drain → ACC_DRAIN(25)
  obtain ⟨k₁₅, c₁₅, h₁₅, hc₁₅l, hp₁₅⟩ := wl_park_str_b_reaches_25_p26 (c₁₄.stk (10 : Fin 27)) c₁₄ hc₁₄l rfl
  have hN₁₅ : wlOrbit (1 + k₂ + k₃ + k₄ + k₅ + 1 + k₇ + k₈ + k₉ + k₁₀ + 1 + k₁₂ + k₁₃ + k₁₄ + k₁₅) ⟨some (7 : Fin 168), v, S⟩ = some c₁₅ := by
    rw [wl_orbit_add hN₁₄, h₁₅]
  -- @26 preservation chain truncated at ACC_DRAIN(25): same pattern as the landed _fuel
  -- lemma's hp26 block (raw step segments 1/6/11 contribute rfl tower-reads; rcases-rewritten
  -- hp₅/hp₁₀ re-anchored to clean LHS via defeq `have`s), minus segs 16–21.
  have hp26 : c₁₅.stk (26 : Fin 27) = S (26 : Fin 27) := by
    rw [hp₁₅, hp₁₄, hp₁₃, hp₁₂]
    have hb₁₁ : cfg₁₁.stk (26 : Fin 27) = S₁₀ (26 : Fin 27) := rfl
    rw [hb₁₁]
    have hb₁₀ : S₁₀ (26 : Fin 27) = c₉.stk (26 : Fin 27) := hp₁₀
    rw [hb₁₀, hp₉, hp₈, hp₇]
    have hb₆ : cfg₆.stk (26 : Fin 27) = S₅ (26 : Fin 27) := rfl
    rw [hb₆]
    have hb₅ : S₅ (26 : Fin 27) = c₄.stk (26 : Fin 27) := hp₅
    rw [hb₅, hp₄, hp₃, hp₂]
    rfl
  exact ⟨_, c₁₅, hN₁₅, hc₁₅l, hp26⟩

#print axioms wl_conv_trunc_reaches_25

-- ---------------------------------------------------------------------------
-- Part 2: entry → ACC_DRAIN(25) route
-- ---------------------------------------------------------------------------

/-- **wl_entry_route_reaches_25** — the entry-anchor route: from any entry config (label 0,
wlRunStk shape), some orbit reaches ACC_DRAIN(25) with @26 = b :: S 26 cons-shaped (the PEEL_BLANK
seed, threaded through QLOOP + conversion chain). Composes wl_entry_peel (0→3) +
wl_qloop_reaches_7_p26 (3→7) + wl_conv_trunc_reaches_25 (7→25). -/
theorem wl_entry_route_reaches_25 : ∀ (j b t acc0 v S),
    ∃ (k : ℕ) (c' : walkPhaseTM.Cfg),
      wlOrbit k ⟨some (0 : Fin 168), v,
        wlRunStk (List.replicate j false ++ [true, true, b] ++ t) acc0 S⟩ = some c' ∧
      c'.l = some (25 : Fin 168) ∧
      c'.stk (26 : Fin 27) = b :: S (26 : Fin 27) := by
  intro j b t acc0 v S
  have hpeel := wl_entry_peel j b t acc0 v S
  let entry : walkPhaseTM.Cfg := ⟨some (0 : Fin 168), v,
    wlRunStk (List.replicate j false ++ [true, true, b] ++ t) acc0 S⟩
  let cfg₃ : walkPhaseTM.Cfg := ⟨some (3 : Fin 168), (some b, v.2),
    wlBlankStk t (List.replicate j false ++ acc0) b S⟩
  have hp : wlOrbit (j + 3) entry = some cfg₃ := hpeel
  have hc₃l : cfg₃.l = some (3 : Fin 168) := rfl
  obtain ⟨k₁, c₇, h₁, hc₇l, hp₁⟩ := wl_qloop_reaches_7_p26 (cfg₃.stk (8 : Fin 27)) cfg₃ hc₃l rfl
  obtain ⟨k₂, c₂₅, h₂, hc₂₅l, hp₂⟩ := wl_conv_trunc_reaches_25 c₇ hc₇l
  have hN₁ : wlOrbit ((j + 3) + k₁) entry = some c₇ := by
    rw [wl_orbit_add hp, h₁]
  have hN₂ : wlOrbit ((j + 3) + k₁ + k₂) entry = some c₂₅ := by
    rw [wl_orbit_add hN₁, h₂]
  -- @26 threads: c₂₅ ← c₇ (hp₂) ← cfg₃ (hp₁); wlBlankStk reads b :: S 26 at slot 26 (rfl).
  have h26 : c₂₅.stk (26 : Fin 27) = b :: S (26 : Fin 27) := by
    rw [hp₂, hp₁]
    rfl
  exact ⟨_, c₂₅, hN₂, hc₂₅l, h26⟩

#print axioms wl_entry_route_reaches_25

-- ---------------------------------------------------------------------------
-- Part 3: full lifecycle seeding route — entry → R_DRIVER(155)
-- ---------------------------------------------------------------------------

/-- **wl_entry_route_seeds_rdriver** — the full lifecycle seeding route as one orbit fact: from any
entry config (label 0, wlRunStk shape), the orbit passes ACC_DRAIN(25) and reaches R_DRIVER(155)
with @4 = true :: c₂₅.stk 5 — the TMARK content loaded by the DUP chain at CP_A, plus the B-driver
+1 seed. Composes: entry→25 (Part 2) + dup_loading (25→29, @4 := t₂₅) + corridor_reg (29→89, reg.B
= none endpoint, inc 16a) + seeding end-to-end (89→155, inc 15). @26 nonemptiness threads by
orbit_26_nonempty (inc 7 gate pattern); the corridor gate's cons-shape comes from decomposing the
threaded nonemptiness at c₂₉. -/
theorem wl_entry_route_seeds_rdriver : ∀ (j b t acc0 v S),
    ∃ (k N : ℕ) (c₂₅ cR : walkPhaseTM.Cfg),
      wlOrbit k ⟨some (0 : Fin 168), v,
        wlRunStk (List.replicate j false ++ [true, true, b] ++ t) acc0 S⟩ = some c₂₅ ∧
      c₂₅.l = some (25 : Fin 168) ∧
      wlOrbit N c₂₅ = some cR ∧
      cR.l = some (155 : Fin 168) ∧
      cR.stk (4 : Fin 27) = true :: c₂₅.stk (5 : Fin 27) := by
  intro j b t acc0 v S
  -- Leg 0: entry → ACC_DRAIN(25), @26 cons-shaped
  obtain ⟨k₀, c₂₅, horb₀, hc₂₅l, h26⟩ := wl_entry_route_reaches_25 j b t acc0 v S
  -- Leg 1: DUP-chain loading 25 → 29, @4 := t₂₅ (inc 7's prelude pattern)
  obtain ⟨k₁, c₂₉, horb₁, hl₂₉, h4₂₉, _h5₂₉, _h6₂₉, _h9₂₉⟩ :=
    wl_prelude_dup_loading (c₂₅.stk (9 : Fin 27)) (c₂₅.stk (4 : Fin 27)) (c₂₅.stk (5 : Fin 27))
      (c₂₅.stk (6 : Fin 27)) c₂₅ hc₂₅l rfl rfl rfl rfl
  -- @26 nonempty at c₂₉ + cons decomposition (inc 7 gate-threading pattern)
  have hne₂₅ : c₂₅.stk (26 : Fin 27) ≠ [] := by
    rw [h26]; exact List.cons_ne_nil _ _
  have hne₂₉ : c₂₉.stk (26 : Fin 27) ≠ [] := orbit_26_nonempty hne₂₅ horb₁
  obtain ⟨b', r, hcons⟩ : ∃ (b' : Bool) (r : List Bool), c₂₉.stk (26 : Fin 27) = b' :: r := by
    cases hc : c₂₉.stk (26 : Fin 27) with
    | nil => exact absurd hc hne₂₉
    | cons x y => exact ⟨x, y, rfl⟩
  -- Leg 2: corridor_reg 29 → 89, @4 carried + reg.B = none endpoint (inc 16a/16b)
  obtain ⟨N₂, c₈₉, horb₂, hl₈₉, h4₈₉, hreg₈₉⟩ := wl_A_corridor_tmark2_reg hl₂₉ b' r hcons
  -- @26 nonempty at c₈₉ (threads along the corridor orbit)
  have hne₈₉ : c₈₉.stk (26 : Fin 27) ≠ [] := orbit_26_nonempty hne₂₉ horb₂
  -- Leg 3: seeding end-to-end 89 → 155, @4 := true :: tmark2 (inc 15)
  obtain ⟨N₃, cR, horb₃, hcRl, hcR4⟩ :=
    wl_A_post_89_seeds_rdriver_tmark2 (c₂₉.stk (4 : Fin 27)) c₈₉ hl₈₉ hreg₈₉ h4₈₉ hne₈₉
  -- Glue: the c₂₅ → cR sub-orbit (dup + corridor + seeding)
  have horb₁₂ : wlOrbit (k₁ + N₂) c₂₅ = some c₈₉ := by
    rw [wl_orbit_add horb₁, horb₂]
  have horbFull : wlOrbit (k₁ + N₂ + N₃) c₂₅ = some cR := by
    have h3 : k₁ + N₂ + N₃ = (k₁ + N₂) + N₃ := by omega
    rw [h3, wl_orbit_add horb₁₂, horb₃]
  -- @4 chain: cR.stk 4 = true :: c₂₉.stk 4 = true :: c₂₅.stk 5
  have h4final : cR.stk (4 : Fin 27) = true :: c₂₅.stk (5 : Fin 27) := by
    rw [hcR4, h4₂₉]
  exact ⟨k₀, k₁ + N₂ + N₃, c₂₅, cR, horb₀, hc₂₅l, horbFull, hcRl, h4final⟩

#print axioms wl_entry_route_seeds_rdriver
