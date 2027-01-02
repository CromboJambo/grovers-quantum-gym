import WalkLedger

open Turing StateTransition TM2 Stmt

/-!
# Probe: corridor with reg endpoint + full seeding route — inc 16b

Lands the headline seed-side theorem for cells(R)=T+1:
  CP_A(29) ∧ cons-shaped BLANK@26 ⇒ some orbit reaches R_DRIVER(155)
  with @4 = true :: cfg.stk 4.

Composition:
1. `wl_A_corridor_tmark2_reg` — corridor variant: same six-leg chain as wl_A_corridor_tmark2,
   segment 6 swapped to wl_A_span_leg_tmark2_reg (inc 16a), endpoint carries reg.B = none.
2. `wl_A_corridor_seeds_rdriver_tmark2` — compose the corridor orbit with inc-15's end-to-end
   seeding fact wl_A_post_89_seeds_rdriver_tmark2:
   - @26 ≠ [] at POST_S(89): cons-shaped hypothesis ⇒ nonempty, threaded by orbit_26_nonempty.
   - reg.B = none: corridor variant endpoint.
   - @4 = cfg.stk 4: corridor carry; seeding adds the true head.
   Orbit composition via wl_orbit_add.

With this, the seed side of cells(R)=T+1 is a single orbit fact from CP_A(29) with cons-shaped
@26 — no intermediate gates. Cell-count promotion (Gap R-2) still rides B.2 measure work.
-/

-- ---------------------------------------------------------------------------
-- Part 1: corridor variant with reg.B = none endpoint
-- ---------------------------------------------------------------------------

/-- **wl_A_corridor_tmark2_reg** — CP_A(29) → POST_S(89) carrying TMARK2@4 AND reg.B = none.
Same six-leg chain as wl_A_corridor_tmark2; segment 6 uses wl_A_span_leg_tmark2_reg (inc 16a),
whose endpoint reg conjunct comes from the disjunctive span closure: reg.B = none is established
by the FUSED_SV(99) exhaustion step and preserved along the SE chain. -/
theorem wl_A_corridor_tmark2_reg {cfg : walkPhaseTM.Cfg} (h29 : cfg.l = some (29 : Fin 168))
    (blank : Bool) (rest26 : List Bool)
    (h26 : cfg.stk (26 : Fin 27) = blank :: rest26) :
    ∃ (N : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit N cfg = some c' ∧
      c'.l = some (89 : Fin 168) ∧ c'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) ∧
      c'.var.2.1 = none := by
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
  -- Segment 6: A-span leg with reg conjunct, 92 → 89, carrying @4 and reg.B = none
  obtain ⟨N₆, c₈₉, horb₆, hc₈₉l, hc₈₉4, hc₈₉reg⟩ := wl_A_span_leg_tmark2_reg hc₉₂l
  have horbFinal : wlOrbit (N₁ + 1 + N₂ + N₃ + N₄ + N₅ + N₆) cfg = some c₈₉ := by
    have h3 : N₁ + 1 + N₂ + N₃ + N₄ + N₅ + N₆ = (N₁ + 1 + N₂ + N₃ + N₄ + N₅) + N₆ := by omega
    rw [h3, wl_orbit_add horb₁₂₃₄₅]
    exact horb₆
  -- @4 chain: c₈₉ = c₉₂ = c₇₉ = c₅₉ = c₃₆ = c₃₂term ≡ S₃₁ = cfg
  have h4chain : c₈₉.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) :=
    hc₈₉4.trans (hc₉₂4.trans (hc₇₉4.trans (hc₅₉4.trans (hc₃₆4.trans hc₃₁4))))
  exact ⟨N₁ + 1 + N₂ + N₃ + N₄ + N₅ + N₆, c₈₉, horbFinal, hc₈₉l, h4chain, hc₈₉reg⟩

-- ---------------------------------------------------------------------------
-- Part 2: full seeding route — CP_A(29) → R_DRIVER(155)
-- ---------------------------------------------------------------------------

/-- **wl_A_corridor_seeds_rdriver_tmark2** — the headline seed-side theorem: from CP_A(29) with
cons-shaped BLANK@26, some orbit reaches R_DRIVER(155) with @4 = true :: cfg.stk 4. Composes the
corridor variant (reg endpoint) with inc-15's end-to-end seeding fact; @26 ≠ [] threads by
orbit_26_nonempty from the cons-shaped hypothesis. -/
theorem wl_A_corridor_seeds_rdriver_tmark2 {cfg : walkPhaseTM.Cfg}
    (h29 : cfg.l = some (29 : Fin 168))
    (blank : Bool) (rest26 : List Bool)
    (h26 : cfg.stk (26 : Fin 27) = blank :: rest26) :
    ∃ (N : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit N cfg = some c' ∧
      c'.l = some (155 : Fin 168) ∧ c'.stk (4 : Fin 27) = true :: cfg.stk (4 : Fin 27) := by
  obtain ⟨K, c₈₉, horbCorr, hc₈₉l, hc₈₉4, hc₈₉reg⟩ :=
    wl_A_corridor_tmark2_reg h29 blank rest26 h26
  -- @26 ≠ [] at POST_S(89): cons-shaped ⇒ nonempty, threaded along the corridor orbit
  have hne : cfg.stk (26 : Fin 27) ≠ [] := by rw [h26]; exact List.cons_ne_nil _ _
  have h26c : c₈₉.stk (26 : Fin 27) ≠ [] := orbit_26_nonempty hne horbCorr
  -- inc-15 end-to-end: POST_S(89) + reg.B=none + @4=tmark2 + @26≠[] ⇒ R_DRIVER(155), @4 = true::tmark2
  obtain ⟨M, cR, horbEnd, hcRl, hcR4⟩ :=
    wl_A_post_89_seeds_rdriver_tmark2 (cfg.stk (4 : Fin 27)) c₈₉ hc₈₉l hc₈₉reg hc₈₉4 h26c
  have horbFinal : wlOrbit (K + M) cfg = some cR := by
    rw [wl_orbit_add horbCorr, horbEnd]
  exact ⟨K + M, cR, horbFinal, hcRl, hcR4⟩

#print axioms wl_A_corridor_tmark2_reg
#print axioms wl_A_corridor_seeds_rdriver_tmark2
