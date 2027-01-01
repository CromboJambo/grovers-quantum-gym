import WalkLedger

open Turing StateTransition TM2 Stmt

/-!
# Probe: seeding-chain composition — POST_S(89) → R-BRANCH(132) with @4 = true :: t (inc 14a)

The inc-14 seeding chain: compose the landed route-stitch pieces into the general cells(R)=T+1
seeding fact. From any POST_S(89) config with reg.B = none and TMARK2@4 = tmark2, some orbit
reaches R-BRANCH(132) with @4 = true :: tmark2 — the B none-step handoff pushes the machine
marker (+1), so R-DRIVER(155) will consume exactly |tmark2|+1 = T+1 markers when the B.3
correspondence ties the count.

**Scoping discovery (this probe's first build)**: `wl_bdriver_none_step_tmark2` already exists —
inc 8 (`6289654`) landed it plus `wl_post_s_bseed_tmark2`, the ZERO-WIDTH seed handoff gated on
(@10 = [] ∨ head true) ∧ @7 = []. Per the inc-9 grounding amendment (spec :163-187), that corner
fact is non-vacuous only for the B=0 ∧ mode-bit-true family: on a general orbit both gates FAIL at
first POST_S arrival (@10 = [f] dual-fuel, @7 undrained) — the walk reaches B via the region-A
exhaustion exit. The GENERAL seeding fact lives at B DRIVER (inc 8g: `wl_B_fuel_iterate` +
`wl_B_handoff_to_rmat`). This probe's new content is the dual-fuel coverage: route fact (inc 13) →
B fuel iteration @4 twin (inc 13) → inc-8 handoff, ungated on fuel shape.

Design note — minimal conclusion: the seeding fact carries only (l=132 ∧ @4 = true :: tmark2).
Inc 8's `wl_bdriver_none_step_tmark2` exposes exactly those stack conjuncts (no pos-2/@7 read-off);
extending it would break existing obtain-pattern consumers, and nothing downstream of R-BRANCH
needs them (rDrain facts gate on label only — wl_R_fuel_iterate/wl_R_unconditional_exit). If a
future increment needs pos-2 at 132, the shaped-lemma extension becomes its own named gap.

Composition (all landed pieces):
1. wl_A_post_89_route_tmark2 (inc 13): POST_S → DRIVER_B(130), @4 = t, pos-2 = none — all three
   fuel branches ungated.
2. wl_B_fuel_iterate_tmark2 (inc 13): 130 → 130 with @7 = [], @4 = t, pos-2 = none.
3. wl_bdriver_none_step_tmark2 (inc 8): shaped handoff — one step to 132, @4 := true :: cfg.stk 4.

B.3 scoping inventory (named gaps, docs-only this increment):
- Gap R-1: composed orbit route 132 → 155 (R-MAT cluster: rmat_branch → pf2_a/b → pt2_a/b → … →
  R-DRIVER). Per-label shaped step facts exist (wl_rmat_* battery); no orbit-level route theorem.
  Labels 132–154 are all off the writer set {26, 28, 130, 155}, so @4 rides the route by
  wl_orbit_tmark2_const_nonwriters once the route exists (inc-13 B-side pattern). Per spec :208-210
  the count accounting is "complete except orbit-route composition" — this is that remainder.
- Gap R-2: cell-count promotion (walkledger-cell-count-derivation.md §1 is DERIVED-level):
  consumption side landed existence-only (wl_R_fuel_iterate: 155 → @4 = []; wl_R_unconditional_exit:
  → HALTED); cells(R)=T+1 promotion needs the count lemmas riding B.2 measure / B.4 per the
  derivation spec's evidence gate.
-/

-- ================= Seeding-chain composition =================

/-- **Seeding-chain composition — inc 14a headline.** From any POST_S(89) config with reg.B =
none and TMARK2@4 = tmark2, some orbit reaches R-BRANCH(132) with TMARK2@4 = true :: tmark2.
The route fact (inc 13) carries @4 through the A-region to DRIVER_B — all three fuel branches
ungated (the dual-fuel coverage inc 8's corner handoff lacks); the B fuel iteration (inc 13)
consumes BRUN with @4 untouched; the shaped handoff (inc 8) pushes the machine marker. R-DRIVER(155)
will consume exactly |tmark2|+1 = T+1 markers (B.3 correspondence — Gaps R-1/R-2 in the header). -/
theorem wl_A_post_89_seeds_r_tmark2 : ∀ (tmark2 : List Bool), ∀ (cfg : walkPhaseTM.Cfg),
    cfg.l = some (89 : Fin 168) → cfg.var.2.1 = none → cfg.stk (4 : Fin 27) = tmark2 →
    ∃ (N : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit N cfg = some c' ∧
      c'.l = some (132 : Fin 168) ∧ c'.stk (4 : Fin 27) = true :: tmark2 := by
  intro tmark2 cfg h89 hnone h4
  -- Leg 1: route fact POST_S → DRIVER_B(130), @4 + pos-2 carried (all fuel branches)
  obtain ⟨N, c₁₃₀, horb₁, hl₁, hreg₁, h4₁⟩ := wl_A_post_89_route_tmark2 tmark2 cfg h89 hnone h4
  -- Leg 2: B fuel iteration — BRUN consumed, @4 + pos-2 carried
  obtain ⟨k, c₁₃₀', horb₂, hl₂, hstk₂, hreg₂, h4₂⟩ :=
    wl_B_fuel_iterate_tmark2 hl₁ hreg₁ tmark2 h4₁
  -- Leg 3: shaped handoff (inc 8) — one step to R-BRANCH(132), @4 := true :: t
  obtain ⟨c₁₃₂, hstep₃, hl₃, h4₃⟩ := wl_bdriver_none_step_tmark2 hl₂ hstk₂
  have horb₃ : wlOrbit 1 c₁₃₀' = some c₁₃₂ := wl_orbit1_of_step_eq hstep₃
  -- @4 chain: handoff push + iteration preservation + seed value
  have h4chain : c₁₃₂.stk (4 : Fin 27) = true :: tmark2 :=
    h4₃.trans (congrArg (List.cons true) h4₂)
  -- Orbit composition: N + (k + 1) steps, right-associated peels
  have p₁ := wl_orbit_add (M := k + 1) horb₁
  have p₂ := wl_orbit_add (M := 1) horb₂
  refine ⟨N + (k + 1), c₁₃₂, Eq.trans p₁ (Eq.trans p₂ horb₃), hl₃, h4chain⟩

#print axioms wl_A_post_89_seeds_r_tmark2
