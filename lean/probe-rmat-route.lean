import WalkLedger

open Turing StateTransition TM2 Stmt

/-!
# Probe: R-MAT cluster orbit route with @4 carry — Gap R-1 (inc 15)

The rMat pass-through composition `wl_rmat_reaches_driver` is landed but ∃-form (label-level
reachability only). This probe re-proves the route with explicit orbit equations and a TMARK2@4
conjunct, so the seeding chain extends end-to-end: POST_S(89) → … → R-DRIVER(155) with @4 = true :: t.

Route structure (from the landed leg proofs):
- MAT_R_BRANCH(132) dispatches on SEL@26: [] halts (gate), false::rest → PF2_A(133), true::rest →
  PT2_A(135).
- PF chain: 133 self-loops draining PF@12 into SCR@11 → exit to MAT_PF2_B(134); 134 self-loops
  draining SCR@11 (dual-push CONST@16 + PF@12) → exit directly to R_DRIVER(155), stack unchanged.
- PT chain mirrors: 135 drains @13 → 136; 136 drains @11 → 155.
All route labels {132–136} are off the writer set {26, 28, 130, 155}, and every route step's
shaped successor reads slot 4 definitionally (update towers touch {26}, {12,11}, {11,16,12},
{13,11}, {11,16,13} — never 4), so @4 threads through the drain inductions as an IH conjunct.

Proof-structure note (two builds' lessons):
1. Each leg uses the landed `wl_rmat_pf_a_reaches_b` idiom: rcases first, then an INTERNAL aux
   lemma over NON-DEPENDENT stack binders (`S' : Fin 27 → List Bool`), applied at the end to the
   dependent rcases'd stack. Mixing the dependent `(k : walkPhaseTM.K) → List (walkPhaseTM.Γ k)`
   stack with non-dependent shaped-stack machinery inline breaks simp: K/Γ are record projections
   (`K := Fin 27`, `Γ _ := Bool` in WalkPhase.lean), and simp's rfl discharger runs at reducible
   transparency, so it cannot delta-unfold them — goals like `[] = []` / `S 11 = S 11` survive
   unsolved even though they are definitionally reflexive at default transparency.
2. Cons cases mirror the goal-side rewrite idiom (`rw [← heta, hS]`) from the original legs.

Declarations:
1-4. Drain legs with orbit equations + @4 (pf_a 133→134, pf_b 134→155, pt_a 135→136, pt_b 136→155).
5. wl_rmat_route_tmark2 — umbrella: wlRMatLabel + SEL@26 gate ⇒ orbit to 155 with @4 carried.
6. wl_A_post_89_seeds_rdriver_tmark2 — end-to-end: POST_S(89) ∧ reg.B=none ∧ @4=t ∧ @26≠[] ⇒
   orbit to R-DRIVER(155) with @4 = true :: t. The @26 hypothesis threads by orbit_26_nonempty
   (unconditional lift); upstream discharge of @26 ≠ [] at POST_S entry is entry-anchor territory
   (named gap, cf. inc 7/8 gate handling).
-/

-- ================= Stage 1: PF chain legs =================

/-- **PF@12 drain route with @4 carry.** From any MAT_PF2_A(133) config, some orbit reaches
MAT_PF2_B(134) with TMARK2@4 preserved. Induction on the PF@12 stack; each some-step self-loops
at 133 (shaped successor reads slot 4 definitionally), exhaustion exits to 134. -/
theorem wl_rmat_pf_a_route_tmark2 : ∀ (pf : List Bool) (tmark2 : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (133 : Fin 168) → cfg.stk (12 : Fin 27) = pf →
      cfg.stk (4 : Fin 27) = tmark2 →
      ∃ (N : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit N cfg = some c' ∧
        c'.l = some (134 : Fin 168) ∧ c'.stk (4 : Fin 27) = tmark2 := by
  intro pf tmark2 cfg h133 hS h4
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (133 : Fin 168) := by simpa using h133
  subst hl0
  have h4raw : S (4 : Fin 27) = tmark2 := h4
  -- aux over non-dependent stack binders (see header note: dependent/non-dependent mixing
  -- breaks simp's rfl discharger through the K/Γ record projections)
  have aux : ∀ (pf' : List Bool) (v' : CCReg) (S' : Fin 27 → List Bool),
      S' (12 : Fin 27) = pf' → S' (4 : Fin 27) = tmark2 →
      ∃ (N : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit N ⟨some (133 : Fin 168), v', S'⟩ = some c' ∧
        c'.l = some (134 : Fin 168) ∧ c'.stk (4 : Fin 27) = tmark2 := by
    intro pf'
    induction pf' with
    | nil =>
      intro v' S' hS' h4'
      have hf := wl_rmat_pf2_a_none v' (S' (11 : Fin 27)) S'
      have hsh : wlRMatPfAStk [] (S' (11 : Fin 27)) S' = S' := by
        funext k
        by_cases h12 : k = (12 : Fin 27)
        · subst h12; simp [wlRMatPfAStk, hS']
        · by_cases h11 : k = (11 : Fin 27)
          · subst h11; simp [wlRMatPfAStk]
          · simp [wlRMatPfAStk, h12, h11]
      rw [hsh] at hf
      refine ⟨1, ⟨some (134 : Fin 168), (none, v'.2.1, v'.2.2.1, v'.2.2.2.1, v'.2.2.2.2), S'⟩, ?_, rfl, h4'⟩
      exact wl_orbit1_of_step_eq hf
    | cons b rest ih =>
      intro v' S' hS' h4'
      have hseq := wl_rmat_pf2_a_some v' b rest (S' (11 : Fin 27)) S'
      have heta : wlRMatPfAStk (S' (12 : Fin 27)) (S' (11 : Fin 27)) S' = S' := by
        funext k
        by_cases h12 : k = (12 : Fin 27)
        · subst h12; simp [wlRMatPfAStk]
        · by_cases h11 : k = (11 : Fin 27)
          · subst h11; simp [wlRMatPfAStk]
          · simp [wlRMatPfAStk, h12, h11]
      have hgoal : ∃ (N : ℕ) (c'' : walkPhaseTM.Cfg),
          wlOrbit N ⟨some (133 : Fin 168), v', wlRMatPfAStk (b :: rest) (S' (11 : Fin 27)) S'⟩ =
            some c'' ∧ c''.l = some (134 : Fin 168) ∧ c''.stk (4 : Fin 27) = tmark2 := by
        have horb0 : wlOrbit 1 ⟨some (133 : Fin 168), v',
            wlRMatPfAStk (b :: rest) (S' (11 : Fin 27)) S'⟩ =
            some ⟨some (133 : Fin 168), (some b, v'.2.1, v'.2.2.1, v'.2.2.2.1, v'.2.2.2.2),
              wlRMatPfAStk rest (b :: S' (11 : Fin 27)) S'⟩ := wl_orbit1_of_step_eq hseq
        obtain ⟨k', c'', horb', hl', h4''⟩ :=
          ih (some b, v'.2.1, v'.2.2.1, v'.2.2.2.1, v'.2.2.2.2)
            (wlRMatPfAStk rest (b :: S' (11 : Fin 27)) S')
            (by simp [wlRMatPfAStk]) h4'
        have p := wl_orbit_add (M := k') horb0
        exact ⟨1 + k', c'', Eq.trans p horb', hl', h4''⟩
      rw [← heta, hS']
      exact hgoal
  exact aux (S (12 : Fin 27)) v S rfl h4raw

/-- **PF@11 drain route with @4 carry.** From any MAT_PF2_B(134) config, some orbit reaches
R_DRIVER(155) with TMARK2@4 preserved. Induction on SCR@11; each some-step self-loops at 134
(dual-push CONST@16 + PF@12), exhaustion exits to 155 with the stack unchanged. -/
theorem wl_rmat_pf_b_route_tmark2 : ∀ (scr : List Bool) (tmark2 : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (134 : Fin 168) → cfg.stk (11 : Fin 27) = scr →
      cfg.stk (4 : Fin 27) = tmark2 →
      ∃ (N : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit N cfg = some c' ∧
        c'.l = some (155 : Fin 168) ∧ c'.stk (4 : Fin 27) = tmark2 := by
  intro scr tmark2 cfg h134 hS h4
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (134 : Fin 168) := by simpa using h134
  subst hl0
  have h4raw : S (4 : Fin 27) = tmark2 := h4
  have aux : ∀ (scr' : List Bool) (v' : CCReg) (S' : Fin 27 → List Bool),
      S' (11 : Fin 27) = scr' → S' (4 : Fin 27) = tmark2 →
      ∃ (N : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit N ⟨some (134 : Fin 168), v', S'⟩ = some c' ∧
        c'.l = some (155 : Fin 168) ∧ c'.stk (4 : Fin 27) = tmark2 := by
    intro scr'
    induction scr' with
    | nil =>
      intro v' S' hS' h4'
      have hf := wl_rmat_pf2_b_none v' (S' (16 : Fin 27)) (S' (12 : Fin 27)) S'
      have hsh : wlRMatPfBStk [] (S' (16 : Fin 27)) (S' (12 : Fin 27)) S' = S' := by
        funext k
        by_cases h11 : k = (11 : Fin 27)
        · subst h11; simp [wlRMatPfBStk, hS']
        · by_cases h16 : k = (16 : Fin 27)
          · subst h16; simp [wlRMatPfBStk]
          · by_cases h12 : k = (12 : Fin 27)
            · subst h12; simp [wlRMatPfBStk]
            · simp [wlRMatPfBStk, h11, h16, h12]
      rw [hsh] at hf
      refine ⟨1, ⟨some (155 : Fin 168), (none, v'.2.1, v'.2.2.1, v'.2.2.2.1, v'.2.2.2.2), S'⟩, ?_, rfl, h4'⟩
      exact wl_orbit1_of_step_eq hf
    | cons b rest ih =>
      intro v' S' hS' h4'
      have hseq := wl_rmat_pf2_b_some v' b rest (S' (16 : Fin 27)) (S' (12 : Fin 27)) S'
      have heta : wlRMatPfBStk (S' (11 : Fin 27)) (S' (16 : Fin 27)) (S' (12 : Fin 27)) S' = S' := by
        funext k
        by_cases h11 : k = (11 : Fin 27)
        · subst h11; simp [wlRMatPfBStk]
        · by_cases h16 : k = (16 : Fin 27)
          · subst h16; simp [wlRMatPfBStk]
          · by_cases h12 : k = (12 : Fin 27)
            · subst h12; simp [wlRMatPfBStk]
            · simp [wlRMatPfBStk, h11, h16, h12]
      have hgoal : ∃ (N : ℕ) (c'' : walkPhaseTM.Cfg),
          wlOrbit N ⟨some (134 : Fin 168), v',
            wlRMatPfBStk (b :: rest) (S' (16 : Fin 27)) (S' (12 : Fin 27)) S'⟩ =
            some c'' ∧ c''.l = some (155 : Fin 168) ∧ c''.stk (4 : Fin 27) = tmark2 := by
        have horb0 : wlOrbit 1 ⟨some (134 : Fin 168), v',
            wlRMatPfBStk (b :: rest) (S' (16 : Fin 27)) (S' (12 : Fin 27)) S'⟩ =
            some ⟨some (134 : Fin 168), (some b, v'.2.1, v'.2.2.1, v'.2.2.2.1, v'.2.2.2.2),
              wlRMatPfBStk rest (b :: S' (16 : Fin 27)) (b :: S' (12 : Fin 27)) S'⟩ :=
          wl_orbit1_of_step_eq hseq
        obtain ⟨k', c'', horb', hl', h4''⟩ :=
          ih (some b, v'.2.1, v'.2.2.1, v'.2.2.2.1, v'.2.2.2.2)
            (wlRMatPfBStk rest (b :: S' (16 : Fin 27)) (b :: S' (12 : Fin 27)) S')
            (by simp [wlRMatPfBStk]) h4'
        have p := wl_orbit_add (M := k') horb0
        exact ⟨1 + k', c'', Eq.trans p horb', hl', h4''⟩
      rw [← heta, hS']
      exact hgoal
  exact aux (S (11 : Fin 27)) v S rfl h4raw

-- ================= Stage 2: PT chain legs =================

/-- **PT@13 drain route with @4 carry.** From any MAT_PT2_A(135) config, some orbit reaches
MAT_PT2_B(136) with TMARK2@4 preserved. Mirror of the PF A-leg. -/
theorem wl_rmat_pt_a_route_tmark2 : ∀ (pt : List Bool) (tmark2 : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (135 : Fin 168) → cfg.stk (13 : Fin 27) = pt →
      cfg.stk (4 : Fin 27) = tmark2 →
      ∃ (N : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit N cfg = some c' ∧
        c'.l = some (136 : Fin 168) ∧ c'.stk (4 : Fin 27) = tmark2 := by
  intro pt tmark2 cfg h135 hS h4
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (135 : Fin 168) := by simpa using h135
  subst hl0
  have h4raw : S (4 : Fin 27) = tmark2 := h4
  have aux : ∀ (pt' : List Bool) (v' : CCReg) (S' : Fin 27 → List Bool),
      S' (13 : Fin 27) = pt' → S' (4 : Fin 27) = tmark2 →
      ∃ (N : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit N ⟨some (135 : Fin 168), v', S'⟩ = some c' ∧
        c'.l = some (136 : Fin 168) ∧ c'.stk (4 : Fin 27) = tmark2 := by
    intro pt'
    induction pt' with
    | nil =>
      intro v' S' hS' h4'
      have hf := wl_rmat_pt2_a_none v' (S' (11 : Fin 27)) S'
      have hsh : wlRMatPtAStk [] (S' (11 : Fin 27)) S' = S' := by
        funext k
        by_cases h13 : k = (13 : Fin 27)
        · subst h13; simp [wlRMatPtAStk, hS']
        · by_cases h11 : k = (11 : Fin 27)
          · subst h11; simp [wlRMatPtAStk]
          · simp [wlRMatPtAStk, h13, h11]
      rw [hsh] at hf
      refine ⟨1, ⟨some (136 : Fin 168), (none, v'.2.1, v'.2.2.1, v'.2.2.2.1, v'.2.2.2.2), S'⟩, ?_, rfl, h4'⟩
      exact wl_orbit1_of_step_eq hf
    | cons b rest ih =>
      intro v' S' hS' h4'
      have hseq := wl_rmat_pt2_a_some v' b rest (S' (11 : Fin 27)) S'
      have heta : wlRMatPtAStk (S' (13 : Fin 27)) (S' (11 : Fin 27)) S' = S' := by
        funext k
        by_cases h13 : k = (13 : Fin 27)
        · subst h13; simp [wlRMatPtAStk]
        · by_cases h11 : k = (11 : Fin 27)
          · subst h11; simp [wlRMatPtAStk]
          · simp [wlRMatPtAStk, h13, h11]
      have hgoal : ∃ (N : ℕ) (c'' : walkPhaseTM.Cfg),
          wlOrbit N ⟨some (135 : Fin 168), v', wlRMatPtAStk (b :: rest) (S' (11 : Fin 27)) S'⟩ =
            some c'' ∧ c''.l = some (136 : Fin 168) ∧ c''.stk (4 : Fin 27) = tmark2 := by
        have horb0 : wlOrbit 1 ⟨some (135 : Fin 168), v',
            wlRMatPtAStk (b :: rest) (S' (11 : Fin 27)) S'⟩ =
            some ⟨some (135 : Fin 168), (some b, v'.2.1, v'.2.2.1, v'.2.2.2.1, v'.2.2.2.2),
              wlRMatPtAStk rest (b :: S' (11 : Fin 27)) S'⟩ := wl_orbit1_of_step_eq hseq
        obtain ⟨k', c'', horb', hl', h4''⟩ :=
          ih (some b, v'.2.1, v'.2.2.1, v'.2.2.2.1, v'.2.2.2.2)
            (wlRMatPtAStk rest (b :: S' (11 : Fin 27)) S')
            (by simp [wlRMatPtAStk]) h4'
        have p := wl_orbit_add (M := k') horb0
        exact ⟨1 + k', c'', Eq.trans p horb', hl', h4''⟩
      rw [← heta, hS']
      exact hgoal
  exact aux (S (13 : Fin 27)) v S rfl h4raw

/-- **PT@11 drain route with @4 carry.** From any MAT_PT2_B(136) config, some orbit reaches
R_DRIVER(155) with TMARK2@4 preserved. Mirror of the PF B-leg. -/
theorem wl_rmat_pt_b_route_tmark2 : ∀ (scr : List Bool) (tmark2 : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (136 : Fin 168) → cfg.stk (11 : Fin 27) = scr →
      cfg.stk (4 : Fin 27) = tmark2 →
      ∃ (N : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit N cfg = some c' ∧
        c'.l = some (155 : Fin 168) ∧ c'.stk (4 : Fin 27) = tmark2 := by
  intro scr tmark2 cfg h136 hS h4
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (136 : Fin 168) := by simpa using h136
  subst hl0
  have h4raw : S (4 : Fin 27) = tmark2 := h4
  have aux : ∀ (scr' : List Bool) (v' : CCReg) (S' : Fin 27 → List Bool),
      S' (11 : Fin 27) = scr' → S' (4 : Fin 27) = tmark2 →
      ∃ (N : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit N ⟨some (136 : Fin 168), v', S'⟩ = some c' ∧
        c'.l = some (155 : Fin 168) ∧ c'.stk (4 : Fin 27) = tmark2 := by
    intro scr'
    induction scr' with
    | nil =>
      intro v' S' hS' h4'
      have hf := wl_rmat_pt2_b_none v' (S' (16 : Fin 27)) (S' (13 : Fin 27)) S'
      have hsh : wlRMatPtBStk [] (S' (16 : Fin 27)) (S' (13 : Fin 27)) S' = S' := by
        funext k
        by_cases h11 : k = (11 : Fin 27)
        · subst h11; simp [wlRMatPtBStk, hS']
        · by_cases h16 : k = (16 : Fin 27)
          · subst h16; simp [wlRMatPtBStk]
          · by_cases h13 : k = (13 : Fin 27)
            · subst h13; simp [wlRMatPtBStk]
            · simp [wlRMatPtBStk, h11, h16, h13]
      rw [hsh] at hf
      refine ⟨1, ⟨some (155 : Fin 168), (none, v'.2.1, v'.2.2.1, v'.2.2.2.1, v'.2.2.2.2), S'⟩, ?_, rfl, h4'⟩
      exact wl_orbit1_of_step_eq hf
    | cons b rest ih =>
      intro v' S' hS' h4'
      have hseq := wl_rmat_pt2_b_some v' b rest (S' (16 : Fin 27)) (S' (13 : Fin 27)) S'
      have heta : wlRMatPtBStk (S' (11 : Fin 27)) (S' (16 : Fin 27)) (S' (13 : Fin 27)) S' = S' := by
        funext k
        by_cases h11 : k = (11 : Fin 27)
        · subst h11; simp [wlRMatPtBStk]
        · by_cases h16 : k = (16 : Fin 27)
          · subst h16; simp [wlRMatPtBStk]
          · by_cases h13 : k = (13 : Fin 27)
            · subst h13; simp [wlRMatPtBStk]
            · simp [wlRMatPtBStk, h11, h16, h13]
      have hgoal : ∃ (N : ℕ) (c'' : walkPhaseTM.Cfg),
          wlOrbit N ⟨some (136 : Fin 168), v',
            wlRMatPtBStk (b :: rest) (S' (16 : Fin 27)) (S' (13 : Fin 27)) S'⟩ =
            some c'' ∧ c''.l = some (155 : Fin 168) ∧ c''.stk (4 : Fin 27) = tmark2 := by
        have horb0 : wlOrbit 1 ⟨some (136 : Fin 168), v',
            wlRMatPtBStk (b :: rest) (S' (16 : Fin 27)) (S' (13 : Fin 27)) S'⟩ =
            some ⟨some (136 : Fin 168), (some b, v'.2.1, v'.2.2.1, v'.2.2.2.1, v'.2.2.2.2),
              wlRMatPtBStk rest (b :: S' (16 : Fin 27)) (b :: S' (13 : Fin 27)) S'⟩ :=
          wl_orbit1_of_step_eq hseq
        obtain ⟨k', c'', horb', hl', h4''⟩ :=
          ih (some b, v'.2.1, v'.2.2.1, v'.2.2.2.1, v'.2.2.2.2)
            (wlRMatPtBStk rest (b :: S' (16 : Fin 27)) (b :: S' (13 : Fin 27)) S')
            (by simp [wlRMatPtBStk]) h4'
        have p := wl_orbit_add (M := k') horb0
        exact ⟨1 + k', c'', Eq.trans p horb', hl', h4''⟩
      rw [← heta, hS']
      exact hgoal
  exact aux (S (11 : Fin 27)) v S rfl h4raw

-- ================= Stage 3: umbrella route fact =================

/-- **rMat pass-through route with TMARK2@4 carry — Gap R-1 headline.** Every rMat config
(labels 132–136) reaches R_DRIVER(155) with TMARK2@4 preserved, gated on the sole halt arm
(MAT_R_BRANCH(132) with SEL@26 = [] halts instead). Orbit-level twin of `wl_rmat_reaches_driver`
with explicit orbit equations. -/
theorem wl_rmat_route_tmark2 {cfg : walkPhaseTM.Cfg} (hmat : wlRMatLabel cfg)
    (hgate : cfg.l = some (132 : Fin 168) → cfg.stk (26 : Fin 27) ≠ [])
    (tmark2 : List Bool) (h4 : cfg.stk (4 : Fin 27) = tmark2) :
    ∃ (N : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit N cfg = some c' ∧
      c'.l = some (155 : Fin 168) ∧ c'.stk (4 : Fin 27) = tmark2 := by
  rcases cfg with ⟨l0, v, S⟩
  obtain ⟨l, hl, hlo, hhi⟩ := hmat
  have hl' : l0 = some l := by simpa using hl
  subst hl'
  have hcases : l = (132 : Fin 168) ∨ l = 133 ∨ l = 134 ∨ l = 135 ∨ l = 136 := by
    have hnat : l.val = 132 ∨ l.val = 133 ∨ l.val = 134 ∨ l.val = 135 ∨ l.val = 136 := by omega
    rcases hnat with h | h | h | h | h
    · exact Or.inl (Fin.eq_of_val_eq h)
    · exact Or.inr (Or.inl (Fin.eq_of_val_eq h))
    · exact Or.inr (Or.inr (Or.inl (Fin.eq_of_val_eq h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.eq_of_val_eq h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Fin.eq_of_val_eq h))))
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · -- MAT_R_BRANCH(132): gate excludes the halt arm; branch into PF or PT chain
    have hne : S (26 : Fin 27) ≠ [] := hgate rfl
    cases hS26 : S (26 : Fin 27) with
    | nil => exact (hne hS26).elim
    | cons b rest =>
      have heta : wlRMatSelStk (S (26 : Fin 27)) S = S := by
        funext k
        by_cases h26 : k = (26 : Fin 27)
        · subst h26; simp [wlRMatSelStk]; rfl
        · simp [wlRMatSelStk, h26]; rfl
      rw [← heta, hS26]
      cases b with
      | false =>
        have hseq := wl_rmat_branch_false v rest S
        obtain ⟨k₁, c₁₃₄, horb₁, hl₁, h4₁⟩ :=
          wl_rmat_pf_a_route_tmark2 ((wlRMatSelStk (false :: rest) S) (12 : Fin 27)) tmark2
            ⟨some (133 : Fin 168), (some false, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
              wlRMatSelStk (false :: rest) S⟩ rfl rfl h4
        obtain ⟨k₂, c₁₅₅, horb₂, hl₂, h4₂⟩ :=
          wl_rmat_pf_b_route_tmark2 (c₁₃₄.stk (11 : Fin 27)) tmark2 c₁₃₄ hl₁ rfl h4₁
        have horb₀ : wlOrbit 1 ⟨some (132 : Fin 168), v,
            wlRMatSelStk (false :: rest) S⟩ = some ⟨some (133 : Fin 168),
            (some false, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
            wlRMatSelStk (false :: rest) S⟩ := wl_orbit1_of_step_eq hseq
        have p₁ := wl_orbit_add (M := k₁ + k₂) horb₀
        have p₂ := wl_orbit_add (M := k₂) horb₁
        refine ⟨1 + (k₁ + k₂), c₁₅₅, Eq.trans p₁ (Eq.trans p₂ horb₂), hl₂, h4₂⟩
      | true =>
        have hseq := wl_rmat_branch_true v rest S
        obtain ⟨k₁, c₁₃₆, horb₁, hl₁, h4₁⟩ :=
          wl_rmat_pt_a_route_tmark2 ((wlRMatSelStk (true :: rest) S) (13 : Fin 27)) tmark2
            ⟨some (135 : Fin 168), (some true, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
              wlRMatSelStk (true :: rest) S⟩ rfl rfl h4
        obtain ⟨k₂, c₁₅₅, horb₂, hl₂, h4₂⟩ :=
          wl_rmat_pt_b_route_tmark2 (c₁₃₆.stk (11 : Fin 27)) tmark2 c₁₃₆ hl₁ rfl h4₁
        have horb₀ : wlOrbit 1 ⟨some (132 : Fin 168), v,
            wlRMatSelStk (true :: rest) S⟩ = some ⟨some (135 : Fin 168),
            (some true, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
            wlRMatSelStk (true :: rest) S⟩ := wl_orbit1_of_step_eq hseq
        have p₁ := wl_orbit_add (M := k₁ + k₂) horb₀
        have p₂ := wl_orbit_add (M := k₂) horb₁
        refine ⟨1 + (k₁ + k₂), c₁₅₅, Eq.trans p₁ (Eq.trans p₂ horb₂), hl₂, h4₂⟩
  · -- MAT_PF2_A(133): PF chain
    obtain ⟨k₁, c₁₃₄, horb₁, hl₁, h4₁⟩ :=
      wl_rmat_pf_a_route_tmark2 (S (12 : Fin 27)) tmark2 ⟨some (133 : Fin 168), v, S⟩ rfl rfl h4
    obtain ⟨k₂, c₁₅₅, horb₂, hl₂, h4₂⟩ :=
      wl_rmat_pf_b_route_tmark2 (c₁₃₄.stk (11 : Fin 27)) tmark2 c₁₃₄ hl₁ rfl h4₁
    have p₁ := wl_orbit_add (M := k₂) horb₁
    refine ⟨k₁ + k₂, c₁₅₅, Eq.trans p₁ horb₂, hl₂, h4₂⟩
  · -- MAT_PF2_B(134): PF B-leg direct
    exact wl_rmat_pf_b_route_tmark2 (S (11 : Fin 27)) tmark2 ⟨some (134 : Fin 168), v, S⟩ rfl rfl h4
  · -- MAT_PT2_A(135): PT chain
    obtain ⟨k₁, c₁₃₆, horb₁, hl₁, h4₁⟩ :=
      wl_rmat_pt_a_route_tmark2 (S (13 : Fin 27)) tmark2 ⟨some (135 : Fin 168), v, S⟩ rfl rfl h4
    obtain ⟨k₂, c₁₅₅, horb₂, hl₂, h4₂⟩ :=
      wl_rmat_pt_b_route_tmark2 (c₁₃₆.stk (11 : Fin 27)) tmark2 c₁₃₆ hl₁ rfl h4₁
    have p₁ := wl_orbit_add (M := k₂) horb₁
    refine ⟨k₁ + k₂, c₁₅₅, Eq.trans p₁ horb₂, hl₂, h4₂⟩
  · -- MAT_PT2_B(136): PT B-leg direct
    exact wl_rmat_pt_b_route_tmark2 (S (11 : Fin 27)) tmark2 ⟨some (136 : Fin 168), v, S⟩ rfl rfl h4

-- ================= Stage 4: end-to-end seeding chain =================

/-- **End-to-end seeding chain — inc 15 headline.** From any POST_S(89) config with reg.B = none,
TMARK2@4 = tmark2, and SEL@26 ≠ [], some orbit reaches R_DRIVER(155) with TMARK2@4 = true :: tmark2.
Composes: seeding fact (inc 14, POST_S → R-BRANCH(132), @4 = true :: t) + rMat route (Gap R-1,
132 → 155, @4 carried). The @26 hypothesis threads along the seeding orbit by `orbit_26_nonempty`
(unconditional lift); upstream discharge of @26 ≠ [] at POST_S entry is entry-anchor territory
(named gap — cf. inc 7/8 gate handling). R-DRIVER(155) now consumes exactly T+1 markers: the seed
side of cells(R)=T+1 is a single orbit fact. -/
theorem wl_A_post_89_seeds_rdriver_tmark2 : ∀ (tmark2 : List Bool), ∀ (cfg : walkPhaseTM.Cfg),
    cfg.l = some (89 : Fin 168) → cfg.var.2.1 = none → cfg.stk (4 : Fin 27) = tmark2 →
      cfg.stk (26 : Fin 27) ≠ [] →
    ∃ (N : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit N cfg = some c' ∧
      c'.l = some (155 : Fin 168) ∧ c'.stk (4 : Fin 27) = true :: tmark2 := by
  intro tmark2 cfg h89 hnone h4 h26
  -- Leg 1: seeding fact POST_S → R-BRANCH(132), @4 = true :: tmark2
  obtain ⟨N₁, c₁₃₂, horb₁, hl₁, h4₁⟩ := wl_A_post_89_seeds_r_tmark2 tmark2 cfg h89 hnone h4
  -- @26 ≠ [] threads along the seeding orbit (unconditional lift)
  have h26' : c₁₃₂.stk (26 : Fin 27) ≠ [] := orbit_26_nonempty h26 horb₁
  -- rMat label at c₁₃₂: label 132 ∈ [132, 136]
  have hmat : wlRMatLabel c₁₃₂ := ⟨(132 : Fin 168), hl₁, by decide, by decide⟩
  -- Leg 2: rMat route 132 → R_DRIVER(155), @4 = true :: tmark2 carried
  obtain ⟨N₂, c₁₅₅, horb₂, hl₂, h4₂⟩ :=
    wl_rmat_route_tmark2 (cfg := c₁₃₂) hmat (fun _ => h26') (true :: tmark2) h4₁
  have p := wl_orbit_add (M := N₂) horb₁
  refine ⟨N₁ + N₂, c₁₅₅, Eq.trans p horb₂, hl₂, h4₂⟩

#print axioms wl_rmat_pf_a_route_tmark2
#print axioms wl_rmat_pf_b_route_tmark2
#print axioms wl_rmat_pt_a_route_tmark2
#print axioms wl_rmat_pt_b_route_tmark2
#print axioms wl_rmat_route_tmark2
#print axioms wl_A_post_89_seeds_rdriver_tmark2
