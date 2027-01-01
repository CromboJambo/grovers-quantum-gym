import WalkLedger

/-!
# Probe E — B-driver seed handoff (inc 8): POST_S(89) → DRIVER(130) → R-BRANCH(132), @4 = true :: t

Composition target from walkledger-spec-tmark2.md inc-7 amendment:
"Remaining for cells(R)=T+1: B-driver seed handoff (`wl_A_region_exit` zero-width
branch → DRIVER(130)) + `wl_bdriver_none_step` composition."

Route: POST_S(89) carrying TMARK2@4 = t, zero-width GENFUEL@10 condition
(head = true or []), BRUN@7 = [] ⇒ two steps reach R-BRANCH(132) with
TMARK2@4 = `true :: t` — the +1 seed of cells(R) = T+1.

Components: `wl_post_s_none_gen` / `wl_post_s_true_gen` (δ(89) zero-width
branches — both update ONLY slot 10, so @4 and @7 ride through the hop);
strengthened `wl_bdriver_none_step_tmark2` carrying the @4 seed conjunct
(the witness already has the shape — `wlBDrvStk [] (true :: S 4) S`); orbit
glue via `wl_orbit_succ` + `wl_orbit_add`.

Gates (@10 zero-width, @7 = []) are hypotheses at the corridor endpoint —
upstream discharge is entry-anchor territory (cf. inc 7's @26 gate).
-/

namespace ProbeEBseed

/-- **B-driver exhaustion step, strengthened** — as `wl_bdriver_none_step`, but
the conclusion carries the TMARK2@4 seed conjunct explicitly: the successor's
@4 is `true :: cfg.stk 4` (the +1 push made visible for orbit composition). -/
theorem wl_bdriver_none_step_tmark2 {cfg : walkPhaseTM.Cfg}
    (h130 : cfg.l = some (130 : Fin 168))
    (h7 : cfg.stk (7 : Fin 27) = []) :
    ∃ c', walkPhaseTM.step cfg = some c' ∧ c'.l = some (132 : Fin 168) ∧
      c'.stk (4 : Fin 27) = true :: cfg.stk (4 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (130 : Fin 168) := by simpa using h130
  subst hl0
  -- pointwise shaped form: any stack with @7 = [] is wlBDrvStk [] (S 4) S
  -- (wl_bdriver_none_step's key-lemma pattern, inlined)
  have hshape : S = wlBDrvStk [] (S (4 : Fin 27)) S := by
    have key : ∀ (T : Fin 27 → List Bool), T (7 : Fin 27) = [] →
        T = wlBDrvStk [] (T (4 : Fin 27)) T := by
      intro T hT
      funext k
      by_cases hk7 : k = (7 : Fin 27)
      · subst hk7; simp [wlBDrvStk, hT]
      · by_cases hk4 : k = (4 : Fin 27)
        · subst hk4; simp [wlBDrvStk, hk7]
        · simp [wlBDrvStk, hk7, hk4]
    exact key S h7
  rw [hshape]
  refine ⟨⟨some (132 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
    wlBDrvStk [] (true :: S (4 : Fin 27)) S⟩, ?_, rfl, ?_⟩
  · exact wl_bdriver_none v (S (4 : Fin 27)) S
  · simp [wlBDrvStk]; rfl

/-- **B-driver seed handoff (inc 8)**: from POST_S(89) carrying TMARK2@4 = t,
with the zero-width GENFUEL@10 condition and BRUN@7 = [], two steps reach
R-BRANCH(132) with TMARK2@4 = `true :: t` — the +1 seed of cells(R) = T+1.

Composes the δ(89) zero-width branches (`wl_post_s_none_gen` /
`wl_post_s_true_gen`; both update only slot 10, so @4 and @7 ride through)
with the strengthened B-driver exhaustion step (seed conjunct explicit).
Upstream discharge of the @10/@7 gates at the corridor endpoint is
entry-anchor territory (cf. inc 7's @26 gate). -/
theorem wl_post_s_bseed_tmark2 {cfg : walkPhaseTM.Cfg} {t : List Bool}
    (h89 : cfg.l = some (89 : Fin 168))
    (h4 : cfg.stk (4 : Fin 27) = t)
    (h10 : cfg.stk (10 : Fin 27) = [] ∨
      ∃ (rest : List Bool), cfg.stk (10 : Fin 27) = true :: rest)
    (h7 : cfg.stk (7 : Fin 27) = []) :
    ∃ (c'' : walkPhaseTM.Cfg), wlOrbit 2 cfg = some c'' ∧
      c''.l = some (132 : Fin 168) ∧ c''.stk (4 : Fin 27) = true :: t := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (89 : Fin 168) := by simpa using h89
  subst hl0
  cases h10 with
  | inl hnil =>
    -- zero-width / exhaustion branch: POST_S none → DRIVER(130), reg.1 := none
    have hnil' : S (10 : Fin 27) = [] := hnil
    have hstep1 : walkPhaseTM.step (⟨some (89 : Fin 168), v, S⟩ : walkPhaseTM.Cfg) =
        some ⟨some (130 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
          Function.update S (10 : Fin 27) []⟩ :=
      wl_post_s_none_gen v S hnil'
    -- slot reads through `update S 10 []` at slots ≠ 10 (landed by_cases idiom, :22591)
    have h7c : (Function.update S (10 : Fin 27) []) (7 : Fin 27) = [] := by
      simp [Function.update]
      exact h7
    have h4upd : (Function.update S (10 : Fin 27) []) (4 : Fin 27) = t := by
      simp [Function.update]
      exact h4
    obtain ⟨c₂, hstep2, hl₂, h4₂⟩ :=
      wl_bdriver_none_step_tmark2
        (cfg := ⟨some (130 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
          Function.update S (10 : Fin 27) []⟩) rfl h7c
    refine ⟨c₂, ?horb₁, hl₂, ?h4f₁⟩
    · -- orbit glue: `show (1 + 1)` makes the goal syntactically match wl_orbit_add's pattern
      have e1 : wlOrbit 1 (⟨some (89 : Fin 168), v, S⟩ : walkPhaseTM.Cfg) =
          some ⟨some (130 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
            Function.update S (10 : Fin 27) []⟩ := by
        have hp := wl_orbit_succ hstep1 0
        simpa [wlOrbit] using hp
      have e2 : wlOrbit 1 (⟨some (130 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
          Function.update S (10 : Fin 27) []⟩ : walkPhaseTM.Cfg) = some c₂ := by
        have hp := wl_orbit_succ hstep2 0
        simpa [wlOrbit] using hp
      show wlOrbit (1 + 1) (⟨some (89 : Fin 168), v, S⟩ : walkPhaseTM.Cfg) = some c₂
      rw [wl_orbit_add e1]
      exact e2
    · -- c₂.stk 4 = true :: (130-cfg).stk 4; the projection iota-reduces to (update S 10 []) 4 = t
      have hred : (⟨some (130 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
          Function.update S (10 : Fin 27) []⟩ : walkPhaseTM.Cfg).stk (4 : Fin 27) = t := by
        show (Function.update S (10 : Fin 27) []) (4 : Fin 27) = t
        exact h4upd
      exact h4₂.trans (congrArg (fun x => true :: x) hred)
  | inr hcons =>
    obtain ⟨rest, hS10⟩ := hcons
    -- zero-width branch: POST_S true → DRIVER(130), reg.1 := some true
    have hS10' : S (10 : Fin 27) = true :: rest := hS10
    have hstep1 : walkPhaseTM.step (⟨some (89 : Fin 168), v, S⟩ : walkPhaseTM.Cfg) =
        some ⟨some (130 : Fin 168), (some true, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
          Function.update S (10 : Fin 27) rest⟩ :=
      wl_post_s_true_gen rest v S hS10'
    have h7c : (Function.update S (10 : Fin 27) rest) (7 : Fin 27) = [] := by
      simp [Function.update]
      exact h7
    have h4upd : (Function.update S (10 : Fin 27) rest) (4 : Fin 27) = t := by
      simp [Function.update]
      exact h4
    obtain ⟨c₂, hstep2, hl₂, h4₂⟩ :=
      wl_bdriver_none_step_tmark2
        (cfg := ⟨some (130 : Fin 168), (some true, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
          Function.update S (10 : Fin 27) rest⟩) rfl h7c
    refine ⟨c₂, ?horb₂, hl₂, ?h4f₂⟩
    · have e1 : wlOrbit 1 (⟨some (89 : Fin 168), v, S⟩ : walkPhaseTM.Cfg) =
          some ⟨some (130 : Fin 168), (some true, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
            Function.update S (10 : Fin 27) rest⟩ := by
        have hp := wl_orbit_succ hstep1 0
        simpa [wlOrbit] using hp
      have e2 : wlOrbit 1 (⟨some (130 : Fin 168), (some true, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
          Function.update S (10 : Fin 27) rest⟩ : walkPhaseTM.Cfg) = some c₂ := by
        have hp := wl_orbit_succ hstep2 0
        simpa [wlOrbit] using hp
      show wlOrbit (1 + 1) (⟨some (89 : Fin 168), v, S⟩ : walkPhaseTM.Cfg) = some c₂
      rw [wl_orbit_add e1]
      exact e2
    · have hred : (⟨some (130 : Fin 168), (some true, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
          Function.update S (10 : Fin 27) rest⟩ : walkPhaseTM.Cfg).stk (4 : Fin 27) = t := by
        show (Function.update S (10 : Fin 27) rest) (4 : Fin 27) = t
        exact h4upd
      exact h4₂.trans (congrArg (fun x => true :: x) hred)

end ProbeEBseed

#print axioms ProbeEBseed.wl_bdriver_none_step_tmark2
#print axioms ProbeEBseed.wl_post_s_bseed_tmark2
