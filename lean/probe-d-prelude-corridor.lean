import WalkLedger

open Turing StateTransition TM2 Stmt

/-!
# Probe D — cells(R)=T+1 route stitch (inc 7): prelude (25→29) + corridor (29→89)

Composition target from walkledger-spec-tmark2.md item-5 amendment (Update 9):
"Remaining for cells(R)=T+1: prelude segment (25→29, shaped @4 := t) + corridor +
B-driver seed composition."

Route: ACC_DRAIN(25) →(wl_prelude_dup_loading) CP_A(29) →(wl_A_corridor_tmark2) POST_S(89),
glued by wl_orbit_add. Composed conclusions: label 89 + TMARK2@4 = t (DUP-loaded markers).

Gate threading (@26): the corridor needs cons-shaped BLANK@26 at CP_A(29). Strategy:
`orbit_26_nonempty` (unconditional lift, WalkLedger.lean:21560) preserves nonemptiness
from the ACC_DRAIN hypothesis along the prelude orbit; decompose c₂₉.stk 26 ≠ [] into a
cons and feed the corridor's gate. Upstream discharge of the hypothesis itself: PEEL_BLANK(2)
seeds @26 exactly once and no prelude label after the peel writes it (WalkLedger header
:18928) — entry-anchor assembly territory (cf. wl_prelude_reaches_mat_p26_reg).

After this probe lands: B-driver seed handoff via `wl_A_region_exit` (zero-width branch →
DRIVER(130)) + `wl_bdriver_none_step` composition = the cells(R)=T+1 disposition pin.
-/

theorem wl_prelude_corridor_tmark2 : ∀ (o w_rev t e6 : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (25 : Fin 168) →
      cfg.stk (9 : Fin 27) = o → cfg.stk (4 : Fin 27) = w_rev →
      cfg.stk (5 : Fin 27) = t → cfg.stk (6 : Fin 27) = e6 →
      cfg.stk (26 : Fin 27) ≠ [] →
      ∃ (k : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit k cfg = some c' ∧
        c'.l = some (89 : Fin 168) ∧ c'.stk (4 : Fin 27) = t := by
  intro o w_rev t e6 cfg h25 h9 h4 h5 h6 h26ne
  -- Leg 1: prelude segment 25 → 29, @4 := t (DUP-chain slot accounting, commit 892645c)
  obtain ⟨k₁, c₂₉, horb₁, hl₂₉, h4₂₉, _h5₂₉, _h6₂₉, _h9₂₉⟩ :=
    wl_prelude_dup_loading o w_rev t e6 cfg h25 h9 h4 h5 h6
  -- Gate threading: nonemptiness lifts unconditionally along the prelude orbit
  have hne₂₉ : c₂₉.stk (26 : Fin 27) ≠ [] := orbit_26_nonempty h26ne horb₁
  -- cons decomposition of nonemptiness
  obtain ⟨b, r, hcons⟩ : ∃ (b : Bool) (r : List Bool), c₂₉.stk (26 : Fin 27) = b :: r := by
    cases hc : c₂₉.stk (26 : Fin 27) with
    | nil => exact absurd hc hne₂₉
    | cons x y => exact ⟨x, y, rfl⟩
  -- Leg 2: corridor 29 → 89 carrying @4 (inc 6 stitch, wl_A_corridor_tmark2)
  obtain ⟨N, c₈₉, horb₂, hl₈₉, h4₈₉⟩ := wl_A_corridor_tmark2 hl₂₉ b r hcons
  -- Glue: orbit additivity (term-mode Eq.trans pattern per inc 9c-3)
  have horbFinal : wlOrbit (k₁ + N) cfg = some c₈₉ := by
    rw [wl_orbit_add horb₁, horb₂]
  exact ⟨k₁ + N, c₈₉, horbFinal, hl₈₉, h4₈₉.trans h4₂₉⟩

#print axioms wl_prelude_corridor_tmark2