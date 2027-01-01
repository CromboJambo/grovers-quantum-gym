# Spec — TMARK2@4 lifecycle (R-fuel story)

**Status:** owner-picked (2026-12-20) — weave order **2 → 4 → partial 1 → 3 → rest of 1**: this
spec runs FIRST (items 1/2/4/5 standalone; item 3 fuel iteration rides the descent spec's rDrain
cycle-return). Grounded against HEAD `e30582c` (post inc 5g).
**Update (2026-12-21, post arc):** items 1/2/4 LANDED — slot-4 invariance battery over rMat
(inc 6a), generalized R-driver pops `wl_rdriver_some_gen` (inc 6b), exit-chain attachment
`wl_R_exit_reaches_halt` (inc 6c). Item 3's full version landed inside the descent workstream as
inc 8e (`wl_R_fuel_iterate` + `wl_R_unconditional_exit` — all TMARK2@4 consumed → HALTED), per
this spec's dependency-note decision. Item 5 stays re-scoped to the B.4 prelude-facts workstream
with its explicit gate (provenance links landed: `wl_entry_wrev`, `wl_bdriver_none`, `wl_rdriver_some/none`; the DUP-loading gap keeps its scoped owner).
**Update (2026-12-24):** item 5 progress — prelude step facts fully landed (`wl_repair_some/none_gen`,
`wl_dup_a_some/none_gen`, `wl_dup_b_some/none_gen` + reaches families incl. `_p26` variants; inc 6d's
"no step facts" claim superseded in b2-measure-design). Slot-4 writer set pinned machine-wide
{26, 28, 130, 155} (`m_touches_4_false`, decide-exhaustive) — the preservation window (labels 29–129)
is a machine fact. Remaining for item 5: the DUP-chain slot-accounting induction (@4 = reverse(TMARK),
@5 restored at CP_A entry).
**Design doc:** §8 rDrain nuance + §9 inc-5 notes authoritative. Fuel-slot discipline: R2
(`wlFuelSlot` — a slot is that region's fuel ONLY in that phase; never a global sum).

## Goal

The TMARK2@4 lifecycle as machine facts, end to end: entry census (slot 4 = WREV) → prelude repair
drain → mid-walk loading → **B-driver seeding** → one consumption per R cell → exhaustion →
BASE_TT(156) → DRAIN(158) → halt. Plus the existence-only exit half of `cells(R) = T+1`
(the count arithmetic itself stays B.4 territory — disposition-level pins only).

## Current state

**Landed:**

- `wl_rdriver_some` (:808): R_DRIVER(155) pops TMARK2@4 → SKEL_R(157), reg.1 := marker, @4 := tail.
- `wl_rdriver_none` (:833): @4 empty → BASE_TT(156), reg.1 := none. Docstring already frames this as
  "the exit half of cells(R) = T+1" with `wl_entry_tmark` + DUP loading + `wl_bdriver_none`.
- `wl_bdriver_none`: B DRIVER(130) exhaustion **seeds** @4 (pushes `true :: tmark2`), BRUN@7 := [],
  goto MAT_R_BRANCH(132). (`wl_bdriver_some` pops @7 BRUN only; TMARK2 passes through untouched.)
- rMat raw facts (5g): labels 132–136 write @11/@12/@13/@16/@26 — **@4 is not written by any of
  them per δ code** (WalkPhase.lean:1271–1318). Invariance unproved, though.
- BASE_TT(156) push-only facts (5a); `wl_drain_none` halt fact; DRAIN(158) battery.
- `wlFuelSlot .rDrain = some 4` (:216) with the §8 nuance: TMARK2 depletes to 0 inside rDrain but
  DRAIN work (component 3) remains before halt — fuel exhaustion ≠ region transition here.
- Entry census: slot 4 holds WREV = reverse w at entry (`tmark2AtWP` accessor, :268); repair drains
  WREV@4 → RFWD@6 freeing slot 4 (WalkPhase.lean:314); DUP copies TMARK@5's content to @4
  (correction #5, WalkPhase.lean:321).

**Missing:** items below.

## Work items

1. **Slot-4 invariance battery over rMat (132–136).** Per-label
   `step cfg = some cfg' → cfg'.stk 4 = cfg.stk 4` — mirror of the 4s slot-5 battery. Trivial for
   most labels (δ writes @11/@12/@13/@16/@26 only), but the battery must be PROVED per label, not
   asserted from δ reading (4s lesson: "a label whose pushes were never checked is exactly where a
   surprise write hides"). Phase-scoped: the claim is about the post-seeding window only.
2. **Generalized R-driver pop** — `wl_rdriver_some_gen` for opaque stacks (mirror of
   `wl_ldriver_some_gen` :5582): rewrite the GOAL's stack into update-tower form, δ evaluates by
   rfl; never rewrite INTO a hypothesis (Λ/Fin 168 implicit-transparency boundary).
3. **rDrain fuel iteration** — from any R_DRIVER(155) config with finitely many TMARK2 markers, some
   orbit reaches @4 = [] (mirror of `wl_L_fuel_iterate` / 4s-5c marker-list induction). Needs item 1
   invariance along the R-cell path + cycle-return composition. **Dependency note:** the full
   version rides the descent spec's rDrain cycle-return; an orbit-level standalone version is
   possible but weaker — decide at increment time whether to land it inside the descent workstream.
4. **Exit-chain attachment** — BASE_TT(156) → DRAIN(158) entry → `wl_drain_none` halt, composed into
   `wl_R_exit_reaches_halt` (mirror of `wl_L_exit_reaches_161`). BASE_TT step facts landed (5a);
   needs the composition + DRAIN-entry shape bridge. Standalone — no descent-spec dependency.
5. **Seeding accounting pin** — WREV@4 entry census + repair drain + DUP loading + bdriver seed ⇒
   TMARK2 count before the R phase = T+1, existence-only form. **Re-scoped after survey (inc 6d):**
   the full accounting needs prelude-region facts that do not exist yet — repair(26)/DUP_A(27)/
   DUP_B(28) have zero step facts landed, and a complete "nothing writes @4 between DUP and B
   seeding" claim needs a slot-4 invariance battery across the mid-walk span (labels 29–130). That
   is B.4-track work (ledger arithmetic), not a standalone pin: item 5 moves to the B.4 prelude-facts
   workstream with an explicit gate. Provenance links already landed: entry census (`wl_entry_wrev`),
   the +1 seed (`wl_bdriver_none`), R consumption (`wl_rdriver_some/none`). The gap named in the
   WalkLedger header (:739 "the DUP-loading step is the remaining provenance gap for cells(R)=T+1")
   stays open, now with a scoped owner.

   > **Discharge update (2026-12-24):** both named gaps are closed. (a) Prelude-region facts: the
   > repair/DUP_A/DUP_B step facts landed earlier; the shaped slot-accounting induction landed as
   > `wl_acc_drain_clears_residue` / `wl_repair_drains_wrev` / `wl_dup_a_copies_tmark` /
   > `wl_dup_b_seeds_tmark2`, composed by `wl_prelude_dup_loading` (commit 892645c): from ACC_DRAIN(25)
   > with @4 = w_rev, @5 = t pinned, some orbit reaches CP_A(29) with @4 = t, @5 = t. (b) The
   > "nothing writes @4 between DUP and B seeding" claim: discharged WITHOUT a per-label battery by a
   > structural lift — `stepAux_stk4_preserved` (Stmt-tree induction: arms with `touches4 = false`
   > preserve the stack through `stepAux`) + `wl_step_preserves_tmark2` (label-level, via definitional
   > step unfolding) + `wl_step_preserves_tmark2_of_ne` (window consumption via `m_touches_4_false`).
   > Remaining for cells(R)=T+1: orbit-route composition (CP_A → B exhaustion) only — every δ fact and
   > invariance piece is proven. Probe checkpoint: lean/probe-slot4-lift.lean.

   > **Follow-up (2026-12-24, orbit tool + route map):** `wl_orbit_tmark2_const_nonwriters` landed —
   > orbit-level slot-4 invariance for any orbit off the writer set {26, 28, 130, 155} (generalizes
   > `wl_r_orbit_tmark2_const`; predicate `wlNonWriter4`). Route grounding: the finite-leg skeleton
   > 25 → 29 → 31 → 36 → 59 → 79 → 92 → 89 is fully landed (see b2-measure-design Update 3 for the
   > leg inventory + gates); POST_S(89) hands off disjunctively via `wl_A_region_exit` (zero-width →
   > DRIVER(130) direct; dual-fuel → A-loop iteration, descent territory). Remaining: the skeleton
   > stitch + @26 BLANK gate threading — no new δ facts, no new reachability legs.

   > **Amendment (2026-12-25):** "no new reachability legs" held, but the stitch needs **per-region
   > range-closure lemmas** (the orbit lift's range hypothesis is not exposed by ∃-form
   > reachability) — see b2-measure-design Update 4. PSV closure landed first (`wl_psv_cycle_succ` /
   > `wl_psv_orbit_upto_mat` / J1 leg `wl_psv_leg_tmark2`: LOOP(32) → MAT dispatch(36) carrying
   > TMARK2@4). The MAT drain closure followed (Update 5: `wlMatDrainLabel` / `wl_mat_drain_succ` /
   > `wl_mat_orbit_upto_driver` / J2a leg `wl_mat_leg_tmark2`: MAT dispatch(36) → L-DRIVER(59);
   > closure covers the post-dispatch labels {37, 38, 39, 40, 159, 160} — label 36 excluded because
   > its δ empty-@26 branch halts, dispatch peeled separately under the BLANK gate). The L-region
   > closure followed (Update 6: `wlLRegionLabel` / `wl_l_region_succ` / `wl_l_orbit_upto_aentry` /
   > J2b leg `wl_L_leg_tmark2`: L-DRIVER(59) → A-ENTRY(79); cell-path machinery reused as-is, chain
   > interval rides omega, no step peeled — the leg starts inside the range). Remaining closure:
   > A entry + cluster span (79 → 89), then the full stitch assembly.

   > **Amendment (2026-12-25, J3a):** the "A entry + cluster span" closure splits in two — **J3a**
   > (entry segment 79 → 92) landed (Update 7: `wlAEntrySegLabel` / `wl_a_entry_seg_succ` /
   > `wl_a_entry_seg_upto_92` / J3a leg `wl_A_entry_leg_tmark2`: A-ENTRY(79) → FUSED_S(92) carrying
   > TMARK2@4). New discharge pattern: SKEL_G(84)'s @10 = [] halt-edge (diverting to the FUSED
   > variant at 61, outside the range) is unreachable on this orbit — ENTRY pushes onto @10 and every
   > drain preserves it — so the audit threads a **conditional stack-shape invariant**
   > `c.l ≠ some 79 → c.stk 10 ≠ []` and the bad branch dies by contradiction; no peel, no extra
   > range labels. **J3b** (span 92 → … → 89) landed same day (Update 8: `wlASpanLabel` /
   > `wl_a_span_succ` / `wl_a_span_upto_89` / J3b leg `wl_A_span_leg_tmark2`: FUSED_S(92) →
   > POST_S(89) carrying TMARK2@4). No halt-edge in the span (every successor stays in
   > [92, 115] ∪ {89}; only exit is SE14 nil-case 115 → 89), so the closure needs NO conditional
   > invariant — plain range mirror over an explicit 24-label Or-chain; shaped labels 92/97/98
   > bridge record-field stack typing via concrete-typed funext lemmas. Remaining: **the full
   > 25→89 stitch assembly** (chain the landed MAT → L → A-entry → A-span legs into one
   > TMARK2-carrying corridor).

   > **Amendment (2026-12-25, inc 6 stitch):** the stitch assembly landed same day (Update 9:
   > `wl_A_corridor_tmark2` — CP_A(29) with cons-shaped BLANK@26 → POST_S(89), TMARK2@4 carried
   > end-to-end over 29 → 31 → 32 → 36 → 59 → 79 → 92 → 89). New machinery: exact-value @26 orbit
   > lift (`wl_step_stk26_preserved` + `wl_orbit_stk26_const`, labels outside {2, 36, 132}) + CP
   > mini-package (`wlCPLabel` {29, 30} / total successor audit exiting at PUSH_ONE(31) / closure
   > mirror) + dual-carry legs `wl_cp_leg_tmark2_p26` (29→31) and `wl_psv_leg_tmark2_p26` (32→36).
   > Design note: the `_p26` reachability witnesses do NOT carry the gate through the closure/lift
   > dance — their @26 conjuncts are about the witness config (step k), not the least-reach config
   > (N ≤ k) — so the exact-value lift supplies @26 on the same orbit as @4. The corridor starts
   > post-DUP: labels 26/28 are slot-4 writers (REPAIR/DUP_B transform @4), so `wl_prelude_dup_loading`'s
   > shaped conclusion (@4 := t) is the upstream fact. Remaining for cells(R)=T+1: prelude segment
   > (25→29) + corridor + B-driver seed composition.
   >
   > **Inc 7 route-stitch (2026-12-29, probe D green in two rounds):** `wl_prelude_corridor_tmark2`
   > lands — ACC_DRAIN(25) with nonempty @26 ⇒ some orbit reaches POST_S(89) carrying TMARK2@4 = t.
   > Gate threading rides `orbit_26_nonempty` (unconditional lift) + cons decomposition; no new closure
   > lemma needed (prelude labels 25–29 avoid the slot-26 writer set {2, 36, 132}). Upstream discharge
   > of the @26 hypothesis is entry-anchor territory (PEEL_BLANK(2) seeds once; cf.
   > `wl_prelude_reaches_mat_p26_reg`). Remaining for cells(R)=T+1: B-driver seed handoff
   > (`wl_A_region_exit` zero-width branch → DRIVER(130)) + `wl_bdriver_none_step` composition.

   > **Amendment (2027-01-01, inc 8 — B-driver seed handoff):** The remaining item landed —
   > `wl_post_s_bseed_tmark2`: POST_S(89) carrying TMARK2@4 = t, zero-width GENFUEL@10 condition
   > (@10 = [] or head true), BRUN@7 = [] ⇒ `wlOrbit 2` reaches R-BRANCH(132) with @4 = `true :: t` —
   > the +1 seed of cells(R)=T+1. Composition: δ(89) zero-width branches (`wl_post_s_none_gen` /
   > `wl_post_s_true_gen`; both update ONLY slot 10, so @4/@7 ride through — slot reads via
   > `simp [Function.update]`, Fin-literal disequalities decide outright) + strengthened
   > `wl_bdriver_none_step_tmark2` (seed conjunct `c'.stk 4 = true :: cfg.stk 4` explicit — the old
   > statement left it inside the witness; proof mirrors the key-lemma shaped-form pattern) + orbit glue
   > (`wl_orbit_succ` ×2 + `wl_orbit_add`; pattern note: the goal must be `show`n as `wlOrbit (1 + 1)`
   > — a bare literal `2` does not match the `N + M` rewrite pattern). Axioms clean
   > [propext, Classical.choice, Quot.sound] (in-file receipts); probe lean/probe-e-bseed-handoff.lean
   > (~1 s). **Remaining for cells(R)=T+1**: endpoint-gate discharge (@10 zero-width + @7 = [] at the
   > corridor endpoint — entry-anchor territory; a slot-7 writer scan along 25–89 would decide whether
   > @7 threads from entry, cf. inc 7's `orbit_26_nonempty` lift) + the R-phase consumption side
   > (R_DRIVER(155) orbit eating the seeded markers).

## Risks / open questions

- **Slot-4 multiplexing**: WREV (entry/prelude) vs TMARK2 (rDrain fuel) share slot 4. Every
  invariance/iteration claim must be phase-scoped; the R2 discipline (`wlFuelRemaining` reads only
  the current phase's slot) is the guardrail — do not re-introduce global slot reasoning.
- **Mid-walk loading path**: surveyed (inc 6d) — repair(26)/DUP_A(27)/DUP_B(28) carry no step
  facts, and the full accounting needs a slot-4 invariance battery across labels 29–130. Item 5
  re-scoped to the B.4 track (see item 5 above). Also noted: the DUP_B comment (:330 "exhaustion →
  halt") is stale — code pushes false @15 → goto 29 (PSV derivation); fix when prelude facts land.
  *(2026-12-24: superseded — step facts + shaped accounting landed (892645c), and the invariance
  battery discharged structurally via `stepAux_stk4_preserved`; see item 5 discharge update.)*
- **Item 3 coupling**: fuel iteration without cycle-return composition risks proving the wrong
  statement (orbits that leave the R-cell path). Prefer landing it with the descent spec's rDrain
  leg; items 1/2/4 are standalone (item 5 re-scoped to B.4).

## Size

**Medium — 3–5 increments.** Mostly mechanical mirrors of landed L patterns (slot-5 battery,
`wl_L_fuel_iterate`, `wl_L_exit_reaches_161`). The lowest-risk pick of the four specs; also the
most self-contained (only item 3 has a cross-spec dependency).

## Standing constraints

Zero-sorry policy; U-7 evidence gates; AC-5d (no numeric bound); design doc §9 same-pass updates;
`feat(M3′c-1): B.2 inc N — …` commits via `-F` msgfile; probe-first; axiom-clean; `lake build
WalkLedger` gate.