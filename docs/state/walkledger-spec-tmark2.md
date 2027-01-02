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

   > **Amendment (2027-01-01, inc 9 grounding — probe-stk7-geometry): the POST_S seeding route is NOT the walk's seeding route.** Scan-authoritative orbit dump of cfgWP(false) (lean/probe-stk7-geometry.lean; visits(89)=1, visits(130)=3 = B+1 with B=2):
   >
   > ```
   > ^361  POST_S(89):  @4=ff @7=ff @10=[f]   mode bit FALSE → dual-fuel branch (→87 GENFUEL build)
   > ^679  B DRIVER(130): pops BRUN item 1 (@7: ff→f) → some → SKELETON_B(131)
   > ^680-^730  B cell unit: [117→118→119]×6 (FUSED_B register drain) → 120 FIN_C → 121×5 RESTORE_S
   >            → 122×7 NEWCTR → 123..126 → 127×7 → 128 → 129×7 (O/head-digit drain) → back to 130
   > ^731  B DRIVER visit 2: pops BRUN item 2 (@7: f→[]) → some → second cell unit
   > ^783  B DRIVER visit 3: @7 empty → NONE branch → seeds @4 := true::ff, goto R-BRANCH(132)
   > ^784  R-BRANCH(132): @4=tff (seeded)
   > ^793→^1028  R_DRIVER(155) consumes markers one per cell: tff→ff→f→[] (3 = T+1 cells)
   > ^1028+ exhaustion → BASE_TT(156) → DRAIN(158) → halt ^1498
   > ```
   >
   > **Consequences:**
   > 1. POST_S(89) is visited ONCE per orbit (A-region dispatch hub in name only); both inc-8 handoff
   >    gates FAIL at first arrival: @10 = [f] (mode bit false, |w|≠0 → dual-fuel branch) and @7 = ff
   >    (BRUN undrained). The walk reaches B DRIVER(130) via the region-A exhaustion exit (^679), not
   >    via POST_S's zero-width branch.
   > 2. BRUN@7 drains ONLY at label 130 (δ scan: slot 7 has exactly two occurrences in WalkPhase.lean —
   >    130's pop + the brunAtWP accessor; nothing writes it). Region B (post-A) is where draining
   >    happens, so @7 = [] can never hold at a POST_S arrival on a general orbit (BRUN drains after A,
   >    and the orbit never returns from B to A). `wl_post_s_bseed_tmark2` remains a true machine fact
   >    but is non-vacuous only for the corner family (B = 0 ∧ mode bit true); it does NOT carry
   >    cells(R)=T+1. **The "endpoint-gate discharge" item above is superseded.**
   > 3. The general seeding fact lives at B DRIVER: *from 130 with @7 = replicate k false and @4 = t,
   >    the orbit visits 130 exactly k+1 times — first k take the some branch (pop BRUN, one B cell
   >    unit each, cycle-return via 131 → FUSED_B/RESTORE_S/NEWCTR/O-drain loops → 129 → 130), visit
   >    k+1 takes the NONE branch and seeds @4 := true::t → R-BRANCH(132).* ~~Requires: (a) B cycle-return
   >    closure over labels {131, 117–129} with data-dependent drain-loop counts (fuel-iteration
   >    machinery, mirror of the L-region cell-path closures J2b), (b) BRUN-drain induction over
   >    replicate k false. Size: medium-large (the L closure took multiple updates).~~
   >    **[AMENDED 2027-01-01: (a)+(b) LANDED as B.2 inc 8g — `wl_B_fuel_iterate_aux`/`wl_B_fuel_iterate`
   >    (:12926/:12973) + `wl_bdriver_none_step` + `wl_B_handoff_to_rmat` (:12986). Survey error: the
   >    TMARK2 frontier was read without cross-checking B.2 incs 8e–8h/9c-2.]**
   > 4. @4 = t preservation from corridor through region A to the seeding visit is empirically confirmed
   >    (@4=ff at ^361/^679/^783) and covered structurally by `m_touches_4_false` (writers {26,28,130,155};
   >    none visited between POST_S and the seed).
   >
   > **Re-scoped remaining work for cells(R)=T+1 (AMENDED 2027-01-01, post-inc-9 survey — see design
   > doc §9.38 Addenda 2–3):**
   > - ~~**9-seed**~~ **LANDED as B.2 inc 8g** — the "B DRIVER seeding fact" above re-described landed
   >   machinery: `wl_B_fuel_iterate` (:12973; consumes ALL BRUN markers, one cell visit per marker,
   >   gated reg.B = none) + `wl_bdriver_none_step` (seed conjunct @4 := true::tmark2) +
   >   `wl_B_handoff_to_rmat` (:12986; 130 + reg.B = none ⇒ orbit to R-BRANCH(132)). Nothing to grind.
   > - **Item 3+4 standalone half**: rDrain consumption stack landed (incs 8b–8e: TMARK2 battery ×19,
   >   generalized visit-consume, `wl_R_unconditional_exit`, `wl_R_exit_reaches_halt`); per B.2 Update
   >   2 the count accounting is complete except orbit-route composition.
   > - **Route stitch = the true remainder** (WalkLedger header :746 + B.2 Update 2): entry census +
   >   DUP-chain loading + window invariance + B-driver seed all proven; remaining = orbit-route
   >   composition CP_A → B exhaustion — the region-A dual-fuel segment (POST_S(89) → A-loop
   >   iteration → 130, @4 = t preserved, reg.B = none at arrival). "Descent territory"
   >   (wlFuelSlot .A = none by design). CORRECTED (design doc §9.38 Addendum 3): this is M3′c-1/B.4
   >   work ON leg 4a's critical path — B.3 correspondence needs the R region's T+1 cell count — not
   >   :5197 work; ruling 2's Rust-simulator-first order governs the G3 evaluator site only. Next
   >   increment: probe-first grounding of the region-A dual-fuel route fact.

**Route-stitch grounding (2027-01-01, `lean/probe-aroute-grounding.lean`)** — empirical structure
of the POST_S(89) → DRIVER_B(130) segment, pinned fixture orbit (`cfgWP`, both blanks identical):

- **POST_S(89) is visited exactly once** (^361, both blanks). The A-loop is **MAT_SEL(116)-centric**,
  not POST_S-centric: drain pipeline (89 → 87×3 → 88×3 → 86×1 → 85×2 → 116, 10 steps) then
  N × (GEN chain [head false→162 / true→164] → … → 166 → FUSED depletion (61–63)×k → FIN(64)/65 →
  E-chain (66–78) → 116); exit at 116 with @10 = [] → DRIVER_B(130) (`wl_mat_sel_exit_bdriver_gen`).
- **Consumption law**: exactly one GENFUEL@10 bit per iteration — @10 sequence
  [f,t,t,f] → [t,t,f] → [t,f] → [f] → [] (5 MAT_SEL visits, ^371/^443/^518/^598/^678). Termination
  measure candidate for the generic fact: **|GENFUEL@10|**.
- **Invariants at every visit and at arrival**: reg.B (= `var.2.1`) = none (the
  `wl_B_handoff_to_rmat` gate, discharged instance-side); TMARK2@4 = [f,f] stable end-to-end (all
  segment labels off the writer set {26, 28, 130, 155} — including GEN-chain labels 161–166);
  BRUN@7 intact at arrival (B fuel untouched).
- **Arrival index**: ^679 = 361 + 318 — the exact prelude+L+A boundary of the `wp_halt_false` ledger.
- **Pins** (native_decide GREEN, axioms [propext, Classical.choice, Quot.sound, native-decide]):
  `aroute_post_s_entry` (^361), `aroute_mat_sel_consumption` (five-visit @10 law),
  `aroute_arrival_130` (arrival state).

**Next increment (statement shape — proposal, not yet Lean)**: generic A-loop iteration theorem in
WalkLedger — from any POST_S(89) config with reg.B = none and TMARK2@4 = tmark2, some orbit reaches
DRIVER_B(130) with reg.B = none ∧ TMARK2@4 preserved. Proof route: induction on |GENFUEL@10|;
iteration step = the GEN→FUSED→E cycle closure (one bit consumed), base case =
`wl_mat_sel_exit_bdriver_gen`. Open sub-obligations spotted during grounding: (i) δ audit of cycle
labels {61–78, 161–166} for @10 writes (empirically none — length drops by exactly one per visit);
(ii) FUSED-depletion sub-cycle termination (finite by stack depletion, `wl_a_fused_allnone` → FIN);
(iii) non-writer lift over the cycle labels (interval/omega argument as in `wlNonWriter4_of_span_label`).

> **Amendment (2027-01-01, inc 12 — TMARK2@4 mirror battery + A-loop iteration carry): the
> MAT_SEL-seeded half of the proposal LANDED.** 35 declarations spliced into WalkLedger (inc 12
> section after inc 11c; probe provenance `lean/probe-aroute-tmark2.lean`, all green, axioms
> [propext, Classical.choice, Quot.sound] on every declaration). Core deliverable:
> **`wl_A_cycle_iteration_tmark2`** — from MAT_SEL(116) with @10 = fuel, pos-2 = none, and
> TMARK2@4 = tmark2, some orbit reaches DRIVER_B(130) with @10 = [], pos-2 = none, AND
> TMARK2@4 = tmark2 (induction on |fuel|; dispatch mf/mt → GEN traverse → cycle body → IH).
> All three sub-obligations discharged: (i)/(ii) ride the landed inc 11b/11c stk10_reg battery —
> @4 threaded as a trailing conjunct through every mirror (MAT_SEL dispatch, RESTORE_C/S drains,
> FIN→NEWCTR, GEN drain families ×4 + traverses, FUSED routing + strong-induction depletion twin,
> NEWCTR SumC, E-chain drains ×4 + full 69→116 composition, MAT_SEL exit); (iii) resolved by
> **per-waypoint preservation** (`wl_step_preserves_tmark2_of_ne` + `m_touches_4_false`, decide-
> exhaustive) instead of the proposed interval/omega lift — decision note: mechanical threading of
> ~15 existing mirrors is guaranteed-green and lower-risk than a fresh succ-audit over 29+
> data-dependent branch labels. Threading mechanisms observed: single-step mirrors discharge @4 by
> rfl (δ successors keep slot 4 definitionally); list-induction drains thread the IH conjunct
> (slot-4 shape-independence of wlRCStk/wlRSStk/wlNCStk, as @10 already had); explicit segment
> compositions use `Function.update_of_ne` (hoisted `have` — inline terms lose implicit synthesis);
> FUSED threads through the continuation helper with `stepAux_stk4_preserved`.

**Next increment (inc 13 — route-fact assembly)**: (a) drain-pipeline @4 twin — POST_S(89) dual-fuel
segment 89 → 87×3 → 88×3 → 86 → 85×2 → MAT_SEL(116) carrying @4 (labels {85–89} off the writer set;
mirror of `wl_A_drain_pipeline_exit` + the inc 11g-i disjunction shape); (b) `wl_B_fuel_iterate` @4
seed conjunct (B cell-unit labels {117–129, 131} non-writers — mechanical); then compose the full
route fact: POST_S(89) with reg.B = none ∧ TMARK2@4 = tmark2 ⇒ DRIVER_B(130) with both preserved —
the input B.3 correspondence needs for cells(R)=T+1 (design doc §9.38 Addendum 3, leg 4a critical path).

> **Amendment (2027-01-01, inc 13 — route-fact assembly LANDED).** Both pieces landed and were
> spliced into WalkLedger (inc 13 section after inc 12; probe provenance `lean/probe-aroute-post89.lean`;
> all green, axioms [propext, Classical.choice, Quot.sound] on every declaration). Correction to the
> proposal's segment description: the pipeline is POST_S(89) →(1 step)→ AW_A(87) →rfwd→ AW_B(88)
> →scr→ BF_B(86) →push→ BF_A(85) →runw→ MAT_SEL(116) — the "×3"/"×2" multiplicities above were a
> garbled grounding trace, not label counts. Landed: (a) the three `_reg` drains extended with a
> trailing TMARK2@4 conjunct + `wl_A_drain_pipeline_exit_reg_tmark2` (drain labels {85–88} off the
> writer set; successor update towers touch only the drained slot + @10/@11, so slot-4 read-offs
> reduce by kernel computation — no preservation lemma needed inside the drains); (b)
> **`wl_B_fuel_iterate_tmark2`** — @4 = tmark2 survives B's fuel consumption (bridge
> `wl_b_cellpath_nonwriter4`: cell path {117–129} ∪ {131} off the writer set; visit-consume mirror:
> first step updates @7 only, tail carried by `wl_orbit_tmark2_const_nonwriters`). Headline:
> **`wl_A_post_89_route_tmark2`** — POST_S(89) with reg.B = none ∧ TMARK2@4 = tmark2 ⇒ DRIVER_B(130)
> with both preserved, all three POST_S branches covered ungated (zero-width nil/true exit in one
> step via `wl_post_s_none_gen`/`wl_post_s_true_gen`; dual-fuel runs pipeline + iteration). Design
> note: no @10 conjunct — the dual-fuel path arrives with @10 = [] for free, zero-width branches
> arrive with @10 = rest, and nothing downstream of DRIVER_B reads @10 (B keys on BRUN@7; the
> none-step handoff pushes TMARK2@4). The route-stitch arc is complete end-to-end: prelude legs →
> POST_S(89) → route fact → B fuel iteration → none-step handoff seeds R with T+1 markers.

**Next increment (inc 14 — seeding-chain composition + B.3 scoping)**: compose the landed pieces
into the cells(R)=T+1 seeding chain (route-fact arrival at 130 + `wl_B_fuel_iterate_tmark2` +
none-step handoff `wl_bdriver_none_step` with @4 := true :: t → R-region consumption accounting),
then scope the B.3 per-region cell-count correspondence (design doc §9.38 Addendum 3 item 5) — the
last WalkLedger-side input to leg 4a's M3′c-2 families.

> **Amendment (2027-01-01, inc 14 — seeding-chain composition LANDED + B.3 scoped).**
> `wl_A_post_89_seeds_r_tmark2` spliced into WalkLedger (inc 14 section after inc 13; probe
> provenance `lean/probe-aroute-seedchain.lean`; green, axioms [propext, Classical.choice,
> Quot.sound]): POST_S(89) with reg.B = none ∧ TMARK2@4 = tmark2 ⇒ some orbit reaches R-BRANCH(132)
> with @4 = true :: tmark2. Composition: route fact (inc 13, all fuel branches ungated — the
> dual-fuel coverage inc 8's corner handoff lacks) → B fuel iteration @4 twin (inc 13) → inc-8
> shaped handoff. **Scoping discovery**: `wl_bdriver_none_step_tmark2` already existed — inc 8
> (`6289654`) landed it plus `wl_post_s_bseed_tmark2`, the ZERO-WIDTH seed handoff; per the inc-9
> grounding amendment (:163–187) that corner fact is non-vacuous only for B=0 ∧ mode-bit-true, and
> the general seeding lives at B DRIVER (inc 8g). The first probe draft collided on the handoff
> name; resolution = consume inc 8's lemma verbatim, minimal conclusion (l=132 ∧ @4 = true :: t —
> nothing downstream of R-BRANCH needs pos-2/@7 read-offs; extending inc 8's statement would break
> obtain-pattern consumers). **Process lesson**: the pre-write grep for existing facts matched only
> single-line statement shapes and missed the multi-line one — name-based greps (`grep -n "<name>"`)
> are the reliable scoping instrument, not statement-shape patterns.
>
> **B.3 scoping inventory (named gaps)** — per :208–210 the count accounting is "complete except
> orbit-route composition"; that remainder plus promotion gate:
> - **Gap R-1**: composed orbit route 132 → 155 (R-MAT cluster: rmat_branch → pf2_a/b → pt2_a/b → …
>   → R-DRIVER). Per-label shaped step facts exist (`wl_rmat_*` battery); no orbit-level route
>   theorem. Labels 132–154 are all off the writer set {26, 28, 130, 155}, so @4 rides the route by
>   `wl_orbit_tmark2_const_nonwriters` once the route exists (inc-13 B-side pattern). Next increment.
> - **Gap R-2**: cell-count promotion (`walkledger-cell-count-derivation.md` §1 is DERIVED-level):
>   consumption side landed existence-only (`wl_R_fuel_iterate`: 155 → @4 = []; `wl_R_unconditional_exit`:
>   → HALTED); cells(R)=T+1 promotion needs the count lemmas riding B.2 measure / B.4 per the
>   derivation spec's evidence gate. Rides on Gap R-1 + B.2 work; not independently grindable.

**Next increment (inc 15 — Gap R-1: R-MAT cluster orbit route)**: compose the `wl_rmat_*` per-label
step battery into an orbit-level route theorem 132 → 155 with @4 carried (orbit lift over the
non-writer range), then the seeding chain extends end-to-end: POST_S(89) → … → R-DRIVER(155) with
@4 = true :: tmark2 — one orbit fact away from stating cells(R)=T+1's seed side as a single theorem.

> **Amendment (2027-01-01, inc 15 — Gap R-1 LANDED).** `wl_rmat_route_tmark2` +
> `wl_A_post_89_seeds_rdriver_tmark2` spliced into WalkLedger (inc 15 section after inc 14; probe
> provenance `lean/probe-rmat-route.lean`; green, axioms clean `[propext, Classical.choice,
> Quot.sound]`). **Gap R-1 discharged** — but NOT via the planned `wl_orbit_tmark2_const_nonwriters`
> lift: the landed umbrella `wl_rmat_reaches_driver` is ∃-form (label-level reachability), so the
> route was re-proved with explicit orbit equations + @4 conjuncts. Six declarations: four drain legs
> (`wl_rmat_{pf_a,pf_b,pt_a,pt_b}_route_tmark2`: 133→134, 134→155, 135→136, 136→155, each an
> induction on the drain stack with @4 as IH conjunct — all route labels {132–136} off the writer
> set and every shaped successor reads slot 4 definitionally), the umbrella `wl_rmat_route_tmark2`
> (any wlRMatLabel config reaches R_DRIVER(155) with @4 carried, gated on the sole halt arm: SEL@26
> = [] at 132), and the end-to-end `wl_A_post_89_seeds_rdriver_tmark2` (POST_S(89) ∧ reg.B=none ∧
> @4=t ∧ @26≠[] ⇒ orbit to R-DRIVER(155) with @4 = true :: t — seeds +1 before R consumes). The
> @26 hypothesis threads along the seeding orbit by `orbit_26_nonempty` (unconditional lift);
> upstream discharge of @26 ≠ [] at POST_S entry remains entry-anchor territory (named gap, cf.
> inc 7/8 gate handling). **Process lessons (4 probe iterations: 38 → 14 → 4 → 0 errors):**
> (1) `walkPhaseTM.K`/`Γ` are FinTM2 record projections (`K := Fin 27`, `Γ _ := Bool`); simp's rfl
> discharger runs at reducible transparency and cannot delta-unfold them, so eta bridges mixing the
> rcases'd dependent stack with non-dependent shaped-stack machinery leave syntactically-reflexive
> residuals (`[] = []`, `S k = S k`) unsolved — the pretty-printer hides the type mismatch. Fixes:
> explicit trailing `; rfl` (the landed idiom) or the aux-lemma idiom below. (2) Drain-leg proof
> structure must mirror `wl_rmat_pf_a_reaches_b`: rcases first, then an INTERNAL induction over
> non-dependent binders (`S' : Fin 27 → List Bool`), applied at the end to the dependent stack; the
> IH takes `(v') (S')` as separate arguments — a packed Cfg literal fails elaboration. (3) When
> composing ∃-form legs, an intermediate config's label is known only propositionally — pass `hl₁`,
> never `rfl`, as the downstream leg's label hypothesis.

> **Amendment (2027-01-02, inc 16 — Gap R-3 LANDED: full seeding route CP_A(29) → R_DRIVER(155)).**
> Two-part increment spliced into WalkLedger (inc 16a/16b sections after inc 15; probe provenance
> `lean/probe-corridor-reg.lean` + `lean/probe-corridor-seeds.lean`; green, axioms clean). **Gap R-3**
> (named during inc-15 scoping): the corridor endpoint needed reg.B = none (var.2.1) to feed inc-13's
> dual-fuel cycle iteration and inc-15's end-to-end seeding fact, but the span leg returns the
> LEAST-REACH config and discards the reg conjunct its internal witness concludes. Resolution:
> FUSED_SV(99) pops PSV@15 → c2 and the both-nil branch requires none, so
> `wl_a_fused_sv_both_none`'s register conclusion establishes var.2.1 = none AT THE STEP LEVEL for
> 99→101 (δ fact A); every SE-chain step [102,115] preserves c2 (only pop continuation in range is
> `(h, s.2)`, writing c1 — δ fact B). Formulated as the disjunctive closure invariant
> "c.var.2.1 = none ∨ c.l ∈ [92,100]" (`wlSpanEarlyLabel`), maintained by an audit mirror of
> `wl_a_span_succ` (`wl_a_span_succ_regdisj`, 45 arms) and consumed by a strengthened closure
> (`wl_a_span_upto_89_regdisj`); at the first reach of 89 the disjunct is forced left (89 < 92).
> **inc 16a**: `wl_A_span_leg_tmark2_reg` — span leg + reg.B conjunct. **inc 16b**:
> `wl_A_corridor_tmark2_reg` (corridor variant, segment-6 swap) + the headline
> `wl_A_corridor_seeds_rdriver_tmark2`: CP_A(29) ∧ cons-shaped BLANK@26 ⇒ orbit to R_DRIVER(155)
> with @4 = true :: cfg.stk 4 — **the seed side of cells(R)=T+1 is now a single orbit fact from
> CP_A(29), no intermediate gates** (@26 ≠ [] threads by `orbit_26_nonempty`). Cell-count promotion
> (Gap R-2) still rides B.2 measure. **Process lessons (probe iterations: 16a 3 → 2 → 0; 16b 3 → 0
> errors):** (1) the not-early helper branch keys on the PREDECESSOR label, not the successor — arm
> 115's 89-exit resolves ¬early(115), Or.inr. (2) `omega` cannot reduce `Fin.val` literals →
> `decide`. (3) Application-spine parse: passing `cfg.stk (4 : Fin 27)` as an explicit argument to a
> ∀-binder theorem needs parentheses (else the spine splits at `cfg.stk`). (4) The audit mirror was
> generated programmatically from the landed audit's exact lines — pre-verifying every δ fact against
> lemma conclusions (δ facts A/B, SE-chain continuation patterns) cut the iteration count versus
> inc 15's hand-rolled trajectory.

> **Amendment (2027-01-02, inc 17 — entry-anchor lifecycle route LANDED).** The last route-stitch
> gap: the seed side now runs from the walk's ENTRY with no intermediate gates. Three declarations
> spliced after inc 16b (probe provenance `lean/probe-entry-route.lean`; green on iteration 2, axioms
> clean): (1) `wl_conv_trunc_reaches_25` — truncation of wl_conv_chain_reaches_32_fuel's landed
> segment composition (segs 1–15 verbatim; seg 15 lands exactly at ACC_DRAIN(25) via
> wl_park_str_b_reaches_25_p26), @26 threading tower truncated to match; (2) `wl_entry_route_reaches_25`
> — peel (0→3) + QLOOP (3→7) + truncation, endpoint @26 = b :: S 26 cons-shaped (PEEL_BLANK seed
> threaded); (3) **`wl_entry_route_seeds_rdriver`** — entry ⇒ orbit passes ACC_DRAIN(25) and reaches
> R_DRIVER(155) with @4 = true :: c₂₅.stk 5 (TMARK content loaded by the DUP chain + B-driver +1
> seed), composing dup_loading (25→29) + corridor_reg (29→89, inc 16a) + seeding end-to-end (89→155,
> inc 15); @26 nonemptiness threads by orbit_26_nonempty (inc 7 gate pattern), the corridor gate's
> cons-shape from decomposing the threaded nonemptiness at c₂₉. **Every lifecycle stage of the spec's
> end-to-end goal now has an orbit-level machine fact.** Remaining for cells(R)=T+1: Gap R-2 only
> (cell-count promotion, rides B.2 measure). Process note: ∃-form segment compositions truncate — a
> "stop at N" variant is the landed proof's prefix cut at the segment landing at N; one error class
> (dropped `t` argument in the cfg₃ wlBlankStk call — tape = t per wl_entry_peel's shape).

> **Amendment (2027-01-02, inc 18 — slot-5 preservation battery LANDED).** The count-story anchor:
> TMARK@5 survives the whole conversion phase untouched, and the R_DRIVER seed count is pinned at
> instance level. Structural half (`m_touches_5_false`, twin of `m_touches_4_false`, decide-exhaustive
> over all 168 labels; probe provenance `lean/probe-slot5-battery.lean`): slot-5 writer set =
> **{27, 28, 59, 91, 99}** — DUP_A drain / DUP_B restore / L-DRIVER per-cell fuel pop / CC_B C0KEEP
> push / FUSED_SV C0KEEP pop. The **[0,26] preservation window** is a machine fact: TMARK@5 = entry
> census survives peel + conversion/parking + ACC_DRAIN + REPAIR — inc-17's c₂₅ anchor. The scan also
> surfaced the slot-5 multiplexing timeline: @5 is **region-L fuel** (L-DRIVER(59) pops one marker per
> cell visit, cells(L)=T; exhaustion visit sees none → CONST_DRAIN_A(161)), then region A reuses it as
> C0KEEP (CC_B push / FUSED_SV pop, balanced), then B/R leave it alone. Instance half (pins appended to
> `lean/probe-walkphase.lean`, native_decide, scan-authoritative, both blanks): **@5 = wpM at ^[81]**
> (first visit to ACC_DRAIN(25) — same step as wp_conv_exit_false; @4 still WREV, @9 = bin(6) residue)
> and **@4 = [t,f,f] = true :: wpM at ^[793]** (R_DRIVER first-visit seed — §10's R entry-contract
> step; @5 = [] after L consumption + C0KEEP netting). Together with inc 17's general route
> (@4 = true :: c₂₅.stk 5 at R_DRIVER), the cells(R)=T+1 seed count is connected end-to-end at
> instance level. General promotion |c₂₅.stk 5| = T still needs range closure + entry-census threading
> along the truncation orbit (rides B.2 / Gap R-2).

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