# Spec — A-section dual-fuel workstream (RUNW@1 + RFWD@6)

**Status:** owner-picked (2026-12-20) — weave order **2 → 4 → partial 1 → 3 → rest of 1**: this
spec runs FOURTH (after the transitions survey pins its entry/exit edges and the descent's non-A
legs bank the reusable machinery). Grounded against HEAD `e30582c` (post inc 5g).
**Update (2026-12-21, post arc):** item 2's OWNER FORK is DECIDED (post-8g): **(iii) sequencing
with (ii) target shape** — recorded in the descent spec §"The A-fork"; item 7 proceeds with an
explicit A-hypothesis slot and `walk_terminates` lands conditional on it. Item 1 (A-section δ survey)
DONE 2026-12-21 against HEAD `bb8a765` — see §"Survey findings". **Item 4 (RFWD-emptying pin) DONE
2026-12-21** — `wl_A_rfwd_empty` (+ the AW_A(87) step-fact pair and the two packaging helpers), landed
in `lean/WalkLedger.lean`. **Item-3 scoping DONE 2026-12-21** (§"Item 3 scoping"): grounded δ re-parse
+ twin-diff pin item 3's route — the compute loop + generic E-chain (61–78) twin-derive from L's landed
41–58 cluster, correcting the survey's "hand-crafted" call; items 3/5/6 remain. **A-3a (item-3 compute
loop 61–68) + A-3b (generic E-chain 69–78) + A-3c-i (CONST-materialization core 80–83) + AW_B(88) +
BF_A/BF_B(85–86) + ENTRY(79)/POST_S(89) LANDED 2026-12-21** — 46 step facts at WalkLedger.lean EOF, axiom-clean. A-3c grounding
corrected the "hand-crafted" call a third time (materialization core twins L's 37–40, +43 offset) and AW_B
a fourth (it twins the landed AW_A(87) drain-copy under a slot+label swap). **BF_A/BF_B are the first
GENUINELY hand-crafted landings** — BF_B(86) is push-only (twins the `wl_a_e4_step`/`e9_step` shape, `rfl`);
BF_A(85) pops RUNW@1 but pushes a *constant* `false`, adapting the AW_A drain template with the push value
swapped (no landed fact pops-and-pushes-a-constant). This completes the GENFUEL-build leg (AW → BF_B → BF_A).
SKEL_G dispatch(84) remains hand-crafted (region-A mode-bit dispatch machinery L lacks); ENTRY(79)/POST_S(89) landed. Region-A
mode-bit dispatch machinery L lacks (L's 60 SKELETON shares only SKEL_G's push-part, not its dispatch tail).
This workstream gates
9c's unconditional form
(the 62-label step-fact surface and the RFWD-emptying pin are prerequisites for discharging the
A-hypothesis).
**Update (2026-12-22, item-6 OPENED):** owner answered reproducibility record §8 — *"the arc's
shape stronger result"*: this spec's item 6 opens as its own arc because the nested dual-fuel WF
delivers a genuinely stronger structural result (the descent-order/measure shape of region A's
execution) that the closed 62-label dispatch construction does not expose. Item-7 assembly is
CLOSED at tag `item7-baseline` (capstone `cd34b92`, hA discharged by `wl_A_terminates_all`), so
item 6 here is **measure refinement, not termination re-proof**. **Correction:** SKEL_G(84) is no
longer deferred — inc 11d (`146cb1c`) landed `wl_a_skel_g_some_gen`/`none_gen` via the twin-diff
route (raw-tower RHS + hupd-rewrite, `rfl`), batch 4 (`d661c12`) covered the skel_g @10 case-split,
and inc 11e (`8d43415`) composed ENTRY(79)→SKEL_G(84)→cluster entry 92; the §"SKEL_G deferral"
section is superseded (kept as the probe-failure record). Full arc scope: §"Item-6 WF arc — opening
scope" at EOF.
**Design doc:** §7 ("Zero-width A degeneration stays separate; no contamination of general A
reasoning"), §4 component roles, §9.33.D numbering note authoritative.

## Goal

Region A's termination treatment: the two-slot fuel story (RUNW@1 + RFWD@6) as machine facts, with
A's own sub-region measure — WITHOUT contaminating the general `wlFuelSlot` map (`.A = none` by
design, :213: "dual source RUNW@1 + RFWD@6; A sub-region workstream (not 'no fuel')").

## Why this is on the critical path

Execution order (`WalkRegion.phase`): prelude 0 → L 1 → **A 2** → B 3 → rMat 4 → rDrain 5 → halt 6.
A sits between L and B; `wlWalkTerminates`'s per-step descent obligation covers A's steps too. The
unified stage map deliberately gives A `none` (:1006: "A is a separate workstream — dual fuel
source"). So the global assembly (descent spec, item 6) cannot close until A has either per-label
ties or a sanctioned region-level nested WF argument.

## Current state

**Landed:**

- `wlFuelSlot .A = none` by design + the R2 discipline comment (A's dual source accounted in its own
  workstream, never a single slot).
- Fuel-pop law grounding (WalkLedger header :65–67): RUNW consumed in A (^255→^679); WREV drain
  sequence pinned [f,t]→[f,f]→[t,f,f]→[]; **"the RFWD-emptying gap must be pinned"** — an explicit
  open grounding obligation.
- A δ code located: WalkPhase.lean:634+ ("A section (P3 regionATM 0-55 -> 61-116; CCReg-native
  verbatim)"); ENTRY pops one RUNW marker (:781); BF_A drains remaining RUNW → push false → GENFUEL
  (:840, "A_f portion"); AW_A drains RFWD → SCR (:854, "pass 1 of the orientation-restoring copy").
- Label-parity mirror: `src/label_parity.rs` pins A at 62 labels (even region — owner-descent count
  exactly at the ceil(n/2) threshold rule).

**Missing (re-grounded against HEAD `bb8a765`):** zero raw step facts for A's 62 labels *beyond the
AW_A(87) drain pair* (item 4 landed `wl_aw_a_some_gen`/`wl_aw_a_none_gen` + the RFWD-emptying pin); no A
measure component. **Correction:** entry/exit edges are NO LONGER unpinned — inc 6d/6e landed them after this
spec's `e30582c` grounding (`wl_L_exit_reaches_161`, `wl_cell_exit_reaches_161`,
`wl_mat_sel_exit_bdriver_gen`, `wl_mat_sel_gen_{mf,mt}_gen`; see §"Survey findings"). The A-ENTRY(79)
vs CONST_DRAIN_A(161) branch is resolved: 161 drains the L-selection residue → 79 pops one RUNW marker
and sets the mode bit.

## Survey findings (item 1 — DONE 2026-12-21, grounded against HEAD `bb8a765`)

δ read mechanically from WalkPhase.lean case patterns (`push`/`pop`/`goto`/`load`), slot names from the
ascribed projections (:1498–1527) — not from comments. All 62 A labels cased and inventoried; control
flow extracted as a goto graph.

### Label inventory (62 = 56 + 6)

- **A proper (61–116, 56 labels):** compute loop FUSED(61)↔RETAIN(62)↔COMPUTE(63) +
  FIN(64)/FIN_C(65)/RESTORE_C(66)/RESTORE_S(67)/NEWCTR(68); E-chain output emission E1–E10 (69–78);
  CONST materialization MF_A(80)/MF_B(81)/MT_A(82)/MT_B(83) + SKEL_G dispatch(84); GENFUEL build
  BF_A(85)/BF_B(86)/AW_A(87)/AW_B(88) + POST_S(89); special-cell CC chain (90–99) + E-chain variant
  (100–115); MAT_SEL(116).
- **CONST_DRAIN_A (161):** drain CONST@16 residue → A-ENTRY(79). ACC_DRAIN idiom; +4 steps |CONST|=3.
- **GEN chain (162–166):** generic-context CONST materialization bypassing SKEL_G dispatch —
  GEN_MF_A(162)/GEN_MF_B(163)/GEN_MT_A(164)/GEN_MT_B(165) + GEN_SKEL(166) → FUSED(61).

### Slot map (grounded; A-relevant slots)

| slot | name | A role |
|------|------|--------|
| @1 | runw | **RUNW fuel** — pop ENTRY(79), BF_A(85) |
| @6 | rfwd | **RFWD fuel** — pop AW_A(87) ONLY; `wpStk` leaves it [] at entry, loaded mid-walk by prelude repair |
| @10 | scr/mf | GENFUEL work-queue + mode bit — push 79/84/85/86/88, pop 84/89/116 |
| @11 | s | SCR intermediate (MF/AW/CC copy buffer) |
| @12 / @13 | pf / pt | CONST sources (special-cell materialization) |
| @14 / @16 / @17 | str / const / ctr | compute-loop operands (FUSED pops; NEWCTR/RESTORE drains) |
| @18 | o | output accumulator (all E-chain + GEN_SKEL pushes) |
| @19–@25 | h / sums / sumc / lenh / lens / rc / rs | compute intermediates |

### Fuel-flow trace (the dual-fuel story)

Region A **consumes both fuels; produces neither** — `wlFuelSlot .A = none` is correct.

- **RUNW@1** (entry value `replicate w.length false`, |w| markers): ENTRY(79) pops 1 marker → mode bit
  @10 (some ⇒ |w|≥1, special CONST=PF → MF_A; none ⇒ |w|=0, CONST=PT → MT_A). BF_A(85) drains the
  remaining |w|−1 markers during GENFUEL build (each → push false @10 = "A_f portion"). Total RUNW
  consumed in A = |w|.
- **RFWD@6** (entry value [], loaded mid-walk by WREV→RFWD repair): drained ONLY at AW_A(87) → SCR@11
  (pass 1 of the orientation-restoring copy), during GENFUEL build. This is the header's "RFWD-emptying
  gap" — item 4 pins the drain-to-empty behavior.

### Control-flow skeleton (per-cell loop)

Entry: L-DRIVER(59) → CONST_DRAIN_A(161) → A-ENTRY(79). The walk then runs a **per-cell loop**:
MAT_SEL(116) pops one GENFUEL@10 bit — `none` ⇒ exit to B-DRIVER(130); `some false` ⇒ GEN_MF_A(162),
`some true` ⇒ GEN_MT_A(164). The GEN chain materializes the cell's CONST and re-enters the generic core
via GEN_SKEL(166) → FUSED(61); the compute loop + E-chain emit output, returning toward MAT_SEL. The
GENFUEL build (POST_S 89 ⇒ AW_A/AW_B/BF_B/BF_A) consumes RFWD@6 + RUNW@1 to rebuild @10. Two exits to
B: MAT_SEL(116) none → 130, and POST_S(89) |w|=0 → 130.

### Entry/exit edges — LANDED (corrects the stale "Missing")

The transition survey (inc 6d/6e, post-dating this spec's `e30582c` grounding) pinned both:
- **Entry:** `wl_L_exit_reaches_161` (:5766, 4t), `wl_cell_exit_reaches_161` (:5822, 4u), inc 6e —
  L-driver exhaustion → CONST_DRAIN_A(161) → A-ENTRY(79); `regionOf 161 = .A`.
- **Exit:** `wl_mat_sel_exit_bdriver_gen` (:8300, 6d) — MAT_SEL(116) none → B-DRIVER(130);
  `wl_mat_sel_gen_mf_gen` / `wl_mat_sel_gen_mt_gen` (:8328 / :8314) — GEN-chain entries.

### Twin-derivation determination (decision input for item 3)

B has a **reduced** compute twin: FUSED_B(117)/COMPUTE_B(119) skip A's sym/FIN extension ("no sym"),
and B's E-chain is the shared tail (E6–E10 at 125–129, "shared with full cycle"). So:
- **E-chain output labels** (A 69–78 / 102–115 vs B 125–129): partial δ-structural overlap — candidate
  for twin-derivation from the landed B/L E-chain step facts, per cluster.
- **Compute loop** (FUSED/RETAIN/COMPUTE/FIN/RESTORE/NEWCTR): A's full-sym variant (dual-sum COMPUTE +
  FIN/FIN_C) is **A-specific** — hand-crafted shaped families (inc 5f/5g precedent), not a B twin.
- **CONST materialization + GENFUEL build + GEN chain**: A-specific (region-A PF/PT alternation, the
  correction-#8 generic bypass). Hand-crafted.

Net: expect ~1/3 of the 62-label surface (E-chain) to ride twins; ~2/3 hand-crafted — at the upper end
of the spec's "add ~2 increments if fully hand-crafted" risk band. The measure target (decided A-fork,
descent spec §"The A-fork") is a region-level nested WF over (|RUNW@1|, |RFWD@6|) composed at the
region boundary to fill `wlATerminates` / the hA slot — this survey's fuel trace + control-flow skeleton
are exactly what that fix must cover.

## Item 3 scoping — derivation routes (grounded against HEAD `a870a4f`, 2026-12-21)

Mechanical δ re-parse of all 62 A labels (WalkPhase.lean :634–1154) + structural twin-diff against the
landed **L compute cluster** (labels 41–58, WalkPhase.lean :483+; facts `wl_compute_step` :1909,
`wl_retain_step` :1962, `wl_fused_*`/`wl_fin_*`/`wl_restore_*`/`wl_newctr_*`/`wl_e*_step_tie` in
WalkLedger.lean). **Scope correction to the item-1 survey:** the survey checked only B as a twin source
and called A's compute loop "hand-crafted"; but L carries the FULL-SYM compute cluster at 41–58 (dual-sum
`faSumO`/`faCarryO` COMPUTE + FIN/FIN_C), δ-structurally identical to A's 61–78 modulo label tokens.

### Twin-diff result (A 61+k vs L 41+k, k = 0..17)

15/18 exact on push/pop/goto-slot structure; the three flagged rows resolve as:
- **k=0 FUSED (41≅61):** identical — pop @17/@16/@14 → allNone branch (initial diff artifact).
- **k=5 RESTORE_C (46 vs 66):** ONE intentional divergence — L pushes CONST@16 on the some-branch; A
  DISCARDS (no push). δ comment (WalkPhase.lean :679–688) documents why: region A re-materializes CONST
  per cell via MAT_SEL, so a persisting RESTORE_C push would dual-push onto MT_B and double CONST width
  (pass-1 round-3 defect). Twin-derive with the @16 push dropped.
- **k=17 E10 exit (58 vs 78):** benign — internal structure identical; exit target differs (L → DRIVER
  59, A → MAT_SEL 116). Region-specific goto only.

### Per-cluster derivation routes

| cluster | labels | route | twin source / note |
|---|---|---|---|
| compute loop | 61–68 | **twin** (L 41–48) | `wl_compute_step`/`wl_retain_step`/`wl_fused_*`/`wl_fin_*`/`wl_restore_*`/`wl_newctr_*`; RESTORE_C(66) drops the @16 push |
| generic E-chain | 69–78 | **twin** (L 49–58) | `wl_e*_step_tie`; exit 78 → MAT_SEL 116 |
| A-ENTRY + CONST materialization | 79–84 | hand-crafted | RUNW@1 pop → mode @10; PF/PT @12/@13 → @11 → CONST@16; SKEL_G dispatch |
| GENFUEL build | 85–89 | hand-crafted | RUNW drain (BF) + RFWD→@10 move (AW/POST_S); **AW_A(87) LANDED (item 4)** |
| CC chain special-cell | 90–99 | partial twin + hand | mirrors compute loop 92–98 w/ @5/@15 entry-exit; needs per-label δ audit (possible RESTORE_C skip) |
| special-cell E-chain | 100–115 | partial twin + hand | mirrors generic E-chain + @8/@9 accumulator interaction |
| MAT_SEL | 116 | hand-crafted raw fact | exit edges LANDED (inc 6d: `wl_mat_sel_exit_bdriver_gen`, `wl_mat_sel_gen_{mf,mt}_gen`) |
| CONST_DRAIN_A | 161 | hand-crafted drain | ACC_DRAIN idiom CONST@16 → A-ENTRY 79 |
| GEN chain | 162–166 | **internal-A twin** | 162–165 ≅ 80–83 (CONST materialization), exit retargeted via GEN_SKEL(166)→FUSED 61 |

Net: ~18 labels twin-derive from L (compute + E-chain), ~5 ride internal-A twins (GEN chain), 1 landed
(AW_A 87), ~38 hand-crafted — vs the survey's "~2/3 hand-crafted, compute loop hand-crafted." The
compute-loop correction is the material change.

### Proposed increment sequencing (owner-steerable)

- **A-3a** compute-loop twin battery (61–68): twin-derive from L 41–48, hand-adjust RESTORE_C. Establishes A's compute shaped families. ✅ **DONE 2026-12-21:** 14 raw step facts landed at WalkLedger.lean EOF (`wl_a_fused_allnone`/`wl_a_fused_some`, `wl_a_retain_step`, `wl_a_compute_step`, `wl_a_fin_true`/`false`, `wl_a_fin_c_true`/`false`, `wl_a_restore_c_some`/`none`, `wl_a_restore_s_some`/`none`, `wl_a_newctr_some`/`none`). 13 are pure Fin-168 label-token swaps of L's 41–48 (shaped defs reused as-is, rDrain precedent :6839); the one hand-crafted divergence is `wl_a_restore_c_some` — region A discards the popped Rc head (single-slot @24 update, no CONST@16 push). Probe green first elaboration, all 14 axiom-clean `[propext, Classical.choice, Quot.sound]`. FUSED sub-combination battery + RETAIN non-lockstep cases deferred.
- **A-3b** generic E-chain twin battery (69–78): twin-derive from L 49–58, exit retargeted to MAT_SEL. ✅ **DONE 2026-12-21:** 14 raw step facts landed at WalkLedger.lean EOF (`wl_a_e1_step` … `wl_a_e10_none`). All 14 are pure token-swaps of L's E-chain facts under a uniform +20 label offset (49→69 … 58→78); shaped defs (`wlE3Stk`/`wlE5Stk`/`wlE8Stk`/`wlE10Stk`) + `wl_update3_same_slot` reused as-is. The one divergence — E10's exhaustion exit — is a label retarget (L 58→DRIVER(59) becomes A 78→MAT_SEL(116), δ WalkPhase.lean:776), not a proof restructuring. Probe green first elaboration; all 14 axiom-clean `[propext, Classical.choice, Quot.sound]`.
- **A-3c** CONST materialization + GENFUEL build (79–89, minus landed 87). Split by grounding: **A-3c-i** (materialization core 80–83) is a **+43-offset twin of L's 37–40** — third correction to the survey's "hand-crafted" call; ✅ **DONE 2026-12-21:** 8 `_gen` facts landed (`wl_a_mf_a/b_some/none_gen`, `wl_a_mt_a/b_some/none_gen`), hypothesis-parameterized so no shaped defs needed, with the two dual-push exhaustion exits retargeted (L→CTR_SEED(159) becomes A→SKEL_G(84)). **AW_B(88)** — fourth correction, ✅ **DONE 2026-12-21:** `wl_aw_b_some_gen`/`wl_aw_b_none_gen` twin the landed AW_A(87) drain-copy (`wl_aw_a_some_gen`/`wl_aw_a_none_gen`) under a simultaneous slot-swap (RFWD@6→SCR@11 becomes SCR@11→GENFUEL@10) + label-swap (self-loop 87→88, exit 88→86); completes the GENFUEL-build orientation pair with item-4's AW_A. **BF_A/BF_B(85–86)** — first *genuinely* hand-crafted landings (no token-swap twin), ✅ **DONE 2026-12-21:** `wl_bf_b_step` (push-only machine-constant `true`→GENFUEL@10, the x₀[|w|]=true cell; twins the landed `wl_a_e4_step`/`wl_a_e9_step` push-only shape — register `v` unchanged, proof `rfl`) + `wl_bf_a_some_gen`/`wl_bf_a_none_gen` (pop RUNW@1 but push a *constant* `false`, discarding the popped head into reg.1 — adapts the `wl_aw_a_*_gen` drain template with the push value swapped from popped `b` to constant `false`; exhaustion → MAT_SEL 116). Completes the GENFUEL-build leg (AW → BF_B → BF_A; pushes prepend so the last push lands at GENFUEL's head). **A-3c-ii remainder:** ENTRY(79) + POST_S(89) ✅ **DONE 2026-12-21** (5 facts: `wl_entry_some/none_gen`, `wl_post_s_true/false/none_gen` — pop + constant-push + branch-to-two-targets template); SKEL_G dispatch(84) ⏸️ **DEFERRED** (see §"SKEL_G deferral" below).
- **A-3d** CC chain + special-cell E-chain (90–115): partial twins + accumulator/entry-exit; largest chunk, δ audit first. ✅ **DONE 2026-12-21:** δ audit confirmed six of seven special-cell compute-loop labels (92, 94–98) are mechanical +31/+30 offset twins of A-3a (61–68); RETAIN_S(93) is a hand-crafted *simplification* (single stride branch, no Rc push). CC_A/CC_B(90–91) are drain-copy/dual-push twins of AW_A/MF_B. SV pass (99–101) hand-crafted. SE chain (102–115) decomposes into three recurring patterns: triple-push (≡E1/E2), drain-copy→O@18 (≡AW_A/CC_A with dest swap), single-push true@18 (≡BF_B with slot swap). **A-3d-i** ✅ 11 special-cell compute-loop twins. **A-3d-ii-a** ✅ 4 CC chain facts. **A-3d-iii** ✅ 20 SE-chain facts (triple-push ×5 via wl_update3_same_slot, drain-copy ×12, single-push ×3). **A-3d-i-b** ✅ 2 RETAIN_S(93) facts (bare rfl). **A-3d-iv** ✅ 5 SV-pass facts (FUSED_SV double-pop, COMPUTE_SV push+load, FIN_SV carry branch). Total: 42 step facts, all axiom-clean.
- **A-3e** MAT_SEL raw fact + CONST_DRAIN_A + GEN chain (116, 161–166): GEN chain rides A-3c's families. ✅ **DONE 2026-12-21:** 14 facts landed — MAT_SEL(116) ×3 (pop+double-branch, none→DRIVER 130 / true→164 / false→162), CONST_DRAIN_A(161) ×2 (ACC_DRAIN pure drain, none→ENTRY 79), GEN_MF_A/B(162–163) ×4 + GEN_MT_A/B(164–165) ×4 (label retargets of MF/MT 80–83, exits to GEN_SKEL 166), GEN_SKEL(166) ×1 (triple-push [f,t,f]→O@18 constants via wl_update3_same_slot, goto FUSED 61). All axiom-clean, build green first attempt.

## Work items

1. **Survey first (mandatory, per the increment-scoping discipline) ✅ DONE 2026-12-21:** A-section δ
   inventory — all 62 labels, slot-usage map, fuel-flow trace, region entry/exit edges, twin-derivation
   determination. Recorded in §"Survey findings" below.
2. **Dual-fuel measure decision — OWNER FORK.** Options:
   - **(i) Sequential phases**: RUNW phase then RFWD phase; one lex component over (|RUNW@1|,
     |RFWD@6|) with a phase bit. Simplest; requires the survey to confirm the phases are strictly
     sequential.
   - **(ii) Two nested WF arguments**: each slot's depletion gets its own well-founded treatment,
     composed at the boundary (mirrors the compute-loop nesting precedent). More machinery, no
     sequencing assumption.
   - **(iii) Extend `WlCellMeasure`** with an A-specific constructor riding the third component.
     Keeps μ a flat triple; touches the gated general-lex assembly.
   Per the termination-measure-lex discipline ("design-doc internal contradictions are owner
   decisions"), this fork gets surfaced, not guessed. `wlFuelSlot .A = none` stays regardless.

   **OWNER DECISION 2026-12-21: Option (i) — sequential phases.** Hard gate verified PASS before
   commitment. Feasibility evidence (transition-graph census, WalkPhase.lean δ source):

   **Measure formalization LANDED 2026-12-21 (inc A-4a, commit db8814d):**
   - `WlAFuelPhase` inductive + reverse-indexed rank (preFuel=4 > rfwdDrain=3 > intermediate=2 > runwDrain=1 > postFuel=0)
   - `wlAFuelPhaseOfLabel`: label→phase map (87→rfwdDrain, 85→runwDrain, 88/86→intermediate)
   - `wlAFuelRemaining`: phase-dependent slot read (@6 RFWD / @1 RUNW; `none` outside drain phases)
   - `wlADualFuelMeasure`: combined `(phaseRank, fuelRemaining?)` pair for lex descent
   - Per-loop descent ties: `wl_a_rfwd_drain_descent` (AW_A cons → |RFWD@6|−1),
     `wl_a_runw_drain_descent` (BF_A cons → |RUNW@1|−1)
   - Phase transition WF: `wl_a_phase_transition_wf` (rank ordering rfwd > intermediate > runw)
   - Zero-width guardrail preserved: `wlFuelSlot .A = none` untouched; A measure is a separate component
   - All axiom-clean `[propext, Classical.choice]` subset of baseline

   **Item 6 integration prerequisites LANDED 2026-12-21 (inc A-4b/c/d/e):**
   - A-4b (`fcacf1c`): RUNW drain termination — `wl_A_runw_empty_aux` / `wl_A_runw_empty`
     (BF_A 85 → MAT_SEL 116, slot 1 = []; packaged wrappers `wl_bf_a_drain_step_gen` / `wl_bf_a_exhaust_gen`)
   - A-4c (`d74f7c8`): SCR drain termination — `wl_A_scr_empty_aux` / `wl_A_scr_empty`
     (AW_B 88 → BF_B 86, slot 11 = []; packaged wrappers `wl_aw_b_drain_step_gen` / `wl_aw_b_exhaust_gen`)
   - A-4d (`2a4ed0f`): A-region drain pipeline exit — `wl_A_drain_pipeline_exit`
     (AW_A 87 →k₁→ AW_B 88 →k₂→ BF_B 86 →₁→ BF_A 85 →k₄→ MAT_SEL 116; composed via wl_orbit_add)
   - A-4e (`4344644`): **A-region exit theorem** — `wl_A_region_exit`
     Disjunctive form from POST_S(89): zero-width branch (true/[] → DRIVER 130) ∨
     dual-fuel branch (false → AW_A 87 → drain pipeline → MAT_SEL 116).
     This is the OWNER descent obligation consumed by global walk_terminates assembly.
   - Full A-region drain pipeline: AW_A(87)[RFWD@6] → AW_B(88)[SCR@11] → BF_B(86)[push true] → BF_A(85)[RUNW@1] → MAT_SEL(116)
   - All axiom-clean `[propext, Classical.choice, Quot.sound]` baseline; no new assumptions

   - **RUNW@1**: zero push sites in the entire δ; popped only at ENTRY(79) (single mode-determination
     pop) and BF_A(85) (drain loop). Monotonically decreasing; never replenished.
   - **RFWD@6**: one push site — repair label 26 (WREV@4 → RFWD@6), strictly inside the P1 pipeline
     (labels 24–28), which is forward-only and unreachable from any label ≥ 60. One pop site — AW_A(87)
     drain loop. Replenishment after depletion is structurally impossible.
   - **Consumption order within region A**: ENTRY(79) pops 1 RUNW marker → materialization + special cell
     → POST_S(89) → AW_A(87) drains RFWD@6 to empty → AW_B(88) → BF_B(86) → BF_A(85) drains remaining
     RUNW@1 → MAT_SEL(116). RFWD depletion strictly precedes RUNW drain; phases are sequential, not
     interleaved.
   - **Generic cell loop is closed**: MAT_SEL(116) → GEN_MF/MT(162–165) → GEN_SKEL(166) → FUSED(61) →
     E-chain(69–78) → E10 exhaustion → MAT_SEL(116). No backward edge to labels < 60; no path back to
     repair(26) or any fuel-replenishment site.
   - **No phase-cycle counterexample exists.** Neither fuel can be replenished after its depletion phase
     begins. Option (i)'s sequencing assumption is validated by the transition graph, not assumed.

   **Design caveat for measure formalization:** ENTRY(79) pops one RUNW marker *before* the RFWD phase.
   The lex measure must account for this pre-phase consumption — either as a "phase 0" with its own
   descent, or by folding it into the initial condition of the RUNW counter. This is a design detail,
   not a feasibility blocker.

   **Zero-width interaction (Item 5 Invariant 2):** For |w|=0, POST_S(89) routes mode=true → DRIVER(130)
   *before* AW_A/BF_A — neither fuel slot is ever touched. The dual-fuel measure is structurally
   unreachable for the zero-width case; the descent theorem carries |w|≥1 as an explicit hypothesis.
3. **Raw step facts for A labels** (62 — the largest label surface in the walk). Scoping DONE
   2026-12-21 (§"Item 3 scoping"): route pinned by mechanical twin-diff, not assumption — compute loop
   + generic E-chain (61–78) twin-derive from L's 41–58 (one intentional RESTORE_C divergence); GEN
   chain rides an internal-A twin of CONST materialization; ~38 labels remain hand-crafted. Increment
   sequencing proposed there (owner-steerable). ✅ **ALL INCREMENTS LANDED 2026-12-21** — A-3a (14) +
   A-3b (14) + A-3c-i (8) + AW_A item-4 (2+helpers) + AW_B (2) + BF_A/B (3) + ENTRY/POST_S (5) +
   A-3d-i (11) + A-3d-ii-a CC (4) + A-3d-iii SE (20) + A-3d-i-b RETAIN_S (2) + A-3d-iv SV (5) +
   A-3e MAT_SEL/CONST_DRAIN/GEN (14) = **104 step facts**, 61/62 labels covered. SKEL_G(84) ⏸️ deferred
   (see §"SKEL_G deferral") — **superseded 2026-12-22:** landed in inc 11d (`146cb1c`), twin-diff route;
   entry path fully composed (inc 11e `8d43415`). All axiom-clean `[propext, Classical.choice, Quot.sound]`.
4. **RFWD-emptying gap pin** (the header's explicit obligation) ✅ **DONE 2026-12-21:** `wl_A_rfwd_empty`
   proves that from any AW_A(87) config, some orbit reaches AW_B(88) with RFWD@6 = `[]` — existence-only
   (AC-5d), no step-count bound. Mechanism: the AW_A(87) δ is a one-step-per-marker drain loop (pop RFWD@6
   → push SCR@11, self-loop; exhaustion → AW_B 88), so plain structural induction on the RFWD list mirrors
   `wl_L_fuel_iterate_aux`. Two new step facts (`wl_aw_a_some_gen` / `wl_aw_a_none_gen`, two-slot towers
   mirroring `wl_repair_some_gen`/`wl_repair_none_gen`) plus **packaging helpers** (`wl_aw_a_drain_step_gen`
   / `wl_aw_a_exhaust_gen`) that prove the per-step slot facts at a PLAIN `Fin 27 → List Bool` stack — the
   `wl_ldriver_visit_consume_gen` lesson: `rcases` on a Cfg leaves the stack at the dependent `(k : K) →
   List (Γ k)` type, where `Function.update` read-backs unfold into cast-laden dite reductions simp/`dif`
   cannot reduce, so the induction consumes packaged facts via `obtain` instead of reading back on the
   dependent stack. Orbit composition via `wl_orbit_add` + type-directed `Eq.trans` (no rw on the step
   equation — the Λ/Fin 168 boundary). Axiom-clean `[propext, Classical.choice, Quot.sound]`.
5. **Zero-width degeneration separation** (§7): ✅ **CONTRACT DEFINED 2026-12-21.** Three invariants,
   each grounded in existing machinery (no new proof obligations; structural evidence from δ + landed facts):

   **Invariant 1 — Structural separation.** The mode bit at GENFUEL@10 head (set by ENTRY(79)'s RUNW@1
   pop) is the structural discriminator: `none` → mode=true → PT materialization path (MT_A 82);
   `some b` → mode=false → PF materialization path (MF_A 80). The two paths use disjoint materialization
   chains (MF vs MT) and disjoint CONST sources (PF@12 vs PT@13).
   *Evidence:* δ WalkPhase.lean:780–788 (ENTRY branch); landed `wl_entry_some_gen`/`wl_entry_none_gen`;
   StreamModel `sm_full_dw0_encoder` (native_decide pin, |w|=0 → special cell alone, sym=x₀[0]=true).

   **Invariant 2 — Measure separation.** The dual-fuel descent argument (Item 2 sequential phases) is
   structurally unreachable for |w|=0: POST_S(89) routes mode=true → DRIVER(130) *before* AW_A(87)/BF_A(85),
   so neither RUNW@1 nor RFWD@6 is ever drained in the zero-width case. The general measure map excludes
   A's dual source entirely (`wlFuelSlot .A = none`, WalkLedger.lean:213) — no single-slot descent theorem
   can accidentally capture A's fuel. The positive-width descent carries |w|≥1 as an implicit precondition,
   discharged by the mode-bit branch at ENTRY/POST_S.
   *Evidence:* δ WalkPhase.lean:871–877 (POST_S true→130, false→87); landed `wl_post_s_true`/`wl_post_s_false`;
   `wlFuelSlot` definition + comment "zero-width guardrail" (WalkLedger.lean:200–201, 2942–2943).

   **Invariant 3 — Semantic separation.** |w|=0 does not silently inherit ordinary OWNER behavior: it takes
   the PT path (MT_A/MT_B materialization), exits region A after the special cell alone (POST_S → DRIVER 130),
   and never enters the GENFUEL-build chain (AW_A → AW_B → BF_B → BF_A) or the generic-cell dispatch loop
   (MAT_SEL → GEN_MF/MT → GEN_SKEL → FUSED). The StreamModel D-w0 note confirms this is a boundary instance
   of the unified `smGenA` formula (range(1) = special cell), not a separate model branch — but on the machine
   side the semantic path is distinct (PT not PF, no generic cells, no dual-fuel consumption).
   *Evidence:* StreamModel.lean:39–48 (D-w0 note); δ structure (ENTRY→82 vs 80; POST_S→130 vs 87);
   landed step facts for MT_A/MT_B (`wl_a_mt_a_some_gen` etc.) confirming the PT path is fully covered
   independently of the PF path.

   **Integration obligation (Item 6):** A's dual-fuel descent theorem must carry |w|≥1 as an explicit
   hypothesis (or equivalently, mode=false as a precondition). The |w|=0 case is a separate statement
   discharged by Invariant 2's structural unreachability — no new proof needed, only the hypothesis
   discipline at the integration boundary.
6. **Integration with the descent spec**: route A labels in the global dispatch to whatever item 2
   decides (per-label ties or nested argument).

## Risks / open questions

- **Largest raw-fact surface** (62 labels vs B's 15, rDrain's 22, rMat's 5) — estimate assumes the
  survey finds reusable structure; if A is fully hand-crafted, add ~2 increments.
- **Dual fuel breaks the single-slot abstraction**: any measure extension is an owner decision with
  downstream effects on the gated WlCellMeasure lex assembly (descent spec item 6).
- **W-decomposition interaction**: fuel = 2T+n vs W = 2T+n+1 (O-4) and A_true-is-progress-not-fuel
  (§7) — the B.4 ledger bound later sums per-region bounds; A's dual source must not leak into that
  accounting as a single slot.
- **Entry/exit edges depend on the transition spec's survey** (correction cluster flow); coordinate
  so the two specs don't duplicate the δ reading of 159–167.

## SKEL_G(84) deferral — technical hypothesis for next investigation

**SUPERSEDED 2026-12-22:** resolved by inc 11d (`146cb1c`) via the twin-diff route (state RHS as δ's
raw tower + hupd-rewrite so δ reduces, `rfl` — the `wl_a_mt_a_some_gen`/`wl_a_se5_none_gen`
skeleton), not by any of the seven probe strategies below. Kept as the probe-failure record.

**Status (historical):** ⏸️ DEFERRED after seven failed probe strategies (v1–v7, 2026-12-21). The label is genuinely
hand-crafted (region-A mode-bit dispatch machinery L lacks), but the failure pattern revealed a structural
obstacle beyond "find the right shaped definition."

**What we learned:** SKEL_G's δ combines e6-style triple-push [f,t,f]→O@18 with a mode-dispatch tail
(pop@10 + branch). The triple-push values contain reads from intermediate update states:
`Function.update S 10 []` appears *inside* the pushed values, not merely as part of the outer stack structure.

Seven strategies tested (all fail):
- v1: bare `rfl` → fails (nested pop wrapper prevents reduction)
- v2: hupd+Eq.trans → untested (superseded by v3)
- v3: type ascription + neq-helper → elaboration errors (congrArg lambda can't infer Cfg type)
- v4: two-parameter shaped def → rfl fails (δ reads through `update S 10 []` which doesn't match shaped branches)
- v5: lambda-based single-slot shaped def → test harness broken (missing Inhabited, simp misuse)
- v6: E-chain pattern adaptation → same structural mismatch as v4
- v7: E-chain with explicit type ascription → rfl still fails (shaped def doesn't reduce through δ)

**Root cause hypothesis:** The proof isn't necessarily missing a rewrite. Its chosen abstraction boundary
may be wrong. Unlike `wlE3Stk` (which works because its input already has the post-pop shape baked in),
SKEL_G requires reasoning about the computational history that produced the intermediate states, not just
matching the final syntactic shape.

**Recommended direction for next investigation:** The missing abstraction may be an **intermediate-state
evaluator** rather than another shaped-stack definition. Instead of trying to make the entire δ expression
reduce into a matching shaped definition, consider decomposing the proof:

1. Establish the intermediate states produced by each update.
2. Prove the relevant reads against those states.
3. Normalize the triple-push values independently.
4. Reassemble the outer stack equality.

This changes the proof boundary from matching the final syntactic shape to reasoning about the computational
history that produced it. Not claiming this solves SKEL_G — it gives the next investigation a different
direction rather than an eighth variation of v4/v6/v7.

**Accounting:** 5 new proven facts (ENTRY + POST_S), 7 unsuccessful proof strategies, 1 unresolved structural
obligation. Zero reason to compromise the axiom-clean baseline. The objective is not to make SKEL_G surrender;
it's to discover whether SKEL_G is an isolated exception or evidence that the current proof machinery needs
another layer. A-3d (CC chain + special-cell E-chain) may encounter another transition with the same
intermediate-state behavior, which could reveal a reusable proof abstraction.

## Size

**Large — 6–10 increments.** The highest-effort pick; also the one with a genuine owner fork inside
it (item 2). Best chosen if A-coverage is wanted as its own durable workstream rather than folded
into the descent assembly's sequencing decision.

## Standing constraints

Zero-sorry policy; U-7 evidence gates; AC-5d; design doc §9 same-pass updates; `feat(M3′c-1): B.2
inc N — …` commits via `-F` msgfile; probe-first; axiom-clean; `lake build WalkLedger` gate.

## Item-6 WF arc — opening scope (2026-12-22, owner decision)

**Owner answer to reproducibility record §8** (`walkledger-item7-reproducibility.md`): item-6 opens
as its own arc because the nested dual-fuel WF delivers a **stronger structural result about the
shape of region A's descent arc** — the well-founded measure structure of A's execution as an exposed
object. Dispatch proves *that* every A label terminates (62 case analyses + orbit composition); the
WF arc proves *how* the walk descends through A — the descent order itself, which is B.4
ledger-bound substrate. Termination is CLOSED (item-7 baseline, tag `item7-baseline`); this arc is
measure refinement, not re-proof.

### Target shape (proposed — owner-steerable)

Region-A well-founded descent assembly: from any region-A entry config (carrying the |w|≥1 /
mode=false hypothesis discipline of §"Integration obligation" above), some orbit exits region A
(to B-entry DRIVER(130) or HALTED), proved by `WellFounded.fix` over the nested structure — NOT by
62-way case dispatch. The headline exposes the descent order as an object with four decrease legs:

1. phase-rank descent across dual-fuel phases (preFuel → rfwdDrain → intermediate → runwDrain → postFuel);
2. fuel-remaining decrease within drain phases (RFWD@6, then RUNW@1);
3. |GENFUEL@10| decrease per cell cycle at MAT_SEL(116);
4. `wlDepletionL` decrease within each FUSED compute loop.

Per §5.1 + skill ref `termination-measure-lex.md`: composition of per-region WF fixes at region
boundaries through orbit glue is the sanctioned route; NO global flat cross-mode order on the
mode-tagged `WlCellMeasure` (gated, and the settled ruling forbids defining one).

### Landed machinery inventory (re-derived against HEAD `d00b5f4`, post-capstone)

| Leg | Declarations | Inc / commit | WalkLedger.lean |
|---|---|---|---|
| Dual-fuel measure | `WlAFuelPhase` + rank, `wlAFuelPhaseOfLabel`, `wlAFuelRemaining`, `wlADualFuelMeasure` | A-4a `db8814d` | :21904–21947 |
| Drain descent ties | `wl_a_rfwd_drain_descent`, `wl_a_runw_drain_descent`, `wl_a_phase_transition_wf` | A-4a `db8814d` | :21990–22009 |
| RFWD emptying | `wl_A_rfwd_empty` (+aux) | item 4 | :20080 |
| RUNW drain term. | `wl_A_runw_empty` (+aux, wrappers) | A-4b `fcacf1c` | :22104 |
| SCR drain term. | `wl_A_scr_empty` (+aux, wrappers) | A-4c `d74f7c8` | :22192 |
| Drain pipeline exit | `wl_A_drain_pipeline_exit` (87→88→86→85→116) | A-4d `2a4ed0f` | :22218 |
| Region exit (disj.) | `wl_A_region_exit` (POST_S 89 → 130 ∨ drain pipeline) | A-4e `4344644` (+recovery `ac68ab9`) | :22286 |
| GEN-A compute loop | `wl_a_fused_step_cases`, `wl_a_retain_routes_compute`, `wl_a_compute_routes_fused`, `wl_a_fused_reaches_fin` (strong-induction exit) | G1-3b-i (:23219 banner) | :23426–23760 |
| Cell cycle | `wl_A_cycle_body_reaches_mat_sel` (61→116), `wl_A_cycle_iteration` (116, @10 induction → 130) | inc 11c `d15130b` | :27495–27517 |
| SKEL_G dispatch | `wl_a_skel_g_some_gen` / `none_gen` | inc 11d `146cb1c` | :27574–27610 |
| Entry composition | ENTRY(79)→SKEL_G(84)→cluster entry 92 | inc 11e `8d43415` | — |
| Dispatch layer (item-7, CLOSED) | 61× `wl_A_term_N` + `wl_A_post_89_terminates` + `wl_A_terminates_all` | batches 1–8 `663050f`…`8ce7614` | :29745, :30668 |

### Named gaps

- **G1 — no per-step descent dispatch for A.** The WF-fix body needs a "every step exits region A or
  descends the nested measure" tie family (the `wl_chain_step_descent` analog). None exists: the drain
  ties are measure-level, the GEN-A depletion facts live inside existence lemmas, and the G1-3b-i
  comment records that region A has no `_step_tie` conjunctions. The dispatch layer's route lemmas are
  orbit-existence shaped, not descent-conjunction shaped.
- **G2 — the nested measure/order object is undefined.** How (phaseRank, fuelRemaining?) composes with
  |GENFUEL@10| and `wlDepletionL` across phase boundaries. The composition-at-boundaries route needs an
  explicit carrier (nested inductive or sum-typed); per §5.1 no flat `Prod.Lex` over mode-tagged
  components. Scratch-probe validation first (three cheap probes per `termination-measure-lex.md`:
  WF synthesis, fix elaboration, whether any per-label dispatch is needed at all).
- **G3 — existence-form pieces are not WF-fix legs.** `wl_A_cycle_iteration`, `wl_A_drain_pipeline_exit`,
  `wl_a_fused_reaches_fin` carry the right invariants (@10 carried/consumed, pos-2 cleared/carried, slot
  reads) but conclude reachability, not descent conjunctions; the fix body needs them repackaged (or
  re-derived) with measure-decrease conjuncts.
- **G4 — hypothesis discipline at the boundary.** The |w|≥1 / mode=false precondition (§"Integration
  obligation") must be carried explicitly by the headline; the |w|=0 case stays discharged by
  Invariant 2's structural unreachability — no new proof, only hypothesis threading.

### Scope boundary

Prelude loops (QLOOP/PSV) are OUT of this arc — descent-spec flag (b) / D-track territory. The arc's
domain is the 62 A-region labels {61..116} ∪ {161..166}; entry CONST_DRAIN_A(161), exit
DRIVER(130)/HALTED.

### Increment plan (owner-steerable; numbering provisional)

- **12a — measure/order foundation probe. ✅ DONE (2026-12-22).** Nested inductive carrier chosen over
  flat `Prod.Lex` and sum-typed flattening. Negative control: flat `Prod.Lex` cannot express the required
  ordering over the mode-tagged component; the nested inductive supplies the missing ordering structure
  (structural, not cosmetic). Three findings preserved into 12b: (i) structural hierarchy of the carrier,
  (ii) the F5 boundary below, (iii) the 62-label dispatch tower is execution/orbit machinery and NOT the
  termination carrier. No lib changes at probe stage.
- **12b — per-step descent tie family for A (G1/G3). ✅ LANDED (2026-12-22).** ~5 scope-level constructors
  (NOT the 62-label tower); one landed-orbit tie theorem per relation edge, each of the form actual
  transition → configuration-determined scope assignment → descent witness. Pipeline fuel read via
  `.getD 0` (F5 discipline). Landed into `WalkLedger.lean` (+1199 lines: Carrier v2 + tie family + §8 axiom
  audit); compiles clean, zero `sorryAx`, deps within `[propext, Classical.choice, Quot.sound]`. Record
  below (§"12a/12b landed record").
- **12c — WF fix assembly (G2/G4). 🔶 IN PROGRESS — foundation + postS + pipeline fix bodies LANDED (2026-12-23).** The fix-body
  infrastructure is landed and verified sorry-free: C predicate `wlAScopeTerminates`, orbit glue
  (`wlATerminates_of_step`/`_of_orbit`), region-B anchor `wl_regionOf_130`, and the terminal scope
  `wlAScopeTerminates_exited` (the `wlAScopeOf` label-extraction blocker discharged via if-chain peel + aesop).
  **First non-terminal fix body landed:** `.postS` (`wlAScopeOf_postS_label` inversion +
  `wlAScopeTerminates_postS`, commit `35a80ce`) — validates the full pattern end-to-end (scope inversion →
  band-pin → tie riding via explicit `cfg` → in-body carry-threading O-3 → IH + orbit glue), sorry-free.
  **Second non-terminal scope landed:** `.pipeline` (`4fb108f`) — all four `WlAPipePos` positions
  (rfwd/mid86/mid88/runw) + dispatcher `wlAScopeTerminates_pipeline`, sorry-free. Two-layer inversion
  (wlAScopeOf → pipeline branch → wlAPipePosOf), fuel band-pins via the landed rfl-level examples, runw's
  else-branch needing the band guard + omega, drain/exhaust fuel-descent witnesses.
  **Third non-terminal scope landed:** `.corridor` (`8c2f501`) — 33-label O-2 dispatch onto the
  item-7 baseline `wl_A_term_*` legs (style deviation flagged in-docstring for owner review: the
  ties drop the `var.2.1 = none` conjunct, so the body rides the census-guarded term legs directly;
  `_ih` binder kept for assembly-signature uniformity). Build green, axioms baseline-clean, census
  guard OK 62/62 (item-7 baseline untouched).
  **Fourth non-terminal scope + assembly landed:** `.cycle` (`4899a14`) — 24-label O-2 dispatch
  (116 ∪ 61–78 ∪ 162–166) onto the same term-leg route (style note in docstring); then
  `wlAScopeTerminates_wf` (`d43a0e2`) — the `WellFounded.fix` assembly over `wlAScopeStep_wf`:
  every scope of the carrier terminates, descent order exposed as well-founded recursion.
  **item-6 arc complete.** REMAINING on the arc: B.4 ledger bound (measure refinement riding
  the assembly's descent-order exposure). Verification gates for any further increment: olean
  import check + census guard re-run (`check_item7_census.py` must stay green — item-7 baseline
  untouched). Handoff obligations O-1/O-2/O-3 below. Record in §"12c foundation landed record".

### 12a/12b landed record (2026-12-22)

**What landed.** Carrier v2 + the per-constructor tie family, appended to `WalkLedger.lean` as the item-6
descent arc's foundation layer. The carrier is a nested inductive over ~5 scope-level positions with
hypothesis-carrying constructors (`WlAScopeStep`), so illegal transitions are unprovable (12a discipline).
Scope assignment `wlAScopeOf` is a pure configuration-determined definition — no proof-directed selection
anywhere. The tie family discharges G1/G3: every relation edge has a theorem that the actual machine
realizes it, riding landed orbit lemmas (`wl_a_*`, `wl_mat_sel_*`, cycle/chain legs) with successor scope
assignment + descent inequality where the edge carries one.

**Three obligations, kept separate (owner directive).**
1. Scope ASSIGNMENT (`wlAScopeOf`): where the machine is — pure config-determined def.
2. Legal transitions (`WlAScopeStep`): the inductive relation — hypothesis-carrying constructors make
   illegal transitions unprovable.
3. WF: those transitions cannot continue indefinitely — nested `Acc` proof, local `ℕ` ingredients only;
   no cross-scope order ever defined.

**F5 boundary (preserved, not weakened).** `Option ℕ` has no `WellFounded` instance (12a gate 2b). All
fuel/depletion descent lives in constructor hypotheses over bare `ℕ`. The landed ties' `.getD 0`
projection (`wl_a_rfwd_drain_descent` :21990 / `wl_a_runw_drain_descent` :21999) is cited as witness; no
`Option` order is invoked. Pipeline fuel uses `.getD 0` — this respects the F5 boundary and does NOT invent
an order over `Option ℕ`.

**F6 carrier revision (discovered during 12b grounding).** The 12a carrier treated AW_B(88) as a
measure-less transit hop (`pipe_mid88_mid86`, single step). The δ facts contradict this:
`wl_aw_b_some_gen` (:20821) is an 88 SELF-LOOP draining SCR@11, and `wl_aw_b_none_gen` (:20833) /
`wl_aw_b_exhaust_gen` (:22140) fire only at @11 = []. The landed A-4e docstring already sanctions this
("SCR@11 decreases during intermediate"), so mid88 IS a drain position with SCR@11 fuel. Carrier v2
replaces `pipe_mid88_mid86` with `pipe_mid88_drain {n m} (h : m < n)` + `pipe_mid88_exhaust {n}
(h : n = 0)`, and `pipe_rfwd_exhaust` now targets `.pipeline .mid88 (some j)`. This is an HONEST EXTENSION
of `wlAFuelRemaining`'s two-slot tracking with the @11 slot A-4e already names — owner requirement 2
forbids both inventing descent AND omitting real descent; F6 is the latter.

**Handoff obligations for 12c.**
- **O-1** — the fix body carries the entry-path marker invariant (SKEL_G(84)-nil / POST_S-[] are δ-dead on
  the entry path; ENTRY always pushes a mode marker) as a hypothesis, discharging it. The {80..84} corridor
  ties are stated DISJUNCTIVELY `(∃ orbit to 89) ∨ cfg.stk 10 = []`; the right disjunct is exactly F3's
  δ-dead condition.
- **O-2** — the fix body case-splits on `cfg.l` inside the `.corridor` / `.chainTraverse` cases and applies
  the per-label tie lemmas. The carrier stays at ~5 scope constructors; label case-splits live only inside
  tie discharges (owner requirement 3).
- **O-3** — cycle fuel accounting: @10-carry conjuncts are exposed by the landed `_stk10_reg` legs and
  threaded through compositions; the tie conclusions here are minimal (orbit + landing label + assignment
  match), carry-threading happens in the fix body.

**Non-interference.** item-7 baseline untouched: no dispatch-layer or capstone change; census guard must
stay green. The WF assembly is a structural companion to `wl_A_terminates_all`, not a replacement.

### 12c foundation landed record (2026-12-23)

**What landed.** The `WellFounded.fix` fix-body infrastructure over the nested scope carrier, appended to
`WalkLedger.lean` (+74 lines; `import Aesop` added — repo-standard, cf. PvsNP/SimpleTMToFinTM2). Verified
sorry-free on baseline axioms `[propext, Classical.choice, Quot.sound]`:

- `wlAScopeTerminates` (C predicate) — scope `s` terminates iff every config assigned scope `s`, carrying
  the entry-path `var.2.1 = none` discipline (G4/O-1), reaches halt or region B. Mirrors
  `wl_A_terminates_all`'s conclusion shape so 12c is a true structural companion (same result via the WF
  route instead of dispatch).
- `wlATerminates_of_step` / `wlATerminates_of_orbit` — orbit glue: the fix-body's recursion carriers. A step /
  an orbit of length N to a terminating successor preserves termination (`wl_orbit_succ` / `wl_orbit_add`).
- `wl_regionOf_130` — region-B anchor for the terminal scope (regionOf's 117..131 branch).
- `wlAScopeTerminates_exited` — the terminal scope `.exited` discharges at N = 0: halted (`l = none`, via
  `wlHalted`) or region B (`l = 130`).

**The wlAScopeOf extraction blocker (discharged).** The terminal case needs
`wlAScopeOf cfg = some .exited → cfg.l = none ∨ cfg.l.val = 130`. `wlAScopeOf` is a `match` + 8-branch
if-chain on the label; the `.exited` result comes only from the `v = 130` guard. Navigation findings:
(i) `interval_cases` over `Fin 168` blows the heartbeat budget (each case re-unfolds the if-chain + stack
projections — per-case `isDefEq` > 1.6M heartbeats); rejected. (ii) `simp [wlAScopeOf]` on a variable label
leaves the guards symbolic and `split` hits a `dite`/implication form. (iii) The working discharge:
`simp only [wlAScopeOf] at h; split at h; · exact ‹v = 130›; · exfalso; repeat' split at h <;> aesop` —
peel the chain, aesop closes the residual scope-distinctness contradictions. Local `maxHeartbeats 1600000`
scoped to the terminal theorem only (repo convention: `set_option ... in`).

**Boundary note (recorded, not routed around).** The extraction is a genuine proof-engineering friction point
of `wlAScopeOf`'s nested if-chain, not a mathematical gap. aesop discharges it soundly (kernel-checked);
the alternative is a ~40-line sequential `by_cases` band split (wl_regionOf_B_range pattern). aesop chosen
for concision + repo precedent; swap to manual if audit prefers.

**12c COMPLETE.** All non-terminal scope fix bodies landed — `.postS` (`35a80ce`), `.pipeline`
(`4fb108f`, all four positions + dispatcher), `.corridor` (`8c2f501`), `.cycle` (`4899a14`,
term-leg dispatch — style note in docstring) — plus the `WellFounded.fix` assembly (`d43a0e2`).
Next frontier item on the arc: B.4 ledger bound (substrate now exposed by the assembly). The
historical template guidance below remains for reference:
given `cfg` with `wlAScopeOf cfg = some s`, invert the
scope to pin `cfg.l` (if-chain peel + aesop), select the tie for the relevant `WlAScopeStep` edge (passing
`cfg` explicitly so the implicit argument resolves), re-derive the carry-threading `var.2.1 = none` in-body
from the concrete step lemmas (O-3), apply orbit glue to reduce to the successor scope's IH, discharge
O-1/O-2/O-3. The `.postS` body is the worked template: inversion → band-pin (`m = (@10).head?`) → three-way
`@10` split → tie via explicit `cfg` → `Option.some.inj (hstep.symm.trans hc)` carry-thread → IH + glue.
`.pipeline` **landed** with a 4-way `WlAPipePos` split + fuel-descent witnesses (`pipe_*_drain {n m}
(h : m < n)`, `pipe_*_exhaust (h : n = 0)`); `.cycle` adds the `fuelList`/iteration-work edges;
`.corridor` is the ~32-label orbit-shaped case (ties cite `_reg` legs that already conclude
`var.2.1 = none`). Then assemble
`WellFounded.fix wlAScopeStep_wf` into the region-A headline as a structural companion to
`wl_A_terminates_all`. Census guard + capstone build must stay green throughout (non-interference).

### Relationship to the closed item-7 arc

This arc does NOT reopen hA and does not modify the dispatch layer or capstone.
`wl_A_terminates_all` stays the termination proof; the WF assembly is a structural companion
(descent-order exposure, B.4 ledger-bound substrate). Any regression of the census guard or the
capstone build blocks this arc.