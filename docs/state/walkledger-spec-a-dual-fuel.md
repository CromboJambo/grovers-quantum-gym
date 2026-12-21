# Spec — A-section dual-fuel workstream (RUNW@1 + RFWD@6)

**Status:** owner-picked (2026-12-20) — weave order **2 → 4 → partial 1 → 3 → rest of 1**: this
spec runs FOURTH (after the transitions survey pins its entry/exit edges and the descent's non-A
legs bank the reusable machinery). Grounded against HEAD `e30582c` (post inc 5g).
**Update (2026-12-21, post arc):** item 2's OWNER FORK is DECIDED (post-8g): **(iii) sequencing
with (ii) target shape** — recorded in the descent spec §"The A-fork"; item 7 proceeds with an
explicit A-hypothesis slot and `walk_terminates` lands conditional on it. Item 1 (A-section δ survey)
DONE 2026-12-21 against HEAD `bb8a765` — see §"Survey findings". **Item 4 (RFWD-emptying pin) DONE
2026-12-21** — `wl_A_rfwd_empty` (+ the AW_A(87) step-fact pair and the two packaging helpers), landed
in `lean/WalkLedger.lean`; items 3/5/6 stay pending. This workstream gates 9c's unconditional form
(the 62-label step-fact surface and the RFWD-emptying pin are prerequisites for discharging the
A-hypothesis).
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
3. **Raw step facts for A labels** (62 — the largest label surface in the walk). Survey decides the
   derivation route; expect hand-crafted shaped families like inc 5f/5g.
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
5. **Zero-width degeneration separation** (§7): A's zero-width case stays a separate statement; no
   contamination of general A reasoning. Scope what "separate" means concretely after the survey.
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

## Size

**Large — 6–10 increments.** The highest-effort pick; also the one with a genuine owner fork inside
it (item 2). Best chosen if A-coverage is wanted as its own durable workstream rather than folded
into the descent assembly's sequencing decision.

## Standing constraints

Zero-sorry policy; U-7 evidence gates; AC-5d; design doc §9 same-pass updates; `feat(M3′c-1): B.2
inc N — …` commits via `-F` msgfile; probe-first; axiom-clean; `lake build WalkLedger` gate.