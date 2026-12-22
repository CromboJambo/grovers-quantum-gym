# Spec — Descent lemmas & WF assembly (`walk_terminates`)

**Status:** refreshed (2026-12-20, post inc 8h; supersedes the e30582c-grounded weave
string) — items 1–5 CLOSED. Item 4 batteries: 8a B `wl_brun_inv_*` × 14 + 8b rDrain
`wl_tmark2_inv_*` × 19; orbit-level lift & range closure 8c (rDrain full stack; B unified invariance
+ orbit lift) + 8f (reg.B register-preservation battery `wl_breg_inv_*` × 14 + unified
`wl_b_step_breg_inv` + gated range closure `wl_b_orbit_cell_upto_first_driver`). Item 3: rMat
pass-through composition 8d (`wl_rmat_reaches_driver`, halt-gated on 132/SEL@26 = []). Item 5 both
sides: R 8e (`wl_R_fuel_iterate` + `wl_R_unconditional_exit` — all TMARK2@4 consumed → HALTED,
discharges inc 6c's deferral); B 8g (`wl_bdriver_visit_consume_gen` + `wl_B_fuel_iterate` +
`wl_B_handoff_to_rmat` — all BRUN@7 consumed → rMat(132) handoff; reg.B = none gate discharged by
global assembly from the region invariant). All existence-only per AC-5d. Owner A-fork decision recorded
(post-8g): **(iii) sequencing with (ii) target shape** — item 7 proceeds with an explicit A-hypothesis
slot; `walk_terminates` lands conditional on it. Inc 8h landed the prelude exit leg: MAT cluster +
CTR_SEED → L-DRIVER(59) (23 decls, gated on BLANK@26 = b :: rest). Scope survey: labels 4–35
(conversion chain) carry ZERO step facts — a conversion battery is a named prerequisite before any
entry→59 assembly. Remaining: item-7 assembly (A-slot predicate + conditional `walk_terminates`) —
the conversion battery completed 2026-12-20 (8i–8l ✅ all landed); item-7 scoped 2026-12-21
(~3 inc, architecture fork recorded — see Item-7 assembly scope section). Inc 9a landed
2026-12-21: both gate audits CLOSED (@26 discharges from entry data; reg.B fallback fires — A-slot
must carry `var.2.1 = none`) + entry instantiation pin (`wl_cfgWalkPhase_peel_pin`,
`wl_entry_peel_from_cfgWalkPhase`). Inc 9b-1 landed 2026-12-21: `wlATerminates` Prop def (mandatory
register conjunct) + `wl_B_entry_dispatch`. Inc 9b-2a landed 2026-12-21: `_p26` QLOOP cycle body +
qloop leg (route (a) — mechanical `_p8` re-runs with the @26 conjunct). Inc 9b-2a-ii landed
2026-12-21: PSV mirror (same pipeline). Inc 9b-2b-i landed 2026-12-21: all 21 conv-chain segment
lemmas re-run with the @26 conjunct. Inc 9b-2b-ii landed 2026-12-21: conv-chain leg + prelude
composition — 8h BLANK@26 gate discharged. Inc 9c-1 landed 2026-12-21: per-step @26 nonempty
preservation + orbit lift (first leg of item-7 assembly; structural `touches26` predicate + landed
36/132 step facts). Inc 9c-2 landed 2026-12-21: config-level B-entry dispatch strengthening
(GAP-2 — `wl_B_cell_reaches_driver_cfg` / `wl_B_entry_dispatch_cfg`; reg.B = none at the reached
DRIVER_B(130) config via first-reach unpack + the 8f range closure). Inc 9c-3 landed 2026-12-21:
full chain composition — `wl_walk_terminates_of_A` proves `wlWalkTerminates` from the A hypothesis
slot alone (zero new machinery: orbit-additivity Eq.trans chains over the landed legs; rMat gate via
the 9c-1 lift from the post-prelude config; audit finding — WalkInstanceValid gates no leg). Item-7
assembly was complete modulo hA — **hA DISCHARGED 2026-12-22**: dispatch layer 62/62 A-region
labels (`wl_A_term_N` + post_89, batches 1–7 `663050f`…`0ecacc4`), universal wrapper
`wl_A_terminates_all` (inc 11g-x `8ce7614`: 62-disjunct decide + per-label dispatch tower),
capstone `wl_walk_full_termination` (inc 11g-xi `cd34b92`) — unconditional
`wlWalkTerminates M T n w residue`, axiom-clean `[propext, Classical.choice, Quot.sound]`.
**Item-7 assembly CLOSED.** Item-6 A nested dual-fuel WF (`walkledger-spec-a-dual-fuel.md`)
**OPENED 2026-12-22 as its own arc** (owner answer to reproducibility record §8: the arc's shape is
a stronger structural result) — measure refinement, not termination; scope + inc plan 12a–c in that
spec's §"Item-6 WF arc — opening scope". The item-7 baseline (tag `item7-baseline`) stays frozen.

**Design doc:** `docs/state/walkledger-b2-measure-design.md` §4–§7 authoritative; this spec scopes the
work, does not restate it. Skill references: `termination-measure-lex.md`, `walkledger-compute-wf.md`.

## Goal

Prove the B.2 headline: `walk_terminates (h : WalkInstanceValid n w) : wlWalkTerminates M T n w residue`
— existence only (AC-5d; no numeric bound, never conflated with B.4). Route: per-step lex-descent of
`wlMeasure` over every active label → `WellFounded.fix` assembly → orbit reaches a halted config.

## Current state

**Landed (the substrate is mostly there):**

- Statement shape: `wlHalted`/`wlIterateWalk`/`wlWalkTerminates` + both readings' iff (inc 4q,
  WalkLedger.lean:4120–4232). Zero-sorry policy: Prop def, proof comes with the assembly.
- Measure components: `wlPhasesRemaining` (inc 1) + phase-drop lemma; `wlFuelRemaining` (R2,
  inc 2) + driver some-step decrease ties; unified stage map `wlCellStageAux` covering L/B/rMat/
  rDrain (:1015–1036, machine-verified in probe-stagemaps.lean); drain-slot map; `WlCellMeasure`
  + nested compute-loop depletion witness `wlDepletionL`; `wlMeasure : ℕ × ℕ × WlCellMeasure`
  (:2288). Prod.Lex WF synthesis landed (:2192, :3114).
- L-region config-level story COMPLETE (4s/4t/4u): slot-5 invariance battery, orbit assembly,
  fuel iteration (`wl_L_fuel_iterate`), visit-consume loop body, `wl_cell_reaches_driver`,
  `wl_cell_exit_reaches_161`.
- B-region config-level story COMPLETE (6f–6j): advance/drain descent batteries + chain WF fix
  (`wl_b_chain_reaches_driver`), `wlDepletionB` nested-WF compute leg (`wl_b_compute_reaches_fin`,
  reg.B = none gate), cell case analysis (`wl_b_cell_reaches_driver`: every wlBCellPathLabel config
  with reg.B = none reaches DRIVER_B(130)).
- rDrain region config-level story COMPLETE (7a–7e): advance/drain descent batteries + chain WF fix
  (`wl_r_chain_reaches_driver`), `wlDepletionR` nested-WF compute leg (`wl_r_compute_reaches_fin`,
  NO gate — δ-verified: FUSED_R pops all three operands into the positions allNone reads before
  branching), cell case analysis (`wl_r_cell_reaches_driver`: every wlRCellPathLabel config reaches
  R_DRIVER(155)). Inc 5d battery gap fixed (wl_r_fused_passthrough_ctr twin-derived from L).
- Raw δ step facts for ALL post-L regions (incs 5a–5g): L pre-existing, B complete, rDrain
  complete, rMat complete. Blocker item 2 discharged.
- Orbit glue: `wl_orbit_add`, label extraction, `wl_reaches_of_step` descent/exit branches.

**Missing (the obligation):**

1. **B cycle-return composition** — ✅ LANDED (incs 6f–6j): `wl_b_cell_reaches_driver` closes the B
   cell path at config level (SKELETON_B(131) → FUSED_B battery → RETAIN_B/COMPUTE_B/FIN_C → E-chain
   → E10_B(129) → DRIVER_B(130), mirror of `wl_cell_reaches_driver`), with `wlDepletionB` as the
   two-operand compute-loop witness. The reg.B ≡ none closure at region entry remains global-assembly
   work (items 6/7).
2. **rDrain cycle-return composition** — ✅ LANDED (incs 7a–7e): `wl_r_cell_reaches_driver` closes the rDrain
   cell path at config level (SKEL_R(157) → FUSED_R battery → RETAIN_R/COMPUTE_R/FIN_R/
   FIN_C_R → E-chain → E10_R(154) → R_DRIVER(155)), with `wlDepletionR` as the three-operand
   compute-loop witness. NO register gate (unlike B's reg.B = none phantom operand — δ audit,
   inc 7d header). Inc 5d battery gap fixed (wl_r_fused_passthrough_ctr twin-derived from L).
3. **rMat pass-through composition** — 132 → (PF chain 133→134 or PT chain 135→136) → R_DRIVER(155).
   Short path, no cell cycles (`wlFuelSlot .rMat = none`; stage ranks branch 0 / drains 1→2).
   ✅ CLOSED (8d): `wl_rmat_reaches_driver` — four atomic drain-stack induction legs over the 5g
   shaped facts + two chain compositions + halt-gated headline (132 with SEL@26 = [] halts; gate
   discharged at region entry by item 6).
4. **Fuel-slot invariance batteries** for B (@7 BRUN) and rDrain (@4 TMARK2) along their cell paths
   (mirror of the 4s slot-5 battery) — prerequisite for per-region fuel iteration.
   ✅ CLOSED: batteries (8a `7fd9646` B × 14; 8b rDrain × 19) + orbit-level lift & range closure
   (8c: rDrain full five-lemma stack `wl_r_step_tmark2_inv`/`wl_r_cell_succ_label`/
   `wl_r_cell_succ_exists`/`wl_r_orbit_tmark2_const`/`wl_r_orbit_cell_upto_first_driver`; B unified
   invariance + orbit lift gate-free, closure/existence gated on reg.B = none). Deferred: B's range
   closure needs the reg.B register-preservation battery (items 6/7 territory).
5. **Per-region fuel iteration** — cells(B) = |BRUN| visits, cells(R) = |TMARK2| visits; needs
   generalized driver pops for opaque stacks (`wl_ldriver_some_gen` :5582 pattern → B/R variants).
   ✅ CLOSED — R side (8e): `wl_rdriver_visit_consume_gen` + `wl_R_fuel_iterate`/`_aux` +
   `wl_R_unconditional_exit` (rides 6b driver pops + 7e reachability + 8c lift stack + 6c exit
   chain). B side (8f prerequisite + 8g): reg.B register-preservation battery (`wl_breg_inv_*` × 14
   + unified `wl_b_step_breg_inv`) + gated range closure, then `wl_bdriver_visit_consume_gen` +
   `wl_B_fuel_iterate`/`_aux` + `wl_B_handoff_to_rmat` (exit = D-E boundary push → rMat(132);
   reg.B = none gate discharged by global assembly from the region invariant). All existence-only
   per AC-5d.
6. **Global lex-descent theorem** — per-step `wlMeasure` strict decrease, dispatched over all active
   labels (decide-routed Or-chain dispatch per the termination-measure-lex idiom; one-time
   `maxRecDepth` bump ~50 s for the 168-element range), routing each label class to its landed tie.
7. **A-section coverage** — OPEN FORK, see below (DECIDED post-8g: (iii)+(ii)).
8. **Prelude exit path + conversion chain** — MAT cluster + CTR_SEED → L-DRIVER(59): ✅ LANDED (8h,
   gated on BLANK@26 = b :: rest; `wl_mat_ctr_seed_reaches_driver` — 14 step facts + 6 drain
   inductions + 3 compositions). Conversion chain (labels 4–35): OPEN — zero step facts per the 8h
   coverage histogram (re-verified 2026-12-20: `some (N : Fin 168)` count = 0 for every N ∈ 5..35;
   label 4 appears only as `wl_step3_cons`'s successor). Scoped same day — see **Conversion battery
   scope** below: strict linear chain, no routing skips available, ~4 increments via six generic
   patterns. Entry side already landed: `wl_entry_peel` (entry → label 3 in j+3 steps; seeds
   BLANK@26 = [b] — discharges inc 8h's gate for entry configs) + `wl_step3_cons` (QLOOP cons step).

## The A-fork (DECIDED post-8g — owner: (iii) sequencing, (ii) target shape)

Region A (phase 2, labels 61–116, 62 labels) sits between L and B in execution order
(`WalkRegion.phase`: prelude 0, L 1, **A 2**, B 3, rMat 4, rDrain 5, halt 6). The stage map gives
A `none` (separate workstream — dual fuel RUNW@1 + RFWD@6). But the §4 descent obligation is
per-step: every step of the whole walk must decrease μ or ride a nested WF argument. Options:

- **(i)** Extend the stage map + per-label ties for A (rides the A dual-fuel spec — largest scope).
- **(ii)** Region-level nested dual-fuel WF argument for A (A's own well-founded measure over
  (|RUNW@1|, |RFWD@6|), composed at the region boundary; no per-label flat descent needed if the
  nested argument covers every A step — mirrors the compute-loop treatment).
- **(iii)** Land items 1–6 for L/B/rMat/rDrain first and state the assembly theorem with an explicit
  A-hypothesis slot, closing it when the A spec lands. (Honest gating, per §7 discipline — but
  `wlWalkTerminates` stays unproved until then.)

Recommendation: **(iii)** as sequencing, **(ii)** as the target shape — it matches the established
nested-WF precedent and keeps the A workstream's owner fork isolated.

**Decision (owner, post-8g): (iii) as sequencing with (ii) as target shape.** Item 7 proceeds now with
an explicit A-hypothesis slot; `walk_terminates` lands conditional on it. The A region-level nested
dual-fuel WF argument ((ii)) composes at the region boundary when the A spec lands — mirrors the
compute-loop precedent. Inc 8h is this path's first leg (prelude exit, gated).

## Work items → increments (rough)

| # | Increment | Depends on | Size |
|---|-----------|------------|------|
| 1 | B cycle-return composition + `wlDepletionB` | raw facts (done) | ✅ DONE — 6f advance + 6g drain + 6h dispatch/WF-fix + 6i compute leg + 6j cell case analysis (`wl_b_cell_reaches_driver`: every wlBCellPathLabel config with reg.B = none reaches DRIVER_B(130)) |
| 2 | rDrain cycle-return composition + depletion mirror | raw facts (done) | ✅ DONE — 7a advance + 7b drain + 7c dispatch/WF + 7d compute leg + 7e cell case analysis (`wl_r_cell_reaches_driver`: every wlRCellPathLabel config reaches R_DRIVER(155); NO register gate, δ-verified; inc 5d battery gap fixed — wl_r_fused_passthrough_ctr twin-derived) |
| 3 | rMat pass-through tie (short path) | 5g facts (done) | ✅ DONE — 8d: `wl_rmat_reaches_driver` (halt-gated on 132/SEL@26 = []) + four drain-stack induction legs + two chain compositions + `wl_reaches_label_of_step` glue |
| 4 | Fuel invariance batteries @7/@4 + generalized driver pops | items 1–2 paths | ✅ CLOSED — batteries 8a B (`wl_brun_inv_*` × 14) + 8b rDrain (`wl_tmark2_inv_*` × 19); lift & range closure 8c (rDrain full stack; B gate-free lift + gated closure; B range closure deferred to register battery, items 6/7) |
| 5 | Per-region fuel iteration (cells(B), cells(R)) | item 4 | ✅ CLOSED — R side 8e (`wl_R_fuel_iterate` + `wl_R_unconditional_exit`, exit-to-halt); B side 8f+8g (reg.B battery × 14 + gated range closure; `wl_B_fuel_iterate` + `wl_B_handoff_to_rmat`, exit-to-rMat(132)); all existence-only AC-5d |
| 6 | A-coverage decision + whatever it requires | owner steer / A spec | ✅ DECIDED post-8g — (iii)+(ii): item 7 with explicit A-slot now; A nested dual-fuel WF arg composed at region boundary when the A spec lands |
| 7 | Global descent dispatch + `WellFounded.fix` assembly + `walk_terminates` (conditional on item 6 slot) | items 1–6 + conversion battery | first leg ✅ 8h (MAT+CTR_SEED→59, gated); battery ✅ COMPLETE 8i–8l (2026-12-20); assembly scoped 2026-12-21 (~3 inc, R/D fork — see Item-7 assembly scope section) |

**Total: ~8–12 increments. Largest workstream; the critical path to `wlWalkTerminates`.**

## Conversion battery scope (labels 4–35, scoped 2026-12-20)

δ survey of WalkPhase.lean :98–403 + `regionOf` (:133). The prelude execution path is a STRICT
LINEAR CHAIN with two nested loops — every branch is a stack-emptiness exit (forced), no
data-dependent routing, no dead labels: **no sub-chain skips available**; all 32 labels must be
covered. Path: peel(0–2, landed) → QLOOP cycle {3 ⇄ [4→5→6], @8 decreasing → exit 7} → rounds
1–3 single-pass adders (7→…→24: INC_n / ADV_n / FIN_n / FLIP_n / PARK_A / PARK_B per pattern PF,
PT, STR) → ACC_DRAIN(25) → repair(26) → DUP_A(27) → DUP_B(28) → CP_A(29) → CP_B(30) → PUSH_ONE(31)
→ PSV LOOP cycle {32 ⇄ [33→34→35], fuel@8 decreasing → exit 36}.

Six generic patterns cover all 32 labels — δ code is verbatim-identical within each class except
slots/targets, so instantiation is template-copy (the 8h discipline):

| Pattern | Labels | Shape | Template source |
|---------|--------|-------|-----------------|
| P0 trivial steps | 5/9/15/21/34 (FIN carry-out ×5), 7/13/19 (INC push+load ×3), 31 (PUSH_ONE), 3-exhaustion | one-step facts, no loop | one-liner rfl facts (~12) |
| P1 single-source drain | 6/10/16/22/35 (FLIP ×5), 11/17/23 (PARK_A ×3), 25 (ACC_DRAIN discard), 26 (repair), 27 (DUP_A), 29 (CP_A) | pop source → exit or push target + self-loop | 8h drain inductions; ACC_DRAIN's discard shape (no push on cons branch) is the only variant |
| P2 dual-push drain | 12/18/24 (PARK_B ×3), 28 (DUP_B), 30 (CP_B) | pop source → exit or dual-push + self-loop | exact 8h MAT_PF_B twins |
| P3 two-source adder pass | 4/8/14/20 (ADV_c/1/2/3 — verbatim identical), 33 (ADV variant: slots swapped + dead match arms) | pop @a + pop @b → both-none exit, else faSum push + carry load + self-loop | **NEW machinery**: pair induction (outer over o_a generalizing o_b; nil-a case = inner single-source drain induction). δ reduces faSum/faCarry on concrete heads by rfl — step facts stay one-liners |
| P4 LOOP step | 32 | pop fuel@8 → push true@9 + carry reset → 33; exhaustion → 36 | two facts |
| P5 cycle compositions | QLOOP cycle (exit 7); PSV LOOP cycle (exit 36) | induction over the loop stack; cons case = one full cycle via orbit glue segments | compute-loop idiom (termination-measure-lex "Nested loops") |

Increment plan (~4 inc, bottom-up build order):

- **8i**: ✅ LANDED 2026-12-20 (30 decls: P0 ×15 + P2 step facts ×10 + drain inductions ×5; probe
  green first run, zero fix rounds; `wl_step<N>_*` naming — the `wl_fin_*` family is taken by the
  L-region FIN/FIN_C facts at labels 44/45).
- **8j**: ✅ LANDED 2026-12-20 (36 decls: step-fact pairs ×24 + drain inductions ×12; probe green
  first run, zero fix rounds; ACC_DRAIN's discard shape = pop with no push on the cons branch).
- **8k**: ✅ LANDED 2026-12-20 (27 decls: case facts ×20 + pair inductions ×5 + LOOP(32) ×2; one fix
  round — call-site args only; the combined two-slot no-op rewrite is the new lemma shape).
- **8l**: ✅ LANDED 2026-12-20 — **BATTERY COMPLETE** (14 decls: generic QLOOP cons fact + `_p8`
  preservation re-runs ×4 + cycle inductions ×2 (`wl_qloop_reaches_7`, `wl_psv_loop_reaches_36`) +
  fin_flip compositions ×4 + 22-segment chain stitch `wl_conv_chain_reaches_32` + headline
  `wl_prelude_reaches_mat`; one fix round — intro-name swap in the psv p8 induction + three
  simpa/let traps → direct `exact`). Then item-7 assembly (A-slot + conditional `walk_terminates`).

Flags:

- **(a) Stale δ comments** — WalkPhase.lean :294 ("PARK_STR_B … exhaustion → halt") and :330
  ("DUP_B … exhaustion → halt") contradict δ: both route onward (24→25; 28→push false@15→29). Under
  the U-7 verbatim-extraction ruling these are NOT edited silently; recorded for owner decision.
- **(b) Item-6 descent question** — prelude labels have no cell stage in `wlCellStageAux`, so the
  global descent dispatch will need nested-WF treatment for the two prelude loops (same as B/rDrain
  compute legs). Whether the battery's drain inductions transfer directly to depletion witnesses or
  need a separate pass is an assembly-time question — check `wlDepletionL`'s shape before item-7
  assembly (8l landed existence-only without it; the descent treatment stays deferred).

## Risks / known traps

- **μ-neutral routing steps** in compute loops (RETAIN/COMPUTE deplete nothing): no single-step
  descent lemma exists for the loop body — compose the full iteration before applying IH
  (termination-measure-lex, "Nested loops" idiom). Validated on L; B/rDrain variants ride it.
- **Boundary floor guards**: E10→DRIVER is exhaustion at the FLOOR of both chain components, not a
  local descent (`wl_e10_exit_step_tie` pattern). Region exits need the same check before claiming
  boundary descent — "check the measure at BOTH sides of every exhaustion/advance transition."
- **Arbitrary-stack generalization**: reached configs aren't shape-shaped; driver pops must be
  generalized via the update-tower rewrite (`wl_ldriver_some_gen` pattern) or the fuel iteration sticks.
- **WlCellMeasure's general lex order was gated** ("general WF assembly later", :2396): item 6 needs
  it landed as a proper WF fact on the third component, including the compute-loop nesting.
- **Decide-dispatch cost**: the 168-label Or-chain lemma is one-time ~50 s at `maxRecDepth 40000`;
  applications are free. Validate reduction once in a probe before splicing.

## Item-7 assembly scope (scoped 2026-12-21)

**Target**: `walk_terminates (h : WalkInstanceValid n w) (hA : A-slot) : wlWalkTerminates M T n w
residue` — existence only (AC-5d). Statement shape landed: `wlWalkTerminates` Prop def (:4214) +
both readings' iff (`wl_walk_terminates_iff_orbit_none`, :4219); entry config `cfgWalkPhase`
(WalkPhase.lean:1562), validity = `2*|w|+1 ≤ n` (:86).

### Architecture fork (owner decision)

Two survey findings frame it:

1. **Flat per-step μ descent cannot cover the prelude loops.** Labels 0–35 are `.idle` mode with
   `wlFuelSlot .prelude = none` → μ is CONSTANT along the QLOOP(3)/PSV LOOP(32) cycles (flag b).
   The compute loops (FUSED/RETAIN/COMPUTE, all regions) are likewise per-step μ-neutral — landed
   precedent composes full iterations before IH (`wl_depletion_descent_wf` nested-WF pattern).
2. **Every region exit has landed as an existence lemma.** Termination composes from them with no
   new μ machinery: existence chains through `wl_orbit_add`, and the result IS wlWalkTerminates'
   config-level reading.

- **(R) Reachability chain** — compose the landed hops + A-slot + gate discharges (~3 inc). Fastest
  honest path to conditional `walk_terminates`. The per-step descent theorem (obligation item 6)
  stays open — it is B.4 ledger-bound substrate, a separate claim (AC-5d never conflates).
- **(D) Dispatch + fix** — the spec's stated route: global Or-chain decide-routed dispatch over all
  168 labels routing each class to its tie / nested WF, then `WellFounded.fix` assembly. Delivers
  BOTH `walk_terminates` and the per-step descent theorem; materially more work (one-time ~50 s
  `maxRecDepth 40000` kernel pass + prelude-loop nested WF + compute-loop iteration composition).

**Recommendation: R now, D deferred until B.4 actually needs the per-step theorem.** If the owner
picks D, the increment plan below extends with a dispatch increment (costs above).

### Chain inventory (the landed legs)

| Hop | Lemma | Gate |
|---|---|---|
| entry → 3 | `wl_entry_peel` (j+3 steps; seeds BLANK@26 = [b]) | none |
| 3 → 36 | `wl_prelude_reaches_mat` (8l: QLOOP cycle + chain + PSV LOOP) | none |
| 36–40, 159–160 → 59 | `wl_mat_ctr_seed_reaches_driver` (8h) | BLANK@26 = b :: rest |
| L cells → 59 | `wl_cell_reaches_driver` | none |
| 59 → 161 | `wl_L_exit_reaches_161` (fuel iteration + none-step) | none |
| A: 161/any .A → B entry | **hA slot** (item-6 decision (iii)) | hypothesis |
| B cells → 130 | `wl_b_cell_reaches_driver` | reg.B = none |
| 130 → 132 | `wl_B_handoff_to_rmat` | reg.B = none |
| 132–136 → 155 | `wl_rmat_reaches_driver` | SEL@26 ≠ [] at 132 |
| rDrain cells → 155 | `wl_r_cell_reaches_driver` | none |
| 155 → halt | `wl_R_unconditional_exit` | none |

### Gate discharges (9a verification items — AUDITED 2026-12-21)

1. **Entry instantiation pin ✅ LANDED (9a)** — `wl_tape_peel_bridge` + `wl_cfgWalkPhase_peel_pin` +
   `wl_entry_peel_from_cfgWalkPhase`: cfgWalkPhase instantiates the peel family at j := M.q,
   b := M.blank, t := residue, acc0 := [] (tape bridges by encLenUnary unfold + append assoc;
   BitString = List Bool per PvsNP.lean:32, no coercion layer; residue = [] needs no special casing —
   the peel law is ∀-quantified over t). Stack slot map verified (WalkPhase.lean:1492): @0 tape,
   @1 runw, @2 start, @3 accept = [], @4 wrev, @5 tmark (T fuel), @7 brun (B fuel); rest []. The
   companion lemma is the exact 9c application shape (M.q + 3 steps → label 3, BLANK@26 = [M.blank]).
2. **BLANK@26 audit ✅ CLOSED — both gates discharge from entry data**: δ sites for slot 26 are
   exactly labels 2 (seed), 36 and 132 (MAT pop/push-back restore; their halt-on-none branches are
   never taken on the entry flow). No other label touches slot 26 (other "26" grep hits are LABEL
   numbers, Fin 168 — red herrings); no mid-flow regeneration. Remaining code work: `_p26` orbit-
   preservation corollary family (8l pattern) so reached-at-36 configs carry the seed into the 8h
   leg — scheduled in 9b. rMat SEL@26 ≠ [] follows from @26 = [M.blank] at label 132.
3. **reg.B audit ✅ CLOSED — fallback fires**: c2 (var.2.1) is written by pop callbacks at labels
   4/8/14/20/33 (prelude ADV), 41 (L FUSED), 61/92/99 (A region), 137 (rDrain FUSED_R); `allNone`
   branches at 41/61/92/117/137. L/A/rDrain FUSED arms write c2 in-step before branching (fresh —
   no gate needed, consistent with the landed gate-free batteries); region B never writes c2;
   **only FUSED_B(117) reads a reg.B it did not write itself** (phantom operand, inc 6i). Its value
   at B entry is A's last c2 write — NOT dischargeable from entry data ⇒ the A-slot exit state MUST
   carry `var.2.1 = none` (item 4). Within B no arm writes c2 → the conjunct threads through all B
   steps and every B gate discharges from it. If A cannot prove the conjunct, phantom divergence is
   reachable in real execution — machine-design review trigger, not a proof gap.
4. **A-slot shape (landed 9b-1)** — Prop def `wlATerminates cfg := ∃ N c', wlOrbit N cfg = some c' ∧
   (wlHalted c' ∨ ∃ l, c'.l = some l ∧ regionOf l = .B) ∧ c'.var.2.1 = none` (the B disjunct needs
   the existential-label form — `regionOf` takes a bare `Fin 168`, while `c'.l : Option (Fin 168)`;
   zero-sorry shape policy: stated, unproved until the A spec lands) + hypothesis `(hA : ∀ cfg,
   regionOf-region A → wlATerminates cfg)`. The register conjunct is MANDATORY per audit 3 (was "only
   if demanded"). The future A nested dual-fuel WF argument (item-6 decision (ii)) fills hA at the
   region boundary. B-entry dispatch landed: `wl_B_entry_dispatch` (region-B + reg.B = none →
   reaches 130; labels 117–119/120–129/131 ride `wl_b_cell_reaches_driver`, label 130 is orbit 0).

### Increment plan (~3 inc, architecture R)

- **9a — gate audits + entry pin ✅ DONE (2026-12-21)**: both δ audits closed (@26 discharges from
  entry data; reg.B fallback fires — A-slot carries `var.2.1 = none`); entry pin landed as
  `wl_tape_peel_bridge` / `wl_cfgWalkPhase_peel_pin` / `wl_entry_peel_from_cfgWalkPhase`
  (WalkLedger.lean +103, build green, baseline axioms). Audit notes → design §9 inc-9a entry.
- **9b-1 — A-slot predicate + B-entry dispatch ✅ DONE (2026-12-21)**: `wlATerminates` Prop def
  (WITH the mandatory register conjunct; existential-label B disjunct — regionOf takes bare Fin);
  `wl_regionOf_B_range` + `wl_regionB_cell_path` + `wl_B_entry_dispatch` (region-B + reg.B = none →
  reaches 130). WalkLedger.lean +99, build green, baseline axioms. Design §9 inc-9b-1 entry.
- **9b-2a — `_p26` QLOOP cycle body + qloop leg ✅ DONE (2026-12-21)**: route (a) chosen by survey
  (orbit-lift route has an unresolved MAT(36)-continuation boundary; re-runs ride landed `_p8`
  proofs). `wl_flip_c_reaches_3_p26` / `wl_adv_c_reaches_5_p26` / `wl_fin_flip_c_reaches_3_p26` /
  `wl_qloop_reaches_7_p26` — @26 conjunct threaded by rfl tower-reads (cycle towers write only
  slots 8–11). WalkLedger.lean +301, build green, baseline axioms. Design §9 inc-9b-2a entry.
- **9b-2a-ii — `_p26` PSV mirror ✅ DONE (2026-12-21)**: `wl_flip_psv_reaches_32_p26` /
  `wl_adv_psv_reaches_34_p26` / `wl_fin_flip_psv_reaches_32_p26` / `wl_psv_loop_reaches_36_p26`
  (same transform pipeline as 9b-2a; PSV towers write only slots {8,9,10,15}). WalkLedger.lean +295,
  build green, baseline axioms. Design §9 inc-9b-2a-ii entry.
- **9b-2b-i — `_p26` conv-chain segment family part 1 ✅ DONE (2026-12-21)**: all 21 segment
  lemmas re-run with the @26 conjunct (ADV ×3 double induction, FLIP ×3 + FIN_FLIP composites ×3
  register-split, park/drain ×12 single induction). WalkLedger.lean +1352, build green, 21/21
  baseline axioms. Design §9 inc-9b-2b-i entry.
- **9b-2b-ii — conv-chain leg + prelude composition ✅ DONE (2026-12-21)**: `wl_conv_chain_reaches_32_p26`
  (straight-line re-run; @26 chain threaded backwards through the 18 segment conjuncts, rfl tower
  bridges at the two rcases gaps where raw step facts destructure configs) + `wl_prelude_reaches_mat_p26`
  (peel + qloop_p26 + conv_p26 + psv_p26; conclusion: BLANK@26 = b :: S 26 at MAT(36)). WalkLedger.lean
  +193, build green, baseline axioms. Discharges the 8h BLANK@26 gate for 9c via the 9a pin
  instantiation (b := M.blank, S 26 = []). Design §9 inc-9b-2b-ii entry. The `_p26` family is complete.
- **9c — global chain assembly** (sub-scoped 2026-12-21 into 9c-1/9c-2/9c-3): `walk_terminates`
  theorem composing all hops from cfgWalkPhase (peel → prelude → 8h leg → L exit → hA → B handoff →
  rMat → R unconditional exit), gated on WalkInstanceValid + hA (+ any audit fallbacks);
  wlWalkTerminates via the config-level reading. Zero-sorry except hA (hypothesis by design).
  - **9c-1 — per-step @26 nonempty preservation + orbit lift ✅ DONE (2026-12-21)**:
    `step_26_nonempty` / `orbit_26_nonempty` + infrastructure (`touches26`, `stepAux_stk_26`,
    `m_touches_26_false`). Mechanism: one per-step δ lemma + orbit induction — no leg re-runs;
    discharges GAP-1 (rMat gate needs @26 ≠ [] at 132, seeded at peel label 2). Generic labels via
    structural touches26 predicate + induction-on-Stmt preservation + fin_cases × 168 discharge;
    special labels {2, 36, 132} via hand rfl reduction (label 2) and landed step facts
    (`wl_mat_l_branch_{false,true}_gen`, `wl_rmat_branch_{false,true}` with wlRMatSelStk shape
    bridge). WalkLedger.lean +227, build green, 5/5 baseline axioms. Design §9 inc-9c-1 entry.
  - **9c-2 — B-leg config-level strengthening ✅ DONE (2026-12-21)**:
    `wl_B_cell_reaches_driver_cfg` + `wl_B_entry_dispatch_cfg` (GAP-2: dispatch legs consume hb
    internally but conclude labels-only — the config-level twins carry reg.B = none at the reached
    DRIVER_B(130) config via first-reach unpack + the 8f range closure, the dance
    `wl_bdriver_visit_consume_gen` runs internally). B-internal; no spec changes needed.
    WalkLedger.lean +58, build green, baseline axioms. Design §9 inc-9c-2 entry.
  - **9c-3 — full chain composition ✅ DONE (2026-12-21)**:
    `wl_walk_terminates_of_A` — assembles cfgWalkPhase → pin → prelude → 8h leg → L exit → A handoff
    → B dispatch/handoff → rMat → R exit → HALTED into `wlWalkTerminates`, conditional on the hA slot
    alone. Zero new machinery: term-mode Eq.trans chains riding `wl_orbit_add` (inferred types — no
    entry-literal transcription); labels-only conclusions unpacked via `wl_orbit_label_eq_some`;
    rMat gate discharged by lifting `orbit_26_nonempty` from the post-prelude config (prelude_p26's
    @26 shape) along the composed sub-orbit. Audit finding: WalkInstanceValid gates no leg — the
    spec's "gated on WalkInstanceValid + hA" resolves to hA only (validity remains a B.4 concern).
    WalkLedger.lean +80, build green, baseline axioms. Design §9 inc-9c-3 entry. Item 7 assembly
    complete modulo hA; the A nested dual-fuel WF (a-dual-fuel spec) fills the slot.
- **(Deferred) D track**: dispatch increment only if the owner picks D or B.4 needs per-step descent.

### Risks / known traps

- **PUSH_ONE @8 re-seed** (new finding): label 31 pushes true@8 — a single |@8| prelude fuel
  component CANNOT decrease monotonically across the whole prelude (QLOOP consumes → empty → chain →
  PUSH_ONE re-seeds → PSV LOOP consumes). Do NOT "fix" the measure by extending wlFuelSlot .prelude
  to some 8; prelude termination rides per-cycle nested WF (D) or existence lemmas (R).
- **A-slot honesty**: walk_terminates stays conditional until the A spec lands (§7 discipline); the
  Prop def is statement shape, not evidence.
- **Gate fallbacks** (resolved by 9a): audit 2 found NO @26 consumption between peel and rMat — both
  gates discharge from entry data (pending only the `_p26` preservation corollaries, 9b). Audit 3
  fired the reg.B fallback: the A-slot carries `var.2.1 = none` as a mandatory conjunct. Never
  silently restate lemmas (U-7).
- **B coverage check**: verify `wlBCellPathLabel` spans all of 117–131 (hA's output can land on any
  .B label); the Fin routing case-split catches gaps.
- **Label-79 variant**: `wl_L_exit_reaches_79` (deeper exit via GEN chain / embedded L-cycle copy)
  coexists with `wl_L_exit_reaches_161` (the region-boundary edge per the regionOf owner calls);
  assembly uses the 161 edge — note 79, don't chase it.

## Standing constraints (all specs)

Zero-sorry policy; U-7 evidence gates (reachability ≠ termination; witnesses are disposition-only);
AC-5d (no numeric bound here — B.4 separate); design doc §9 same-pass updates; commit format
`feat(M3′c-1): B.2 inc N — …` via `-F` msgfile; probe-first (`lake env lean` against cached oleans);
axiom-clean `[propext, Classical.choice, Quot.sound]`; `lake build WalkLedger` as the corruption gate.