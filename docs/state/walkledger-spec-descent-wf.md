# Spec — Descent lemmas & WF assembly (`walk_terminates`)

**Status:** refreshed (2026-12-20, post inc 8f; supersedes the e30582c-grounded weave
string) — items 1–2 CLOSED (B: 6f–6j; rDrain: 7a–7e, both cell-path reachability). Item 4 CLOSED:
batteries (8a B `wl_brun_inv_*` × 14 + 8b rDrain `wl_tmark2_inv_*` × 19) + orbit-level lift & range
closure (8c — rDrain full stack; B unified invariance + orbit lift + gated closure/existence). Item 3 CLOSED:
rMat pass-through composition (8d — `wl_rmat_reaches_driver`: every rMat config reaches R_DRIVER(155),
gated on the sole halt arm 132/SEL@26 = []). Item 5 R side LANDED (8e): `wl_R_fuel_iterate` +
`wl_R_unconditional_exit` — from any R_DRIVER(155) config, some orbit consumes all TMARK2@4 markers
and reaches a HALTED config (discharges inc 6c's deferral). Item 5 B-side prerequisite LANDED (8f):
reg.B register-preservation battery (`wl_breg_inv_*` × 14 + `wl_b_step_breg_inv`) + gated range
closure (`wl_b_orbit_cell_upto_first_driver`, strengthened with the reg.B conjunct — discharges the
inc 8c deferral). Remaining: item 5 B side visit-consume + fuel iteration (rides 8f directly), then
the A-fork decision gates global assembly (items 6–7).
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
   🔶 R side CLOSED (8e): `wl_rdriver_visit_consume_gen` + `wl_R_fuel_iterate`/`_aux` +
   `wl_R_unconditional_exit` (rides 6b driver pops + 7e reachability + 8c lift stack + 6c exit
   chain; existence-only per AC-5d). 🔶 B-side prerequisite CLOSED (8f): reg.B register-preservation
   battery (`wl_breg_inv_*` × 14 + unified `wl_b_step_breg_inv`) + gated range closure
   (`wl_b_orbit_cell_upto_first_driver` with the reg.B = none conjunct threaded through — discharges
   the inc 8c deferral); visit-consume + fuel iteration ride these directly next.
6. **Global lex-descent theorem** — per-step `wlMeasure` strict decrease, dispatched over all active
   labels (decide-routed Or-chain dispatch per the termination-measure-lex idiom; one-time
   `maxRecDepth` bump ~50 s for the 168-element range), routing each label class to its landed tie.
7. **A-section coverage** — OPEN FORK, see below.

## The A-fork (must be decided before item 6)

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

## Work items → increments (rough)

| # | Increment | Depends on | Size |
|---|-----------|------------|------|
| 1 | B cycle-return composition + `wlDepletionB` | raw facts (done) | ✅ DONE — 6f advance + 6g drain + 6h dispatch/WF-fix + 6i compute leg + 6j cell case analysis (`wl_b_cell_reaches_driver`: every wlBCellPathLabel config with reg.B = none reaches DRIVER_B(130)) |
| 2 | rDrain cycle-return composition + depletion mirror | raw facts (done) | ✅ DONE — 7a advance + 7b drain + 7c dispatch/WF + 7d compute leg + 7e cell case analysis (`wl_r_cell_reaches_driver`: every wlRCellPathLabel config reaches R_DRIVER(155); NO register gate, δ-verified; inc 5d battery gap fixed — wl_r_fused_passthrough_ctr twin-derived) |
| 3 | rMat pass-through tie (short path) | 5g facts (done) | ✅ DONE — 8d: `wl_rmat_reaches_driver` (halt-gated on 132/SEL@26 = []) + four drain-stack induction legs + two chain compositions + `wl_reaches_label_of_step` glue |
| 4 | Fuel invariance batteries @7/@4 + generalized driver pops | items 1–2 paths | ✅ CLOSED — batteries 8a B (`wl_brun_inv_*` × 14) + 8b rDrain (`wl_tmark2_inv_*` × 19); lift & range closure 8c (rDrain full stack; B gate-free lift + gated closure; B range closure deferred to register battery, items 6/7) |
| 5 | Per-region fuel iteration (cells(B), cells(R)) | item 4 | 🔶 R side DONE — 8e (`wl_rdriver_visit_consume_gen` + `wl_R_fuel_iterate` + `wl_R_unconditional_exit`, existence-only AC-5d); B-side prerequisite DONE — 8f (reg.B battery × 14 + unified invariance + gated range closure); B visit-consume/fuel iteration next |
| 6 | A-coverage decision + whatever it requires | owner steer / A spec | fork |
| 7 | Global descent dispatch + `WellFounded.fix` assembly + `walk_terminates` | items 1–6 | 2 inc |

**Total: ~8–12 increments. Largest workstream; the critical path to `wlWalkTerminates`.**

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

## Standing constraints (all specs)

Zero-sorry policy; U-7 evidence gates (reachability ≠ termination; witnesses are disposition-only);
AC-5d (no numeric bound here — B.4 separate); design doc §9 same-pass updates; commit format
`feat(M3′c-1): B.2 inc N — …` via `-F` msgfile; probe-first (`lake env lean` against cached oleans);
axiom-clean `[propext, Classical.choice, Quot.sound]`; `lake build WalkLedger` as the corruption gate.