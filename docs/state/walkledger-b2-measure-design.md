# WalkLedger B.2 — termination measure design (resource vs execution accounting)

**Status: DESIGN.** No Lean landed yet; no termination claimed. Mandate 2026-12-18: build the
well-founded termination measure **first**; cycle-return composition lives *inside* it; the six
driver lemmas stay independently-proven transition facts; **no step-count bound (1498) until the
symbolic measure supports it.**

> **Update (2027-01-02):** status line above is historical — termination is CLOSED
> (`wl_walk_full_termination`, unconditional, tag `item7-baseline`) and the item-6 nested dual-fuel WF
> arc is complete (12a/12b/12c). The remaining B.2-side work for cells(R)=T+1 (Gap R-2) is scoped in
> §"Gap R-2 scoping" at EOF: Track 1 seed-count promotion (~2 increments, all machinery has landed
> twins), Track 2 visit-count faithfulness (only if the visit definition is ruled required), Track 3
> assembly.

Supersedes/corrects §9.36.L.2 (`g3-evaluator-design.md:4833–4852`) where noted below. Builds on the
landed substrate in `lean/WalkLedger.lean`: `WalkRegion` enum + `.phase` (execution order 0..6),
`wlStride`/`wlHeadIdx` + `wl_headIdx_succ/lt`, six driver fuel-pop lemmas, `wl_entry_*`.

## 1. Architecture — two accounting systems (the distinction B.2 formalizes)

The machine runs two simultaneous, **non-interchangeable** accountings:

- **Resource accounting** — what is consumed / preserved / transformed / transferred. Fuel markers
  (TMARK@5→L, RUNW@1 + RFWD@6→A, BRUN@7→B, TMARK2@4→R), START@2 (preserved), tape/O.
- **Execution accounting** — how much work remains before halt: cells processed (Ctr/headIdx),
  emission widths, drain remainder.

They interact — fuel depletion gates region transitions; progress tracks cell position — but are not
interchangeable: a fuel marker is not a step, and a processed cell is not a consumed marker. B.2's
job is to give each its **own measure component** and prove their interaction well-founded. This is
the formalization the mandate asks for.

## 2. Three preservation requirements (hard design constraints)

- **R1 — Separate fuel from progress.** TMARK consumption = resource depletion; Ctr advancement =
  cell progression. Neither alone proves termination. The measure keeps them as DISTINCT components;
  the Ctr ledger is evidence of progress, **never** the termination argument (U-7 standing
  constraint, `g3-evaluator-design.md:4962`).
- **R2 — Model slot multiplexing temporally.** A slot's meaning is phase-dependent: slot 5 = TMARK
  during L, then C0KEEP during the A special cell; slot 4 = WREV at entry, TMARK2 by R. No slot is a
  globally typed resource. Fuel-remaining must be indexed by **(phase, slot-role)**, never summed
  across phases.
- **R3 — Width-dependent descent explicit.** The measure accommodates: Ctr advancement,
  carry-independent termination, changing emission widths, the bounded FIN carry loop, DRAIN
  exhaustion. Do **not** force a fixed-cycle induction onto a variable-width machine.

## 3. Reconciliation with §9.36.L.2 (blueprint corrections)

The step-5 blueprint proposed lexicographic *(region phase index, fuel remaining, cycle-label
descent)*. Two corrections from landed evidence:

- **C1 — O-4 fuel correction.** `:4839` says "Total fuel = W = 2T+n+1." Wrong per the O-4
  reconciliation: cells = 2T+n+1 but fuel markers = **2T+n** (A_true is a cell with NO fuel). The
  measure's fuel component counts actual markers (2T+n); A_true appears in *progress* (cells), not
  fuel. This is R1 made concrete: A_true is progress-without-fuel. No formula may cite W as fuel.
- **C2 — Temporal slots.** `:4835` lists fuel stacks as if globally typed. Per R2, the measure
  indexes fuel by phase; slot 5 counts as TMARK only while in L, and its C0KEEP role in A is a
  different resource entirely (not subtracted from L's fuel).

## 4. Measure structure (on the landed substrate)

`μ(c)` = lexicographic triple over ℕ×ℕ×ℕ, each component a descent quantity:

1. **`phasesRemaining(c)`** — reverse phase rank of the current region, `6 − WalkRegion.phase r`, so
   halt = 0 and advancing regions strictly decreases it. A region transition fires when component 2
   hits 0 and this drops. (Defined from the existing `.phase`; no new enum.)
2. **`fuelRemaining(c)`** — remaining markers of the CURRENT phase's fuel slot, phase-indexed per R2.
   Decreases at each driver some-step (the six driver lemmas are the transition facts it rides); on
   exhaustion the region transitions and component 1 drops.
3. **`cellWork(c)`** — width-aware within-cell descent (**the crux**, §5).

Descent obligation: every `walkPhaseTM.step` strictly decreases `μ` lexicographically; termination
then follows from well-foundedness of the lex order on ℕ×ℕ×ℕ. B.2 statement shape (per §9.36.L.2
`:4850`, final at landing): `walk_terminates (inst : WalkInstanceValid) : ∃ N, halted (iterateWalk
inst N)` — existence only; the *bound* is B.4's job and stays separate (AC-5d, no conflation).

## 5. The crux — width-aware `cellWork` (R3)

`cellWork` must decrease every within-cell step **regardless of width**. Candidate framings (to
settle before coding):

- **(a) active-drain remainder** — the length of the stack currently being drained (E-chain emission,
  COMPUTE digit loop, FIN carry, DRAIN |O|). Each drain step pops one element → decreases. Width enters
  only as the *initial* length, never as a fixed cycle count.
- **(b) cycle-label rank** within the region's E1..E10 chain + a sub-loop counter.

Avoid: "steps remaining in a fixed-length cycle" — widths vary per cell (head-digit growth), so no
fixed cycle length exists. The FIN carry loop is bounded by Ctr digit count O(log q) and is
carry-independent (NEWCTR resets carries between cells, WalkPhase.lean:543+); DRAIN is bounded by
|O| ≤ emitted width. This component is the substantial B.2 work — it requires per-label descent
reasoning over the cycle, which is why composition cannot be a standalone lemma (derivation §9 poke
verdict).

### 5.1 Framing decision — SETTLED (2026-12-18, empirically grounded)

**Decision: hybrid — cell-stage rank (primary) ⊕ active-drain remainder (secondary), lexicographic — with a nested depletion treatment for the compute loop.** Neither pure candidate gives strict descent at *every* within-cell step. Grounded by a stack-length dump of one full L cell (`walkPhaseTM` from `cfgWP false`, steps ^140–^192, Fin-27 slot lengths per step):

- **Pure (b) cycle-label rank fails.** The compute phase is a *backward* loop — FUSED(41)→RETAIN(42)→COMPUTE(43)→FUSED(41) — and every drain stage self-loops (RESTORE_C 46→46, NEWCTR 48→48, E3 51→51, E5 53→53, E8 56→56, E10 58→58). A label rank rises on loop-back and is constant inside a drain loop; no sub-loop counter exists in machine state to break the tie. Rejected as primary.
- **Pure (a) drain-remainder fails at push-only steps.** The E-chain interleaves drains with push-only tag emissions (E1/E2/E4/E6/E7/E9 push constants to O; SKELETON pushes [f,t,f]); RETAIN/COMPUTE push to H/lenH/Rc/Rs/SumS/SumC/lenS. On those steps no source stack shrinks, so a bare drain-remainder neither decreases nor is defined.

**Observed cell structure (one L cell, ^140–^192):**
1. **Compute loop** drains STR@14 ∧ CONST@16 ∧ Ctr@17 in lockstep — FUSED pops one from each per iteration (^142→^152: 3,3,3 → 0,0,0), exiting to FIN(44) on all-none. Iteration count = max of the three lengths (cell 2 enters Ctr=4 vs STR/CONST=3 and runs 4 iterations) — data-dependent, exactly the R3 width-dependence. **But** each iteration is three steps: FUSED (drain) then RETAIN + COMPUTE (build — push H/lenH/Rc/Rs, SumS/SumC/lenS; deplete nothing).
2. **FIN / FIN_C** (44,45): carry-out handling, single pass at this instance.
3. **RESTORE_C / RESTORE_S** (46,47): drain Rc@24→CONST@16, Rs@25→STR@14.
4. **NEWCTR** (48): drain SumC@21→Ctr@17, reset carries.
5. **E-chain** (49–58): push-only tags (E1,E2,E4,E6,E7,E9) interleaved with drains lenS@23(E3), SumS@20(E5), lenH@22(E8), H@19(E10) → O@18. E10 exhaustion → DRIVER(59).

**The hybrid (E-chain + restore/newctr phases).** `cellWork(c) = lex(stagesRemaining(c), activeDrainRemainder(c))`:
- **stagesRemaining** — reverse-rank of the current cell-stage in the order FIN < FIN_C < RESTORE_C < RESTORE_S < NEWCTR < E1 < … < E10. Decreases at every push-tag / phase-transition step (the primary carries those).
- **activeDrainRemainder** — length of the stack being drained in the current drain stage (Rc/Rs in restore/newctr; lenS/SumS/lenH/H in E-chain). Decreases by exactly 1 per drain-loop iteration while stagesRemaining is constant (the secondary carries those).

Lex-descent holds at every step of these phases: push-tag/transition steps drop the primary; drain iterations hold the primary and drop the secondary. **R3 satisfied** — width enters only as initial stack lengths, never a fixed cycle count. O@18 grows monotonically within a cell (0→31 in the dump) and is *not* a descent component here; its exhaustion is rDrain-phase work (component roles are region-dependent, §8).

**Compute-loop caveat — the real crux.** The compute phase interleaves one drain step (FUSED pops STR/CONST/Ctr) with two *build* steps (RETAIN; COMPUTE) that deplete nothing. No drain-remainder measure decreases at a build step, so **a uniform per-step lex descent cannot cover the compute loop** — chasing such a lemma is a dead end. Resolution: cellWork's compute component is **remaining depletion** `|STR@14| + |CONST@16| + |Ctr@17|`, a ℕ that strictly decreases at each FUSED (which pops one from each non-empty stack) while the loop continues and is bounded below by 0; RETAIN/COMPUTE are μ-neutral but always route back to FUSED, so the compute loop is well-founded by this depletion even though μ is flat on those two labels. The compute loop thus gets a *nested* well-founded argument; the E-chain/restore phases keep the flat stage⊕drain hybrid. This is the one place cellWork is not a flat per-step descent, flagged so the Lean increment does not attempt a uniform-descent lemma for it.

**Typing note for the Lean increment.** Components 1–2 are `(WalkRegion → …)` / `(WalkRegion → stack → ℕ)`; cellWork needs *label-level* resolution within a region, so it stages as `wlCellStage : Fin 168 → Option ℕ` (cell-cycle labels → stage rank; `none` off-cell) plus a per-stage drain-slot map. `regionOf` stays deferred; cellWork descent lemmas are per-label transition facts on `walkPhaseTM.step`, mirroring the six driver lemmas' style — with the compute-loop depletion component stated as its own well-founded fact rather than folded into the flat lex chain. B and R cell cycles are structurally analogous (reduced-B cluster; R-MAT + R cells) — the stage map covers their label sets too.

**Not claimed:** no descent lemma lands in this increment — it settles §5's framing gate with empirical grounding so the Lean definition is not written against a wrong model. Per-label descent proofs are the next increment and must treat the compute loop via the nested depletion argument (a uniform per-step descent lemma for RETAIN/COMPUTE cannot exist). Judgment call: owner steer welcome to reverse the hybrid or redirect the compute-loop treatment before Lean commits.
## 6. Lean increment sequence

1. Define `wlPhasesRemaining` from `WalkRegion.phase`; prove region-transition drop.
2. Define phase-indexed `fuelRemaining` (R2); tie to the driver lemmas (fuel decreases at some-steps).
3. Settle §5 framing; define `cellWork`; prove per-label within-cell descent.
4. Assemble `μ` + lex-descent theorem → `walk_terminates` shape, **no numeric bound**.
5. Only then: B.4 ledger as the sum of per-region step bounds (separate statement, not conflated).

## 7. Not claimed (evidence gates)

- No termination theorem yet — design only.
- No step-count / 1498 bound until `μ` supports it (mandate).
- No W = 2T+n+1 as fuel (O-4); fuel = 2T+n, A_true is progress-not-fuel.
- Driver lemmas remain independent transition facts — not re-derived here.
- Zero-width A degeneration stays separate; no contamination of general A reasoning.

## 8. Status checkpoint (2026-12-18, post increment 2)

**Landed:** inc 1 `wlPhasesRemaining` + region-transition drop (`f15e942`); inc 2 phase-indexed
`fuelRemaining` (R2) + driver some-step decrease tie (`dc3961d`). All component lemmas `[propext]`.

**Pending:** inc 3 `cellWork` — **framing settled (§5.1, 2026-12-18): hybrid cell-stage rank ⊕
active-drain remainder, empirically grounded; pure label-rank and pure drain-remainder each
rejected.** Next: Lean `wlCellStage` + per-label descent lemmas — compute loop via nested depletion
(§5.1 caveat: RETAIN/COMPUTE deplete nothing, so no flat per-step descent exists there);
E-chain/restore keep the flat stage⊕drain hybrid. Then μ assembly + lex-descent (inc 4),
B.4 ledger (inc 5).

**rDrain nuance (found in inc 2, recorded for durability):** WalkRegion splits R into rMat (phase 4,
^784–^793 handoff) and rDrain (phase 5, ^793→halt = R cells + DRAIN). By elimination the TMARK2-
consuming R cells live in rDrain, so `wlFuelSlot .rDrain = @4`; regionOf confirmation pending.
Consequence for the measure: **fuel hitting 0 does not always transition regions** — within rDrain,
TMARK2 depletes to 0 but DRAIN work (component 3) remains before halt. So the lex-descent's component
roles are region-dependent: fuel drives the L/B transitions, but rDrain→halt is driven by cellWork,
not fuel. The "region transition fires when component 2 hits 0" shorthand (§4) holds for single-fuel
regions only.

## 9. Status checkpoint (2026-12-20, post inc 5g)

**Landed since §8** (`lake build WalkLedger` green post inc 5g; zero sorries; 375
declarations per extract_decls):

- **conversion region** (6a8abed) — first step past the peels: `wl_step3_cons` (QLOOP with a
  head in Q-accumulator@8 pops one marker into register.1, pushes true onto S-marker@11, resets
  the carry field, goes to label 4 / ADV_c — the first step of the QLOOP → ADV_c → FIN_c →
  FLIP_c cycle that consumes one q marker per cycle) + `wlConvStk`, a per-label conversion stack
  shape. The QLOOP exhaustion branch (slot 8 empty → label 7) does not reduce by bare rfl and is
  deferred; the non-exhaustion branch is the prelude-relevant case.
- **inc 3** — cellWork: drain-slot map + `activeDrainRemainder` (§5.1 hybrid stage⊕drain
  framing), cell-cycle step-facts (multi-push tag emissions, E-chain drain loops, between-cell
  restore/newctr drains, compute loop), and the general nested-descent lemma (`wlDepletionL`
  decrease).
- **incs 4a/4c/4d** — termination-measure order + compute-loop nested-descent witness; μ
  assembly (`wlMeasure`, mode-dependent cellWork); chain-mode drain-descent measure core
  (owner req 3).
- **incs 4e–4k** — owner-descent roadmap steps 1–6 step-ties: E3/E5/E8/E10 some-case ties,
  none-case advancement + stagesRemaining descent, push tags, RESTORE_C/RESTORE_S/NEWCTR drains,
  FIN/FIN_C branches, DRAIN tail, compute loop.
- **inc 4l** — mode-transition ordering + first region tie (roadmap step 7): compute→chain
  FUSED(41) all-none → FIN(44) with wlDepletionL = 0; discharges the boundary guard inc 4f
  deferred.
- **incs 4m/4n** — reachability substrate + chain advance/branch lex-descent
  (`wl_chain_advance_descent`); drain-label descent (ff6433d — cycle-return keystone: drain
  labels self-loop while their source slot is active; arbitrary-stack wrappers matching inc 4m's
  interface).
- **inc 4o** (9f0e185) — WF assembly: `wl_chain_reaches_driver` — every chain config reaches
  DRIVER(59) via `WellFounded.fix`. First well-founded induction consumed in the WalkLedger
  track. Roadmap step 7 keystone.
- **inc 4p-A** (68869db) — FUSED mirror-shape operand patterns: eight-pattern coverage of
  FUSED(41)'s operand emptiness across Ctr@17/CONST@16/STR@14, assumption-free ∀-coverage
  (owner ruling 12-19); grounds the compute-loop nested-depletion WF induction (sub-inc C).
- **inc 4p-C** — compute-phase nested-depletion WF assembly (sub-inc C): `wl_fused_step_cases`
  (eight-pattern FUSED step-case over arbitrary stacks, successor components exposed), μ-routing
  ties `wl_retain_routes_compute` / `wl_compute_routes_fused` (RETAIN(42)/COMPUTE(43) never touch
  a wlDepletionL operand — depletion invariant), and the strong-induction assembly
  `wl_fused_reaches_fin` → headline `wl_compute_reaches_fin`: every compute-phase config
  (labels 41/42/43) reaches FIN(44). The §5.1 nested witness: each FUSED pop strictly drops
  wlDepletionL and the μ-neutral pair routes back — IH re-applies at the original bound.
  Axiom-clean `[propext, Classical.choice, Quot.sound]`.
- **inc 4q** — `iterateWalk`/`halted` definitions: the §4 walk_terminates statement shape
  (blocker inventory item 5) lands as code. `wlHalted` (label `none` = halt), `wlIterateWalk`
  (orbit monad from `cfgWalkPhase`, shared with the peel law's `(flip bind step)^[N]` form),
  `wlWalkTerminates` (the statement shape as a Prop def — existence only, AC-5d: no numeric
  bound). Grounding: `wl_step_none_iff` (step-at-halt behavior), `wl_orbit_succ_bind`
  (peel-at-one, bind form), `wl_orbit_none_iff` — both readings of §4's `halted (iterateWalk
  inst N)` are faithful and interchangeable; `wl_drain_none_halted` ties `wlHalted` to the
  first machine-level halt fact. The theorem itself is NOT landed: its descent obligation
  rides blocker items 1–4 (cycle-return composition, B/rMat/rDrain step facts, region
  transitions). Axiom-clean `[propext, Classical.choice, Quot.sound]`.
- **inc 4q-B** — mode-boundary composition: `wl_compute_reaches_driver` — every compute-phase
  config reaches DRIVER(59). Route: inc 4p-C → FIN(44); intermediate extracted via
  `wl_orbit_label_eq_some`; FIN(44) ∈ chain range; inc 4o's chain WF assembly → DRIVER(59);
  orbits compose by `wl_orbit_add` (`Function.iterate_add_apply` + `Nat.add_comm`). First
  composition ACROSS a mode boundary — the compute witness (wlDepletionL drop) and the chain
  witness (stages⊕drain lex drop) chain through FIN(44). Cycle-return proper (SKELETON entry,
  B/rMat/rDrain facts, region transitions) remains gated. Axiom-clean.
- **inc 4q-C** — `wl_skeleton_reaches_driver`: every SKELETON(60) config reaches DRIVER(59). One
  step into FUSED(41) via the landed `wl_skeleton_step` (dependent-stack defeq bridge), then inc
  4q-B's compute-class assembly. Completes the SKELETON→core→DRIVER segment of cycle return —
  blocker item 1's entry-to-exit leg. Per-region fuel iteration (N cell visits via DRIVER TMARK
  pops) remains. Axiom-clean.
- **inc 4r** — `wl_ldriver_visit_return`: one full L cell visit from a marker-present DRIVER(59)
  config returns to DRIVER(59). Composes the driver fuel tie (`wl_ldriver_some`, inc 2) with the
  cycle-return stitch (inc 4q-C) through `wl_reaches_of_step` — the per-visit loop body of fuel
  iteration. T-visit composition (cells(L) = T) gated on: (a) slot-5 invariance along the cell path
  (no δ case for labels 41–58/60 writes slot 5 — verified across the landed step facts; the reached
  config's stack is opaque to reachability, so the battery must land first); (b) WF induction over
  the marker count. Driver-tie docstring + design doc updated same pass. Axiom-clean.
- **inc 4s-1** — slot-5 (TMARK) invariance battery, chunk 1: `wl_tmark_inv_fin`,
  `wl_tmark_inv_fin_c`, `wl_tmark_inv_e1/e2/e4/e6/e7/e9` — eight per-step TMARK@5 preservation
  lemmas for the push-only cell-path labels (FIN 44, FIN_C 45, E1 49, E2 50, E4 52, E6 54, E7 55,
  E9 57). δ audit confirmed: no case for labels 41–58/60 writes slot 5; only DRIVER(59) pops
  TMARK@5. Proof-engineering notes landed in-file: `rw [fact] at hstep` fails across the Λ/Fin 168
  and K/Fin 27 defeq boundaries (implicit transparency) — use Eq.trans + Option.some.inj; slot reads
  after subst close by plain rfl, not simp/rw on Function.update. Remaining battery: drain labels
  (4s-2), compute cluster + SKELETON (4s-3), unified `wl_step_tmark_inv` + orbit lift (4s-4).
  Axiom-clean.
- **inc 4s-2** — slot-5 (TMARK) invariance battery, chunk 2: `wl_tmark_inv_restore_c`,
  `wl_tmark_inv_restore_s`, `wl_tmark_inv_newctr`, `wl_tmark_inv_e3/e5/e8/e10` — seven per-step
  TMARK@5 preservation lemmas for the drain labels (RESTORE_C 46, RESTORE_S 47, NEWCTR 48, E3 51,
  E5 53, E8 56, E10 58). Drain mechanics landed in-file (verified on E3 first, templated ×7):
  eta-bridge the stack into shape form inside hstep (`rw [← heta] at hstep`), `generalize` the
  drained slot + `cases src` to split cons/nil structure inside the hypothesis, ride the shaped
  some/none facts per branch via Eq.trans + Option.some.inj, read slot 5 by rfl. With chunks 1–2,
  every cell-path label except the compute cluster (41/42/43) and SKELETON(60) is covered.
  Axiom-clean.
- **inc 4s-3** — slot-5 (TMARK) invariance battery, chunk 3: `wlFusedStk_eta` (the 8th shape-eta
  bridge, completing the E3/RC/RS/NC/E5/E8/E10 family), `wl_tmark_inv_fused` (41),
  `wl_tmark_inv_retain` (42), `wl_tmark_inv_compute` (43), `wl_tmark_inv_skeleton` (60).
  **Battery coverage complete: every cell-path label (41–58, 60) now has per-step TMARK@5
  invariance.** Cluster mechanics landed in-file: FUSED's inline funext shape bridge does not
  survive the dependent-stack boundary (by_cases hypotheses fail to rewrite the unfolded ite for a
  rcased dependent stack) — `wlFusedStk_eta` + the chunk-2 reverse eta bridge replaces it; RETAIN's
  non-all-some register patterns have no landed explicit facts, so the 8-way register split lands
  fresh rfl step equations with towers copied from `wl_retain_routes_compute` (nested updates must
  be parenthesized — unparenthesized towers mis-parse as over-application). Axiom-clean.
- **inc 4s-4** — orbit assembly: `wlCellPathLabel` (compute 41–43 ∨ chain 44–58 ∨ SKELETON 60 —
  exactly the labels whose δ cases write no slot 5), `wl_step_tmark_inv` (unified per-step TMARK@5
  invariance over the whole cell range — one case-split on the predicate + the 20 battery lemmas),
  `wl_cell_succ_label` (cell-path closure: successors stay in range or exit to DRIVER(59); only
  exit is E10(58) exhaustion — assembled from the routing facts, `wl_chain_advance_descent`, and
  the seven drain descents), and `wl_orbit_tmark_const` (orbit-level slot-5 preservation: TMARK@5
  is constant from an orbit's start to any index whose predecessors are all cell configs —
  including the step INTO DRIVER(59), since the battery's hypothesis sits on the SOURCE label).
  The lift's range hypothesis covers indices < N only; the IH carries the slot-5 equality and the
  hypothesis supplies the cell config at index k for the battery step. Axiom-clean.
- **inc 4s-5a** — fuel-iteration prerequisites: `wl_cell_succ_exists` (every cell-path config has an
  explicit some-successor — assembled from the routing facts, `wl_chain_advance_descent`, and the
  seven drain descents; the existence half Lemma A presupposes) and
  `wl_orbit_cell_upto_first_driver` (range closure: if N is a first-reach index for DRIVER(59) from
  a cell-path config, every j ≤ N has an orbit config in cell range ∪ {59}; induction on j, the
  59-case below N contradicts minimality). Together these discharge `wl_orbit_tmark_const`'s range
  hypothesis: minimality gives label ≠ 59 below N, range closure + Lemma A give cell ∨ 59 at every
  j ≤ N. Axiom-clean.
- **inc 4s-5b** — first-reach extraction + the visit-consume lemma: `wl_orbit_least_label` (any
  reached label has a LEAST orbit index carrying it, no earlier index doing so — least-number
  principle over `wlReachesLabel` via `Nat.find`/`find_spec`/`find_min`, generic over the label)
  and `wl_ldriver_visit_consume` (**one L-cell visit consumes exactly one TMARK**: from DRIVER(59)
  with `marker :: tRest` at slot 5, the orbit reaches a config at label 59 whose slot 5 is
  `tRest`). Pure assembly of pre-landed pieces: driver pop (`wl_ldriver_some`) + first reach from
  SKELETON + range closure (4s-5a) discharging the lift's hypothesis + orbit lift (4s-4) carrying
  slot 5 + `wl_orbit_succ` re-indexing. This is the L-region fuel-iteration loop body. Axiom-clean
  (Classical.choice via Nat.find — standard set).
- **inc 4s-5c** — **the fuel-iteration induction: all L-region markers consumed.** Four
  declarations: `wl_ldriver_some_gen` (driver pop generalized to arbitrary stacks — goal-side
  update-tower rewrite + rfl δ evaluation; rewriting INTO a hypothesis hits the Λ/Fin 168
  implicit-transparency boundary), `wl_ldriver_visit_consume_gen` (visit-consume generalized the
  same way), and `wl_L_fuel_iterate_aux` / `wl_L_fuel_iterate` — **from any DRIVER(59) config, some
  orbit reaches a DRIVER config with TMARK@5 = []**: plain structural induction on the marker list,
  one visit per cons cell, orbits composed via `Function.iterate_add` + `comp_apply` through
  type-directed Eq.trans/congrArg (rcases leaves stacks at abstract K/Γ; rw against
  `some (59 : Fin 168)` there hits the same transparency boundary). With `wl_ldriver_none`, the
  reached empty-TMARK config steps to A-ENTRY(161) — the L-region exit condition. Existence-only;
  no numeric bound (B.4 ledger bound stays separate, AC-5c/5d). Axiom-clean.
- **inc 4t** — **the L-region exit**: `wl_ldriver_none_step` (from ANY config at DRIVER(59) with
  TMARK@5 = [] — opaque stack — one step exists to CONST_DRAIN_A(161), register.1 := none; the
  arbitrary-stack analogue of the wlLDrvStk-shaped `wl_ldriver_none`) and `wl_L_exit_reaches_161`
  (**from any DRIVER(59) config, some orbit reaches label 161**: fuel iteration consumes all
  markers → empty-TMARK DRIVER config → one none-step to 161). This is the exit half of cells(L) =
  T in existence-only form and a component of `wlWalkTerminates`'s L obligation. Proof mechanics:
  rcases leaves slot-5 hypotheses at unreduced projection form (reduce once before simp/exact);
  congrArg's function argument needs an explicit lambda (the `_` placeholder mis-elaborates); rw is
  safe in the exit composition because the fuel-iteration orbit equation's LHS carries a bare cfg
  variable. Axiom-clean.
- **inc 4u** — **descent-tree lift: every cell-path config exits to CONST_DRAIN_A(161)**. Two
  declarations, both pure assembly: `wl_cell_reaches_driver` (every wlCellPathLabel config — compute
  41–43 ∨ chain 44–58 ∨ SKELETON 60 — reaches DRIVER(59), by case analysis over the three
  pre-landed reachability lemmas: `wl_compute_reaches_driver` via FIN 44, `wl_chain_reaches_driver`
  (inc 4o WF fix over wlChainMeasure), `wl_skeleton_reaches_driver`) and `wl_cell_exit_reaches_161`
  (**every cell-path config eventually reaches 161**: reach DRIVER, consume all TMARK markers via
  fuel iteration, one driver-none step to 161; two-phase composition through `wl_orbit_add`). The
  L-region narrative is now closed at the config level in existence-only form — a component of
  `wlWalkTerminates`'s L obligation; full assembly still rides blocker items 1–4. Axiom-clean.
- **inc 5a** — **B/rDrain push-only cell-cycle step facts (blocker item 2, first leg)**. Eight
  labels across B (B1 123, B2 124, E6 125, E7 126, E9 128, SKELETON_B 131) and rDrain (BASE_TT 156,
  SKEL_R 157), all "push tag onto O@18 + goto" with registers untouched — the wl_e1_step /
  wl_e6_step pattern (rfl unfolds δ into the same-slot update tower; `wl_update3_same_slot` collapses
  it; single-push labels ride plain rfl). Storage convention pinned by landed wl_e6_step: each push
  PREPENDS, so O@18 holds the REVERSE of δ source order (B2/BASE_TT source [t,f,f] → storage
  `false :: false :: true`; δ comments describe stream order, lemmas state storage form). Grounding:
  WalkPhase.lean δ code B :1155-1269, R :1319-1486. Not landed (subsequent increments of blocker
  item 2): drain-loop labels (RESTORE_S 121, NEWCTR 122, E8 127, E10 129), branch/pop labels
  (FUSED_B 117, RETAIN_B 118, COMPUTE_B 119, FIN_C 120, DRIVER 130), all of rMat (132–136), and the
  rest of rDrain (137–155). Axiom-clean.
- **inc 5b** — **B drain-loop step facts (blocker item 2, second leg)**. Four labels × some/none:
  RESTORE_S(121) Rs@25→stride@14 (`wl_b_restore_s_some/none`), NEWCTR(122) SumC@21→Ctr@17 with
  exhaustion = carry-reset load → B1 (`wl_b_newctr_some/none`), E8(127) lenH@22→O@18 constant-false
  emission (`wl_b_e8_some/none`), E10(129) head@19→O@18 popped-value emission → DRIVER(130)
  (`wl_b_e10_some/none`). All four are δ-structurally identical to their L twins (47/48/56/58); the
  shaped stack families (wlRSStk/wlNCStk/wlE8Stk/wlE10Stk) are label-independent slot assignments and
  transfer as-is. Bodies derived mechanically from the landed L lemmas by label-token swap
  ((l : Fin 168) tokens only — Fin 27 slots untouched), re-verified against the B δ code
  (WalkPhase.lean :1187-1194, :1195-1211, :1237-1243, :1248-1256). Green first-try. Not landed: B
  branch/pop labels, rMat, rDrain drain battery (same twin pattern — next), descent lemmas (ride the
  B chain WF assembly once every B label has raw facts). Axiom-clean.
- **inc 5c** — **rDrain drain-loop step facts (blocker item 2, third leg)**. Seven labels ×
  some/none: RESTORE_C(142) Rc@24→CONST@16 (`wl_r_restore_c_some/none`), RESTORE_S(143) Rs@25→STR@14
  (`wl_r_restore_s_some/none`), NEWCTR(144) SumC@21→Ctr@17 with exhaustion = carry-reset load → E1
  (`wl_r_newctr_some/none`), E3(147) lenS@23→O@18 constant-false (`wl_r_e3_some/none`), E5(149)
  SumS@20→O@18 popped-value (`wl_r_e5_some/none`), E8(152) lenH@22→O@18 constant-false
  (`wl_r_e8_some/none`), E10(154) head@19→O@18 popped-value → R_DRIVER(155) (`wl_r_e10_some/none`).
  All seven δ-structurally identical to their L twins (46/47/48/51/53/56/58); shaped families
  (wlRCStk/wlRSStk/wlNCStk/wlE3Stk/wlE5Stk/wlE8Stk/wlE10Stk) transfer as-is. Bodies derived
  mechanically by label-token swap, re-verified against the rDrain δ code (WalkPhase.lean
  :1365-1455). Green first-try. Not landed: rDrain compute cluster (FUSED_R/RETAIN_R/COMPUTE_R —
  dual-fuel), R_DRIVER(155) TMARK2@4 fuel structure, rMat, B branch/pop labels; descent lemmas ride
  the per-region chain WF assemblies. Axiom-clean.
- **inc 5d** — **rDrain FUSED_R step-fact battery (blocker item 2, fourth leg)**. Seven-case
  battery for the compute-cluster entry point at label 137: every none/some combination of the three
  operand pops (Ctr@17/CONST@16/STR@14). All-none → FIN_R(140) (`wl_r_fused_allnone`, termination
  base case); every nonempty combination → RETAIN_R(138) with operands shrunk by one head
  (`wl_r_fused_some` + five mixed-case lemmas: const_only/str_only/ctr_const/ctr_str/const_str).
  δ-structurally identical to L's FUSED(41) battery (WalkPhase.lean :1320-1327 vs :482-490);
  wlFusedStk transfers as-is; bodies derived mechanically by label-token swap. Green first-try.
  Survey note: all three drivers (L 59 / B 130 / R 155) already had raw facts pre-5a
  (`wl_ldriver_*`/`wl_bdriver_*`/`wl_rdriver_some/none`). Not landed: RETAIN_R(138)/COMPUTE_R(139)/
  FIN_R(140)/FIN_C_R(141) (L twins wl_retain_step/wl_compute_step/wl_fin_*/wl_fin_c_*), rDrain E-chain
  push-only labels (E1 145, E2 146, E4 148, E6 150, E7 151, E9 153 — L twins wl_e1_step etc.), B
  compute cluster (reduced variants — no pure token-swap path), rMat. Axiom-clean.
- **inc 5e** — **rDrain front-end completion + E-chain (blocker item 2, fifth leg) — rDrain raw-fact
  coverage COMPLETE**. Twelve lemmas: RETAIN_R(138) lockstep (`wl_r_retain_step` — the all-nonempty
  outcome of FUSED_R), COMPUTE_R(139) (`wl_r_compute_step` — dual-sum + carry load, self-loop to
  FUSED_R), FIN_R(140)/FIN_C_R(141) carry-out branch pairs (`wl_r_fin_true/false`,
  `wl_r_fin_c_true/false`), E-chain push-only E1(145)/E2(146)/E4(148)/E6(150)/E7(151)/E9(153)
  (`wl_r_e1_step` ... `wl_r_e9_step`). All δ-structurally identical to their L twins (WalkPhase.lean
  :1328-1446 vs :497-621); wlRetainStk/wlComputeStk/wlFinStk transfer as-is; bodies derived
  mechanically by label-token swap. Green first-try. **rDrain region now covered at the raw δ level
  end-to-end**: drivers (pre-existing) + FUSED battery (5d) + front-end/E-chain (this) + drain
  battery (5c) + BASE_TT/SKEL_R push-only (5a). Not landed: B compute cluster (reduced variants —
  hand-crafted), rMat (new shaped families needed), all descent lemmas. Axiom-clean.
- **inc 5f** — **B compute-cluster step facts (blocker item 2, sixth leg) — first HAND-CRAFTED
  increment of the post-L workstream; B raw-fact coverage COMPLETE**. Twelve lemmas + three shaped
  families (wlBFusedStk/wlBRetainStkNoRs/wlBRetainStkRs), δ WalkPhase.lean :1156-1186:
  FUSED_B(117) five-case battery (`wl_bfused_allnone`/`bsome`/`ctr_only`/`str_only`/`ctr_str`) —
  two operand pops (Ctr@17, STR@14), reg.B passes through UNPOPPED ("y? ≡ none" is a region
  invariant, not an assumption raw facts may make); all-none splits on reg.B emptiness → FIN_C(120)
  (base case; B skips FIN) or RETAIN_B(118). Reduction caveat: with reg.A = none the `allNone`
  match must inspect reg.B — arbitrary-v statements leave δ STUCK on a non-constructor scrutinee, so
  str_only uses the concrete region-invariant register while the Ctr-present lemmas (short-circuit at
  reg.A = some) keep arbitrary v. RETAIN_B(118) four register-shape lemmas (`wl_bretain_step_some_
  none`/`none_some`/`some_some`/`none_none`) — H@19 + lenH@22 pushes, Rs@25 on s?-some only (no Rc
  branch); covers every FUSED_B successor shape 1:1. COMPUTE_B(119) (`wl_bcompute_step`) — SumC-only
  advance + carry load (carryS dead), self-loop; bare rfl. FIN_C(120) pair (`wl_bfin_c_true/false`) —
  push true digit when set, goto RESTORE_S(121) either way; bare rfl. **B region now covered at the
  raw δ level end-to-end**: drivers (pre-existing) + push-only (5a) + drain battery (5b) + compute
  cluster (this). Not landed: rMat (new shaped families), all descent lemmas. Axiom-clean.
- **inc 5g** — **rMat step facts (blocker item 2, seventh leg — the LAST region); rMat raw-fact
  coverage COMPLETE, and with it ALL of blocker item 2**. Eleven lemmas + five shaped families
  (wlRMatSelStk/PfAStk/PfBStk/PtAStk/PtBStk), δ WalkPhase.lean :1271-1318, hand-crafted (no L twin
  has raw step facts — MAT_L_BRANCH(36) is uncovered too). MAT_R_BRANCH(132) three-way dispatch on
  the BLANK selector @26 (`wl_rmat_branch_none`/`false`/`true`): pop/push-back idiom (raw tower =
  double update at 26, net stack identity), none → halt (mathlib `halt` yields label `none` — HALTED
  config, mirrors wl_drain_none's shape), false → PF drain(133), true → PT drain(135). PF2_A(133)/
  PT2_A(135) (`wl_rmat_pf2_a_some/none`, `wl_rmat_pt2_a_some/none`): drain buffers PF@12 / PT@13
  into SCR@11, self-loop; exhaustion → the B-stage. PF2_B(134)/PT2_B(136) (`wl_rmat_pf2_b_some/
  none`, `wl_rmat_pt2_b_some/none`): DUAL-push materialization — drained bit re-pushed into CONST@16
  AND PF@12 / PT@13 (three-slot tower, by_cases cascade at @11/@16/@12 or @11/@16/@13); exhaustion →
  R_DRIVER(155) (§E retarget; P6 had halt here). Green first-try. **All four post-L regions now
  covered at the raw δ level end-to-end**: L (pre-existing) + B (5a/5b/5f) + rDrain (5a/5c/5d/5e) +
  rMat (this). Not landed: all descent lemmas, TMARK2@4 story, A-section dual-fuel, region
  transitions as machine facts. Axiom-clean.

**What this is NOT** (evidence gates §7 + U-7 standing constraint): inc 4o lands REACHABILITY of
DRIVER(59) from chain configs — not `walk_terminates`, not a step-count bound. The Ctr ledger
remains evidence of progress; the lexicographic measure must independently establish well-founded
descent.

**Next (per §6 sequence + the in-file blocker inventory):** complete the descent obligations for
`wlWalkTerminates` — statement shape exists (inc 4q), mode-boundary composition landed (4q-B),
cell-core segment closed (4q-C), per-visit loop body landed (4r), the slot-5 invariance battery is
COMPLETE (4s-1/2/3: every cell-path label 41–58/60 covered), the orbit assembly landed (4s-4:
unified invariance + cell-path closure + orbit-level TMARK preservation), and the fuel-iteration
prerequisites landed (4s-5a: successor existence + range closure up to first DRIVER), the
visit-consume loop body landed (4s-5b: least-reach extraction + one-TMARK-per-visit), and the
fuel-iteration induction landed (4s-5c: arbitrary-stack generalization + marker-list recursion →
TMARK empty), the L-region exit landed (4t: DRIVER configs reach CONST_DRAIN_A 161), and the
descent-tree lift landed (4u: every cell-path config reaches 161 — the L region drains, existence-
only). The L-region story is COMPLETE at the config level. The B/rMat/rDrain workstream is COMPLETE
at the raw δ level (5a: push-only step facts for B + rDrain; 5b: B drain-loop battery; 5c: rDrain
drain battery; 5d: rDrain FUSED_R battery; 5e: rDrain front-end + E-chain — rDrain COMPLETE; 5f: B
compute cluster — B COMPLETE; 5g: rMat selection-branch + PF/PT materialization handoff with exits
retargeted to R_DRIVER 155, new shaped families at @11/@12/@13/@16/@26 — rMat COMPLETE). **Blocker
item 2 (raw step facts for every post-L label) is now fully landed.** Remaining: all descent
lemmas, TMARK2@4 —
seeded by B's DRIVER exhaustion push, consumed one per R cell; empty → BASE_TT → DRAIN → halt. Then
A-section
dual-fuel workstream and region transitions as machine facts (blocker items 1–4) gate
`wlWalkTerminates`'s full assembly.
Then B.4 ledger bound (AC-5c/5d — separate statement, never conflated). Boundary-contract functions,
fuel-pop law / W decomposition remain gated; the start@2 consumption audit is discharged
(2026-12-24 — preservation theorem `wl_cp_window_restores_start` + exclusion battery
`m_touches_2_false`). `wlPhasesRemaining`
(WalkRegion → ℕ = 6 − phase) and `wlFuelRemaining` exist config-indexed; regionOf's tie to step
transitions is still deferred in-file ("rides a later increment").

**inc 6a (2026-12-20, first phase of the owner weave — Spec 2 item 1):** TMARK2 slot-4 invariance
over rMat. Five eta bridges for the rMat shaped families + five per-label invariance batteries
(labels 132–136: `step cfg = some cfg' → cfg'.stk 4 = cfg.stk 4`), mirroring the wl_tmark_inv_*
mechanics. δ audit against code (WalkPhase.lean:1271–1318): no rMat label writes @4. Successor
labels verified against the landed 5g facts — all four A/B "some" cases are SELF-LOOPS (drain
iterations); only none advances. The weave order is owner-picked: **2 → 4 → partial 1 → 3 → rest of
1** (specs: `docs/state/walkledger-spec-{tmark2,region-transitions,descent-wf,a-dual-fuel}.md`,
committed in 31a708b). Next in the TMARK2 track: generalized R-driver pop (opaque stacks),
BASE_TT→DRAIN→halt exit-chain attachment, seeding accounting pin; fuel iteration rides the descent
spec's rDrain cycle-return.

**inc 6b (2026-12-20, TMARK2 track — Spec 2 item 2):** generalized R-driver facts for opaque stacks:
`wl_rdriver_some_gen` (TMARK2@4 = marker::tRest → SKEL_R(157), @4 := tRest) + `wl_rdriver_none_step`
(any config at label 155 with @4 = [] → one step to BASE_TT(156)). Direct mirrors of the L versions —
twin derivation, green first-try. These are the visit-consume + exit-detection primitives for cells(R);
the fuel iteration (Spec 2 item 3) and exit-chain attachment (item 4) consume them.

**inc 6c (2026-12-20, TMARK2 track — Spec 2 item 4):** rDrain exit chain BASE_TT→DRAIN→halt.
`wl_drain_some_gen` + `wl_drain_none_step` (opaque-stack mirrors of the 6b driver facts) +
`wl_drain_reaches_halt` (induction on O@18; nil = one none-step, cons = generalized drain step + IH,
composed via iterate_add + comp_apply) + `wl_R_exit_reaches_halt` (full chain: from ANY config at
R_DRIVER(155) with TMARK2@4 = [], some orbit reaches a halted config — 2 steps + k drain steps).
Conditional exit only: the unconditional version rides the fuel iteration (Spec 2 item 3, deferred to
partial 1 per the weave). All four green first-try; baseline axiom profile.

**inc 6d (2026-12-20, Spec 4 survey + TMARK2 item-5 re-scope):** correction-cluster δ trace pins the
execution order: prelude materialization (38/40) → CTR_SEED(159→160, seeds Ctr@17 from STR@14,
resets c4/c5) → L-DRIVER(59) none → CONST_DRAIN_A(161, discards CONST@16) → A-ENTRY(79, RUNW@1 mode
branch) → [A per-cell loop] → MAT_SEL(116): bit false→GEN_MF_A(162) / true→GEN_MT_A(164) (GEN chain,
correction #8) → GEN_SKEL(166) → FUSED(61); **bit none → B DRIVER(130) = the A→B edge**. Two stale
WalkPhase comments fixed in place (:623 L-DRIVER target, MAT_SEL "halt" claim); a third (DUP_B :330)
noted for the B.4 prelude work. Bonus landing: `wl_mat_sel_exit_bdriver_gen` + `_gen_mt_gen` +
`_gen_mf_gen` — full δ coverage of MAT_SEL(116), previously fact-less; all green first-try, baseline
axioms. TMARK2 item 5 (seeding accounting) re-scoped to the B.4 track: repair(26)/DUP_A(27)/DUP_B(28)
carry no step facts and the full cells(R)=T+1 claim needs a slot-4 invariance battery across labels 29–130 — ledger-arithmetic work, not a standalone pin.

> **Correction (2026-12-24):** the "carry no step facts" claim above is stale — all three labels now
> have full δ coverage + reaches families: `wl_repair_some/none_gen` (:14473/:14486) +
> `wl_repair_reaches_27` (:15236), `wl_dup_a_some/none_gen` (:14499/:14512) +
> `wl_dup_a_reaches_28` (:15289), `wl_dup_b_some/none_gen` (:13853/:13870) +
> `wl_dup_b_reaches_29` (:14081); slot-26-preserving `_p26` variants of both reaches families also
> landed (:19418/:19471). Slot-4 exclusion battery landed (`m_touches_4_false`, decide-exhaustive):
> the machine-wide writer set is exactly {26, 28, 130, 155} — the preservation window (labels 29–129)
> is a machine fact. Remaining B.4 prelude-facts item: the DUP-chain slot-accounting induction
> (@4 = reverse(TMARK), @5 restored at CP_A entry).

> **Update (2026-12-24, commit 892645c):** the DUP-chain slot-accounting induction landed — four
> shaped links + headline composition: `wl_acc_drain_clears_residue` (25→26: SCR@9 conversion
> residue discarded, @4/@5/@6 passed through), `wl_repair_drains_wrev` (26→27: WREV@4 drains onto
> RFWD@6 in reverse-pop order — with o = reverse(w) at entry, RFWD receives w in original order,
> List.reverse_reverse), `wl_dup_a_copies_tmark` (27→28: TMARK@5 drains onto SCR@9),
> `wl_dup_b_seeds_tmark2` (28→29: dual push copies every element to BOTH stacks; combined with
> link 2 the double reversal cancels — TMARK2@4 receives exactly TMARK's content t), composed by
> `wl_prelude_dup_loading` (headline: from ACC_DRAIN(25) with @4 = w_rev, @5 = t pinned, some orbit
> reaches CP_A(29) with @4 = t, @5 = t, @6 = w_rev.reverse ++ e6, @9 = []). All five axiom-clean;
> census 62/62. B.4 prelude-facts item DISCHARGED: at CP_A entry TMARK2@4 holds exactly T markers,
> so B DRIVER(130)'s +1 push (`wl_bdriver_none`) makes cells(R) = T+1 once the preservation window
> (labels 29–129 — machine fact via `m_touches_4_false`) is composed into the count; ledger-
> arithmetic remainder only, no new δ facts needed. Build lesson logged: simp unfolds
> Function.update into a DEPENDENT dite (Γ-indexed stk) and refuses to reduce it — kernel rfl does;
> trailing-rfl pattern for all tower read-offs + append shuffles.

> **Update 2 (2026-12-24, slot-4 structural lift):** the window-invariance half of item 5 discharged
> WITHOUT a per-label battery: `stepAux_stk4_preserved` (Stmt-tree induction — arms with
> `touches4 = false` preserve TMARK2@4 through `stepAux`; push/pop read-offs at k ≠ 4 via
> `simp [Function.update, h4k]`, branch needs TWO IH binders, Lean 4 cases Bool `false`-first) +
> `wl_step_preserves_tmark2` (label-level; `FinTM2.step` unfolds by rfl on constructor literals —
> `FinTM2.step := Turing.TM2.step tm.m`, mathlib Computable.lean:43/97) +
> `wl_step_preserves_tmark2_of_ne` (window consumption via `m_touches_4_false`). Lemma names worth
> keeping: `Bool.or_eq_false_iff` (core @[simp], the or-extraction), `decide_eq_false_iff_not`
> (mathlib, decide-to-negation). cells(R)=T+1 accounting now complete except orbit-route composition
> (CP_A → B exhaustion): entry census + DUP-chain loading + window invariance + B-driver seed all
> proven. Probe checkpoint: lean/probe-slot4-lift.lean; WalkLedger header provenance note updated.

> **Update 3 (2026-12-24, orbit-level lift + route map):** grounding the orbit-route composition
> produced two results. (a) `wl_orbit_tmark2_const_nonwriters` landed — orbit-level slot-4
> invariance generalizing `wl_r_orbit_tmark2_const` from the rDrain cell path to the machine-wide
> writer set {26, 28, 130, 155} (new predicate `wlNonWriter4`; verbatim mirror of the r-version
> peel via `wl_orbit_succ_bind`, each step discharged by `wl_step_preserves_tmark2` +
> `m_touches_4_false`). Green first-try; probe checkpoint lean/probe-orbit-stk4.lean (imports the
> WalkLedger olean — `lake build WalkLedger` once to refresh it). (b) Route map: the finite-leg
> skeleton 25 → 29 → 31 → 36 → 59 → 79 → 92 → 89 is FULLY landed — `wl_prelude_dup_loading` /
> `wl_cp_b_reaches_31` / PUSH_ONE single step / `wl_psv_loop_reaches_36` (gate-free) /
> `wl_mat_ctr_seed_reaches_driver` (gate: BLANK@26 = b::rest, threads from PEEL_BLANK per the inc
> 8l gate note) / `wl_L_fuel_iterate` (consumes TMARK@5 → []) / `wl_L_exit_reaches_79` /
> `wl_A_entry_path_reaches_cluster_gen` (gate-free) / `wl_A_cluster_span_reaches_89_reg`. POST_S(89)
> hands off disjunctively (`wl_A_region_exit`): zero-width (@10 = [] or true-head) → DRIVER(130)
> direct in one step; dual-fuel (false-head) → AW_A(87) drain pipeline → MAT_SEL(116) → GEN chain →
> A-loop re-entry — per-cell ITERATION, wlADualFuelMeasure descent territory, not a finite stitch.
> All route labels are non-writers, so the orbit lift threads @4 = t through any such orbit; the
> next increment is the skeleton stitch (≈6 `wl_orbit_add` peels + @26 gate threading), landing
> "some orbit reaches POST_S(89) with @4 = t" — one disjunctive step from the B-driver seed.

> **Update 4 (2026-12-25, scope correction + J1 leg landed):** grounding the stitch corrected its
> shape: the orbit lift `wl_orbit_tmark2_const_nonwriters` carries TMARK2@4 only when every
> intermediate config's label is supplied as a non-writer, and the ∃-form reachability lemmas do
> not expose intermediate labels — so the stitch needs **per-region range-closure lemmas**, not just
> `wl_orbit_add` peels. The L and rDrain regions have them (`wl_cell_succ_label` /
> `wl_r_cell_succ_label`); PSV/MAT/A-entry did not. Increment 1 landed: `wlPsvCycleLabel` (labels
> 32–35) + `wl_psv_cycle_succ` (unified successor audit — liveness + range in one case-split; the
> cycle has a single exit, LOOP-nil → 36) + `wlNonWriter4_of_psv_cycle` + `wl_psv_orbit_upto_mat`
> (mirror of the r-version closure) + **`wl_psv_leg_tmark2`**: from LOOP(32), some orbit reaches MAT
> dispatch(36) carrying TMARK2@4 unchanged (least-label + closure + orbit lift). Green; probe
> checkpoint lean/probe-psv-closure.lean. Probe lessons: `decide` inside anonymous-constructor
> elaboration against a def-headed ∃ goal loses numeral ascriptions — use explicit
> `(by decide : (l : Fin 168) ≠ (w : Fin 168))`; `wlOrbitLabel N cfg = c.l` directly after the
> orbit rewrite (no `some` wrapper — `.l` is already an Option); Or-chain + `rfl` closes cycle-label
> disjunctions on open terms where `decide`/`simp` refuse. Remaining closures: MAT cluster
> (36 → 59), L fuel iterate (has machinery — check reuse), A entry path + cluster span (79 → 89).

> **Update 5 (2026-12-25, MAT drain closure + J2a leg landed):** increment 2 landed —
> `wlMatDrainLabel` (post-dispatch labels {37, 38, 39, 40, 159, 160}) + `wl_mat_drain_succ`
> (unified successor audit: PF branch 37→38, PT branch 39→40, both merging at 159; CTR seed
> 159→160→**59**; every drain a pure self-loop from landed generic δ facts) +
> `wlNonWriter4_of_mat_drain` + `wl_mat_orbit_upto_driver` (closure mirror) + **`wl_mat_leg_tmark2`**:
> from MAT dispatch(36) with BLANK@26 = b :: rest, some orbit reaches L-DRIVER(59) carrying TMARK2@4.
> Design note: label 36 is excluded from the closure range — its δ empty-@26 branch halts (no
> some-successor), so the dispatch step is peeled separately under the gate; the reachability witness
> composes directly from the post-dispatch config (`wl_mat_pf_a_reaches_38` / `wl_mat_pt_a_reaches_40`
> → `wl_mat_pf_b/pt_b_reaches_159` → `wl_ctr_seed_reaches_59`). Green in two probe rounds; checkpoint
> lean/probe-mat-closure.lean. New probe lessons: (1) a projection from an anonymous constructor
> (`⟨...⟩.stk`) fails elaboration without a type ascription — write `(⟨...⟩ : walkPhaseTM.Cfg).stk`;
> (2) after `rcases cfg` + `subst`, the goal's cfg prints in structure-eta form and
> `rw [wl_orbit_add h]` fails its kabstract syntactic precheck against a constructor-form hypothesis —
> compose at term level instead (`(wl_orbit_add (M := N₁) h1).trans hc'orbit`); refine/unification
> handles the eta fine. Remaining closures: L fuel iterate (verify reuse of `wl_cell_succ_label`),
> A entry + cluster span (79 → 89).

> **Update 6 (2026-12-25, L-region closure + J2b leg landed):** increment 3 landed — and it was the
> cheapest closure yet. `wlLRegionLabel` (cell path ∨ DRIVER(59) ∨ CONST_DRAIN_A(161)) +
> `wl_l_region_succ` (successor audit reusing the **landed** cell-path machinery as-is:
> `wl_cell_succ_exists` for liveness + `wl_cell_succ_label` for the range conclusion; driver split on
> TMARK@5 — cons → SKELETON(60) via `wl_ldriver_some_gen`, nil → 161 via `wl_ldriver_none_step`;
> 161 split on CONST@16 — self-loop / exit at 79) + `wlNonWriter4_of_l_region` +
> `wl_l_orbit_upto_aentry` (closure mirror) + **`wl_L_leg_tmark2`**: from any config at L-DRIVER(59),
> some orbit reaches A-ENTRY(79) carrying TMARK2@4. Two economy findings: (1) the chain-label
> predicate is an **interval** (`44 ≤ l.val ≤ 58`), so the non-writer proof for 15 chain labels rides
> `omega` between the writer clusters {26, 28} / {130, 155} — no per-label decide battery; (2) unlike
> the MAT leg, **no step is peeled** — the leg starts at 59, which is inside the range, so the orbit
> lift applies directly with no dispatch gate. Reachability witness: `wl_L_fuel_iterate` (consume
> TMARK@5 to []) composed with `wl_L_exit_reaches_79`. Green in two probe rounds (the only real trap:
> Or-chain nesting depth — the goal's left disjunct is the range def itself, so every "in range"
> conclusion needs one more `Or.inl` than a flat disjunction would); checkpoint lean/probe-l-closure.lean.
> Remaining closure: A entry + cluster span (79 → 89) — then the full 25→89 stitch assembly.

> **Update 7 (2026-12-25, A-entry segment closure + J3a leg landed):** increment 4 landed — J3 split
> in two: **J3a** (entry segment 79 → 92) now, **J3b** (span 92 → … → 89) deferred. `wlAEntrySegLabel`
> ({79, 80, 81, 82, 83, 84, 90, 91}) + `wl_a_entry_seg_succ` + `wlNonWriter4_of_a_entry_seg` +
> `wl_a_entry_seg_upto_92` (closure mirror) + **`wl_A_entry_leg_tmark2`**: from any config at
> A-ENTRY(79), some orbit reaches FUSED_S(92) carrying TMARK2@4. Witness: the landed
> `wl_A_entry_path_reaches_cluster_gen` (zero-width 79→82→83→84→CC-chain→92 or dual-fuel
> 79→80→81→84→…). Design note — **the invariant-threaded halt-edge discharge**: SKEL_G(84) with
> @10 = [] diverts to the FUSED-cluster variant at label 61, outside the range; but on any orbit from
> 79 that branch is unreachable (ENTRY pushes true/false onto @10; every drain fact in the segment
> preserves @10 — SKEL_G's some-step writes @10 but nets to identity on it). So instead of peeling
> (MAT pattern) or range-exclusion, the audit threads a **conditional stack-shape invariant**
> `c.l ≠ some 79 → c.stk 10 ≠ []`: vacuous at ENTRY itself, established by each step's RHS read-off,
> and the 84-nil branch dies by contradiction — the audit stays total with no extra range labels.
> Non-writer battery rides the interval helper `wlNonWriter4_of_label_in_79_91` (all eight labels in
> [79, 91]; omega between writer clusters — no per-label decide). Green in two probe rounds;
> checkpoint lean/probe-a-closure.lean. New probe lessons: (1) `decide` refuses types containing free
> variables **even when the truth value is constant** (`(⟨some 80, v, S⟩).l ≠ some 79`) — use the
> explicit `fun heq => absurd (Option.some.inj heq) (by decide)`; (2) Function.update tower read-offs
> at a ≠ index are **definitionally true** on literal Fin equality — `exact h10` closes them directly,
> while `simp [Function.update]` actually gets stuck on the unfolded dite forms; (3) a bare anonymous
> constructor under a projection in a `have` type annotation fails elaboration ("expected type could
> not be determined") — inline the lambda at the application site where the expected type flows from
> the lemma signature. Remaining: **J3b span segment** (92 → 89: FUSED 8-way shape split via
> RETAIN(93), FIN(95)/legs(97), SV-pass(99/101), SE-chain {104–109} — multi-stack shaped δ with
> measure descent, a different machinery class) — then the full 25→89 stitch assembly.

> **Update 8 (2026-12-25, A-span segment closure + J3b leg landed):** increment 5 landed —
> **J3b** (span 92 → … → 89). `wlASpanLabel` (explicit 24-label Or-chain [92, 115]) +
> `wl_a_span_succ` + `wlNonWriter4_of_span_label` + `wl_a_span_upto_89` (closure mirror) +
> **`wl_A_span_leg_tmark2`**: from any config at FUSED_S(92), some orbit reaches POST_S(89)
> carrying TMARK2@4. Witness: the landed `wl_A_cluster_span_reaches_89_reg` (depletion loop +
> FIN/RS/NC/SV + SE chain). Design note — **no halt-edge, no invariant**: every span successor
> stays in [92, 115] ∪ {89} (the only exit is SE14's nil-case at 115 → 89), so the closure is a
> plain range mirror with NO conditional stack-shape threading (contrast J3a's @10 invariant).
> Range as an explicit Or-chain beat both `interval_cases` ("unsupported type Fin 168") and
> `fin_cases` (wraps substituted Fin literals in beta-redexes `(fun i => i) ⟨0, ⋯⟩` that block
> omega filtering and misalign bullets); rcases-with-rfl dispatch is the proven J3a pattern.
> Shaped labels (92: wlFusedStk @17/@16/@14; 97: wlRSStk @25/@14; 98: wlNCStk @21/@17) rewrite
> the stack into shape form via a **concrete-typed funext lemma** (`show ∀ T : Fin 27 → List Bool,
> …` applied to the rcases'd `S : (k : K) → List (Γ k)`): the defeq bridge is essential because
> simp on ite conditions over record-field-typed stacks stalls at implicit transparency. New probe
> lessons: (1) Bool `cases` orders constructors [false, true] — use named `with | false => … |
> true => …` patterns; (2) the SV/SE `_some_gen` facts take cons variables BEFORE the stack
> argument (`v b rest S h`) — argument-order mismatches surface as "expected Bool" type errors;
> (3) the last Or-chain disjunct is a bare equality — `Or.inr × 23 + rfl`, no `Or.inl` wrapper
> (off-by-one at the chain tail); (4) `rw` does not delta-unfold defs when matching occurrences —
> bridge `wlOrbitLabel N cfg = some 89` to the bind form with a defeq `have` before rewriting;
> (5) implicit-argument witnesses: pass `(cfg := cfg)` explicitly when the first explicit argument
> is a hypothesis mentioning cfg. Green in five probe rounds (104 → 95 → 64 → 3 → 0 errors);
> checkpoint lean/probe-b-span.lean. Remaining: **the full 25→89 stitch assembly** (chain the
> landed legs MAT → L → A-entry → A-span + the B-region legs into one TMARK2-carrying corridor).

> **Update 9 (2026-12-25, skeleton-stitch assembly landed — inc 6):** increment 6 landed —
> **`wl_A_corridor_tmark2`**: from CP_A(29) with cons-shaped BLANK@26 (`blank :: rest26`), some
> orbit reaches POST_S(89) carrying TMARK2@4 unchanged. Route over the Update-3 skeleton:
> 29 →(CP leg) 31 →(PUSH_ONE step) 32 →(PSV leg) 36 →(MAT leg, gate consumed) 59 →(L leg) 79
> →(A-entry leg) 92 →(A-span leg) 89 — six landed legs chained by `wl_orbit_add` peels.
> New machinery (minimal, all mirrors): **`wl_step_stk26_preserved`** (per-step exact @26
> preservation outside {2, 36, 132} — generic-path pattern: hred + `m_touches_26_false` +
> `stepAux_stk_26`) and **`wl_orbit_stk26_const`** (exact-value orbit lift, mirror of
> `orbit_26_nonempty` with per-prefix label exclusions). CP mini-package: `wlCPLabel` {29, 30} +
> successor audit (total — no halt-edge; exit at PUSH_ONE(31)) + closure mirror. Dual-carry legs
> **`wl_cp_leg_tmark2_p26`** (29 → 31) and **`wl_psv_leg_tmark2_p26`** (32 → 36), each carrying
> TMARK2@4 AND BLANK@26 via the two lifts on the same least-reach orbit.
> - **Design note — why the `_p26` reachability witnesses don't carry the gate**: their @26
>   conjuncts are about the *witness* config (at step k), not the *least-reach* config (at N ≤ k)
>   that the closure/lift dance produces. The exact-value lift supplies @26 on the same orbit as
>   @4 — one orbit, both conclusions, no witness mismatch. The `_p26` family stays useful for
>   entry-anchored assemblies (e.g. `wl_prelude_reaches_mat_p26_reg`, which discharges the gate
>   by construction from label 0).
> - **Corridor starts at CP_A(29), not entry**: labels 26/28 are slot-4 writers (REPAIR drains
>   WREV@4, DUP_B loads TMARK2@5 → @4), so the prelude *transforms* @4 rather than carrying it —
>   `wl_prelude_dup_loading`'s shaped conclusion (@4 := t) is the upstream fact; the corridor's
>   job starts post-DUP. Minimal conclusion: label 89 + @4 carried; downstream @26 nonemptiness
>   is free via `orbit_26_nonempty` (unconditional lift).
> - **Probe lessons (Λ-transparency cluster)**: `Λ := Fin 168` is a def, and three failure modes
>   trace to it: (1) `decide` fails to synthesize `Decidable (some 29 = some 30 ∨ …)` at Option-Λ
>   type — finish with explicit `Or.inl/inr rfl` instead; (2) `rw` through a constructor-literal
>   bind term (`some {l := some 31, …} >>= step`) fails occurrence search at implicit transparency
>   ("not type-correct under the implicit transparency level") — use atomic-pattern rws
>   (`wl_orbit_succ_bind`, then the reachability equation) + defeq `exact`; (3) fresh-annotated
>   constructor literals elaborate fine as terms (the friction is rw's pattern re-elaboration, not
>   term formation). Also: `stepAux` is Mathlib's `Turing.TM2.stepAux` — needs
>   `open Turing StateTransition TM2 Stmt`; rcases'd configs need the `cases l` + ∀-binder
>   clean-typed hred pattern (`step_26_nonempty`'s shape) because the destructured stack carries
>   `(k : K) → List (Γ k)` projections. Green in four probe rounds (15 → 3 → 3 → 0 errors);
>   checkpoint lean/probe-c-corridor. Remaining for cells(R)=T+1: prelude segment (25→29, shaped
>   @4 := t) + corridor + B-driver seed composition.

> **Update 10 (2026-12-29, skeleton-stitch arc inc 7 — route stitch):** `wl_prelude_corridor_tmark2`
> composes the two landed endpoints: ACC_DRAIN(25) with nonempty @26 ⇒ POST_S(89) carrying TMARK2@4 = t.
> Leg 1 `wl_prelude_dup_loading` (shaped @4 := t at CP_A(29)); gate threading via `orbit_26_nonempty`
> (unconditional lift — prelude labels avoid the slot-26 writer set {2, 36, 132}) + cons decomposition
> into the corridor's BLANK@26 hypothesis; leg 2 `wl_A_corridor_tmark2`; glued by `wl_orbit_add`.
> Probe D green in two rounds (1 error → 0; lesson: `cases hc : e` generalizes goal occurrences — cons
> branch closes with rfl, not hc). Full build green (6685 jobs, zero errors); axiom-clean
> (propext/Classical.choice/Quot.sound). Checkpoint lean/probe-d-prelude-corridor.lean. Remaining for
> cells(R)=T+1: B-driver seed handoff (`wl_A_region_exit` zero-width branch → DRIVER(130)) +
> `wl_bdriver_none_step` composition.

> **Update 11 (2027-01-01, skeleton-stitch arc inc 8 — B-driver seed handoff):** `wl_post_s_bseed_tmark2`
> lands the spec-tmark2 inc-7 remaining item: POST_S(89) carrying @4 = t with zero-width @10 condition +
> BRUN@7 = [] ⇒ wlOrbit 2 reaches R-BRANCH(132) with @4 = `true :: t` — the +1 seed of cells(R)=T+1.
> δ(89) zero-width branches update ONLY slot 10 (@4/@7 ride through); strengthened
> `wl_bdriver_none_step_tmark2` makes the seed conjunct explicit (witness already had the shape). Orbit
> glue via `wl_orbit_succ` ×2 + `wl_orbit_add` — pattern note: `show wlOrbit (1 + 1)` first, a bare
> literal `2` misses the `N + M` rewrite pattern. Axioms clean [propext, Classical.choice, Quot.sound];
> probe-e ~1 s; checkpoint lean/probe-e-bseed-handoff.lean. Remaining for cells(R)=T+1: endpoint-gate
> discharge (@10/@7 at the corridor endpoint — entry-anchor territory; a slot-7 writer scan along 25–89
> would decide @7 threading) + R-phase consumption side (R_DRIVER(155)).

**inc 6e (2026-12-20, Spec 4 item 2):** L→A transition reachability. CONST_DRAIN_A(161) δ coverage
(`wl_const_drain_a_some_gen` discard step + `wl_const_drain_a_none_gen` → A-ENTRY(79)) +
`wl_const_drain_a_reaches_79` (induction on CONST@16; nil = one none-step, cons = discard step + IH)
+ `wl_L_exit_reaches_79` (composed: from ANY config at L DRIVER(59) with TMARK@5 = [], some orbit
reaches A-ENTRY(79) — driver-none step via `wl_ldriver_none_step`, then the cluster drain, glued by
`wl_orbit_add`). The induction instantiates at the opaque successor because it is fully general over
stack content. All four green first-try; baseline axiom profile. Unconditional version ("from any
L-region config") rides `wl_L_fuel_iterate` — composition shape is `wl_L_exit_reaches_161`'s with
the cluster leg extended.

**inc 6f (2026-12-20, Spec 1 item 1 first leg — partial 1 opens):** B cell path surveyed end to
end: SKELETON_B(131) → FUSED_B(117) [compute loop 117→118→119→117] → FIN_C(120) → RESTORE_S(121,
drain Rs@25) → NEWCTR(122, drain SumC@21 + carry reset) → B1(123) → B2(124) → E6(125) → E7(126) →
E8(127, drain lenH@22) → E9(128) → E10(129, drain H@19) → DRIVER_B(130). Landed `wlBChainLabel`
(FIN_C..E10 = 120..129) + `wl_b_chain_advance_descent` — the six advance-label battery (FIN_C
register-branch via rcases+cases; five unconditional constant-push advances by rfl on arbitrary
stacks), mirror of wl_chain_advance_descent. Machinery check: wlRegionChainMax .B = 10 already
covers the reduced cluster — wlStagesRemaining resolves B labels natively, no new measure needed.
Drain labels (121/122/127/129) need wlDrainSlot extension + drain descent lemmas (next inc);
dispatch + WF fix after. Green first-try; baseline axiom profile.

**inc 6g (2026-12-20, Spec 1 item 1 second leg):** B drain-label descent battery — the four chain
drain labels RESTORE_S(121)/NEWCTR(122)/E8(127)/E10(129) as step-ties + shaped descents +
arbitrary-stack wrappers (12 decls). No wlDrainSlot extension needed: the unified map already
carries the B entries (:1087-1090), and the L shape defs (wlRSStk/wlNCStk/wlE8Stk/wlE10Stk) + eta
bridges transfer as-is — both regions drain the same slots (Rs@25→STR@14, SumC@21→Ctr@17,
lenH@22→O@18, H@19→O@18). Exit disjunct some 130 (DRIVER_B) for all four; only E10_B fires it
(exhaustion → walk loop). Green first-try; baseline axiom profile.

**inc 6h (2026-12-20, Spec 1 item 1 third leg):** B chain dispatch + WF fix — the E-chain leg is
complete. `wl_b_chain_label_cases_all` (10-way split over 120..129; kernel decide + maxRecDepth
40000 bump — sanctioned pattern; docstring must follow `set_option ... in`, not precede it),
`wl_b_chain_step_descent` (advance → inc 6f, drain → inc 6g wrappers), and
`wl_b_chain_reaches_driver`: every B chain config reaches DRIVER_B(130) via WellFounded.fix over
the lex order on wlChainMeasure. Exact mirror of the L pair; exit bridge is the label-generalized
wl_reaches_of_exit (inc 4p-C). Item 1 remainder: compute leg (FUSED_B battery → FIN_C via
wlDepletionB) + wl_b_cell_reaches_driver case analysis.

**inc 6i (2026-12-20, Spec 1 item 1 fourth leg):** B compute leg — `wlDepletionB` (= |STR@14| +
|Ctr@17|, two operands; region B has no CONST) + nested WF assembly. μ-neutral routing pair
`wl_b_retain_routes_compute` / `wl_b_compute_routes_fused` (118→119→117), depletion- and reg.B-
invariant — preservation conjuncts thread the phantom operand through the IH.
`wl_b_fused_step_cases`: four-pattern coverage over arbitrary stacks (mirror-shape rewrite +
emptiness split) with explicit `var.2.1 = none` precondition — the phantom-operand gate: allNone
reads reg.B, which region B never writes; with reg.B ≠ none and both operands empty, FUSED_B would
route to RETAIN_B with NO depletion drop (genuine divergence pattern). Battery transfer: δ erases
reg.A/reg.C at 117 (pop continuations overwrite both positions before allNone branches), so the
concrete-register battery facts (wl_bfused_allnone / wl_bfused_str_only) apply to arbitrary-register
goals by defeq — no inline re-derivation. `wl_b_fused_reaches_fin` + headline
`wl_b_compute_reaches_fin` (with wlBComputeLabel): every B compute-phase config with reg.B = none
reaches FIN_C(120). REACHABILITY only — no numeric bound (AC-5d); closing reg.B ≡ none at region
entry is global-assembly work (items 6/7). Item 1 remainder: cell case analysis.

**inc 6j (2026-12-20, Spec 1 item 1 CLOSE):** B cell-path reachability — item 1 done. `wlBCellPathLabel`
(compute 117–119 ∨ chain 120–129 ∨ SKELETON_B 131; mirror of wlCellPathLabel) + `wl_b_fin_reaches_driver`
(FIN_C(120) → DRIVER_B(130) bridge: intermediate-config extraction via wl_orbit_label_eq_some + chain WF
leg + wl_orbit_add glue — the second-phase composition shape of wl_cell_exit_reaches_161) +
`wl_b_cell_reaches_driver`: every B cell config with reg.B = none reaches DRIVER_B(130). Three-way
dispatch mirrors inc 4u: compute → inc 6i leg + bridge; chain → inc 6h WF direct; SKELETON_B →
wl_skel_b_step (registers untouched — the successor carries the same v, so reg.B = none transfers by
defeq) then the compute leg. Green first-try; baseline axiom profile on all three decls. Next per the
weave: item 2 (rDrain cycle-return composition + depletion mirror).

**inc 7a (2026-12-20, Spec 1 item 2 first leg):** rDrain chain predicate + advance descent battery —
mirror of inc 6f over the full 15-label L-style chain. `wlRChainLabel` (FIN_R..E10_R = 140..154) +
`wl_r_chain_advance_descent`: the eight advance/branch labels — FIN_R(140)/FIN_C_R(141) carry-out
register branches (rcases+cases on D/E, riding wl_r_fin_true/false + wl_r_fin_c_true/false),
E1(145)/E2(146)/E4(148)/E6(150)/E7(151)/E9(153) unconditional constant-push advances (riding the
inc 5e step facts — ride-don't-reconstruct, successor literals verbatim). wlRegionChainMax .rDrain = 15
resolves R labels natively (stage map :1029–1035), no new measure needed. Green first-try; baseline
axiom profile. Item 2 remaining: drain battery (7 drain labels — RESTORE_C_R/RESTORE_S_R/NEWCTR_R/
E3/E5/E8/E10_R, mirror of inc 6g) → dispatch + WF fix → compute leg (wlDepletionR three-operand —
NO phantom-operand gate: all three register positions are pop-written, unlike B) → cell case analysis.
Spec size estimate "2–3 inc" revised to ~4–5 (B took 5 with fewer labels; rDrain has 7 drain labels
vs B's 4).

**inc 7b (2026-12-20, Spec 1 item 2 second leg):** rDrain drain-label descent battery — mirror of
inc 6g over ALL SEVEN rDrain chain drain labels: RESTORE_C(142, Rc@24→CONST@16), RESTORE_S(143,
Rs@25→STR@14), NEWCTR(144, SumC@21→Ctr@17 + carry reset on exhaustion), E3(147, lenS@23→O@18
falses), E5(149, SumS@20→O@18 head digits), E8(152, lenH@22→O@18 falses), E10_R(154, H@19→O@18 head
digits; exhaustion EXITS to R_DRIVER(155)). 21 declarations — per label: some-case step-tie (raw
fact + wlActiveDrainRemainder drop), shaped descent (cases src; nil → advance with first-component
drop / E10_R → exit disjunct; cons → self-loop with second-component drop), arbitrary-stack wrapper
(eta bridge). Twin derivation from inc 6g/L: shape defs (wlRCStk/wlRSStk/wlNCStk/wlE3Stk/wlE5Stk/
wlE8Stk/wlE10Stk) + eta bridges transfer as-is — same slots in both regions; wlDrainSlot already
carries the rDrain entries (:1063–1069), so wlChainMeasure resolves R drain components natively.
Green first-try; baseline axiom profile on all 21. Item 2 remaining: dispatch + WF fix (7c) →
compute leg wlDepletionR (7d, three-operand, no phantom gate) → cell case analysis (7e).

**inc 7c (2026-12-20, Spec 1 item 2 third leg):** rDrain chain dispatch + WF fix — mirror of inc 6h.
`wl_r_chain_label_cases_all` (15-way split over 140..154; kernel decide + maxRecDepth 40000 bump —
sanctioned pattern, docstring follows `set_option ... in`), `wl_r_chain_step_descent` (advance →
inc 7a battery, drain → inc 7b arbitrary wrappers; exit disjunct some 155), and
`wl_r_chain_reaches_driver`: every rDrain chain config reaches R_DRIVER(155) via WellFounded.fix
over the lex order on wlChainMeasure. Exit bridge is the label-generalized wl_reaches_of_exit
(inc 4p-C). No wlDrainSlot extension needed — unified map already carries the rDrain entries
(:1063–1069). Green first-try; baseline axiom profile. Item 2 remaining: compute leg (FUSED_R
battery → FIN_R via wlDepletionR — three operands, NO phantom gate) + cell case analysis (7e).

**inc 7d (2026-12-20, Spec 1 item 2 fourth leg):** rDrain compute leg — `wlDepletionR` (= |STR@14| +
|CONST@16| + |Ctr@17|, three operands) + nested WF assembly. **inc 5d battery gap found + fixed:**
inc 5d's header claimed "every none/some combination of the three operand pops" but landed only SEVEN
of EIGHT facts — `wl_r_fused_passthrough_ctr` (Ctr-only pattern; real per the width invariant — the
counter outlasts its operands, allNone's catch-all fires on reg A = some) was missing. Twin-derived
from L's wl_fused_passthrough_ctr by label-token swap (41→137, 42→138); no landed increment affected
(7a–7c touch only chain labels 140–154). **No phantom-operand gate — verified against δ, not notes:**
allNone reads three register positions (WalkPhase.lean:36-40) and FUSED_R's δ pops ALL THREE stacks
into those positions before the branch (:1320-1327) — no stale read possible, so wl_r_fused_step_cases
carries NO register precondition (B needed `var.2.1 = none`). RETAIN_R(138) δ audit (:1328-1341):
always goto 139, pushes touch only slots 19/22/24/25, registers never written → depletion-invariant
across all EIGHT register shapes; the routing tie needs eight cases and NO preservation conjunct (B:
four cases + reg.B threading). COMPUTE_R(139): single rfl, pushes SumS@20/lenS@23/SumC@21. Headline
`wl_r_compute_reaches_fin` (with wlRComputeLabel): every rDrain compute-phase config reaches FIN_R(140)
— REACHABILITY only, no step bound (AC-5d). Green first-try; baseline axiom profile. Item 2 remaining:
cell case analysis (7e).

**inc 7e (2026-12-20, Spec 1 item 2 CLOSE):** rDrain cell-path reachability — item 2 done.
`wlRCellPathLabel` (compute 137–139 ∨ chain 140–154 ∨ SKEL_R(157); mirror of wlBCellPathLabel) +
`wl_r_fin_reaches_driver` bridge (FIN_R→R_DRIVER via intermediate-config extraction + wl_orbit_add
glue, mirror of inc 6j's B bridge) + `wl_r_cell_reaches_driver`: every rDrain cell-path config
reaches R_DRIVER(155). Three-way dispatch: compute leg rides 7d → bridge; chain cycle rides 7c WF
directly; SKEL_R(157) steps into FUSED_R(137) with registers untouched (wl_skel_r_step, inc 5b —
pushes [f,t,f] onto O@18) then rides the compute leg. NO register precondition — unlike B's reg.B =
none phantom-operand gate, rDrain's FUSED_R pops all three operand stacks into the positions allNone
reads before branching (δ audit, inc 7d header), so no gate exists to close at region entry. Label
layout verified against δ: R_DRIVER(155) pops TMARK2@4 → some SKEL_R(157) / none BASE_TT(156);
SKEL_R pushes [f,t,f] → FUSED_R(137). Green first-try; baseline axiom profile.

**inc 8a (2026-12-20, Spec 1 item 4 first leg):** B fuel-slot invariance battery + generalized
driver pops — mirror of the L slot-5 battery (inc 4s), for BRUN@7. 16 declarations:
`wl_bdriver_some_gen` / `wl_bdriver_none_step` (DRIVER_B(130) pops on OPAQUE stacks: some → pop
BRUN@7 into reg.1, advance SKELETON_B(131); none → push true onto TMARK2@4 — the cells(R) = T+1
handoff marker — advance R-BRANCH(132)) + 14 × `wl_brun_inv_*`: every step from a B cell-path label
(compute FUSED_B(117)/RETAIN_B(118)/COMPUTE_B(119), chain FIN_C(120)..E10_B(129), SKELETON_B(131))
preserves `cfg.stk(7)`. Three findings worth recording:
(i) **K-domain trap** — rcased stacks live at `walkPhaseTM.K`, where simp cannot discharge the
def-unfolded shaped-def slot ifs; shape/eta proofs need a plain-binder key lemma + defeq transport
(the `wlRSStk_eta` application pattern). Isolation-tested: identical script green on a bare
`Fin 27 → List Bool` binder, red on rcased S. Cost three probe rounds.
(ii) **FUSED_B phantom operand** — allNone reads reg.B (WalkPhase.lean:36-40), but B's FUSED δ pops
only Ctr@17/STR@14: with ob ≠ none both empty-stack patterns route to RETAIN_B(118), not FIN_C(120).
The battery case-splits on ob and states the ob≠none successors in δ's raw update-tower shape (the
write-back shape from wl_bfused_allnone's proof); the slot-7 read reduces through the towers by rfl
(7 ∉ {14, 17}).
(iii) **none-driver δ shape** — the opaque-stack rfl route mis-elaborates at DRIVER_B(130) because
δ's raw push reads the post-pop @4 through an update tower; ride `wl_bdriver_none` via pointwise
shape equality instead. Mirror image of wl_rdriver_none_step, whose δ (no push) admitted a direct
rfl route.
Probe green after three fix rounds (6 → 3 → 2 → 0 errors); post-splice build green; baseline axiom
profile on all 16 declarations. Item 4 remaining: rDrain battery @4 TMARK2 (8b), orbit-level lift
(8c).

**Rust-side mirror:** `src/label_parity.rs` (c63ead8, 16 tests) mirrors the region partition and
pins owner-descent label counts against the ceil(n/2) threshold rule — odd regions (L: 27,
B: 15, rMat: 5) strictly above 50%, even regions (prelude: 36, A: 62, rDrain: 22) exactly at it.
Numerical threshold vs information-theoretic guarantee distinction confirmed at instance level.
**inc 8b (2026-12-20, Spec 1 item 4 second leg):** rDrain TMARK2@4 fuel-slot invariance battery —
mirror of inc 8a's BRUN@7 battery over the rDrain cell path. 19 declarations `wl_tmark2_inv_*`:
compute cluster (FUSED_R 137, RETAIN_R 138, COMPUTE_R 139), chain advance (FIN_R 140, FIN_C_R 141,
E1 145, E2 146, E4 148, E6 150, E7 151, E9 153), chain drain (RESTORE_C_R 142, RESTORE_S_R 143,
NEWCTR_R 144, E3 147, E5 149, E8 152, E10_R 154), SKEL_R 157 — every step from a wlRCellPathLabel
config preserves slot 4. δ audit: within the rDrain cell path slot 4 is written ONLY by R_DRIVER(155)'s
pop (the other slot-4 ops live at labels 26/28/130 — regions A/prelude/B-boundary, out of scope).
Generalized driver pops already existed (wl_rdriver_some_gen / wl_rdriver_none_step, inc 6b), so the
increment is battery-only. **No phantom-operand complication** — the structural difference vs B:
rDrain's FUSED_R δ pops all three operands (Ctr@17/CONST@16/STR@14) into the positions allNone reads
before branching, so the eight emptiness patterns ride the inc 5d shaped facts gate-free with no
reg.B side-branches (B's wl_brun_inv_fused needed two ob-split inline-rfl branches). RETAIN_R took
the full 8-way register split (δ branches on reg.B → Rc@24 and reg.C → Rs@25, plus unconditional
H@19/lenH@22) with branch towers copied verbatim from wl_r_retain_routes_compute; COMPUTE_R a single
rfl with the wl_r_compute_routes_fused witness; FIN_R/FIN_C_R register-branch rides of
wl_r_fin_true/false + wl_r_fin_c_true/false; E-chain/SKEL_R arbitrary-stack rides of the inc 5e step
facts; the seven drain labels eta-bridge rides (wlRCStk/wlRSStk/wlNCStk/wlE3Stk/wlE5Stk/wlE8Stk/
wlE10Stk_eta + generalize/cases-src). Probe green FIRST TRY (0 errors, 0 fix rounds — the twin-
derivation discipline from inc 8a's templates paying off); post-splice build green (6685 jobs, ~18s);
baseline axiom profile on all 19 declarations. Item 4 remaining: orbit-level lift (8c) — the
wlRCellPathLabel/wlBCellPathLabel analog of wl_orbit_tmark_const + range closure, then item 5 fuel
iteration rides.

**inc 8c (2026-12-20, Spec 1 item 4 remainder):** orbit-level lift + range closure, both regions —
the L-side lift stack (4s-4: unified invariance + Lemma A + orbit lift; 5a: existence + range
closure) mirrored over the B and rDrain cell paths. 9 declarations. **rDrain lands the full
five-lemma stack** (no gate): `wl_r_step_tmark2_inv` (unified TMARK2@4 invariance over
wlRCellPathLabel, dispatching the 19 inc 8b battery lemmas), `wl_r_cell_succ_label` (Lemma A:
successors stay in cell range ∨ exit to R_DRIVER(155) via E10_R's exhaustion branch),
`wl_r_cell_succ_exists`, `wl_r_orbit_tmark2_const` (orbit lift, verbatim twin of wl_orbit_tmark_const),
`wl_r_orbit_cell_upto_first_driver` (range closure via first-reach minimality). rDrain now has the
complete prerequisite set for item 5's visit-consume assembly. **B lands** `wl_b_step_brun_inv`
(unified BRUN@7 invariance over wlBCellPathLabel, dispatching the 14 inc 8a battery lemmas — gate-free:
the phantom-operand gate was internal to wl_brun_inv_fused's proof), `wl_b_orbit_brun_const` (orbit
lift — also gate-free, pure slot-7 fact under the range hypothesis), plus GATED
`wl_b_cell_succ_label` / `wl_b_cell_succ_exists` (the reg.B = none gate feeds wl_b_fused_step_cases at
FUSED_B(117) only, mirroring wl_b_cell_reaches_driver; SKELETON_B steps into FUSED_B with registers
untouched so the gate transfers by defeq). **Deliberately NOT landed: B's range closure** —
`wl_b_orbit_cell_upto_first_driver` needs reg.B = none at EVERY orbit index below the first DRIVER_B
visit, which needs a B register-preservation battery (no cell-path step writes reg.B) that does not
exist yet; items 6/7 global-assembly territory (same deferral inc 6j recorded for region entry).
Ride-don't-reconstruct throughout: compute via fused_step_cases + routing ties, chain advance via
chain_advance_descent (membership by decide), chain drain via the 7 rDrain + 4 B descent wrappers,
skeleton via skel steps; both orbit lifts and the range closure are verbatim inductions over
wl_orbit_succ_bind. Probe: two errors first run (missing l0-subst in both existence lemmas' skel
branches — fact LHS carries `some 157`/`some 131`, goal still had abstract l0), fixed with the Lemma A
hl'/subst lines; second run green. Post-splice build green (6685 jobs); baseline axiom profile on all
9 declarations. Item 4 CLOSED (battery + lift, both regions); remaining order 3 → 5, with B's
visit-consume additionally gated on the register-preservation battery.

**inc 8d (2026-12-20, Spec 1 item 3):** rMat pass-through composition — the handoff region
(labels 132–136) tied to R_DRIVER(155). 9 declarations. `wl_reaches_label_of_step` (generalizes
`wl_reaches_driver_of_exit` to an arbitrary exit label — one-step label-reachability glue);
`wlRMatLabel` region predicate (mirrors the chain predicates); four atomic legs by list induction
over the drain stacks, riding the inc 5g shaped step facts with eta-bridges (`wl_rmat_pf_a_reaches_b`
133→134 over PF@12; `wl_rmat_pf_b_reaches_driver` 134→155 over SCR@11; `wl_rmat_pt_a_reaches_b`
135→136 over PT@13; `wl_rmat_pt_b_reaches_driver` 136→155 over SCR@11); two chain compositions via
orbit extraction + `wl_orbit_add`, mirroring `wl_b_fin_reaches_driver` (`wl_rmat_pf_reaches_driver`,
`wl_rmat_pt_reaches_driver`); headline `wl_rmat_reaches_driver` — every rMat config reaches
R_DRIVER(155), gated on the sole halt arm (MAT_R_BRANCH(132) with SEL@26 = [] halts; the gate is a
real precondition discharged at region entry by the item 6 global assembly). Probe: three error
classes first run — (1) composition lemmas passed `cN` positionally into implicit-cfg legs (fixed
with `(cfg := cN)`); (2) off-by-one Or-nesting in the 5-label resolution (branches 3–5 each missed
one `Or.inl`; the landed idiom at :5113 confirms elaboration under correct nesting); (3) eta-bridge
simp on a DEPENDENT stack type (`S : (k : K) → List (Γ k)` from rcases) left `S k = S k` unsolved —
simp's built-in rfl closer runs below the K/Γ unfolding transparency; an explicit `rfl` after simp
closes it (the legs are unaffected: their aux quantifies `S : Fin 27 → List Bool` explicitly, where
bare simp closes). Post-splice build green (6685 jobs); baseline axiom profile on all 9 declarations.
Item 3 CLOSED; remaining order: item 5, then the A-fork decision gates items 6–7.

**inc 8e (2026-12-20, Spec 1 item 5, R side):** rDrain fuel iteration + unconditional exit — the
cells(R) story. 4 declarations, verbatim twins of the L-side fuel-iteration stack (inc 4s-5c) with
labels/slots swapped (59→155, 60→157, slot 5→slot 4): `wl_rdriver_visit_consume_gen` (one visit
consumes one TMARK2 — driver pop `wl_rdriver_some_gen` → SKEL_R(157) + first reach
`wl_r_cell_reaches_driver`/`wl_orbit_least_label` + range closure
`wl_r_orbit_cell_upto_first_driver` + orbit lift `wl_r_orbit_tmark2_const` + `wl_orbit_succ`
re-indexing), `wl_R_fuel_iterate_aux` / `wl_R_fuel_iterate` (marker-list induction; the cons case
composes orbits through the type-directed Eq.trans/congrArg chain — the Λ/Fin 168 transparency trap
inherited from L's template, no rw on the visit equation against an rcased dependent stack), and
headline `wl_R_unconditional_exit`: from ANY R_DRIVER(155) config some orbit reaches a HALTED config
(fuel iteration down to @4 = [] + inc 6c's `wl_R_exit_reaches_halt` exit chain — discharges the
deferral recorded in inc 6c's docstring). Existence-only per AC-5d: no numeric bound. Probe: one
error first run (implicit-cfg positional application of `wl_R_exit_reaches_halt` — same family as
inc 8d's composition-lemma errors); fixed with `(cfg := cfg')`. Post-splice build green (6685 jobs);
baseline axiom profile on all 4 declarations. Item 5 R side CLOSED; B side still gated on the reg.B
register-preservation battery (items 6/7 territory), then the A-fork decision gates global assembly.

**inc 8f (2026-12-20, Spec 1 item 5 B-side unblock):** B register-preservation battery + gated range
closure — discharges the deferral inc 8c recorded ("deliberately NOT landed: B's range closure").
16 declarations:

- **Battery (14 per-label `wl_breg_inv_*` + unified `wl_b_step_breg_inv`)**: verbatim twins of the
  inc 8a BRUN@7 battery with the readout swapped from slot 7 to register component `var.2.1`. δ audit
  (WalkPhase.lean:1156–1269): no B cell-path label writes reg.B to a NEW value — 117 carries it or
  erases to none only when already none (allNone branch); 119/122 loads preserve `s.2.1`; everything
  else is push/pop/branch/goto with registers verbatim. Four proof patterns, micro-probed first:
  Pattern A (inline-rfl labels 120/123/124 — underscore-stack hred + congrArg `.var` extraction);
  Pattern B (shaped-fact labels 125/126/128/131 — ride the inc 5a/5b step facts, registers verbatim);
  Pattern C (drain labels 121/122/127/129 — eta/generalize/cases-src verbatim from the BRUN proofs;
  the shaped facts' successor tuples carry `v.2.1` in the B slot literally); 118/119 ride
  `wl_b_retain_routes_compute` / `wl_b_compute_routes_fused`, which ALREADY state `reg'.2.1 = v.2.1`
  as a conjunct (inc 6 series) — one-liners; 117 mirrors `wl_brun_inv_fused`'s skeleton (hshape/
  generalize/4-way emptiness rcases/ob splits), reading `.2.1` off each branch's successor literal.
- **Gated range closure `wl_b_orbit_cell_upto_first_driver`**: mirror of the rDrain version with the
  reg.B = none entry gate AND a strengthened conclusion carrying `c.var.2.1 = none` at every index —
  the induction threads it forward via the battery; consumers needing only range membership (orbit
  lift / visit-consume composition) drop the conjunct.

Probe: green first run (0 errors). Post-splice build green (6685 jobs); baseline axiom profile on all
16 declarations. Item 5's B side now has its last prerequisite: visit-consume composes driver pop
(`wl_bdriver_some_gen`) + gated first reach (`wl_b_cell_reaches_driver`) + this closure + the 8c orbit
lift (`wl_b_orbit_brun_const`) — next increment lands cells(B) = |BRUN| visits, then the A-fork
decision gates items 6–7.

**inc 8g (2026-12-20, Spec 1 item 5 close):** B-side fuel iteration + rMat handoff — the cells(B)
story, closing item 5 on both sides. 4 declarations, verbatim twins of the 8e R-side stack with
labels/slots swapped (155→130, 157→131, slot 4→slot 7), plus two B-specific structural additions:

- `wl_bdriver_visit_consume_gen` — gated on reg.B = none (B's first reach + range closure are
  phantom-operand-gated; the driver pop carries reg.B through verbatim — `wl_bdriver_some_gen`'s
  successor tuple has `v.2.1` in the B slot — so the gate transfers by iota at SKELETON_B(131)).
  Concludes with the reg.B conjunct `cfg₂.var.2.1 = none`, read off the range closure's index-N
  config (Option.some.inj against the label-extracted c₂) — exactly what the fuel-iteration IH needs
  at each reached config. The gate is a real precondition discharged by global assembly from the
  region invariant (inc 8f battery: nothing writes reg.B in B), same status as rMat's halt gate in 8d.
- `wl_B_fuel_iterate_aux` / `wl_B_fuel_iterate` — marker-list induction; cons case composes orbits
  through the type-directed Eq.trans/congrArg chain (Λ/Fin 168 transparency trap inherited from L/8e).
- `wl_B_handoff_to_rmat` — B's exit condition: from ANY label-130 config with reg.B = none, some
  orbit reaches R-BRANCH(132) (fuel iteration down to BRUN@7 = [] + inc 6b's `wl_bdriver_none_step`
  D-E boundary push, the cells(R) = T+1 handoff). Mirrors `wl_R_unconditional_exit`'s exit-to-halt.

Probe: one error first run (implicit-cfg positional application of `wl_bdriver_none_step` — third
occurrence of this family; fixed with `(cfg := cfg')`). Post-splice build green (6685 jobs); baseline
axiom profile on all 4 declarations. **Item 5 CLOSED** (both sides, existence-only per AC-5d).
Remaining: the A-fork decision gates items 6–7 (global descent dispatch + `walk_terminates`).

**inc 8h (2026-12-20, Spec 1 item 7 first leg):** MAT cluster + CTR_SEED → L-DRIVER(59) — the prelude
exit path. Owner A-fork decision recorded this pass: **(iii) sequencing with (ii) target shape** — item 7
proceeds now with an explicit A-hypothesis slot; `walk_terminates` lands conditional on it, and A's
region-level nested dual-fuel WF argument ((ii)) composes at the region boundary when the A spec lands.
Scope survey first: a label-coverage histogram over WalkLedger.lean (grep `some (N : Fin 168)` per
label) found labels 0–3 carry step facts (peel laws + `wl_step3_cons`), **labels 4–35 (conversion /
parking / ACC drain / repair / dup / PSV derivation) carry ZERO**, 36–40 + 159–160 carried zero, and
everything ≥ 41 is covered. So the item-7 leg inventory's Gap 1 splits in two: this increment lands the
MAT/CTR_SEED portion (scoped from 36 with an explicit BLANK@26 gate); **the conversion chain (4–35) is a
separately-named prerequisite** — any entry→59 composition in inc 8i needs a conversion battery first.

23 declarations, mirror of the 6e CONST_DRAIN_A pattern:

- 14 `_gen` step facts by update-tower rewrite + rfl: 36 dispatch (false/true; same-slot pop+push-back
  double-update tower, stated in δ execution order), 37/38 PF drain pair, 39/40 PT drain pair,
  159/160 CTR_SEED pair. The 160 exhaustion step carries the load-reset (c4/c5 := false — P2 entry
  sigma contract; cell 0 inherits carry-in) → L-DRIVER(59).
- 6 drain inductions (`wl_mat_pf_a_reaches_38`, `wl_mat_pf_b_reaches_159`, `wl_mat_pt_a_reaches_40`,
  `wl_mat_pt_b_reaches_159`, `wl_ctr_seed_p1_reaches_160`, `wl_ctr_seed_p2_reaches_59`) — verbatim
  twins of `wl_const_drain_a_reaches_79` with labels/slots swapped; fully general over stack content.
- 3 compositions: `wl_mat_cluster_reaches_159` (gated dispatch, PF/PT path split on the BLANK@26 bit),
  `wl_ctr_seed_reaches_59` (unconditional — both drains exit directly on nil sources),
  `wl_mat_ctr_seed_reaches_driver` (combined).

Gate honesty: δ's empty-BLANK@26 branch at 36 exits the machine early (real behavior, not a proof
artifact); the lemmas gate on `b :: rest`, to be discharged at global assembly from the flow (@26 is
seeded once by the peel section; no other prelude label writes it). Probe: two `cfg₁`→`c₁` typos + one
implicit-cfg positional application of `wl_ctr_seed_reaches_59` (fourth occurrence of that family; fixed
with the hypothesis-only form) on first run; 20/23 green immediately, all fixed same round. Post-splice
build green (6685 jobs); baseline axioms on all 23 (fresh-import olean check 23/23). All existence-only
per AC-5d. Remaining: conversion battery (labels 4–35, newly named), then inc 8i (A-slot predicate +
conditional assembly).

**inc 8i (2026-12-20, conversion battery leg 1):** P0 trivial steps + P2 dual-push drains — first of
four battery increments per the spec's "Conversion battery scope" section (the 8h entry's "inc 8i =
A-slot assembly" wording is superseded by that scoping pass). 30 declarations, WalkLedger.lean +573:

- **P0 (15 trivial facts)** — FIN carry-out pairs on labels 5/9/15/21/34 (`wl_step<N>_true/false`,
  concrete-register form matching the landed L-region `wl_fin_true/false` house pattern at :2014 —
  NOTE: the `wl_fin_*` name family is TAKEN there, hence the peel cluster's `wl_step<N>_<case>`
  convention), INC push+load ×3 (7/13/19), PUSH_ONE(31), QLOOP exhaustion (`wl_step3_nil`, nil
  counterpart to `wl_step3_cons`). All pure rfl except the hupd-rewrite exhaustion fact.
- **P2 (5 dual-push drains)** — PARK_PF_B(12)/PARK_PT_B(18)/PARK_STR_B(24)/DUP_B(28)/CP_B(30):
  `_gen` step-fact pairs (update-tower rewrite + rfl) + drain inductions, verbatim twins of the 8h
  `wl_mat_pf_b_reaches_159` template. DUP_B's exhaustion carries the false@15 PSV seed push;
  PARK_STR_B/DUP_B exits route onward per δ (stale "halt" comments flagged in spec scope flag (a);
  docstrings note the discrepancy).

Probe: **30/30 green on first run** — zero fix rounds (the FIN concrete-register form and the 8h twin
templates transferred verbatim). Post-splice build green (6685 jobs); baseline axioms on all 30 (olean
check 30/30; build-log axiom lines 411 → 441). All existence-only per AC-5d. Remaining battery: 8j
(P1 single-source drains), 8k (P3 adder passes + P4 LOOP), 8l (cycles + chain stitch →
`wl_prelude_reaches_mat`).

**inc 8j (2026-12-20, conversion battery leg 2):** P1 single-source drains — the twelve labels
FLIP_c(6)/FLIP_1(10)/FLIP_2(16)/FLIP_3(22)/FLIP_psv(35), PARK_PF_A(11)/PARK_PT_A(17)/
PARK_STR_A(23), ACC_DRAIN(25), repair(26), DUP_A(27), CP_A(29).

36 declarations, WalkLedger.lean +1005 lines: per label a `_gen` step-fact pair (cons/exhaustion,
update-tower rewrite + rfl) + drain induction (8h template twin, fully general over stack content).
Variants from the P2 family: single push target (one-level tower), and ACC_DRAIN's discard shape
(pop with NO push on the cons branch — both arms gotos; `wl_acc_drain_some_gen`). FLIP_c/FLIP_psv
exhaustions route to CYCLE HEADS (3 / 32) — the 8l cycle compositions consume those inductions as
return segments, so the QLOOP and PSV LOOP cycles now have all their pieces except the P3 adder
passes. Probe: **36/36 green on first run** — zero fix rounds. Post-splice build green (6685 jobs);
baseline axioms on all 36 (olean check 36/36; build-log axiom lines 441 → 477). All existence-only
per AC-5d. Remaining battery: 8k (P3 adder passes + P4 LOOP), 8l (cycles + chain stitch).

**inc 8k (2026-12-20, conversion battery leg 3):** P3 adder passes + P4 LOOP step — the pair
induction lands (the only new machinery in the battery). 27 declarations, WalkLedger.lean +1174:

- **P3 (5 labels × 5 decls)** — ADV_c(4)/ADV_1(8)/ADV_2(14)/ADV_3(20) (δ-verbatim identical except
  self-loop/exit targets) + ADV_psv(33) (slots swapped: a from @15, b from @9; dead `none, none`
  match arms unreachable behind the both-none branch). Per label: FOUR case facts (cons-cons /
  cons-nil / nil-cons / both-nil — the δ match has one arm per source combination) + ONE pair
  induction `wl_adv_*_reaches_*` (outer over o_a generalizing o_b; nil-a = inner single-source
  drain of o_b). Two-slot step facts use a COMBINED no-op rewrite (`update (update S s1 x1) s2 x2
  = S` by nested funext+by_cases following the dite structure — no contradiction branch), then rfl.
  faSum/faCarry stay symbolic (WalkPhase.lean:33): δ match arms select syntactically on concrete
  heads, so no arithmetic reduction is ever needed.
- **P4 (2 decls)** — `wl_step32_cons` / `wl_step32_nil`: LOOP(32) pop fuel@8 → push true@9 + carry
  reset → 33; exhaustion → MAT dispatch(36).

Probe: 27/27 green after ONE fix round (the pair-induction machinery itself compiled first-pass; the
only errors were 15 call sites missing the head/tail args — `wl_adv_*_gen v S …` instead of
`… v a b ra rb S …`). Post-splice build green (6685 jobs); baseline axioms on all 27 (olean check
27/27; build-log axiom lines 477 → 504). All existence-only per AC-5d. With this, the 8l cycle
compositions have EVERY piece: QLOOP = wl_step3_cons + wl_adv_c_reaches_5 + wl_step5_* +
wl_flip_c_reaches_3; PSV LOOP = wl_step32_cons + wl_adv_psv_reaches_34 + wl_step34_* +
wl_flip_psv_reaches_32. Remaining battery: 8l (cycles + chain stitch → `wl_prelude_reaches_mat`).

**inc 8l (2026-12-20, conversion battery leg 4 — BATTERY COMPLETE):** P5 cycles + chain stitch →
`wl_prelude_reaches_mat` headline. 14 declarations, WalkLedger.lean +902 (→ 17296):

- **The @8-preservation discovery** — the cycle inductions are on FUEL@8 and their IH must apply to
  the post-cycle config, which requires slot-@8 invariance through the cycle bodies (ADV/FIN/FLIP
  never write it). The landed drain lemmas hide intermediates behind existentials ("reachability
  carries labels only"), so the four cycle-body drains are RE-RUN with a third conjunct
  `c'.stk 8 = cfg.stk 8` (the `_p8` family): every step tower avoids slot 8, so the conjunct
  threads by rfl read-throughs. No new arithmetic — pure re-runs of the 8j/8k inductions with one
  extra conjunct.
- **Cycle compositions** — `wl_qloop_reaches_7` (3→4→5→6→3 per fuel digit; nil = exit to 7) and
  `wl_psv_loop_reaches_36` (32→33→34→35→32; nil = exit to 36): cons case = cycle step + p8 drain +
  fin_flip_p8 composed via wl_orbit_add, IH applied at the returned head with @8 = rest. The
  generic `wl_step3_cons_gen` lands alongside (the landed wl_step3_cons is wlConvStk-shaped).
- **FIN carry case-split** — `wl_fin_flip_*` ×4 (C, psv, rounds 1/2/3): `rcases v with ⟨A,B,C,E,F⟩`
  + `cases E` works because CCReg is an abbrev of a right-nested product (WalkPhase.lean:31); both
  branches run the flip drain on the respective successor stack.
- **Chain stitch** — `wl_conv_chain_reaches_32`: 22-segment linear path 7→32 (three
  INC/ADV/FIN+FLIP/PARK rounds, ACC_DRAIN, repair, DUP_A/B, CP_A/B, PUSH_ONE), each segment composed
  via wl_orbit_add with cumulative-index annotations; step segments rcases the opaque config first.
- **Headline** — `wl_prelude_reaches_mat`: entry peel (j+3) + QLOOP cycle + chain + PSV LOOP cycle →
  MAT dispatch(36), for any peel-family entry config. Gate note recorded in the docstring: BLANK@26
  is seeded once by PEEL_BLANK(2) and no prelude label after the peel writes it (discharged at
  global assembly, cf. wl_mat_cluster_reaches_159).

Probe: green after ONE fix round — (i) intro-name swap in the psv p8 induction (hypothesis order is
slot-15-first; names were transposed), (ii) three `simpa [wlOrbit]` blocks replaced by direct
`exact hstep` after rw: simpa does not zeta-unfold a tactic-introduced `let` in the goal RHS, while
isDefEq does. Post-splice build green (6685 jobs); baseline axioms 14/14 (fresh-import olean check;
zero sorryAx in the build log). All existence-only per AC-5d. **Conversion battery complete:
8i–8l all landed.** Next: item-7 assembly (A-slot predicate + conditional `walk_terminates`).

**inc 9-scope (2026-12-21, item-7 assembly scoped — docs-only):** Full survey of the assembly
obligations against the landed inventory; scope recorded in spec §"Item-7 assembly scope". Two
findings shape it: (1) flat per-step μ descent cannot cover the prelude loops — labels 0–35 are
`.idle` with `wlFuelSlot .prelude = none`, so μ is constant along QLOOP(3)/PSV LOOP(32), and the
compute loops are per-step μ-neutral everywhere (nested-WF precedent); (2) every region exit has
landed as an existence lemma, so termination composes through `wl_orbit_add` with no new μ machinery.
Architecture fork recorded for the owner: **(R)** reachability chain (~3 inc: 9a gate audits + entry
pin, 9b A-slot predicate + B-entry dispatch, 9c global chain assembly → conditional
`walk_terminates`) vs **(D)** the spec's stated per-step dispatch + `WellFounded.fix` route (also
delivers obligation item 6, materially more work). Recommendation: R now, D deferred until B.4 needs
the per-step theorem. New trap recorded: **PUSH_ONE(31) re-seeds true@8** — a single |@8| prelude
fuel component cannot decrease monotonically across the whole prelude (QLOOP consumes → empty →
chain → re-seed → PSV LOOP consumes); do not extend wlFuelSlot .prelude to some 8. Gate discharges
deferred to 9a: BLANK@26 audit (peel seed → rMat SEL@26), reg.B audit (var.2.1 writes pre-B),
cfgWalkPhase ↔ peel-family instantiation pin (incl. residue = [] edge).

**inc 9a (2026-12-21, item-7 assembly leg 1 — gate audits + entry pin LANDED):** Both δ audits
closed and the entry instantiation pinned; WalkLedger.lean +103 → 17400 lines, build green
(6685 jobs), 3/3 new decls baseline-axiom-clean on fresh-import olean check (zero sorryAx).

- **Entry pin landed**: `wl_tape_peel_bridge` (encLenUnary-associated tape = peel-family tape at
  j := M.q, b := M.blank, t := residue — append assoc; BitString = List Bool per PvsNP.lean:32, so
  no coercion layer; residue = [] needs no special casing, the peel law is ∀-quantified over t) +
  `wl_cfgWalkPhase_peel_pin` (cfgWalkPhase = wlRunStk tape' [] S at S := wpStk …, acc0 := [] —
  slot 0 bridges by the tape equation, slot 8 = [] both sides, rest read through; proved via
  fin_cases pointwise stack equality + reverse-rewrite assembly) + `wl_entry_peel_from_cfgWalkPhase`
  (the exact 9c application shape: M.q + 3 steps from cfgWalkPhase reach label 3 with
  BLANK@26 = [M.blank], Q accumulator = replicate M.q false). Probe mechanics: the config-literal
  assembly needed `rw [← hfun]` BEFORE unfolding cfgWalkPhase (folded LHS ⇒ only the RHS occurrence
  matches; forward direction double-rewrote the nested S argument) + trailing `rfl` (simp's
  reduced-transparency closer cannot see through dependent-field casts on structure literals).
- **@26 audit CLOSED — both gates discharge from entry data**: δ sites for slot 26 are exactly
  three: label 2 (PEEL_BLANK seeds b@26 + false@9), label 36 and label 132 (MAT branches: pop +
  push-back restore, each with a halt-on-none branch that the entry flow never takes). No label in
  3–35, 37–131, or 133–167 touches slot 26 (the other "26" grep hits are LABEL numbers 26/126,
  Fin 168 — red herrings). Consequence: @26 = [M.blank] at both MAT branches along any entry orbit.
  Remaining code work: an orbit-preservation corollary (the `_p26` family — battery re-runs with a
  `c'.stk 26 = cfg.stk 26` conjunct, the 8l `_p8` pattern) so the reached-at-36 config carries the
  seed into the 8h leg; scheduled in 9b.
- **reg.B audit CLOSED — fallback fires, A-slot MUST carry `var.2.1 = none`**: c2 (var.2.1) is
  written by pop callbacks `(s.1, h, s.2.2)` at labels 4/8/14/20/33 (prelude ADV second pops), 41
  (L FUSED), 61/92/99 (A region), 137 (rDrain FUSED_R). `allNone` (WalkPhase.lean:36, matches on
  c1/c2/c3) is branched at 41/61/92/117/137. The L/A/rDrain FUSED arms write c2 IN-STEP before
  branching (fresh value — no gate needed; consistent with the landed gate-free batteries), and
  region B never writes c2 — so **only FUSED_B(117) reads a reg.B it did not write itself** (the
  phantom operand, inc 6i). Its value at B entry is whatever region A's last c2-writing step left:
  NOT dischargeable from entry data. The A-slot exit state must carry `var.2.1 = none`; within B no
  arm writes c2, so the conjunct threads through all B steps (the batteries already preserve it) and
  every B gate discharges from the slot. If the A workstream cannot prove the conjunct, the phantom
  divergence is reachable in real execution — a machine-design review trigger, not a proof gap.
- **wpStk slot map verified** (WalkPhase.lean:1492): @0 tape, @1 runw, @2 start, @3 accept = [],
  @4 wrev, @5 tmark (T fuel), @7 brun (B = n − (2|w|+1) fuel); all other slots []. cfgWalkPhase
  starts registers all-none (initialState), so c2 = none AT ENTRY — the audit question was only
  whether anything overwrites it before B (answer: yes, see above).

Next: 9b (A-slot predicate `wlATerminates` WITH register conjunct + B-entry dispatch + `_p26`
preservation corollary), then 9c (global chain assembly → conditional walk_terminates).

**inc 9b-1 (2026-12-21, item-7 assembly leg 2a — A-slot predicate + B-entry dispatch LANDED):**
WalkLedger.lean +99 → 17499 lines, build green (6685 jobs), 3/3 new decls baseline-axiom-clean on
fresh-import olean check (zero sorryAx). 9b split: this leg lands the statement shape + dispatch;
the `_p26` preservation family is scoped separately as 9b-2 (route decision needs a survey of the
three prelude legs' induction structure — see below).

- **`wlATerminates` Prop def landed** (zero-sorry shape policy, inc 4q): `∃ N c', wlOrbit N cfg =
  some c' ∧ (wlHalted c' ∨ ∃ l, c'.l = some l ∧ regionOf l = .B) ∧ c'.var.2.1 = none`. The register
  conjunct is MANDATORY per the 9a audit (FUSED_B(117)'s phantom operand — region A's last c2 write
  must pin it to none). Note the B disjunct needs the existential-label form: `regionOf : Fin 168 →
  WalkRegion` takes a bare label, while `c'.l : Option (Fin 168)` — the spec's shorthand
  `regionOf c'.l = .B` does not typecheck; landed as `∃ l, c'.l = some l ∧ regionOf l = .B`.
- **`wl_regionOf_B_range`**: regionOf-if-chain inversion (`.B` → 117 ≤ l.val ≤ 131). Trap logged:
  the chain has EIGHT levels — a missed `≤ 136 → .rMat` boundary between `.B` and `.rDrain` made
  the first cascade attempt stick (`split at hr` on an equation hypothesis produced unexpected
  negated forms; the robust route is an explicit `by_cases` boundary cascade, one simp line per
  leaf — read the def's full chain before writing any case-split against it).
- **`wl_regionB_cell_path`**: region-B membership → `wlBComputeLabel ∨ wlBChainLabel ∨ label 130 ∨
  label 131` (omega splits the range; `Fin.eq_of_val_eq` bridges val-equalities to Fin-equalities).
  Label 130 is excluded from `wlBCellPathLabel` by definition — the dispatch handles it separately.
- **`wl_B_entry_dispatch`**: region-B config + reg.B = none → `wlReachesLabel 130 cfg`. Labels
  117–119/120–129/131 ride `wl_b_cell_reaches_driver`; label 130 IS the driver (orbit 0:
  `wlOrbitLabel 0 cfg = cfg.l` — unfold wlOrbitLabel before rewriting, the folded constant hides
  the orbit term). This is the bridge from `wlATerminates`'s B disjunct into landed reachability —
  the grounding pin the zero-sorry policy asks for.
- **9b-2 scoping note (`_p26` family)**: the MAT gate (wl_mat_cluster_reaches_159) needs the
  reached-at-36 config to carry `stk 26 = M.blank :: rest`. The prelude orbit runs cfg₃(label 3,
  @26 = [b]) → c₇ → c₃₂ → c₃₆ via wl_qloop_reaches_7 / wl_conv_chain_reaches_32 /
  wl_psv_loop_reaches_36 — all three are fuel-stack inductions whose conclusions carry labels only.
  Route options: (a) re-run the legs with a slot-26 preservation conjunct (the _p8 template, but
  slot 26 has NO re-seed in 3–35 — unlike @8's PUSH_ONE(31), so the conjunct may thread by pure
  read-through); (b) a unified per-step invariance lemma over [3,35] + orbit lift. Survey the legs'
  induction structure before choosing; do not guess.

Next: 9b-2 (`_p26` preservation family), then 9c (global chain assembly → conditional
walk_terminates).

**inc 9b-2a (2026-12-21, item-7 assembly leg 2b-i — _p26 QLOOP cycle body + qloop leg LANDED):**
WalkLedger.lean +301 → 17800 lines, build green, 4/4 new decls baseline-axiom-clean on fresh-import
olean check (zero sorryAx). Route decision from the 9b-1 scoping note, resolved by survey:

- **Route (a) chosen — mechanical `_p8` → `_p26` re-runs.** The orbit-lift alternative (route (s):
  one per-step invariance lemma over [3,35] + strong-induction lift) has an unresolved boundary
  case: an orbit that passes through MAT(36) mid-walk and continues into the L region needs δ facts
  past 35, cascading the range — and "no return to ≤35 after 36" is not landed machinery. The re-run
  route rides already-proved `_p8` proofs with zero open questions. Survey record: the label map
  (WalkPhase.lean arms) is 3 QLOOP / 4 ADV_c / 5 FIN_c (register branch) / 6 FLIP_c / 7 INC1 /
  8–12 ADV_1..PARK_PF_B / 13 INC2 / 14–18 ADV_2..PARK_PT_B / 19 INC3 / 20–24 ADV_3..PARK_STR_B /
  25 ACC_DRAIN / 26 REPAIR / 27–30 DUP/CP / 31 PUSH_ONE / 32 LOOP / 33 ADV / 34 FIN / 35 FLIP;
  branching labels ride the landed `*_gen` case facts (drains some/none, ADV nil/cons combos),
  INC labels are unconditional raw step facts.
- **Threading is pure rfl tower-reads**: every QLOOP-cycle step tower writes only slots 8–11
  (QLOOP consumes @8 → pushes true@11; ADV_c drains @9/@11 into @10; FIN_c pushes @10 on carry-out;
  FLIP_c drains @10 into @9) — slot 26 untouched, so `c'.stk 26 = cfg.stk 26` discharges by
  defeq at every composition point (update-tower reads reduce when the index differs).
- **Landed**: `wl_flip_c_reaches_3_p26` (drain 6→3), `wl_adv_c_reaches_5_p26` (4→5, double
  induction), `wl_fin_flip_c_reaches_3_p26` (5→3, register case-split on the carry bit — step5_false
  leaves the stack untouched, step5_true pushes @10 only), `wl_qloop_reaches_7_p26` (fuel induction;
  cons case threads c₄ → c₃ → c₂ → cfg₁-tower → S by rw-chain). The first three were generated by
  mechanical string transforms of the landed `_p8` sources (asserted-unique substitutions) — zero
  hand-transcription risk; the qloop leg is the same transform plus the explicit @26 rw-chain.
- **Remaining**: 9b-2a-ii = PSV mirror (`wl_adv_psv/flip_psv/fin_flip_psv_reaches_*_p26` +
  `wl_psv_loop_reaches_36_p26` — structurally identical, slots 15/9/10 instead of 9/11/10);
  9b-2b = conv-chain segment family (~16 segment lemmas: adv_1/2/3, fin_flip_1/2/3, park_pf/pt/str
  a/b, acc_drain, repair, dup_a/b, cp_a/b — each an induction over its source slot riding `*_gen`
  case facts; same transform pattern); then `wl_prelude_reaches_mat_p26` composition (peel + three
  legs, @26 threaded through the wl_orbit_add gluing) discharging the 8h BLANK@26 gate for 9c.

Next: 9b-2a-ii (PSV mirror), then 9b-2b (conv chain), then 9c.

**inc 9b-2a-ii (2026-12-21, item-7 assembly leg 2b-ii — _p26 PSV mirror LANDED):**
WalkLedger.lean +295 → 18095 lines, build green, 4/4 new decls baseline-axiom-clean on fresh-import
olean check (zero sorryAx). Exact twin of inc 9b-2a via the same asserted-unique string-transform
pipeline (first build green): `wl_flip_psv_reaches_32_p26` (drain 35→32),
`wl_adv_psv_reaches_34_p26` (33→34, double induction over @15/@9),
`wl_fin_flip_psv_reaches_32_p26` (34→32, register case-split on the carry bit riding step34 facts +
flip_psv_p26), `wl_psv_loop_reaches_36_p26` (fuel induction; cons case threads the @26 chain by the
same rw-chain). PSV-cycle towers write only slots {8, 9, 10, 15} — slot 26 untouched, conjunct
threads by rfl tower-reads. Both cycle legs of the prelude now carry BLANK@26 preservation; what
remains before `wl_prelude_reaches_mat_p26` is the conv-chain segment family (9b-2b).

Next: 9b-2b (conv chain + prelude composition), then 9c.

**inc 9b-2b-i (2026-12-21, item-7 assembly leg 2b-iii.1 — _p26 conv-chain segment family part 1 LANDED):**
WalkLedger.lean +1352 → 19447 lines, build green, 21/21 new decls baseline-axiom-clean on
fresh-import olean check (zero sorryAx). All 21 conversion-chain segment lemmas re-run with the
BLANK@26 preservation conjunct via the proven mechanical-transform pipeline (third consecutive
first-build-green):

- **ADV drains ×3** (`wl_adv_1_reaches_9_p26`, `wl_adv_2_reaches_15_p26`, `wl_adv_3_reaches_21_p26`):
  double induction over the two source slots, nil-nil single step + three cons branches.
- **FLIP drains ×3** (`wl_flip_1/2/3_reaches_11/17/23_p26`): single induction over the drain slot.
- **FIN_FLIP composites ×3** (`wl_fin_flip_1/2/3_reaches_11/17/23_p26`): register case-split on the
  carry bit riding the flip _p26 lemmas (step9/15/21 true/false facts; the false branch leaves the
  stack untouched).
- **Park/drain segments ×12** (`wl_park_pf_a/b_reaches_12/13_p26`, `wl_park_pt_a/b_reaches_18/19_p26`,
  `wl_park_str_a/b_reaches_24/25_p26`, `wl_acc_drain_reaches_26_p26`, `wl_repair_reaches_27_p26`,
  `wl_dup_a/b_reaches_28/29_p26`, `wl_cp_a/b_reaches_30/31_p26`): all twelve share the single-
  induction shape (uniform nil-rfl / IH-obtain / final-refine patterns — asserted-unique transforms).

Every segment tower writes only slots {2..15} — never 26 — so the conjunct discharges by rfl
tower-reads at every composition point. Dependency closure verified flat: no segment rides another
segment (only gen facts + the three flip lemmas), so the family transformed in two batches with zero
cross-batch surprises.

Remaining in 9b-2b: `wl_conv_chain_reaches_32_p26` (straight-line re-run over these 21 segments —
each multi-step segment's obtain gains the conjunct; raw step-fact segments unchanged) +
`wl_prelude_reaches_mat_p26` composition (peel + qloop_p26 + conv_p26 + psv_p26, @26 threaded
through the wl_orbit_add gluing) discharging the 8h BLANK@26 gate for 9c.

Next: 9b-2b-ii (conv-chain leg re-run + prelude composition), then 9c.

### inc 9b-2b-ii — conv-chain leg + prelude composition (2026-12-21) ✅

`wl_conv_chain_reaches_32_p26` + `wl_prelude_reaches_mat_p26` — the last `_p26` pieces.
WalkLedger.lean +193 → 19,638 lines; build green; fresh-import olean check 2/2 baseline axioms
(zero sorryAx). Also removes a stray duplicated "chain stitch + headline" banner left inside the
9b-2b-i section by the transform script (comment-only).

- **Conv-chain leg**: straight-line re-run of `wl_conv_chain_reaches_32` over the 21 segment
  lemmas — the 18 lemma-backed obtains each gain the @26 conjunct (`hp₂…hp₂₁`); the 4 raw
  step-fact segments (labels 7/13/19/31) are unchanged, their `Function.update` towers (slots
  ≠ 26) contributing rfl tower-reads. The preservation chain threads backwards from c₂₁ to S: at
  the two rcases gaps (seg 6/11 destructure c₅/c₁₀ into components for the raw step facts), the
  rcases-rewritten hp₅/hp₁₀ are re-anchored to clean LHS via defeq `have`s, and the raw towers
  bridge with `rfl` equalities. First-build-green after one fix: bare `S 26` numerals need
  annotation — the stack index type is `walkPhaseTM.K`, which carries no OfNat instance (every
  base-proof index is annotated `(i : Fin 27)`).
- **Prelude composition**: peel + qloop_p26 + conv_p26 + psv_p26 glued by `wl_orbit_add`
  (rcases-free, mirroring the base proof); @26 threads c₃₆ ← c₃₂ ← c₇ ← cfg₃ and closes by rfl —
  `wlBlankStk` reads `b :: S 26` at slot 26. Conclusion: from any peel-family entry config, some
  orbit reaches MAT(36) carrying BLANK@26 = b :: S 26.

**8h gate discharged**: instantiating at cfgWalkPhase via the 9a pin (b := M.blank, S 26 = [] —
wpStk default) yields `c'.stk 26 = [M.blank]` at MAT(36) — exactly what the rMat SEL@26 ≠ [] gate
and the 8h BLANK@26 requirement need. The `_p26` preservation family is complete; only 9c (global
assembly → conditional `walk_terminates`) remains for item 7.

### inc 9c-1 — per-step @26 nonempty preservation + orbit lift (2026-12-21) ✅

`step_26_nonempty` + `orbit_26_nonempty` (+ infrastructure: `touches26`, `stepAux_stk_26`,
`m_touches_26_false`) — first leg of 9c. WalkLedger.lean +227 → 19,864 lines; build green
(6685 jobs); fresh-import olean check 5/5 baseline axioms (zero sorryAx).

- **Mechanism**: one per-step δ lemma + orbit induction — no leg re-runs. The rMat gate
  (`wl_rmat_reaches_driver`) needs `cfg.stk 26 ≠ []` at label 132; the value seeds at peel
  (label 2 pushes BLANK@26) and must ride through hidden orbit intermediates to the rMat handoff.
- **Generic path** (labels ∉ {2, 36, 132}): structural `touches26` Bool predicate over Stmt trees
  (inspects push/pop slot fields + continuations only, ignores closures) + preservation lemma by
  induction on Stmt — `branch` nodes handled by IH on both sides via generalize-on-condition +
  simp (no branch resolution needed). Per-label discharge `m_touches_26_false` via `fin_cases` ×
  168 with decide-first ordering (a direct ∀-decide hit maxRecDepth; the three special labels
  close by hypothesis contradiction, `exfalso; simp_all`).
- **Special labels**: label 2 — hand rfl reduction behind a clean-typed ∀-helper (pop @0 → push
  cons onto @26 → push false @9 → goto 3); labels 36/132 — landed step facts
  (`wl_mat_l_branch_{false,true}_gen`, `wl_rmat_branch_{false,true}`) with exact @26 restoration;
  label 132 bridges through the `wlRMatSelStk (b :: rest) S = S` shape equality.
- **Toolchain findings** (this Lean version): `cond` pretty-prints as core `bif` notation and does
  NOT reduce by rfl on literals — simp/simpa reduces it. Implicit-transparency walls: simp
  equation-matching and rw pattern-matching both fail when terms carry `walkPhaseTM.*` projections
  (rcases'd configs do) — special-label handling stays at term level (rfl equations, landed facts,
  defeq `show` reads), and the generic-path transport uses explicit `congrArg … .mpr` instead of
  rw. Same-index tower reads `(update S i v) i = v` are definitional; simp's own closer can leave
  trivial `X = X` goals open under projections (append `rfl`).

### inc 9c-2 — B-leg config-level strengthening (GAP-2) (2026-12-21) ✅

`wl_B_cell_reaches_driver_cfg` + `wl_B_entry_dispatch_cfg` — config-level twins of the B dispatch
legs. WalkLedger.lean +58 → 19,922 lines; probe green against cached olean, full build green
(6685 jobs); fresh-import axiom check baseline (propext, Classical.choice, Quot.sound — zero
sorryAx).

- **GAP-2**: `wl_b_cell_reaches_driver` / `wl_B_entry_dispatch` consume `hb : cfg.var.2.1 = none`
  internally but conclude labels-only (`wlReachesLabel 130`). The B→rMat handoff
  (`wl_B_handoff_to_rmat`, inc 8g) needs reg.B = none AT THE REACHED config — the config-level
  conclusion is what lets 9c-3 compose hA → B-entry → handoff without re-deriving the register
  conjunct.
- **Mechanism** (ride-don't-reconstruct): first-reach unpack (`wl_orbit_least_label` +
  `wl_orbit_label_eq_some`) + the inc 8f range closure (`wl_b_orbit_cell_upto_first_driver`) at
  index N, recovering reg.B = none at the reached config via `Option.some.inj` — the exact dance
  `wl_bdriver_visit_consume_gen` already runs internally. Dispatch case split rides
  `wl_regionB_cell_path`; the DRIVER_B(130) branch is orbit 0 (label + reg.B carried directly).
- **Same-pass correction**: the inc 8a/8b section header's "What is deliberately NOT landed: B's
  range closure" deferral note marked SUPERSEDED by inc 8f (battery + gated closure landed; 8g
  rides them).

Next: 9c-3 (full chain composition → conditional `walk_terminates`).

### inc 9c-3 — full chain composition → conditional `walk_terminates` (Spec 1, item 7 assembly leg 3) (2026-12-21) ✅

`wl_walk_terminates_of_A` — assembles the entire walk chain from cfgWalkPhase into a proof of
`wlWalkTerminates`, conditional on the A hypothesis slot alone. WalkLedger.lean +80 → 20,002 lines;
probe green against cached olean (exit 0, zero errors), full build green (6685 jobs); fresh-import
axiom check baseline (propext, Classical.choice, Quot.sound — zero sorryAx).

- **Statement**: `theorem wl_walk_terminates_of_A (M T n w residue) (hA : ∀ cfg, (∃ l, cfg.l = some l ∧ regionOf l = .A) → wlATerminates cfg) : wlWalkTerminates M T n w residue`. The hA domain is the existential-label form mirroring `wlATerminates`'s own B disjunct; the L exit lands at CONST_DRAIN_A(161), and `regionOf 161 = .A` (landed rfl example in the region-tie block) fires the slot there.
- **Zero new machinery**: pure orbit-additivity composition — term-mode `Eq.trans` chains riding `wl_orbit_add` with inferred types (no entry-literal transcription anywhere; each stitch's type rides the prelude instantiation's entry literal automatically). Chain: pin → prelude_p26 → MAT(36) → 8h leg → L-DRIVER(59) → L exit → 161 ∈ .A → hA → {HALTED | B-entry} → dispatch_cfg (9c-2) → DRIVER_B(130) → handoff → rMat(132) → R-DRIVER(155) → R exit → HALTED. Labels-only conclusions (L exit, rMat) unpack via `wl_orbit_label_eq_some` before the next hop applies; the entry bridge is one `rw [wl_cfgWalkPhase_peel_pin]` at each branch's final goal.
- **rMat gate discharge** (the last open gate): `orbit_26_nonempty` (9c-1) lifted from the post-prelude config c₁ — where `c₁.stk 26 = M.blank :: S₀ 26` by prelude_p26's config-level conclusion — along the composed sub-orbit c₁ → … → c₁₃₂. No leg re-runs.
- **Audit finding (spec gate resolution)**: `WalkInstanceValid` gates NO leg of the chain — termination mechanics are instance-shape-independent (the Brun slot truncates harmlessly at 0; every hop is unconditional given its local facts). The spec's "gated on WalkInstanceValid + hA" resolves to hA only; validity remains a B.4 ledger-bound concern.
- **Case split**: `wlATerminates`'s conclusion branches — the HALTED branch closes at total = n₁+n₂+n₃+N′; the B branch continues through the remaining five hops (total += n₄+n₅+n₆+n₇).
- **One probe tactic fix**: `simp` does not close `M.blank :: X ≠ []` in this toolchain (it rewrites the goal but leaves cons≠nil open); resolved with the noConfusion idiom (`rw [hc₁₂₆]; intro h; cases h`).

Next: item-6 A nested dual-fuel WF (`walkledger-spec-a-dual-fuel.md`) — fills hA and makes
`walk_terminates` unconditional. Item 7 assembly is complete modulo that slot.

## Gap R-2 scoping — the B.2 measure side of cells(R)=T+1 (2027-01-02, HEAD b5a5e65)

Re-derived against current WalkLedger (post route-stitch arc incs 13–18). The §9 poke's verdict
stands — composition needs cycle-return induction "inside the measure" — but the ground has moved:
termination is CLOSED and the WF arc is complete, so what remains is narrower and better-shaped than
the 2026-12-18 framing suggests.

### Current-state map (verified against HEAD)

| Piece | State | Where |
|---|---|---|
| Unconditional termination | **CLOSED** | `wl_walk_full_termination` (inc 11g-xi capstone; hA discharged by `wl_A_terminates_all`, tag `item7-baseline`) |
| Item-6 nested dual-fuel WF arc | **COMPLETE** | 12a/12b/12c — `wlAScopeTerminates_wf` exposes the descent order; remaining per that spec: "B.4 ledger bound (measure refinement)" only |
| R consumption stack | landed (incs 8b–8e) | `wl_rdriver_some/none`, `wl_rdriver_visit_consume_gen` (full cycle driver→driver), `wl_R_fuel_iterate` (existence form: n markers ⇒ exhaustion at a driver config — **no count conjunct**), `wl_R_unconditional_exit` |
| Seed side, general route | landed (inc 17) | `wl_entry_route_seeds_rdriver`: entry ⇒ orbit passes ACC_DRAIN(25) and reaches R_DRIVER(155) with @4 = true :: c₂₅.stk 5 |
| Slot-5 writer set + preservation window | landed (inc 18) | `m_touches_5_false` {27,28,59,91,99}; [0,26] window machine fact; instance pins @5=wpM ^[81], @4=[t,f,f] ^[793] |
| First-reach extraction | landed (inc 4s-5b) | `wl_orbit_least_label` + `wl_orbit_label_eq_some` |
| Orbit-label counting machinery | **ABSENT** | `wlCountLbl` is probe-only (level 1); no WalkLedger count predicate |

The `wl_R_fuel_iterate_aux` induction already traverses full cycles internally (cons case: one
visit-consume → back at a driver config → IH on the tail), so the cycle-return *machinery* for R is
landed in existence form. What's missing is (i) the seed-count promotion from instance to general and
(ii) — only if cells(R) must be a visit count — the counting conjunct itself.

### Gap decomposition

**Track 1 — seed-count promotion (cells-as-fuel = T+1).** Generalize inc 18's pin: c₂₅.stk 5 = S 5
(entry TMARK) along the entry→25 orbit, for arbitrary entry stack S. Pieces:

- **1a. Prelude range batteries** (scan-authoritative, decide-exhaustive structural scans in the
  touches-style): (A′) successors of labels [0,24] stay within [0,25]; (B′) no label in [26,167] has
  a goto target in [0,24] — the prelude is a closed pipeline, nothing returns. Both are δ-structural
  (goto-field scans), ~30–50 lines each.
- **1b. `wl_step_preserves_tmark5` + orbit lift.** Per-step @5 equality for labels ∉ {27,28,59,91,99}
  — rides `m_touches_5_false` (inc 18) through the `stepAux_stk4_preserved` / `stepAux_stk_26`
  structural-induction pattern; no special-label handling needed inside [0,26] (writer set disjoint).
  Orbit-level twin of `orbit_26_nonempty` (inc 9c-1's mechanism: one per-step δ lemma + orbit
  induction, no leg re-runs).
- **1c. First-reach range closure for entry→25.** Mirror of inc 4s-5a's
  `wl_orbit_cell_upto_first_driver`: if N is the least index reaching label 25 (`wl_orbit_least_label`),
  every j ≤ N has an orbit config at labels [0,24] ∪ {25 at N} — induction on j riding batteries A′/B′
  + minimality. Discharges 1b's range hypothesis for the truncation orbit.
- **1d. Seed-count headline.** Instantiate inc 17 at cfgWalkPhase via the peel pin; thread the entry
  census (`wl_entry_tmark`: slot 5 = replicate T false) through 1b–1c to get c₂₅.stk 5 = replicate T
  false; first-reach tie at 155 (mirror inc 9c-2's unpack dance — `wl_orbit_least_label` +
  `Option.some.inj`, or direct orbit-additivity composition with endpoint uniqueness). Candidate:
  `cells_R_seed_count`: ∃ N cR, wlOrbit N (cfgWalkPhase …) = some cR ∧ cR.l = some 155 ∧
  cR.stk 4 = true :: replicate T false.

Effort: ~2 increments (1a+1b; then 1c+1d). Every piece has a landed twin.

**Track 2 — visit-count faithfulness (driver visits = marker count).** Needed ONLY if cells(R) must be
defined as SKEL_R-entry / driver-some-visit count (§10's probe counted those; whether B.3's
correspondence demands the visit definition is an open question below). Pieces:

- **2a. R cell-cycle label set + range closure.** Scan-authoritative label-set determination (SKEL_R(157)
  + E-chain twin + BASE_TT(156) — exact set to be scanned), then a `wl_cell_succ_label`-style closure
  (L's :5185 is the template): successors stay in cycle ∪ {155, 156}.
- **2b. Orbit-label counting predicate** — the novel piece; no WalkLedger precedent. Count of label
  occurrences along an orbit + additivity lemmas over `wl_orbit_add` (recursive counter vs
  List.range-filter shape — implementation choice, probe first).
- **2c. Counting fuel iteration.** Strengthen `wl_R_fuel_iterate_aux` with a count conjunct: the
  induction already traverses full cycles via `wl_rdriver_visit_consume_gen`; counting adds the
  range-closure guarantee that no intermediate config sits at 155 (rides 2a), so visits = IH
  applications + 1 per cons.

Effort: ~3 increments; 2b is the only genuinely new machinery.

**Track 3 — assembly.** Region-decomposition composition: `wl_walk_full_termination`'s chain waypoints
(MAT(36) → L-DRIVER(59) → 161 → [hA] → DRIVER_B(130) → rMat(132) → R_DRIVER(155)) split the walk
orbit; seed count at first 155 visit = T+1 (Track 1); optional visit-count bridge (Track 2). ~1
increment once Track 1 lands. The B.4 ledger bound (the item-6 arc's stated remainder) rides here —
separate statement, AC-5d discipline unchanged (existence only until the measure supports a bound).

### Open questions (owner steer)

1. **cells(R) definition for the general theorem**: fuel count (@4 markers at rDrain entry — Track 1
   suffices) vs visit count (SKEL_R entries / driver some-visits — requires Track 2)? §10's probe
   counted visits; if B.3's correspondence consumes that definition, Track 2 is mandatory, not
   optional.
2. **Quantification scope**: arbitrary entry stack S (strictly more general, no harder — Track 1
   proves c₂₅.stk 5 = S 5 for any S) vs cfgWalkPhase instances only?
3. **Track 2 counting predicate shape**: recursive counter vs orbit-index filter — probe-first per
   the three-probe discipline (`termination-measure-lex.md`).

### Increment proposal (numbering provisional)

- **M-inc 1** — Track 1a+1b: prelude range batteries + `wl_step_preserves_tmark5` + orbit lift.
- **M-inc 2** — Track 1c+1d: first-reach closure + `cells_R_seed_count` headline.
- **M-inc 3** — Track 3 assembly (fuel-count form of cells(R)=T+1) + B.4 ledger-bound scoping note.
- **M-incs 4–6** — Track 2, only on owner ruling that the visit-count definition is required.

Not claimed: no count theorem lands in this scoping pass; §1's formulas stay [DERIVED] until M-inc 2
(promotion) and — if ruled necessary — M-inc 5 (visit faithfulness) land. The step-count formulas (§4)
stay UNRESOLVED and out of scope (AC-5d).
