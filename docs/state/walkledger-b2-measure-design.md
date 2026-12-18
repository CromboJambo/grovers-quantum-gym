# WalkLedger B.2 — termination measure design (resource vs execution accounting)

**Status: DESIGN.** No Lean landed yet; no termination claimed. Mandate 2026-12-18: build the
well-founded termination measure **first**; cycle-return composition lives *inside* it; the six
driver lemmas stay independently-proven transition facts; **no step-count bound (1498) until the
symbolic measure supports it.**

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

**Pending:** inc 3 `cellWork` — awaiting framing steer (§5: active-drain remainder vs cycle-label
rank). Then μ assembly + lex-descent (inc 4), B.4 ledger (inc 5).

**rDrain nuance (found in inc 2, recorded for durability):** WalkRegion splits R into rMat (phase 4,
^784–^793 handoff) and rDrain (phase 5, ^793→halt = R cells + DRAIN). By elimination the TMARK2-
consuming R cells live in rDrain, so `wlFuelSlot .rDrain = @4`; regionOf confirmation pending.
Consequence for the measure: **fuel hitting 0 does not always transition regions** — within rDrain,
TMARK2 depletes to 0 but DRAIN work (component 3) remains before halt. So the lex-descent's component
roles are region-dependent: fuel drives the L/B transitions, but rDrain→halt is driven by cellWork,
not fuel. The "region transition fires when component 2 hits 0" shorthand (§4) holds for single-fuel
regions only.