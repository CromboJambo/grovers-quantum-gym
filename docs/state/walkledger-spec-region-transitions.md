# Spec — Region transitions as machine facts (blocker item 4)

**Status:** owner-picked (2026-12-20) — weave order **2 → 4 → partial 1 → 3 → rest of 1**: this
spec runs SECOND (survey + L→A leg early; A→B reachability after the survey pins A's exit edge;
rDrain→halt attachment rides the descent spec's rDrain cycle-return). Grounded against HEAD
`e30582c` (post inc 5g).
**Design doc:** §4 component roles + §8 rDrain nuance authoritative; in-file blocker inventory
(WalkLedger.lean:2936–2948) is the source list.

## Goal

Orbit-level region-transition lemmas with measure drops at boundaries, for the true execution order
**prelude(0) → L(1) → A(2) → B(3) → rMat(4) → rDrain(5) → halt(6)** — composing the landed
step-level transition facts into config-level reachability + `wlPhasesRemaining` descent ties.

## Current state

**Step-level edges — all landed:**

| Edge | Fact | Status |
|------|------|--------|
| L exit: DRIVER(59) none → CONST_DRAIN_A(161) | `wl_ldriver_none_step` (4t) + `wl_L_exit_reaches_161` | ✅ |
| B→rMat: DRIVER_B(130) none → MAT_R_BRANCH(132) + TMARK2@4 seed | `wl_bdriver_none` | ✅ |
| rMat→rDrain: PF2_B/PT2_B exhaustion → R_DRIVER(155) | `wl_rmat_pf2_b_none`/`wl_rmat_pt2_b_none` (5g) | ✅ |
| rDrain→halt: DRAIN(158) none → halt | `wl_drain_none` + `wl_drain_none_halted` | ✅ |

**Also landed:** `wlPhasesRemaining` + `wlPhasesRemaining_lt_of_phase_lt` (inc 1); orbit glue
(`wl_orbit_add`, label extraction, descent/exit branches); §8 nuance recorded in-file (fuel 0 ≠
region transition within rDrain; component roles region-dependent).

**Missing:**

1. **The unsurveyed legs.** Execution order says L → **A** → B, but the only landed L-exit fact goes
   to CONST_DRAIN_A(161) — a correction-cluster label. Known comment/code divergences to resolve:
   - WalkPhase.lean:623 comment says L DRIVER none → "A-ENTRY(79), pass-3 frontier"; the landed
     lemma says 161. Comment provenance is stale or describes a different driver — resolve against
     code, never the comment (skill discipline).
   - CONST_DRAIN_A branches: `goto 79` vs `goto 161` on a @16 pop (δ read) — the correction cluster
     (159–167: CTR_SEED / CONST_DRAIN_A / GEN-chain) has internal flow nobody has traced.
   - A entry edge (which label(s) enter 61–116 from the cluster) and A exit edge (which A label
     reaches B's entry — FUSED_B(117)? a driver? unknown) are unpinned. The A dual-fuel spec's
     survey overlaps here; coordinate to avoid duplicate δ reading.
2. **Transition reachability lemmas** — from any config at region R's exit label, some orbit reaches
   region R+1's entry label (compose driver-none facts + correction-label steps via `wl_orbit_add`).
3. **Measure-drop ties at boundaries** — component-1 drop: `wlPhasesRemaining` strictly decreases
   across each transition (inc 1 gives the order fact; needs config-level attachment via regionOf).
   Fuel-component behavior per transition (B's BRUN exhausted → rMat none → rDrain TMARK2 seeded
   mid-walk — the seeding is a component-2 INCREASE inside a phase change; the tie must encode it
   honestly, not gloss it as monotone). CellWork floor-guard generalization (`wl_e10_exit_step_tie`
   pattern) at region exits.
4. **rDrain→halt region-level attachment** — item 4's explicit caveat: "rDrain→halt is grounded at
   the cell-work level by wl_drain_none above, but the region-level attachment rides the cycle-return."
   The DRAIN tail is component-3 work, not fuel (§8) — the transition tie must encode the
   region-dependent component roles.

## Work items → increments (rough)

| # | Increment | Depends on | Size |
|---|-----------|------------|------|
| 1 | Correction-cluster survey + execution-order pin (δ trace of 159–167, A entry/exit edges; resolve the :623 comment divergence in place) | — | 1 inc |
| 2 | L→A transition reachability (via cluster) | item 1 | 1 inc |
| 3 | A→B transition reachability | items 1 + A spec survey | 1 inc |
| 4 | Boundary measure-drop ties (component-1 attachment + fuel seeding honesty + floor guards) | items 2–3 | 1–2 inc |
| 5 | rDrain→halt region-level attachment | descent spec's rDrain cycle-return | 1 inc |

**Total: ~4–6 increments.** The L→A and B→rMat legs are relatively independent; the
rDrain→halt attachment is the only hard cross-spec dependency.

## Risks / open questions

- **Label numbering ≠ execution order** (skill discipline): correction labels carry high numbers but
  execute mid-flow; a naive contiguous-range region map would be wrong. The survey pins the true
  flow from δ goto-targets + section headers, and any `regionOf`/boundary judgment calls get named
  with the lean stated before landing (correctness criterion: monotonicity along execution — any
  assignment keeping `wlPhasesRemaining` non-increasing preserves well-foundedness).
- **Comment/code divergence** (:623 vs landed lemmas): fix stale comments in the same pass as the
  survey (in-file status comments rot exactly like docs/).
- **The TMARK2 seeding step is a component-2 increase at a phase boundary** — if the global descent
  tie is stated as "μ strictly decreases per step", this step needs the nested/boundary treatment,
  not a flat-descent claim. Surface in the descent spec's dispatch design.
- **§8 role-dependence must be encoded, not glossed**: rDrain→halt rides cellWork (DRAIN tail), not
  fuel; B→rMat rides fuel exhaustion + seeding; L→A rides driver exhaustion + cluster repair. Three
  different boundary shapes — one generic "transition tie" lemma shape will not fit all three.

## Size

**Medium — 4–6 increments.** The most survey-dependent pick: item 1's δ trace determines how much of
items 2–5 is mechanical composition vs new fact-landing. Pairs naturally with the TMARK2 spec (the
seeding/consumption facts are the same fuel story seen from the boundary side).

## Standing constraints

Zero-sorry policy; U-7 evidence gates; AC-5d; design doc §9 same-pass updates; `feat(M3′c-1): B.2
inc N — …` commits via `-F` msgfile; probe-first; axiom-clean; `lake build WalkLedger` gate.