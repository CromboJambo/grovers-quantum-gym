# Spec — Region transitions as machine facts (blocker item 4)

**Status:** owner-picked (2026-12-20) — weave order **2 → 4 → partial 1 → 3 → rest of 1**: this
spec runs SECOND (survey + L→A leg early; A→B reachability after the survey pins A's exit edge;
rDrain→halt attachment rides the descent spec's rDrain cycle-return). Grounded against HEAD
`e30582c` (post inc 5g).
**Update (2026-12-21, post arc):** items 1–2 LANDED (inc 6d survey + execution-order pin; inc 6e
L→A transition reachability via CONST_DRAIN_A — both ✅ in the work-items table). Item 3's
orbit-level A→B version stays deferred: the post-8g A-fork decision (descent spec §"The A-fork")
routes item 7 through an explicit A-hypothesis slot, so the orbit-level attachment rides the
a-dual-fuel workstream. Items 4–5 unchanged (boundary measure-drop ties pending; rDrain→halt
region-level attachment still rides descent cycle-return composition).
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

1. ~~**The unsurveyed legs.**~~ **Survey DONE (inc 6d).** δ trace pins the true flow:
   - Prelude materialization exhaustion (MAT_PF_B(38) / MAT_PT_B(40)) → CTR_SEED(159→160):
     STR@14 → SCR@11 reverse, then dual-push into Ctr@17 + STR@14 (reverse-of-reverse = original
     order into BOTH; STR preserved for region A); exhaustion resets c4/c5 := false → L-DRIVER(59).
   - L DRIVER(59) none → CONST_DRAIN_A(161): pop-discard CONST@16 self-loop (|CONST| steps,
     "+4 steps |CONST|=3" per the δ comment); exhaustion → A-ENTRY(79).
   - A-ENTRY(79): pop RUNW@1 mode branch — some (|w|≥1) → push false @10 → 80; none (|w|=0) →
     push true @10 → 82. Region A = special cell only in the |w|=0 case.
   - MAT_SEL(116) per-cell CONST selection: pop GENFUEL bit @10 — false → GEN_MF_A(162), true →
     GEN_MT_A(164) (GEN chain, correction #8: generic-context materialization bypassing SKEL_G
     dispatch; each *_B dual-pushes CONST@16 + PF/PT@12/13; exhaustion → GEN_SKEL(166): push
     [f,t,f] onto O@18 → FUSED(61) generic core). **Bit none → B DRIVER(130) = the A→B edge.**
   - **Comment resolutions (fixed in place, inc 6d):** :623 ("none → A-ENTRY(79), pass-3 frontier")
     was stale — code goes to 161; 79 is the eventual destination via CONST_DRAIN_A. Bonus: the
     MAT_SEL comment claimed "none → halt (region-B stub in this probe)" — also stale (code: goto
     130; the B section is fully landed). Third stale comment noted, NOT fixed (out of survey scope):
     DUP_B(:330) "exhaustion → halt" vs code push false @15 → goto 29 (PSV derivation) — fix when
     prelude facts land.
   - **Bonus landing (inc 6d):** `wl_mat_sel_exit_bdriver_gen` + `wl_mat_sel_gen_mt_gen` +
     `wl_mat_sel_gen_mf_gen` — full δ coverage of MAT_SEL(116), which had no step facts at all.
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
| 1 | Correction-cluster survey + execution-order pin (δ trace of 159–167, A entry/exit edges; resolve the :623 comment divergence in place) | — | ✅ inc 6d |
| 2 | L→A transition reachability (via cluster): CONST_DRAIN_A(161) step facts + drain-to-79 induction (discard-only twin of the DRAIN loop), composed with `wl_ldriver_none_step` | item 1 ✅ | ✅ inc 6e |
| 3 | A→B transition reachability: boundary edge landed (`wl_mat_sel_exit_bdriver_gen`, inc 6d); orbit-level "from any A config" version needs per-cell-loop composition — defer until the descent spec needs it | items 1 + A spec survey | 1+ inc (deferred) |
| 4 | Boundary measure-drop ties (component-1 attachment + fuel seeding honesty + floor guards) | items 2–3 | 1–2 inc |
| 5 | rDrain→halt region-level attachment: cell-level conditional chain landed (`wl_R_exit_reaches_halt`, inc 6c); region-level attachment rides the descent cycle-return | descent spec's rDrain cycle-return | 1 inc |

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