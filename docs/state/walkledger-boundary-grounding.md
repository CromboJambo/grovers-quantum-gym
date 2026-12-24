# WalkLedger boundary-contract grounding pass — 2026-12-18

**Purpose.** Ground the §9.36.L.4 "boundary contracts as config functions of (T,n,w,blank)"
before any contract function is written. This is a *reading + provenance* artifact: it records
what each region boundary actually looks like in `probe-walkphase.lean`, which slot facts are
grounded vs hypothesis vs blocked, and what the cluster lemmas must supply before honest
generalization. No Lean changed; discipline per the handoff ("check provenance before
generalizing any slot", "don't convert instance coincidences into general rules").

**Method.** Read every boundary pin in `lean/probe-walkphase.lean` (instance q=3, |w|=2, s=2,
T=2, B=2; `cfgWP b` entry). Boundary step numbers are **instance regression data**, never
theorem assumptions (§9.36.E / ruling qualification 6).

---

## 1. The six region boundaries

| # | boundary | step | transition | label | pin(s) |
|---|----------|------|------------|-------|--------|
| 1 | L entry   | ^123  | PRELUDE → L      | 36        | `wp_l_entry_false/true` |
| 2 | A entry   | ^255  | L → A (via CONST_DRAIN ^251) | 79 | `wp_const_drain`, `wp_l_exit_false/true` |
| 3 | B entry   | ^679  | A → B            | 130       | `wp_a_exit_false/true` |
| 4 | R-MAT ent | ^784  | B → R-MAT        | 132       | `wp_rmat_entry_false/true` |
| 5 | R entry   | ^793  | R-MAT → R        | 155       | `wp_rmat_exit_false/true` |
| 6 | halt      | ^1498 | R+DRAIN → halt   | `none`    | `wp5_final_false/true`, `wp_halt_false/true` |

These six boundaries index `WalkRegion` (prelude/L/A/B/rMat/rDrain/halt) in `WalkLedger.lean`.
Interior cluster boundaries also exist (^88 repair, ^94, ^123→^132 selection, ^140 seed, ^191
cell0_done, ^251 drain entry) — relevant to per-region fuel laws, not region contracts.

## 2. Ctr / headIdx law — CONFIRMED at the instance

Stride literal `wpSTR = bin(q+3) = bin(6)` (probe:114). Ctr values are exactly
`headIdx(k) = (k+1)(q+3)`, LSB-first binary:

| boundary | Ctr literal | value | = headIdx(k) |
|----------|-------------|-------|--------------|
| A exit ^679  | `raCtrA2`  | bin(48) | headIdx(7)  |
| R-MAT ^784   | `rbCtrB2`  | bin(60) | headIdx(9)  |
| halt ^1498   | `wpCtrR78` | bin(78) | headIdx(12) |

§9.34.E chain: bin(18)=headIdx(2) → bin(48)=headIdx(7) → bin(60)=headIdx(9) → bin(78)=headIdx(12).
This is the progress witness `wl_headIdx_succ`/`wl_headIdx_lt` in `WalkLedger.lean` — evidence of
progress, **not** the termination argument (U-7 standing constraint). The k-values (2/7/9/12) are
instance cell counts; their general formulas are cluster-lemma content (§5 below).

## 3. Fuel consumption timeline (grounded by pins)

| slot | fuel | entry | consumed where | evidence |
|------|------|-------|----------------|----------|
| RUNW@1  | \|w\| markers | `[f,f]` | region A | `wp_const_drain` ^255 = `[f,f]` → `wp_a_exit_false` ^679 = `[]` |
| BRUN@7  | B markers     | `[f,f]` | region B | entry `[f,f]` → `wp_rmat_entry_false` ^784 = `[]` |
| TMARK@5 | T markers     | `[f,f]` | region L, one per cell | ^94/^123/^140 = `[f,f]` → ^191 (cell0_done) = `[f]` → ^251 = `[]` |
| TMARK2@4| boundary+T    | — (see §4) | loaded mid-walk, consumed in R | ^784 = `[t,f,f]` → ^1498 = `[]` |
| RFWD@6  | \|w\| bits    | loaded ^88 (repair) = `wpRFWD=[t,f]` | region A_w | **gap**: no pin shows RFWD emptied |

**Gaps to close before a fuel-pop law:** RFWD@6 emptying is unpinned; TMARK2's *loading* step
(when slot 4 becomes `[t,f,f]`) is between ^679 and ^784, not pinned exactly.

## 4. Slot-4 multiplexing timeline (why no simple entry→boundary formula)

Slot 4 (`tmark2AtWP`) is repurposed repeatedly — it is **not** a single fuel reservoir:

```
entry      : WREV = reverse w = [f,t]        (cfgWalkPhase / cfgWP)
^679 (A exit): [f,f]  = wpM                   (repurposed; value ≠ entry WREV)
^784 (R-MAT): [t,f,f] = TMARK2 loaded         (boundary marker + T markers = T+1 = 3 at T=2)
^1498 halt : []                                (TMARK2 fuel consumed in R)
```

Hypothesis (single-instance, **not** yet generalizable): TMARK2 = `[true] ++ replicate T false`
(boundary marker then T markers). The leading `true` could be blank-dependent — unresolved.
This is exactly the provenance trap the handoff flags: do **not** state a W or slot-4 formula
until the loading step and the marker semantics are pinned.

## 5. START@2 finding — affects the explicit audit obligation

`startAtWP = wpM = [f,f]` is pinned at entry, at ^784 (`wp_rmat_entry_false`:469), **and at
halt** (`wp5_final_false`:534). START@2 is therefore a **preserved resource across the whole
walk, not region fuel** — consistent with the `cfgWalkPhase` grounding table's "CP_A/CP_B
preserving copy (labels 29–31)".

Consequence for the start@2/accept@3 audit (the explicit obligation): the hypothesis "PSV
consumes slot 2" is called into question — the pins show START intact at halt, so PSV either
reads-without-consuming or the consumption model differs. The audit must resolve this with a
theorem or counterexample, not assume consumption. `wl_entry_start` still settles only point
(1) (entry content = `replicate M.start.val false`).

**RESOLVED (2026-12-24):** discharged by preservation theorem, not consumption.
`wl_cp_window_restores_start` (WalkLedger.lean) proves: from any config at CP_A(29) with
START@2 = g and TMP@11 = [], some orbit reaches PUSH_ONE(31) with START@2 restored exactly —
CP_A drains @2 into TMP (`wl_cp_a_drain`), CP_B restores it via the dual-push in LIFO order
(`wl_cp_b_restore_track`); the TMP-empty precondition is the walk's scratch-slot discipline.
`m_touches_2_false` (decide-exhaustive over all 168 labels) confirms no arm outside {29, 30}
mentions slot 2 — the formal backing for the δ scan. The "PSV consumes slot 2" hypothesis is
refuted; START@2 remains a preserved resource. The 2026-12-18 ruling is respected: what was
proved is non-consumption with the window mechanism exhibited, never consumption.

## 6. Generalizability analysis

**Cleanly generalizable now (parameter-independent or directly grounded):**
- Boundary **labels**: fixed machine constants (36/79/130/132/155/none), independent of (T,n,w).
- Fuel-**empty status** at boundaries: RUNW empty at B entry, BRUN empty at R-MAT, TMARK2 empty
  at halt — structural facts the cluster lemmas must reproduce.
- Ctr **stride law**: `wlStride`/`wlHeadIdx` already in `WalkLedger.lean`, confirmed by §2.

**Blocked on cluster lemmas (do NOT write contract functions yet):**
- Boundary **step counts** 123/255/679/784/793/1498 are instance regression data. General
  contracts need per-region step-count formulas (the B.4 ledger coefficients).
- Ctr **cell counts** k = 2/7/9/12 at boundaries are instance values; general k-formulas per
  region come from the cluster lemmas.
- O-stream lengths / residues at boundaries (e.g. `(o@18).len = 66` at A entry) are instance.
- TMARK2 loading step + marker semantics (§4), RFWD emptying (§3 gap).

## 7. Recommended path

The boundary contracts as *parameterized config functions* are **downstream of the cluster
lemmas' cell-count/step formulas**, not upstream — writing them now would hard-code instance
coincidences. Two honest options:

1. **Derive region cell-count/step formulas first** (rides B.4 ledger work), then define contract
   functions `cfgWLE ntry / cfgWLA ntry / …` of (T,n,w,blank) with each slot's provenance cited.
2. **Define contracts at invariant granularity now**: label + fuel-empty status + Ctr-stride
   witness, deferring exact step counts/Ctr values to the cluster lemmas. Weaker, but honest.

Either way, the start@2/accept@3 audit (§5) is a standalone obligation and must not be folded
into the substrate. This record is the grounding input for whichever path is chosen.

**UPDATE (ruling 2026-12-18):** path 1 was chosen, narrowed — derive formulas only where necessary
to make the contracts legitimate. The governing plan is now
`docs/state/walkledger-provenance-spec.md` (revised execution order, resource taxonomy, four
provenance obligations O-1..O-4, and the promotion principle). START@2 is reclassified as a
**preserved resource (provisional)**, not fuel; no PSV consumption theorem until demonstrated.

---
*Grounding reads: probe-walkphase.lean pins at ^88/^94/^123/^132/^140/^191/^251/^255/^679/^784/
^793/^1498; literals wpPF/wpPT/wpSTR/wpPSV/wpRFWD/wpM/wpResidue/wpTape (probe:109–125),
raCtrA2/rbCtrB2/wpCtrR78 (probe:187–217); cfgWP (probe:223). Cross-refs: §9.36.L/M
(g3-evaluator-design.md:4813–4970), §9.34.E Ctr chain, historical/handoff-walkledger-2026-12-18.md.*