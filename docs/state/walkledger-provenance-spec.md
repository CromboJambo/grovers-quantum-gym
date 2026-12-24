# WalkLedger provenance & formula specification — 2026-12-18

**Status.** Governing spec for step-5 (M3′c-1) after the 2026-12-18 ruling. Supersedes the
two-path recommendation in `walkledger-boundary-grounding.md` §7 (ruling chose path 1, narrowed).
This is a **specification**, not an implementation: it fixes what must be established and by what
evidence before any contract function, fuel formula, or consumption theorem is written. No Lean
changed by this document.

---

## 0. Ruling summary (mandate)

1. **Revised execution order** (§2): cell-count/step formulas → fuel provenance → parameterized
   boundary contracts → Ctr/headIdx theorem → B.2/B.4. Path 1 with a narrower commitment: derive
   formulas *only where necessary to make the contracts legitimate*.
2. **Resource taxonomy** (§3): consumed / preserved / control-marker / unaccounted. START@2 is a
   **preserved resource, provisionally**. No PSV consumption theorem until the machine
   demonstrates consumption.
3. **Four provenance obligations** (§5), each with required evidence — kept separate, not folded
   into a substrate.
4. **Next deliverable = this spec**, not another layer of contracts and not more execution proofs.
5. Landed work is preserved: `wl_step3_cons`, `wlConvStk`, the cluster substrate (`WalkRegion`,
   `wlStride`/`wlHeadIdx`, `wl_entry_*`), entry-peel, bridge lemmas — all remain valid components.

## 1. Architectural principle (governing discipline)

> **Never promote an observed instance-level correspondence into a parameterized invariant until
> the operation establishing that correspondence has been proved.**

Implications for step-5:
- An instance pin (e.g. Ctr = bin(48) at ^679) is **regression data**, never a theorem assumption.
- A slot's general form (e.g. "TMARK2 = `[true] ++ replicate T false`") stays a *hypothesis* until
  the loading/consuming operation that produces it is proved on the machine.
- Every formula in §4 carries an explicit **required-evidence** field: the operation or lemma that
  must be proved before the formula may be stated as an invariant. No formula in §4 is asserted.

## 2. Revised execution order

| # | work | reason |
|---|------|--------|
| 1 | Cluster cell-count and step formulas | establish the actual parameterized quantities |
| 2 | Fuel provenance | resolve where every resource originates and terminates |
| 3 | Parameterized boundary contracts | only now derive honest contracts |
| 4 | Ctr/headIdx theorem | connect stride to actual cluster progression |
| 5 | B.2 / B.4 | prove termination and the quantitative ledger bound |

Contracts (old priority 1) move to position 3 because they are *downstream* of the formulas: a
contract function of (T,n,w,blank) whose Ctr value or step count is hard-coded from the instance
would violate §1.

## 3. Resource taxonomy

Four disjoint categories. A slot is assigned only when pin evidence supports it; otherwise it is
**unaccounted** (provenance/consumption not established). "Empty at a boundary" does **not** by
itself establish consumption — the load and consume operations must be identified.

- **Consumed** — demonstrably decreases through machine operations (markers/bits popped per cell).
- **Preserved** — copied or carried through execution; pinned intact across boundaries to halt.
- **Control marker** — determines transitions but is not necessarily consumed.
- **Unaccounted** — provenance or consumption not established; must not be assumed either way.

### Slot classification (census 0–26; grounded status per `walkledger-boundary-grounding.md`)

| slot | accessor | category | evidence / status |
|------|----------|----------|-------------------|
| 0 | tapeAtWP | carried (residue) + emission target | residue pinned intact ^123/^784/^1498; emission appends above peel point |
| 1 | runwAtWP | **consumed** (region A) | `[f,f]` ^255 → `[]` ^679 |
| 2 | startAtWP | **preserved (provisional)** | `wpM` at entry, ^784, and halt ^1498 — intact across the whole walk |
| 3 | acceptAtWP | unaccounted | `[]` throughout; "no consumer identified" (cfgWalkPhase table) |
| 4 | tmark2AtWP | multiplexed → obligation O-1 | `[f,t]`→`[f,f]`→`[t,f,f]`→`[]`; see §5 |
| 5 | tmarkAtWP | **consumed** (region L, one/cell) | `[f,f]` ^94/^123/^140 → `[f]` ^191 → `[]` ^251 |
| 6 | rfwdAtWP | unaccounted → obligation O-2 | loaded `wpRFWD=[t,f]` ^88; emptying unpinned |
| 7 | brunAtWP | **consumed** (region B) | `[f,f]` entry → `[]` ^784 |
| 8 | qAtWP / sumsvAtWP | consumed in conversion (prelude-internal) | `wpQ3=[f,f,f]` at ^6; popped by `wl_step3_cons` |
| 9 | accAtWP | unaccounted | not pinned at read boundaries |
| 10 | mfAtWP (SCR) | working scratch → unaccounted | `[]` ^679/^784/^793; criterion-A output at halt; load/consume timeline open |
| 11 | sAtWP | working scratch → unaccounted | `[]` ^784/^793/^1498 |
| 12 | pfAtWP | preserved/parked | `wpPF` at ^793/halt |
| 13 | ptAtWP | preserved/parked | `wpPT` at ^793/halt |
| 14 | strAtWP | preserved/parked (stride literal) | `wpSTR=bin(q+3)` |
| 15 | psvAtWP | **modified in prelude — not preserved** | `[f]` ^94 → `wpPSV=[t,t]` ^123/^251; relevant to start@2 audit |
| 16 | constAtWP | control/working (materialize/drain cycles) | `[]` ^255, `wpPF/wpPT` ^132/^793/halt |
| 17 | ctrAtWP | progress witness (headIdx) | bin(48)/bin(60)/bin(78); see §4.3 |
| 18 | oAtWP | output accumulator → drained | len 66 ^255 → `[]` halt |
| 19–25 | h/sums/sumc/lenh/lens/rc/rs | working scratch → unaccounted | empty at observed boundaries; timelines open |
| 26 | blankAtWP | **control marker** (blank bit) | `[b]` pinned ^123/^784/^1498; carried, drives selection |

**START@2 ruling:** preserved-resource category, *provisionally*. The pins show it intact at the
intermediate boundary and at halt, so treating it as fuel was premature. **Do not write a PSV
consumption theorem until the machine demonstrates that consumption.** Note PSV@15 is itself
modified in the prelude, so "PSV reads START" cannot be inferred from preservation alone.

## 4. Formula specification (priority 1) — quantities to establish

> **Priority-1 output (2026-12-18):** `docs/state/walkledger-cell-count-derivation.md` derives the
> minimal cell-count formulas (§4.1 below), confirms boundary Ctr predictions against pins, and
> reconciles O-4 at the derivation level (cells=2T+n+1 vs fuel=2T+n; gap = fuel-less A_true) — while
> leaving O-4 formally unresolved and step formulas (§4.2) unresolved pending the cost model.

Each entry: the quantity, its instance anchor (regression only), the parameter-dependence
*hypothesis* (never asserted), and the **required evidence** that must be proved before the formula
may become an invariant (§1). Minimal set needed to make contracts legitimate.

### 4.1 Per-region cell counts
- **Quantity:** `cells(L)`, `cells(A)`, `cells(B)`, `cells(R)` as functions of (T,n,w,q,s).
- **Instance anchor:** Ctr chain bin(18)→bin(48)→bin(60)→bin(78) at cells 2/7/9/12; total 12.
- **Hypothesis (unproved):** each region processes a parameter-determined number of cells driven by
  its fuel markers (TMARK↔L, RUNW/RFWD↔A, BRUN↔B, TMARK2↔R).
- **Required evidence:** for each region, the driver-wrapper loop that pops one fuel marker per
  cell and branches on exhaustion (§9.33.C), proved to iterate exactly `cells(R)` times. Until then
  no boundary Ctr value may be generalized.

### 4.2 Per-region step counts (the cluster k's)
- **Quantity:** `steps(PRELUDE/L/A/B/R-MAT/R+DRAIN)` as functions of the parameters; ledger = Σ.
- **Instance anchor (§9.36.L.3):** prelude 123 / L 128(+4) / A 424 / B 105 / R-MAT 9 / R+DRAIN 705;
  total 1498 (both blanks).
- **Hypothesis (unproved):** each cluster runs "exactly k steps from entry contract to exit
  contract", k = a region formula (L.4).
- **Required evidence:** the cluster lemma for each region — composition of its per-label step
  behavior — giving k symbolically. Instance counts are regression pins, never assumptions.

### 4.3 Ctr progression at boundaries
- **Quantity:** boundary Ctr = `headIdx(k_R)` with `k_R` from §4.1, general in q.
- **Instance anchor:** headIdx(7)=bin(48) ^679, headIdx(9)=bin(60) ^784, headIdx(12)=bin(78) halt;
  stride `wlStride q = q+3` already proved (`wl_headIdx_succ`).
- **Required evidence:** §4.1 cell counts per boundary; then the stride law composes. This is
  priority 4 (Ctr/headIdx theorem), downstream of §4.1.

### 4.4 Fuel totals and W reconciliation
- **Quantity:** per-region fuel consumption; the total `W`.
- **Instance anchor:** entry fuel slots sum to **2T+n** (=11 at T=2,n=7); blueprint §9.36.L.2 states
  "total fuel = W = 2T+n+1" (=12).
- **Provenance caution (§9.29):** `2T+n+1` is the length of `tablePositions T n` and the factor in
  `transitionCellCount = T·(2T+n+1)` — a *table/emission width*, not obviously the fuel-marker total.
  The two may be distinct quantities; §9.36.L.2's "total fuel = W" may conflate them.
- **Required evidence:** obligation O-4 (§5) must reconcile before any W formula is stated.

## 5. Provenance obligations (separate, not folded into a substrate)

| id | gap | required evidence | status |
|----|-----|-------------------|--------|
| O-1 | Slot-4 multiplexing | prove each transformation `[f,t]`→`[f,f]`→`[t,f,f]`→`[]` and its relationship to the next region; identify the TMARK2 loading operation | partial 2026-12-24 — preservation window pinned: `m_touches_4_false` (decide-exhaustive) shows the machine-wide slot-4 writer set is exactly {26, 28, 130, 155}; timeline composition + DUP-chain slot accounting open |
| O-2 | RFWD emptying | identify the exact transition establishing `rfwdAtWP = []` (loaded `wpRFWD` ^88) | closed 2026-12-24 — `wl_A_rfwd_empty` (WalkLedger.lean:20285): any AW_A(87) config has an orbit reaching AW_B(88) with RFWD@6 = []; emptying transition = AW_A exhaustion step (`wl_aw_a_none_gen`) |
| O-3 | TMARK2 loading | establish the loading operation between the A/B boundaries (^679→^784) producing `[t,f,f]` | partial 2026-12-24 — loading operation identified: B DRIVER(130) pushes the +1 machine marker onto the DUP-seeded base (`wl_bdriver_none`, proven); preservation across the window pinned by `m_touches_4_false`; remaining: DUP-chain slot-accounting induction establishing @4 = reverse(TMARK) |
| O-4 | Entry-slot sum vs W | reconcile **2T+n** (entry fuel slots) with **W=2T+n+1**; determine whether W is the fuel total or the §9.29 table-position count, or a distinct quantity | open — highest risk |

O-4 is flagged highest-risk per the ruling: one missing marker can invalidate an otherwise
convincing fuel-accounting argument. No B.2 measure or B.4 ledger may cite W until O-4 closes.

## 6. What this spec does NOT authorize

- **No contract functions** (priority 3) until §4.1/§4.2 formulas are proved.
- **No PSV/start@2 consumption theorem** until the machine demonstrates consumption (§3).
- **No W formula, fuel-pop law, or B.2 measure** citing a total until O-4 closes.
- **No promotion** of any instance pin to an invariant without its establishing operation proved (§1).
- Does not discard landed work — `wl_step3_cons`, `wlConvStk`, substrate, entry-peel, bridges all stand.

> **Update 2026-12-24:** the start@2 audit obligation (boundary-grounding §5) is discharged by
> `wl_cp_window_restores_start` + `m_touches_2_false` — a *preservation* theorem: the CP_A/CP_B
> window restores START exactly, and no arm outside {29, 30} touches slot 2. No consumption
> theorem is claimed; the ruling above stands unchanged.

## 7. Grounding references

- `lean/probe-walkphase.lean` — boundary pins ^6/^88/^94/^123/^132/^140/^191/^251/^255/^679/^784/
  ^793/^1498; literals wpPF/wpPT/wpSTR/wpPSV/wpRFWD/wpM/wpResidue/wpTape/wpQ3 (probe:109–125,260),
  raCtrA2/rbCtrB2/wpCtrR78 (probe:187–217), cfgWP (probe:223).
- `docs/state/walkledger-boundary-grounding.md` — boundary table, Ctr confirmation, fuel timeline,
  slot-4 multiplexing, START@2 finding.
- `docs/state/g3-evaluator-design.md` — §9.36.L/M (4813–4970), §9.29 tablePositions/transitionCellCount
  (2464–2532, 2638), §9.34.E Ctr chain, §9.33.C region drivers.
- `lean/WalkLedger.lean` — substrate (`WalkRegion`, `wlStride`, `wlHeadIdx`, `wl_headIdx_succ/lt`,
  `wl_entry_*`), preserved conversion components.