# WalkLedger priority-1 formula derivation — region cell counts (2026-12-18)

**Mandate.** Priority 1 of `walkledger-provenance-spec.md` §2/§4: the *smallest defensible* set of
per-region cell-count formulas needed to make parameterized boundary contracts legitimate. Step
formulas are attempted only where cleanly derivable; otherwise marked unresolved (constraint 2).
O-4 is treated as **progress, not closure** (constraint 3). Docs-only this round — no Lean changed.

**Method.** Derive from the §9.33.A region i-range decomposition (g3-evaluator-design.md:3371–3384);
recompute all arithmetic independently (not trusting the blueprint's "= W ✓"); confirm against
instance pins (behavioral contact) and `walkPhaseTM` source drivers (structural contact).

## Level discipline (kept distinct throughout)

| level | meaning | status of cell formulas here |
|-------|---------|------------------------------|
| **Observed** | instance pin values — regression behavior | Ctr pins bin(48)/bin(60)/bin(78), fuel timelines, haltStep 1498 |
| **Derived** | parameterized hypotheses — not yet proved general | **all cell-count formulas in §1–§3 live here** |
| **Proven** | machine guarantees (Lean) | only `wl_headIdx_succ/lt` (stride law) + `wl_entry_*`; cell counts are NOT proven |

No formula below is promoted to Proven. Each carries its evidence gate.

---

## 1. Region cell-count formulas — [DERIVED]

From the §9.33.A i-range table, recomputed independently:

| region | i-range | cells | driver fuel | fuel marks |
|--------|---------|-------|-------------|-----------|
| L (left pad) | [−T, −1] | **T** | TMARK | T |
| A_special | {0} | **1** | RUNW entry pop + mode bit | 1 (RUNW) |
| A_f | [1, \|w\|−1] | **\|w\|−1** (\|w\|≥1) | RUNW remaining | \|w\|−1 (RUNW) |
| A_true | {\|w\|} | **1** | machine-constant transition | **0 — fuel-less** |
| A_w | [\|w\|+1, 2\|w\|] | **\|w\|** | RFWD bits | \|w\| (RFWD) |
| B (tt) | [2\|w\|+1, n−1] | **B = n−(2\|w\|+1)** | BRUN | B |
| R (right pad) | [n, n+T] | **T+1** | TMARK2 + 1 machine marker | T+1 |

- **cells(A) = 2\|w\|+1** (= 1 + (\|w\|−1) + 1 + \|w\|), matching \|x₀\| = 2\|w\|+1.
- **W = total cells = T + (2\|w\|+1) + B + (T+1) = 2T+n+1.** Recomputed: at T=2,n=7,\|w\|=2 → 12 ✓.
- Validity side condition: `WalkInstanceValid` (n ≥ 2\|w\|+1) keeps B ≥ 0.

**Evidence gate.** Structural basis = §9.33.A design decomposition; behavioral confirmation = §2
(Ctr predictions) + §6 (fuel timelines); source drivers present (§6). **Not** machine-proved for
general (T,n,w,q); **not** multi-instance tested. Promotion requires the cluster lemmas' driver
cell-count proofs (rides B.2 measure / B.4).

## 2. Boundary Ctr predictions — [DERIVED, instance-confirmed]

Ctr advances by stride per cell (`wl_headIdx_succ`, proven); boundary k = cumulative cells processed:

| boundary | step | k = cumulative cells | headIdx(k)=(k+1)(q+3) | pin | match |
|----------|------|----------------------|------------------------|-----|-------|
| A exit | ^679 | T + (2\|w\|+1) = 7 | bin(48) | `raCtrA2`=bin(48) | ✓ |
| R-MAT | ^784 | + B = 9 | bin(60) | `rbCtrB2`=bin(60) | ✓ |
| halt | ^1498 | W = 12 | bin(78) | `wpCtrR78`=bin(78) | ✓ |

Three **independent** boundaries fit one law — not a coincidence fit. This is the strongest contact:
a derived parameterized quantity predicting observed machine values exactly. (Instance q=3 only.)

## 3. O-4 reconciliation — [DERIVED progress; O-4 stays UNRESOLVED]

The apparent 2T+n vs 2T+n+1 contradiction dissolves once the two quantities are separated:

- **W = 2T+n+1 counts CELLS** (region i-ranges, §1). It is *not* a fuel total.
- **Fuel markers consumed = 2T+n**: TMARK(T) + RUNW(\|w\|) + RFWD(\|w\|) + BRUN(B) + TMARK2(T) +
  1 machine marker = 2T+2\|w\|+B+1 = 2T+n. Recomputed at instance: 11 ✓.
- **Gap = exactly 1 = the fuel-less A_true cell** (machine-constant transition, §9.33.A:3376).

So neither "W=2T+n+1 as total fuel" nor "2T+n as total cells" is correct — they measure different
resources, and A_true accounts for the difference. **Per the ruling, O-4 remains unresolved:** this
is a candidate reconciliation derived from the design table + instance contact; formal closure needs
machine-level proof that the drivers realize these counts generally (and that no other fuel-less or
multi-fuel cell exists at other parameters). No B.2 measure / B.4 ledger may cite W until then.

## 4. Step-count formulas — [UNRESOLVED]

Per-region step counts require the emission-width cost model: per-cell width grows with headIdx digit
count (§9.36.L.3 "per-cell emission widths vary with head-digit growth"), and cycle variants differ
(full symVar cycle / reduced-B / special cluster, §9.33.C). No closed form is derivable minimally.
Instance values (prelude 123 / L 128(+4) / A 424 / B 105 / R-MAT 9 / R+DRAIN 705; total 1498) are
**regression data only**. Marked unresolved per constraint 2; rides B.4 (priority 5).

## 5. Counterexamples preserved (structural information, not bookkeeping failure)

- **\|w\|=0 — A-zone collapse.** cells(A_f)=\|w\|−1=−1 is nonsensical (true count 0, range [1,−1]
  empty); A_special{0} and A_true{\|w\|}={0} **overlap at index 0**. The special cell's symbol
  b=x₀[0]=true here (vs false for \|w\|≥1), detected by the region-A entry pop (§9.33.F.5). So the
  sub-region formulas are valid only for **\|w\|≥1**; cells(A)=2\|w\|+1=1 still holds but the
  decomposition is degenerate. Preserve: this is where the machine's actual structure differs from
  the generic table.
- **T=0.** cells(L)=0 (L driver vacuous, TMARK empty), cells(R)=1 (TMARK2 + machine marker only).
  Formulas remain well-typed but the L/R fuel symmetry breaks.

## 6. Machine-contact evidence

- **Behavioral:** §2 predictions match `raCtrA2`/`rbCtrB2`/`wpCtrR78` exactly at three boundaries.
- **Fuel timelines (pins):** TMARK `[f,f]→[f]→[]` over ^123→^191→^251 = T=2 L cells; BRUN
  `[f,f]→[]` entry→^784 = B cells; TMARK2 `[t,f,f]→[]` ^784→^1498 = T+1=3 R cells. Each fuel count
  equals its region's cell count — one marker per cell, except A_true.
- **Structural (walkPhaseTM source):** exhaustion-branching drivers throughout (QLOOP/ADV/FLIP/PARK/
  DUP/CP/LOOP); **CP_A/CP_B = START preserving copy** (:340) corroborating START@2 = preserved;
  **DUP : TMARK→TMARK2+TMARK, TMARK preserved** (:330).

## 7. What is NOT claimed

- No cell-count formula is a Proven invariant; all are Derived (level 2), gated on §1's evidence.
- O-4 is not closed (§3). W is not used as a fuel total anywhere above.
- Step formulas are not asserted (§4 unresolved).
- Landed work stands: `wl_headIdx_succ/lt`, `wl_entry_*`, `WalkRegion`, `wl_step3_cons`, `wlConvStk`.
  **Driver-cluster building blocks (2026-12-18):** all six region-driver fuel-pop operations are now
  PROVEN on `walkPhaseTM` for symbolic parameters (level 3) — `wl_ldriver_some/none` (TMARK@5),
  `wl_bdriver_some/none` (BRUN@7), `wl_rdriver_some/none` (TMARK2@4). Shared mechanism: pop one fuel
  marker per cell, σ.1 records it, everything else preserved; exhaustion branches to the next region.
  Region-specific: B's none-case uniquely pushes a machine marker onto TMARK2@4 — the "+1" of
  cells(R)=T+1 (T DUP-copied + 1 pushed). The fuel side of cells(L)=T / cells(B)=B / cells(R)=T+1 is
  now machine-grounded; composing the counts still needs the cycle-return induction (§8), so §1 stays
  Derived overall. TMARK2 loading provenance grounded (entry WREV@4 → repair drain → DUP copy → B
  push); the DUP-copy lemma remains open.

## 8. Next evidence steps (only if promotion is desired)

1. Machine-level proof of each driver's cell count (cluster lemmas; rides B.2 lexicographic measure).
2. Resolve the \|w\|=0 A-zone degeneration explicitly (entry-pop branch, §9.33.F.5) before any
   general A-zone statement quantifies over \|w\|.
3. Multi-instance test is **not** cheap: boundary step numbers differ per instance and are unknown
   without the step formula (§4), so generalization must come from source-level driver proofs, not
   re-running the pinned instance.