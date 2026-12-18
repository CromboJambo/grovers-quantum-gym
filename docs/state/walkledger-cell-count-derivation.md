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

## 9. Poke — cell-count composition feasibility (2026-12-18)

Investigated whether the six driver fuel-pop lemmas compose into cells(region)=count. Structural read
of walkPhaseTM source; no new Lean landed (feasibility assessment, evidence-gated).

**Cycle-return path exists.** The L cell cycle returns to its driver: SKELETON(60) → FUSED(41) →
RETAIN/COMPUTE/FIN/FIN_C/RESTORE_C/RESTORE_S/NEWCTR (42–48) → E1..E10 (49–58), and E10's exhaustion
gotos DRIVER(59) (WalkPhase.lean:618). Same shape for B (E10 129 → DRIVER 130) and R (E10 154 →
R_DRIVER 155). The "one cell = one driver visit" control-flow edge is present in all three regions.

**TMARK@5 is driver-exclusive within L.** Across labels 41–60 only the driver (:624) pops/pushes
slot 5; the other slot-5 touches are prelude DUP (:324/:336) and the A region (next item). During L,
TMARK therefore decrements only at the driver — the fuel side of cells(L)=T is clean.

**NEW finding — slot 5 is multiplexed TMARK → C0KEEP (O-1 family).** After L exhausts TMARK@5, the A
region's special cell reuses the freed slot 5 as C0KEEP: CC_B(91) dual-pushes SCR→C0KEEP@5 + Ctr
(:892); FUSED_SV(99) pops C0KEEP@5 + PSV@15 (:969). This is a second multiplexed slot alongside O-1's
slot 4 (WREV→TMARK2). It does not affect cells(L)=T (L runs before the reuse) but must be tracked in
fuel provenance — "slot 5 = TMARK" holds only through the L region.

**Per-cell state varies — the composition obstacle.** NEWCTR(48) advances Ctr each cell (drains
SumC→Ctr, LSB-first) and resets carries; its comment notes "termination is carry-independent." The
cycle is structurally re-entrant, but Ctr/headIdx advances and emission widths grow per cell, so loop
counts are data-dependent. A naive "run the same cycle T times" induction does not typecheck.

**Verdict.** Composing cells(L)=T (and B/R) requires a cycle-return induction over the width-varying
cycle with per-cell Ctr progression — this is the B.2 lexicographic-measure work, not a standalone
lemma. The driver lemmas remain the honest milestone (three proven transfer mechanisms). Recommended
paths: (a) build the termination measure first and let cycle-return live there; or (b) a scoped
instance-level composition probe (native_decide regression, level 1) as an intermediate bridge.
General composition stays Derived until one lands.
## 10. Instance-level composition probe — LANDED (2026-12-18, path b)

§9's recommended path (b) landed as `native_decide` pins in `lean/probe-walkphase.lean`
(`wp_composition_L/B/R`; scan exit 0, zero errors/warnings/sorries). Machine-confirms the §1
cell-count formulas at the pinned instance (q=3, |w|=2, s=2, T=2, B=2, n=7) by counting the
"one cell = one driver visit / one skeleton entry" control-flow edge — the exact edge §9 found
present in all three regions but could not yet compose.

**Method.** Run `walkPhaseTM` from `cfgWP b` to halt (1498 steps), collect the label trace, count
occurrences of each region's skeleton-entry label (entered exactly once per cell via the driver's
some-branch) and its driver label (once per cell + 1 exhaustion visit).

| region | skeleton label | count | = formula | instance value | driver | count | = cells+1 |
|--------|---------------|-------|-----------|----------------|--------|-------|-----------|
| L | 60 (SKELETON) | 2 | cells(L)=T | T=2 ✓ | 59 | 3 | ✓ |
| B | 131 (SKELETON_B) | 2 | cells(B)=n−(2\|w\|+1) | B=2 ✓ | 130 | 3 | ✓ |
| R | 157 (SKEL_R) | 3 | cells(R)=T+1 | T+1=3 ✓ | 155 | 4 | ✓ |

Identical for blank=false and blank=true (cell structure is blank-independent). The driver counts
(cells+1) independently confirm the exhaustion-visit region-transition mechanism §9's poke described:
L's last driver visit routes to A-entry, B's pushes the TMARK2 machine marker then exits to R, R's
routes to BASE_TT.

**What this does NOT change.** Level discipline holds: these are **level-1 instance regressions**,
not general proofs. The §1 formulas stay **[DERIVED]** for general (T,n,w,q) — promotion still
requires the cycle-return induction over the width-varying cycle (B.2 measure, path a). The probe
strengthens the evidence gate (machine-confirmed composition at the instance, on top of the §2 Ctr
boundary fit and the six driver fuel-pop lemmas) but does not promote.

**A-region scoped out.** cells(A)=2|w|+1=5 has no single per-cell driver signal: A's fuel splits
across RUNW@1 (A_special + A_f), RFWD@6 (A_w), and A_true is fuel-less (§1, §5 degeneration). A's
count rides the §2 Ctr boundary law instead (A exit at k=T+(2|w|+1)=7, Ctr=bin(48), pinned
`raCtrA2`). A dedicated A-zone composition probe would need to handle the sub-region structure and
the |w|=0 degeneration separately — deferred.

**Multi-instance still not cheap** (§8 item 3 stands): boundary step numbers differ per instance and
are unknown without the step formula (§4), so generalization must come from source-level driver
proofs (path a), not re-running this probe at other parameters.