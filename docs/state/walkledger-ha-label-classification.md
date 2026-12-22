# hA label classification — A-region route graph (Spec 1, item 7)

Status: **COMPLETE — dispatch layer (62/62), universal wrapper (`wl_A_terminates_all`, `8ce7614`), and capstone (`wl_walk_full_termination`, `cd34b92`) all landed.** Batches 1–8: `663050f`, `09d70ec`, `6fa056a`, `d661c12`, `6073bba`, `03a8776`, `0ecacc4`, `8ce7614`. The descent WF item-7 assembly leg is CLOSED: unconditional walk termination, axiom-clean `[propext, Classical.choice, Quot.sound]`.
**Baseline frozen:** tag `item7-baseline` at `4a65896`; reproducibility record:
`docs/state/walkledger-item7-reproducibility.md` (toolchain, axiom outputs, census guard
`lean/scripts/check_item7_census.py`, invalidation contract).
Method: δ-successor edges extracted from landed raw step facts in `WalkLedger.lean`
(concrete statements — ground truth for single-step behavior); multi-step routes from
landed orbit lemmas. Every hop's pos-2 invariant verified against the actual statement
this pass (see per-table notes).

## Terminal corridors and covered set

**Covered labels (62/62)** — `wlATerminates` proved at EVERY A-region label:
{61, …, 116} (the entire A-band; 89 via `wl_A_post_89_terminates`) ∪ {161, …, 166}.
Census verified mechanically against `wl_A_term_N` declarations + post_89.

Two terminal corridors close every route:

- `wl_A_term_116` — cycle_iteration consumes GENFUEL bits at @10 → 130 ∈ region B.
- `wl_A_post_89_terminates` — @10 true/[] → 130; false → drain pipeline → 116 → cycle_iteration.

Invariant distinction that matters for the wrapper:

- **carry**: route concludes `cfg'.var.2.1 = cfg.var.2.1` (pos-2 threaded from entry gate).
- **RESET-none**: route concludes `cfg'.var.2.1 = none` outright (entry gate unused):
  61 via `wl_A_cycle_body_reaches_mat_sel`, 92 via `wl_A_cluster_span_reaches_89_reg`
  (SvPass reset at 101), 99→101 via `wl_A_sv_pass_reaches_101_reg`.

## Graph-coverage invariant (tracked)

For every A-region label N ∈ {61..116} ∪ {161..166} and every config `cfg` with
`cfg.l = some N` and `cfg.var.2.1 = none`: `wlATerminates cfg`.

Maintained by dispatch batches extending the covered set. Acceptance gate per increment:

1. Axiom audit shows `[propext, Classical.choice, Quot.sound]` only — **no sorryAx**.
   (Regression note: one implicit-arg mistake — positional config passed to a lemma whose
   first explicit argument is the label hypothesis — cascaded sorryAx through 13 downstream
   declarations in probe run 1 of inc 11g-ii. Rule: apply such lemmas with named
   `(cfg := c_M)` arguments.)
2. `lake build WalkLedger` green + olean import smoke check.
3. New route lemmas follow the house pattern: explicit-list `_aux` + `{cfg} (hN)` corollary.

## Classification — all 47 uncovered labels

Notation: `→[lemma]→` = landed orbit route; `→[step fact]→` = raw single-step fact
(dispatch via rcases + `wl_orbit1_of_step_eq`). "carry" = pos-2 preserved verbatim by the
hop; COMPUTE-family steps recompute pos-4/5 (faCarryO) but preserve pos-2 — only pos-2
matters for hA. Self-loops are drain iterations handled inside landed slot-empty inductions.

### Corridor F1 — FUSED/FIN front (3 labels) — CLOSED in inc 11g-v (`6fa056a`)

| Label | Route | Invariants | Notes |
|---|---|---|---|
| 62 | →[wl_a_retain_step_reginv]→ 63 [term_63] | carry (register untouched by δ(62), all 8 push branches) | verified |
| 63 | →[wl_a_compute_step]→ 61 [term_61] | carry (v.2.1 verbatim; pos-4/5 recomputed — irrelevant) | verified |
| 65 | →[wl_a_fin_c_true/false]→ 66 [term_66] | carry (register verbatim, both pos-5 branches) | cases E splits false-first |

**Resolved (inc 11g-v, `6fa056a`)**: `wl_a_retain_step_reginv` proves δ(62)'s register
invariance via the 8-way push pattern (slot 19 always; 22 always false; 24 iff B=some;
25 iff C=some) — the retain branch never touches the register, so pos-2 carries in every
shape. `wl_A_term_63` rides the unconditional COMPUTE step fact; `wl_A_term_65` case-splits
pos-5 (Bool constructor order: false first).

### Corridor E — E-chain interior (5 labels) — CLOSED in inc 11g-v (`6fa056a`)

| Label | Route | Invariants | Notes |
|---|---|---|---|
| 70 | →[lift e2]→ 71 →[e3_lenS_empty_stk10_reg]→ 72 →[lift e4]→ 73 →[e5_sumS_empty_stk10_reg]→ 74 →[lift e6]→ 75 →[lift e7]→ 76 →[e8_lenH_empty_stk10_reg]→ 77 →[lift e9]→ 78 →[e10_head_empty_stk10_reg]→ 116 [term_116] | drain legs: carry + @10; lifts (e2/e4/e6/e7/e9): register verbatim `v` — all verified | self-loops at 71/73/76/78 inside eN drain inductions |
| 72, 74, 75, 77 | tails of the same chain to 116 | as above | |

**Resolved (inc 11g-v, `6fa056a`)**: raw step facts can't apply to opaque intermediates,
so each single-successor hop got an opaque-friendly lift (`wl_A_eX_reaches_Y_reg`,
rcases + orbit1 + rfl conjuncts); term lemmas compose lifts + landed `_stk10_reg` drain
legs with calc-threaded pos-2 and iterated `wl_orbit_add`. Pitfalls hit (probe runs 1–2):
Bool `cases` order is false-first; tuple registers must keep all five components;
composition hypothesis names must be ASCII-consistent; definition order matters for
term_62 → term_63.

### Corridor EN — entry corridor (7 labels) — CLOSED in inc 11g-vi (`d661c12`)

| Label | Route | Invariants | Notes |
|---|---|---|---|
| 80 | →[entry_mf_a_pf_empty_stk10_reg]→ 81 →[entry_mf_b_scr_empty_stk10_reg]→ 84 | carry + @10 (both verified) | self-loop at 80 inside mf_a drain induction |
| 81 | →[entry_mf_b_scr_empty_stk10_reg]→ 84 | carry + @10 | self-loop inside drain |
| 82 | →[entry_mt_a_pt_empty_stk10_reg]→ 83 →[entry_mt_b_scr_empty_stk10_reg]→ 84 | carry + @10 | |
| 83 | →[entry_mt_b_scr_empty_stk10_reg]→ 84 | carry + @10 | self-loop inside drain |
| 84 | case-split @10: cons →[wl_skel_g_step_pack]→ 90; nil →[wl_a_skel_g_none_gen]→ 61 [term_61] | both branches carry (verified: pack has pos-2 conjunct; none_gen register `(none, v.2.1, …)`) | then 90 →[cc_a]→ 91 →[cc_b]→ 92 [term_92] |
| 90 | →[entry_cc_a_ctr_empty_stk10_reg]→ 91 →[entry_cc_b_scr_empty_stk10_reg]→ 92 [term_92] | carry + @10 (verified) | self-loop at 90 inside drain |
| 91 | →[entry_cc_b_scr_empty_stk10_reg]→ 92 [term_92] | carry + @10 | self-loop inside drain |

**Resolved (inc 11g-vi, `d661c12`)**: all six entry drains are uniform opaque-friendly
corollaries (`{cfg} (hN)` → ∃ orbit to next label with slot-empty + @10 carry + pos-2
carry); term lemmas chain them with `Eq.trans hg hnone` threading. 84's @10 split uses the
repo idiom `cases hstk : S (10 : Fin 27) with | nil | cons b rest`; nil branch rides the
verbatim-register `wl_a_skel_g_none_gen` step fact into term_61, cons branch rides
`wl_skel_g_step_pack` (orbit-1 to 90, pos-2 carry) into term_90. Pitfall: extracted RHS
configs must be cut at `:= by` — the statement regex spans the proof body when no blank
line separates them.

### Corridor SC — special-cluster interior (9 labels) — CLOSED in inc 11g-vii (`6073bba`)

| Label | Route | Invariants | Notes |
|---|---|---|---|
| 93 | →[wl_a_retain_s_some + companions]→ 94 →[wl_a_compute_step_sc]→ 92 [term_92] | carry (verbatim; then v.2.1) — verified | fact conditioned on pos-1..3 = some; δ(93) single goto 94 across shapes |
| 94 | →[wl_a_compute_step_sc]→ 92 [term_92] | carry (v.2.1) | verified |
| 95 | →[wl_A_fin_sc_reaches_99_reg]→ 99 (alt: fin_legs_sc → 97) | carry + @10 | orbit lemma encapsulates pos-4 branch |
| 96 | →[wl_a_fin_c_true_sc + companions]→ 97 →[restore_s_rs_empty_stk10_reg_sc]→ 98 →[newctr_sumc_empty_stk10_reg_sc]→ 99 → tail below | carry + @10 (verified) | |
| 97 | →[restore_s_sc]→ 98 → tail | carry + @10 | self-loop inside restore_s_sc induction |
| 98 | →[newctr_sc]→ 99 → tail | carry + @10 | self-loop inside newctr_sc induction |
| 99 | →[wl_A_sv_pass_reaches_101_reg]→ 101 →[wl_A_fin_sv_reaches_102_reg]→ 102 [term_102] | **RESET-none** + @10 at sv_pass; carry + @10 at fin_sv | verified |
| 100 | →[step fact]→ 99 → tail | carry (pos-2 via `.2.1` projection; pos-4/5 recomputed by faCarryO — irrelevant) | verified |
| 101 | →[wl_A_fin_sv_reaches_102_reg]→ 102 [term_102] | carry + @10 | verified |

**Resolved (inc 11g-vii, `6073bba`)**: δ(93) got a register-invariance fact
(`wl_a_retain_s_step_reginv`, 4 branches — pos-1 × pos-3; pos-2 carried verbatim in all,
push pattern varies). 96 case-splits pos-5 (`cases c5` after rcases-ing the register tuple;
Bool false-first) into fin_c_true/false_sc. SvPass at 99 RESETS pos-2 to none — term_99
composes TWO orbit_add hops (sv_pass → fin_sv → term_102) with an intermediate Eq.trans.
Process note: term_101 was initially omitted from the batch and caught by the olean
import check — verify the batch label list against the doc before generating.

SC tail (shared): 99 →[sv_pass]→ 101 →[fin_sv]→ 102 [term_102].

### Corridor SE — SE-chain interior (7 labels + 6 self-loop tails) — CLOSED in inc 11g-viii (`03a8776`)

| Label | Route | Invariants | Notes |
|---|---|---|---|
| 103 | →[wl_a_se2_step]→ 104 →[se3_drain_reaches_105_reg]→ 105 →[step]→ 106 →[se5_drain_reaches_107_reg]→ 107 →[step]→ 108 →[step]→ 109 →[se8_drain_reaches_110_reg]→ 110 →[step]→ 111 →[se10_drain_reaches_112_reg]→ 112 →[step]→ 113 →[se12_drain_reaches_114_reg]→ 114 →[step]→ 115 →[se14_drain_reaches_89_reg]→ 89 [post_89] | seN legs: carry + @10 (verified); step hops (103/105/107/108/110/112/114): register verbatim `v` — all verified | self-loops at 104/106/109/111/113/115 inside seN drain inductions |
| 105, 107, 108, 110, 112, 114 | tail of the same chain to 89 | as above | |

**Resolved (inc 11g-viii, `03a8776`)**: the full SE chain 103 → … → 115 → POST_S(89) is
composed — seN drain legs (6 binders: orbit ∧ l ∧ pos-2 ∧ @10) alternate with seN step
hops (register verbatim `v`, slot-18 pushes only). se14 exits at 89; term_115 hands off to
`wl_A_post_89_terminates`. ALSO landed: E-tail terms 71/73/76/78 — the eN drain legs are
themselves entry-point lemmas (`{cfg} (h71)` etc.), so each tail is a one-obtain compose.
Scope note: the original batch table undercounted — self-loop labels (71/73/76/78 and
104/106/109/111/113/115) are A-region entry points too and need their own term lemmas;
all 22 remaining labels were folded into batches 6–7.

### Corridor GEN — GEN chain (5 labels) — CLOSED in inc 11g-ix (`0ecacc4`)

| Label | Route | Invariants | Notes |
|---|---|---|---|
| 162 | →[gen_mf_a_pf_empty_stk10_reg]→ 163 →[gen_mf_b_scr_empty_stk10_reg]→ 166 →[wl_a_gen_skel_step]→ 61 [term_61] | drains: carry + @10 (verified); skel step: register verbatim `v` (verified) | self-loops at 162/163 inside GEN drain inductions |
| 163 | →[gen_mf_b_scr_empty_stk10_reg]→ 166 → 61 | carry + @10 | |
| 164 | →[gen_mt_a_pt_empty_stk10_reg]→ 165 →[gen_mt_b_scr_empty_stk10_reg]→ 166 → 61 | carry + @10 | self-loop inside drain |
| 165 | →[gen_mt_b_scr_empty_stk10_reg]→ 166 → 61 | carry + @10 | self-loop inside drain |
| 166 | →[wl_a_gen_skel_step]→ 61 [term_61] | carry (verbatim) | verified |

**Resolved (inc 11g-ix, `0ecacc4`)**: GEN drains are uniform `{cfg} (hN)` entry lemmas
(7 binders); term_166 rides the gen_skel step fact (register verbatim `v`, slot-18 push)
into term_61. Probe green run 1; census check confirms 62/62.

### Corridor CD — CONST_DRAIN_A (1 label) — CLOSED in inc 11g-iv (`09d70ec`)

| Label | Route | Invariants | Notes |
|---|---|---|---|
| 161 | →[wl_A_const_drain_a_reaches_79_reg]→ 79 [term_79] | carry (orbit-level, strengthened) | self-loop (@16 drain) inside the strengthened induction |

**Resolved (inc 11g-iv, `09d70ec`)**: `wl_A_const_drain_a_reaches_79_aux_reg` re-proves the
@16-drain induction over the concrete some/none_gen facts with a pos-2 carry conjunct
(identify-form iterate proof mirrored from the original; both conjuncts close by rfl/defeq),
plus `wl_A_const_drain_a_reaches_79_reg` corollary and `wl_A_term_161` dispatch. Axiom-clean,
BUILD GREEN, olean-verified. Covered set now **16 labels**: {61, 64, 66, 67, 68, 69, 79, 85,
86, 87, 88, 89, 92, 102, 116, **161**}.

## Cycle-risk analysis

No uncovered label is trapped in a cycle among uncovered labels:

- Every self-loop label (66, 67, 68, 71, 73, 76, 78, 80–83, 90, 91, 97, 98, 104, 106,
  109, 111, 113, 115, 161–165) has a landed slot-drain induction proving its orbit exits
  to the next corridor label — 161's orbit-level strengthening landed in inc 11g-iv.
- The δ graph funnels every uncovered label into the covered set; the covered set
  terminates via cycle_iteration (116 → 130) or post_89 (89 → 130, or pipeline → 116).
- Determinism note: each config has exactly one successor; "branching" in the tables is
  register/stack-shape case analysis, with companion facts for every shape and a single
  goto label per branch group.

## Dispatch plan (batches)

| Batch | Labels | Work |
|---|---|---|
| 2 ✓ `09d70ec` | 161 | const-drain strengthening + term_161 (the gap — CLOSED) |
| 3 ✓ `6fa056a` | 62, 63, 65, 70, 72, 74, 75, 77 | F1 + E corridors — reginv fact + step lifts + compositions (CLOSED) |
| 4 ✓ `d661c12` | 80–84, 90, 91 | EN corridor — drain routes + skel_g case-split (CLOSED) |
| 5 ✓ `6073bba` | 93–101 | SC interior — reginv δ(93) + leg chains + SvPass two-hop (CLOSED) |
| 6 ✓ `03a8776` | 71, 73, 76, 78, 103–115 | E tails + SE chain (CLOSED; scope corrected to include self-loop tails) |
| 7 ✓ `0ecacc4` | 162–166 | GEN chain — drains → 166 → gen_skel → 61 (CLOSED; **62/62 complete**) |
| 8 ✓ `8ce7614` | — | universal wrapper `wl_A_terminates_all` (62-branch decide dispatch) + capstone `wl_walk_full_termination` (`cd34b92`) |
| 8 | — | universal wrapper: `wl_A_label_cases` (5f51369) + 62-way rcases dispatch |

Each batch lands as its own increment with the acceptance gate above. The wrapper (batch 8)
is blocked until batches 2–7 complete — every A-region label must show a terminating route
before the universal ∀ statement is attempted.