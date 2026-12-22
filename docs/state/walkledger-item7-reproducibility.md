# Reproducibility record — item-7 baseline (walk termination)

Status: **FROZEN BASELINE.** Item-7 assembly CLOSED 2026-12-22. Item-6 opened as its own arc
2026-12-22 (§8 answer recorded below); this record's baseline stays frozen — item-6 work must not
regress the capstone or the census guard.
Baseline commits: `cd34b92` (capstone `wl_walk_full_termination`) + `4a65896` (doc sync),
tagged **`item7-baseline`**. Everything below was re-verified fresh on 2026-12-22 against
the frozen tree — not quoted from session history.

## 1. The result

```lean
theorem wl_walk_full_termination (M : SimpleTM) (T n : ℕ) (w residue : List Bool) :
    wlWalkTerminates M T n w residue :=
  wl_walk_terminates_of_A M T n w residue wl_A_terminates_all
```

Unconditional termination for the quantified `SimpleTM` walk interface, under the
definitions and assumptions encoded in the formalization (`walkPhaseTM`, `wlOrbit`,
`wlWalkTerminates`, `regionOf`). **This is a formal theorem about the model, not
empirical evidence that an arbitrary real-world computation terminates.**

## 2. Theorem dependency chain

```
wl_walk_full_termination                      (capstone, one line)
└─ wl_walk_terminates_of_A                    (walk-level assembly; hA is its ONLY hypothesis)
   └─ hA := wl_A_terminates_all               (universal wrapper, inc 11g-x)
      ├─ wl_A_label_cases                     (62-disjunct case split; kernel `decide` over Fin 168)
      └─ 62× per-label dispatch:
         ├─ wl_A_term_N   (N ∈ {61..88, 90..116, 161..166}; 61 lemmas)
         └─ wl_A_post_89_terminates           (label 89; POST_S descent)
            each term lemma composes:
            ├─ route/orbit lemmas (22 `*_reaches_*`, 43 `*_reg` drain legs, carry+@10 conjuncts)
            ├─ raw step facts (50 `wl_a_*step*`, δ-table behavior at concrete labels)
            └─ walkPhaseTM.step / wlOrbit definitions + orbit additivity (wl_orbit_add, wl_orbit1_of_step_eq)
```

## 3. Inventory (exact counts from the frozen tree)

| Category | Count | Notes |
|---|---|---|
| `wl_A_term_N` termination lemmas | 61 | one per A-region label except 89 |
| `wl_A_post_89_terminates` | 1 | label 89 (POST_S) |
| `wl_A_terminates_all` (wrapper) | 1 | hA shape, explicit cfg |
| **Total wlATerminates-producing results** | **63** | the dispatch layer + wrapper |
| Route lemmas (`*_reaches_*`, `*_reg`) | 22 + 43 | orbit-level legs with pos-2/@10 conjuncts |
| Raw step facts (`wl_a_*step*`) | 50 | δ-table behavior, concrete configs |

The 63 termination results are **infrastructure, not scaffolding**: each encodes a
routing + invariant-preservation argument (pos-2 carry, @10 preservation, register
invariance where needed) and is independently auditable via `#print axioms` + statement
inspection. They outlive the capstone as the machine-level termination argument.

## 4. Toolchain (exact)

| Component | Version |
|---|---|
| Lean | `leanprover/lean4:v4.37.0-rc2` (`lean/lean-toolchain`) |
| Lake | 5.0.0-src+97c12b4 (Lean 4.37.0-rc2, commit 97c12b4b) |
| Mathlib | rev `8b31bd71d0bb7ae0a543b99698089f6df0023f8e` (`lean/lake-manifest.json`, manifest v1.3.0) |

## 5. Reproduction commands

```sh
cd lean
lake build WalkLedger                          # expect: Build completed successfully (6685 jobs)
lake env lean scripts/../<probe>.lean          # axiom probes, below
python3 lean/scripts/check_item7_census.py     # expect: OK ... exit 0
```

Axiom probe file (run with `lake env lean`):

```lean
import WalkLedger
#print axioms wl_walk_full_termination
#print axioms wl_A_terminates_all
#print axioms wl_walk_terminates_of_A
#print axioms wl_A_label_cases
#print axioms wl_A_term_61
#print axioms wl_A_post_89_terminates
```

## 6. Axiom audit output (fresh, 2026-12-22, frozen tree)

```
'wl_walk_full_termination' depends on axioms: [propext, Classical.choice, Quot.sound]
'wl_A_terminates_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'wl_walk_terminates_of_A' depends on axioms: [propext, Classical.choice, Quot.sound]
'wl_A_label_cases' depends on axioms: [propext]
'wl_A_term_61' depends on axioms: [propext, Classical.choice, Quot.sound]
'wl_A_post_89_terminates' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Baseline: `[propext, Classical.choice, Quot.sound]` only. **No `sorryAx` anywhere in the
capstone chain.** (Pre-existing `sorry`s live in other files — e.g. PvsNP.lean — and are
not reachable from this chain; the zero-sorry policy for WalkLedger's item-7 path holds.)

## 7. Census result + invalidation contract

Fresh census (2026-12-22): `wl_A_label_cases` disjuncts = {61..116} ∪ {161..166} =
62 labels = the A-region bands of `regionOf`; every disjunct has a termination lemma
(61 `wl_A_term_N` + post_89); wrapper present. **Missing: NONE.**

Two invalidation paths, both loud by design:

1. **Lean level (primary):** `wl_A_label_cases` is proved by kernel `decide` over
   `Fin 168`. Any change to `regionOf`, the label set, or the case-split statement makes
   that proof fail to elaborate → wrapper fails → capstone fails. The build *cannot* pass
   with a stale case split; a future label addition invalidates the chain at compile time.
2. **Script level (explicit):** `lean/scripts/check_item7_census.py` recomputes the census
   from declarations (disjunct list vs expected bands, per-label lemma existence, wrapper
   presence) and exits nonzero on mismatch. Run it after any label/region change; it will
   fail until the dispatch layer is extended and this record updated.

## 8. Boundary: item-6 is a separate obligation

Item-7 (termination via the 62-label dispatch construction) is CLOSED. Item-6 (A nested
dual-fuel WF, `walkledger-spec-a-dual-fuel.md`: `wlMeasure` over active labels →
`WellFounded.fix`) is **not** implied by, and does not blur, this status. The question
that should govern whether item-6 opens as a new arc:

> What does the nested dual-fuel measure prove that the existing 62-label dispatch
> construction does not already prove — a genuinely stronger structural result, a more
> general termination mechanism, or an alternative proof architecture?

Until that question is answered, item-6 stays scoped-but-unopened.

**Owner answer (2026-12-22):** *"the arc's shape stronger result"* — of the three candidates,
item-6 delivers a genuinely stronger structural result: the **shape of region A's descent arc** —
the nested well-founded measure structure (phase-ranked fuel drain × |GENFUEL@10| cycle count ×
compute depletion) exposed as an object — which the 62-label case dispatch does not provide.
Dispatch proves *that* every A label terminates; the WF arc proves *how* the walk descends through
A. **Item-6 status: scoped-but-unopened → OPENED** as its own arc. Scope, landed-machinery
inventory, named gaps (G1–G4) and increment plan (12a–c): `walkledger-spec-a-dual-fuel.md`
§"Item-6 WF arc — opening scope". The item-7 baseline above is untouched: this arc is measure
refinement, not termination re-proof.

## 9. Provenance of the dispatch layer

Batches 1–8 (all axiom-clean, probe-gated): `663050f` (batch 1, 14 lemmas), `5f51369`
(case split), `09d70ec` (batch 2, const-drain gap), `6fa056a` (batch 3, F1+E), `d661c12`
(batch 4, EN), `6073bba` (batch 5, SC), `03a8776` (batch 6, SE + E tails), `0ecacc4`
(batch 7, GEN — 62/62), `8ce7614` (batch 8, wrapper), `cd34b92` (capstone).
Classification doc: `walkledger-ha-label-classification.md`. Method + pitfalls: skill ref
`walkledger-entry-path.md` (shor-grover-quantum-gym).