# Cook-Levin: Verifier trivialization + repair plan

**Date:** 2026-12-14 · **Status:** active · **Priority:** high (blocks `Cook_Levin`)
**Predecessor:** `pvsnp-matchlemma-handoff.md` (match lemma done, committed `72f5fb0`)

## TL;DR

The FinTM2 bridge is **not** the next blocker. `Verifier` in `lean/PvsNP.lean`
has no computability field, so `InNP` holds for *every* decision problem —
including non-computable ones. `NPComplete SAT` is therefore false as stated,
and `Cook_Levin` is unprovable until the definition is repaired. The bridge
work planned in the predecessor handoff is downstream of this fix.

## Finding (machine-checked)

`lean/PvsNP.lean` now contains `InNP_trivial` (~:87): a 12-line proof that
every `DecisionProblem L` has a `Verifier`:

- `verify w c := L w` (ignore the certificate entirely)
- `certBound := Polynomial.C 1`, empty certificate `[]`
- `sound`/`complete` are then trivial

The `Verifier` docstring says "V is decidable in polynomial time", but no
field enforces it: `verifyTime : Polynomial ℕ` is unused decoration, and
nothing ties `verify` to a machine. The `InNP` docstring's "polynomial-time
verifier" claim is likewise unenforced.

## Consequence: `NPComplete SAT` is false as stated

Second conjunct: `∀ M, InNP M → PolyTimeReducible M SAT`. With trivialized
`InNP`, this ranges over non-computable `M`. Any witness `f` would be
polytime-computable with `M w = SAT (f w)`; `SAT` itself is computable
(decodable in exponential time: enumerate assignments over `varsIn f`), so
`M` would be computable — contradiction by diagonalization. The theorem is
unprovable, and arguably refutable, until `Verifier` gains a real
computability requirement.

**Systemic note:** `InEXP_NP_like` (:214) has the same defect (certificate
bound only, no computability on `verify`). Any repair should fix both or
neither; `InNP_implies_InEXP_NP_like` (:220) is genuine but vacuous under
the current definitions.

## Repair options

### Option A — mathlib-native field

```lean
verifyPoly : ∃ _h : TM2ComputableInPolyTime pairEncode decodePair (fun p => verify p.1 p.2), True
```

- **Pro:** matches the style of `InP` / `PolyTimeReducible`; the reduction
  side of Cook-Levin is already mathlib-shaped.
- **Con:** `P_subset_NP` immediately needs machine composition/rewiring
  (build a machine for `fun p => L p.1` from one for `L`). Mathlib's
  `TM2ComputableInPolyTime.comp` does not exist — that is the same wall as
  the `PolyTimeReducible.trans` sorry (:386, mathlib `proof_wanted`).
  **Likely blocked upstream.**

### Option B — local-model field (RECOMMENDED)

```lean
simulates : ∃ (M : SimpleTM) (T : Polynomial ℕ), ∀ w c,
    (verify w c ↔ acceptsInSteps M (T.eval (w.length + c.length)) (pairEncode w c))
```

- **Pro:** Cook-Levin's core chain lives entirely in the local model where
  `cookLevinCorrect` (:3769) and the match lemma are already proven. The
  simulating machine `M_v` comes for free from the hypothesis instead of
  having to be constructed.
- **Con:** three real work items (G2–G4 below): a partial-input formula
  generalization, a local formula evaluator for `SAT_in_NP`, and the
  SimpleTM→FinTM2 bridge for the reduction's polytime-computability.

## Decomposition (grind-sized)

| # | Step | Depends on | Notes |
|---|------|-----------|-------|
| G0 | ✅ Record the bug: `InNP_trivial` + this doc | — | done 2026-12-14 |
| G1 | Strengthen `Verifier` (Option B field); restate `P_subset_NP`, `unionVerify`/`certBoundUnion`/`InNP_union`, `SAT_in_NP`, `Cook_Levin`; same fix for `InEXP_NP_like` | G0 | machines become documented sorries where needed — honest gaps, not regressions |
| G2 | Partial-input Cook-Levin formula: `gadget_initial_partial` fixing prefix `w # sep`, certificate cells free; generalize `cookLevinCorrect` + match lemma | G1 | the real math of verifier-style Cook-Levin |
| G3 | Local formula-evaluator `SimpleTM` for `SAT_in_NP` (tree-walk on tape, polytime bound) | G1 | self-contained local work |
| G4 | Bridge completion: prove `simAccepts`/`simSoundness` in `SimpleTMToFinTM2.lean`, reconcile the two `SimpleTM` copies, wire `PvsNP` to import it | — | independent of G1–G3; can run in parallel |
| G5 | Reduction `f(w) = encodeFormula φ_w` + `TM2ComputableInPolyTime` via G4; close `Cook_Levin` | G2, G4 | final step |

## Bridge file status (verified 2026-12-14)

- `lean/SimpleTMToFinTM2.lean`: separate lake target (`lakefile.toml`),
  **not imported by `PvsNP.lean`** (which imports mathlib only).
- `toFinTM2` (:439) and `simOneStep` are proven; the two core simulation
  theorems — `simAccepts` (:684) and `simSoundness` (:697) — are **sorry**.
- `PvsNP.lean` carries its own copy of `SimpleTM`/`Config` (:436 ff.),
  duplicating SimpleTMToFinTM2.lean's (:56 ff.) — drift risk; G4 reconciles
  (likely: make PvsNP import the bridge file and delete the duplicate).

## Ripple list for G1 (consumers of `Verifier`/`InNP`)

- `P_subset_NP` :107 — needs a machine simulating `L` from `hPoly` (Option B:
  FinTM2→SimpleTM direction does not exist yet; may itself need a sorry or a
  restatement of `InP` locally)
- `unionVerify` :131, `certBoundUnion` :140, `InNP_union` :146 — combine
  two verifiers; new field composes by taking the max of the two time bounds
  and disjoint-range machines (local-model composition is easier than mathlib's)
- `P_eq_NP` :204 / `P_ne_NP` :207 — statements only; become meaningful post-repair
- `InEXP_NP_like` :214 + `InNP_implies_InEXP_NP_like` :220 — same defect, fix together
- `NPComplete` :424 — definition unchanged; becomes true-or-false again
- `SAT_in_NP` :4795 — needs G3's evaluator machine
- `Cook_Levin` :4864 — sorry comment updated to BLOCKED status

## Open question for the user

Option B's `P_subset_NP` repair has an awkward dependency (FinTM2→SimpleTM
simulation). Alternatives if that proves too heavy: restate `InP` in the
local SimpleTM model too (bigger ripple, but one model everywhere), or leave
`P_subset_NP` with a documented sorry and prioritize G2–G5 (the Cook-Levin
chain itself does not need `P_subset_NP`).