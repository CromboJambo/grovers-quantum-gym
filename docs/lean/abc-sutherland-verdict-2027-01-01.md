# abc / Sutherland rebuild — external-track verdict

**Date:** 2027-01-01 · **Status:** verdict recorded — deferred to external track, no in-repo action
**Sources:** `docs/lean/audit-2026-12-15.md` §8 (line 85), `papers/abc_conjecture/README.md`
(verification-status section), wave-2 survey item 3.

## What is being decided

Audit §8 routes the abc paper's Lean solution (OpenAI Math Release Family 383,
"The abc conjecture", Dec 11 2026) to the **external ftw3 pipeline** — the same
track that proved itself on Beal (9,848-module source build + comparator kernel
re-check). The wave-2 survey ranked `abc_conjecture` station formalization as
deferred for the same reason: the station's own content is scan infrastructure
(SPF sieve, radical tables, gcd/powmod over bounded ranges, quality leaderboard)
with a decidable core, but Theorems A–D are external and attribution-heavy.
This doc records the verdict so the deferral is a decision, not an omission.

## The known comparator failure, characterized

Andrew Sutherland (MIT) rebuilt the Family 383 Lean files on Dec 12 2026
(1,189 modules / 248,201 lines; Lean v4.34.1, mathlib `d13f23b7`;
math.mit.edu/~drew/abc/). Of the four comparator challenges:

| Challenge | Result |
|---|---|
| ClassicalABC | every check passes |
| EffectiveABC | every check passes |
| SharpHigherABC | every check passes |
| MinimalFourTermException | fails **only** `lake comparator`'s proof-term identity check |

The failure mode is fully characterized in the rebuild report: an
**auto-generated typeclass instance differs in size** (7,881 vs 7,688 chars)
between the two proof terms being compared; the **statements are identical**, and
the challenge passes con-leche, con-ron, and all eight other kernels. All
theorems depend only on `propext`, `Classical.choice`, `Quot.sound` — no sorry,
no extra axioms.

**Classification: benign-but-unresolved.** Proof-term identity checks are
sensitive to instance-synthesis details; when statements match across two
rebuilds and ten independent kernels agree, the divergence is almost certainly a
comparator-tool artifact rather than a soundness issue. It stays "unresolved"
only in the sense that nobody has yet isolated *why* the instance sizes differ —
which matters because an unexplained kernel disagreement is exactly the kind of
thing that erodes trust in the other ten agreements.

## Verdict

1. **Deferred to the external ftw3 pipeline.** No in-repo Lean work; the station
   stays 0.0.1 / `formalized: false` (gym policy already recorded in
   `papers/abc_conjecture/README.md`: kernel trust and statement fidelity are
   tracked as separate layers, proofs live in openai/math).
2. **Bounded task for the pipeline when it picks this up:** rebuild Family 383
   under the repo's pinned toolchain (Lean v4.37-rc2, mathlib `8b31bd71`) and
   re-run `lake comparator` on MinimalFourTermException. Two outcomes, both
   informative:
   - failure **persists** across toolchains → stable artifact; isolate the
     diverging instance (pretty-print both terms, diff the instance synthesis)
     and record the isolation in this doc;
   - failure **disappears** → it was v4.34.1-era drift; close the item with a
     note that the current toolchain's comparator accepts the rebuild.
3. **Statement fidelity stays open independently.** Sutherland's own framing —
   "machine-checked, not yet accepted" — stands: whether the formal statements
   capture every claim of the manuscript (especially Theorem A's effective
   constants and Theorem D's exceptional-range bound) is a question kernel
   checking does not settle. Any future acceptance decision needs a statement-
   level reading of the paper against the Lean files, not more kernel runs.

## What would change this verdict

- The ftw3 pipeline producing a rebuild + comparator result (then: execute step 2).
- Alpöge's Dec-7 archive Lean files becoming available with proofs (the paper
  notes they state results *without* proofs — a proof-bearing restatement would
  change the external-artifact landscape).
- A station-side decidable-core certification request from the owner (the scan
  infrastructure has an exact-arithmetic core that could be kernel-certified on
  the theta-lift precedent — currently no claim, no queue slot).
