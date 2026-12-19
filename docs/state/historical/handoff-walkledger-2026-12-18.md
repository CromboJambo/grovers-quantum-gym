# Session handoff: shor-grover-exploration — WalkPhase complete at instance level; step 5 (general termination + ledger) is next

> **ARCHIVED — consumed 2026-12-19.** The step-5 orientation below was implemented: WalkLedger B.2 increments ran through inc 4p-A (`wl_chain_reaches_driver` lands chain-phase reachability of DRIVER(59); `walk_terminates` not yet assembled). Current status: `docs/state/walkledger-b2-measure-design.md` §9; step-5 pointer: `docs/state/g3-evaluator-design.md` §9.36.N. Tree references below pin `d2e8647` and are stale.

Orientation for a fresh session starting `lean/WalkLedger.lean` work (M3′c-1 step 5).
Read this first, then §9.36.L/M in `docs/state/g3-evaluator-design.md` (the blueprint),
then load the `shor-grover-quantum-gym` skill (its `references/fin-tm2-mechanics.md`
carries every accumulated lesson). Tree is clean at commit `d2e8647`; all scans pass —
no verification tasks below are outstanding.

## What was built (this arc, newest last)

### 1. StreamModel.lean — ✅ complete (`592e8ad`, built lean_lib)
Region-structured stream model of the initial gadget: generators smGenL/smGenA/smGenB/
smGenR + composition law, built on PvsNP's own index functions (headVar/symVar/stateVar).
13 pins (12 native_decide + 1 rfl): full-stream encoder anchor, length regressions
(L=66 A=209 B=56 R=133 full=467), D-w0/|w|=1 edges, blank=true structure update, and 4
per-region ties (sub-foldr over tablePositions slices = genRegion ++ baseTT).

### 2. Correspondence layer — ✅ complete (`bb5390f`)
probe-walkphase.lean imports StreamModel; 9 corr pins tie machine O-stack/DRAIN residue
directly to generators at boundaries ^[251]/^[679]/^[784]/^[1498]. Three-way chain
machine ≡ literal ≡ generator ≡ encoder is fully pinned, no gaps. **Key finding**:
corr_drain_true GREEN — CONST materialization (PF false / PT true) matches naive encoder
instantiation via `{M with blank := true}` structure update; U-2's PF/PT duality question
is answered at instance level, so the general theorem may quantify over blank with
explicit materialization.

### 3. WalkPhase.lean — ✅ complete (`a5d876e` + `e13df8b`, built lean_lib)
Canonical machine lib: verbatim extraction of probe lines 86–1583 (CCReg + full-adder
helpers, walkPhaseTM : FinTM2 Λ=Fin168 K=Fin27, wpStk census-slot map, *AtWP accessors).
Diff was exactly +1 import −1498; probe re-scan dumps byte-identical. `cfgWalkPhase`
(M T n w residue) lands per the §I signature with per-slot grounding tabled in §9.36.M;
tie pins corr_cfg_tie_false/true GREEN (accessor conjunctions). Probe now 36
native_decide, scan exit 0 (~2.5s).

### 4. Design docs — ✅ complete (`5a0738a`, `d2e8647`)
§9.36.L = step-5 blueprint (termination measure, ledger structure, cluster granularity,
AC-5a..e). §9.36.M = extraction record + standing constraint. UPDATE 40–42 in
`docs/state/cooklevin-verifier-repair.md` = session log.

## What was NOT done (rejected)

- **Structural Cfg equality via native_decide**: fails — no Decidable instance for the
  function slot field (`Fin 27 → List Bool`). Correct path: per-accessor conjunctions
  (corr_cfg_tie_* pattern; every existing config pin uses it).
- **`List.bind` for generator flattening**: absent from this core-only toolchain.
  Correct path: `List.flatMap` (PvsNP's own idiom, PvsNP.lean:1255).
- **`.map` for cell→sub-stream generators**: produces `List (List Bool)` against a
  `List Bool` return type; elaboration errors point at lambda bodies, not the missing
  flatten. Correct path: flatMap at the definition site (correction #10).
- **Proving general theorems inside probe files**: rejected at U-7 — probes are not built
  modules and cannot host quantified statements. Correct path: promote machine to lib
  (done), proofs in WalkLedger.lean importing WalkPhase + StreamModel.
- **cfgWalkPhase with residue derived from (M,T,n,w)**: not yet possible — the general
  form is deferred by §I's own B.3′ note (definition against CookLevinBuilder's
  emissionCopiesAux at M3′c-2 signature finalization). Residue stays an explicit parameter;
  it is irrelevant to B.2/B.4 (never consumed below the peel point).

### ⚠️ Critical flags

- **start@2 slot rule is assumed, not proven.** cfgWalkPhase sets start := replicate
  M.start.val false. Grounding: instance value wpM=[f,f], CP_A/CP_B preserving copy
  (labels 29–31), startAtWP=wpM pinned at halt. But count-driven consumption of the
  markers is an ASSUMPTION — confirm it in the prelude cluster lemma before any general
  PSV reasoning. The instance cannot catch a wrong rule (s=2 coincidence).
- **Tie-pin scope**: at the WalkPhase instance T = B = |w| = s = 2, so green tie pins
  validate construction drift (slot order, tape blocks, literals) but cannot distinguish
  generalization rules producing identical values. Rule distinctness rests on the
  fuel-provenance audit (§I.2/§I.3) and machine-side consumption lemmas.

## Remaining work (priority order)

### 1. WalkLedger.lean — cluster framework + B.2 bounded termination (blocking step 5/6)
Shared substrate first: entry/exit boundary contracts as functions of (T,n,w,blank),
fuel-pop law (TMARK@5/RUNW@1/RFWD@6/BRUN@7/TMARK2@4 decrease one marker per cell; total
W = 2T+n+1), Ctr advance law (stride q+3 per cell; headIdx(k) = (k+1)(q+3)). Then B.2:
`walk_terminates : ∃ N ≤ ledger inst, halted (iterateWalk inst N)` via the lexicographic
measure (region phase, fuel remaining, cycle-label descent). **Standing constraint from
the U-7 ruling**: the Ctr ledger is evidence of progress, NOT the termination argument —
well-founded descent must be established independently; stride law and fuel consumption
are proved as invariants, never assumed because the regression instance works. 1498 is an
anchor, not the theorem. AC-5b.

### 2. WalkLedger.lean — B.4 ledger bound (parallelizable with 1 off the same substrate)
`ledger T n w blank : ℕ`, upper bound first (U-5; M4′ consumes bounds, closed form is
polish). Per-cluster cost models from §9.33.B/C: prelude 123 / L 128+4 / A 424 / B 105 /
R-MAT 9 / R+DRAIN 705 = 1498 at the instance — regression data only, coefficients derived
during proof. Validity side condition n ≥ 2|w|+1 lives in theorem hypotheses (U-1 minimal).
Per-blank signature per U-2; blank-invariance of the value would be an independent theorem.
AC-5c.

### 3. Prelude cluster lemma confirmation (subsumed by 1, called out explicitly)
Prove the qBlock/blankBlock peel law and confirm count-driven consumption of start@2 —
this is where the cfgWalkPhase assumption gets proved or refuted. Also confirms accept@3
has no consumer (currently flagged).

### 4. Step 6 assembly (after interfaces stable)
General theorem combining B.2/B.3/B.3′/B.4 as four separate statements (never conflated,
line-4640 discipline). B.3′ residue signature finalization needs the CookLevinBuilder
emissionCopiesAux read (M3′c-2 integration surface). Two-output separation holds: only
SCRATCH@10 needs formula equality; TAPE@0 residue feeds M3′c-2 positional lemmas.

## Key implementation decisions (binding)

- Dependency direction (U-4): PvsNP → StreamModel / WalkPhase → WalkLedger proofs →
  assembly. StreamModel and WalkPhase never import each other; WalkLedger imports both.
- Two output surfaces stay separate: SCRATCH@10 (= mfAtWP, formula side, B.3) vs TAPE@0
  residue (tape side, B.3′). Neither substitutes for the other.
- Validity predicate minimal: n ≥ 2|w|+1 only; M.q ≥ 1 automatic via Fin q fields; no
  |w|=0 precondition (D-w0 resolved and exercised); x₀ = encodeLenPref w definitional,
  never a hypothesis.
- Instance pins are regression forever, never theorem assumptions (§E classification).

## What not to do

- Don't let Ctr arithmetic silently become the termination argument (ruling guardrail).
- Don't convert instance coincidences into general rules — the T=B=|w|=s=2 trap already
  bit once (U-3 B-fuel source audit); check provenance before generalizing any slot.
- Don't put instance numerics in general theorem statements (ruling qualification 6).
- Don't refactor probe pins opportunistically (qualification 1) — they are byte-stable;
  additive sections only.
- Don't add properties to the validity predicate for proof convenience (U-1 qualification:
  don't encode conclusions into hypotheses).
- Don't import StreamModel into WalkPhase.lean or PvsNP into StreamModel's dependents
  sideways — keep the U-4 direction clean.

## Environment

- Toolchain: Lean v4.36.0 (core-only for PvsNP/StreamModel/WalkPhase; probes additionally
  import Mathlib.Computability.TuringMachine.Computable + Mathlib.Data.Fintype.Prod).
  `BitString` = `abbrev List Bool`. No mathlib tactics needed in the lib files.
- Scan loop: `cd lean && lake build <Lib>` (libs: PvsNP, StreamModel, WalkPhase) then
  `timeout 280 lake env lean <file>.lean`. Probe scan ~3s; gate-1 discipline prints
  #eval visibility numbers before trusting pins. All scans currently GREEN — do not
  re-verify what already passes; only new work needs scanning.
- Key files: `lean/WalkPhase.lean` (machine + cfgWalkPhase), `lean/StreamModel.lean`
  (generators), `lean/probe-walkphase.lean` (instance literals, 36 pins, corr section —
  tie pins for new general definitions go HERE, since instance literals are probe-local),
  `docs/state/g3-evaluator-design.md` §9.36.A–M (design + rulings + records).
- Repo: github.com/CromboJambo/grovers-quantum-gym, branch main, clean at `d2e8647`.
- Skill: load `shor-grover-quantum-gym` first; corrections #5–#13 and the extraction/
  tie-pin lessons live in its references/fin-tm2-mechanics.md.
