# Cook-Levin: Verifier trivialization + repair plan

**Date:** 2026-12-14 · **Status:** G1 DONE — repair landed, building green · **Priority:** high (blocks `Cook_Levin`)
**Predecessor:** `pvsnp-matchlemma-handoff.md` (match lemma done, committed `72f5fb0`)

**UPDATE (2026-12-17):** G4's core theorems (`simOneStep`/`simAccepts`/`simSoundness`)
are discharged and axiom-audited — see `docs/lean/simpletm-to-fintm2-discharge-2026-12-17.md`.
Remaining in G4: reconcile the two `SimpleTM` copies (PvsNP.lean:250 /
SimpleTMToFinTM2.lean:56) and wire PvsNP to import the bridge. Goal review with
the full sorry inventory and critical-path map: `docs/state/g3-evaluator-design.md` §9.18.

**UPDATE 2 (2026-12-17, G4 wiring):** the reconciliation landed — bridge
definitions namespaced `BridgeTM`, PvsNP imports the bridge, and the
`BridgeInterop` section of PvsNP.lean proves the eager/lazy step semantics
observationally equivalent (`run_equiv`: same state, head, and pointwise tape
reads at every step). See §9.19 of the design doc. G4 is complete; what remains
under its old label is G5 work: the `acceptsInSteps ↔ iterate` table plumbing
and the Part 2 split.

**UPDATE 3 (2026-12-17, G5 pass):** the acceptance plumbing landed
(`G5Plumbing` in PvsNP.lean: `validTable_eq_iterate`,
`acceptsInSteps_iff_iterate`, `acceptsInSteps_bridge` — zero new sorries), and
the design pass found **G2 already resolved**: `cookLevinCorrect_partial` is
proved (partial-input formula, prefix fixed / tail free), aligning exactly with
`pairEncode`'s structure. Part 2's remaining walls are now precisely named:
**G5a** certificate padding/bound enforcement (the (⇒) direction needs
length-B verifying certificates; the Verifier structure doesn't tie short
certificates to their paddings) and **G5b** TM2-computability assembly for the
reduction function (`TM2ComputableInPolyTime.comp` is an upstream
`proof_wanted`). Full anatomy + candidate resolutions: design doc §9.20.

**UPDATE 4 (2026-12-17, item-3 honesty audit):** the option-(ii) audit landed
in G3Evaluator.lean — `occInterleave` layout with local-derivability theorems
(`occInterleave_get_even/odd`, `occInterleave_past_end`) and the
answer-embedding exclusion (`pairEncode_no_answer_embedding`). Verdict: option
(ii) is legitimate as structural relocation; the encoding route relocates the
comparison wall, it does not dissolve it. Design doc §9.21.

**UPDATE 5 (2026-12-17, G5a candidate 2 + Part 2 split):** **G5a is resolved.** A
`Verifier.pad_invariant` field (`verify w c ↔ verify w (c ++ false^k)`) was added — the
verdict is independent of trailing blanks. `SAT_verify` satisfies it because `getBitAt`
reads positionally and defaults out-of-range reads to `false`; all three Verifier
instances (`P_subset_NP`, `InNP_union`, `SAT_in_NP`) carry the field (`cc2f665`). With
G5a in force, the Part 2 split `NP_reduces_to_SAT : ∀ L, InNP L → PolyTimeReducible L SAT`
is landed: legs A–D (formula ↔ tail-acceptance ↔ verified-tail ↔ `L w`) are fully proved
from `cookLevinCorrect_partial` + `v.simulates` + `pad_invariant`. Only **G5b**
(TM2-computability of the reduction function; upstream `proof_wanted`) remains, as a
documented sorry. Sorry count 5 → 6 (the new one is the isolated G5b leg).

**UPDATE 6 (2026-12-17, G5b boundary test):** cross-validation (Rust port ↔ Lean
`#eval`, tiny instances) localized the G5b wall to the **serialization contract**:
`encodeFormula`'s unary length prefixes double each child's encoding at every and/or
node → `f(w)` is 2^Θ(poly(|w|)) bits. Measured exactly (size model matches
measurement to the bit): one transition gadget = 25,185,693 bits; T=4,n=8 instance =
3.4×10⁴⁶ bits. Leg 4a is unprovable under the frozen encoding — a poly-time TM cannot
write exponential-size output. `formulaSize` bakes in the doubling, so
`encodeFormula_size_bound` is honest but vacuous for polynomiality. Fix sketch + exact
numbers: `docs/state/g3-evaluator-design.md` §9.22. **Owner decision required:**
unfreeze `encodeFormula`/`decodeFormulaCore` (§1) and re-prove the round-trip family;
`pairEncode` stays frozen.

**UPDATE 7 (2026-12-17, G5b fix pass executed):** Owner unfroze
`encodeFormula`/`decodeFormulaCore`; `pairEncode` stays frozen. Landed in
`lean/PvsNP.lean`: lenPref dropped from and/or children (grammar position delimits
them; var keeps its lenpref'd `encNat` index — the sole unbounded field). Round-trip
family re-established via three new prefix-stability lemmas (`readLenUnary_append_of_some`,
`readLenPref_append_of_some`, `decodeFormulaCore_append_right` — structural analogues of
`readLenPref_encodeLenPref_tail`). Elaboration green; sorry count unchanged (same legs:
G3, Cook_Levin h_reduction, G5b leg 4a). Measured sizes match §9.22 predictions **exactly**:
f1 = 11,783 bits, f2 = 41,325, f3 (T=4,n=8) = 212,918 — vs pre-fix 6.6×10⁹ / 3.8×10¹³ /
3.4×10⁴⁶. Rust port mirrored (`src/cook_levin_formula.rs`): full bit-level diff of f1 = zero
differing positions over 11,783 bits; crossval tests pin size + trues + head/tail-48 for all
three instances (crate-wide 588/588 green). G5b leg 4a now has a polynomial-size contract
to assemble against. Details: `docs/state/g3-evaluator-design.md` §9.22 Status.

**UPDATE 8 (2026-12-17, G5b leg 4a architecture validated):** The TM2 construction
mechanics for leg 4a are proven end-to-end in an architecture checkpoint (`lean/probe-tm2-arch.lean`,
committed separately as a non-production reference; green under `lake env lean` — zero errors,
zero sorries). Architecture: a
3-label control machine (consume input → build output on a work stack → drain to the output
stack → halt with haltList-exact config), with reusable loop lemmas (`consume_steps`,
accumulator-generalized `drain_steps`) assembled via `Function.iterate_add_apply`. The key
tractability fact: one `TM2.step` = one goto-delimited block, so a loop costs one step per
iteration — polynomial time bounds are arithmetic bookkeeping over the validated step counts
(`|w|+1`, `|l|+1`). Endpoint shape confirmed: `TM2OutputsInTime tm l l' m` unfolds to
`EvalsToInTime tm.step (initList tm l) (some (haltList tm l')) m`, exactly what the probe's
loop lemmas produce. All proof mechanics (FinTM2 instance synthesis, explicit
`TM2.step`/`stepAux` simp args, flip-bind one-step lemma form, numeral-rewrite motive hazard,
funext/omega stack-field glue) are documented in the probe header and the gym skill.
Remaining leg-4a work: replace the fixed-output control machine with the real builder that
computes formula bits from `(M, T, n, x₀)` (variable indices via cellIndex/headVar/stateVar/
symVar arithmetic — `cookLevinFormulaPartial` is a deterministic syntactic function), then
assemble the `Polynomial ℕ` bound and discharge the G5b sorry.

**UPDATE 9 (2026-12-17, leg 4a M0 skeleton landed):** the real builder module exists —
`lean/CookLevinBuilder.lean`, green in 3 elaboration rounds (zero errors/warnings/sorries;
check via `lake env lean CookLevinBuilder.lean`). `builderTM (M, cb, vt) : FinTM2` fixes the
type-level architecture: K = `Fin 4` stacks (0 = input, destructively consumed; 1 = output
accumulator; 2 = count markers/work; 3 = preserved w), Λ = `BuilderPhase = Fin 10` phase
labels, σ = finite registers (`Option Bool` buffered bit at M0). The P0 count phase is
implemented and proven: `count_steps` — in `|w| + 1` steps the machine consumes the input,
leaves `|w|` false-markers on stack 2, preserves w reversed on stack 3, and exits to P1 with
σ = none (one-step lemmas + empty-input trace example included; probe mechanics reused
verbatim). Design doc §9.23 corrected in the same pass: K is the stack-index type (not
control state), δ-unrolling rides σ registers + `goto : σ → Λ` dispatch with term-level
`M.delta` computation inside the `Stmt` state functions, and the stack layout is four-wide
(preserved-w stack added because P0 consumes stack 0 destructively). Next: M1 counter
primitives (unary addition, Horner polynomial evaluation for B and T) — **replanned under
the uniform-family discipline**: §9.24 records the opacity wall (opaque `M_v/cb/vt` cannot
drive concrete runs; computability must be proved as a ∀-family over parameters, then
specialized) and the binding design constraints for M1–M4.

**UPDATE 10 (2026-12-17, leg 4a obligation-shape wall):** M1 is **blocked pending an
owner decision** — §9.25 records a deeper wall than §9.24's opacity problem. The
uniform-family discipline resolves proof-side opacity but not *data availability*:
under `PolyTimeReducible`'s `ea = fun w => w` (:178), the machine's only input is
`w`, so opaque polynomial coefficients (`cb.coeff k`) can never become tape data,
and any loop driven by them sticks at `branch`/`goto` (StackTuringMachine :162-163).
Leg 4a as scoped — machine computes `f` from `w` alone while `f` depends on opaque
verifier data — is not provable, and `Cook_Levin : NPComplete SAT` (:5269) quantifies
over every `InNP` verifier. Corroboration: mathlib contains zero non-trivial
`TM2ComputableInPolyTime` instances (identity only). Recommended resolution **V-A**:
extended-input uniform family — the machine receives `verifierEncoding v w` (δ-table
and coefficient blocks on tape, as in every literature Cook–Levin formalization),
legs 1–3 untouched, `PolyTimeReducible`/`NPComplete` change shape. Variants V-B
(drop computability), V-C (specialize to concrete verifiers), V-D (oracle TMs)
rejected with reasons in §9.25. No M1 machine work proceeds until the owner rules.

**UPDATE 11 (2026-12-17, Gate 1 specialization probe — owner pushback tested):**
The owner declined to approve V-A before testing construction-time parameter
encoding: §9.25 conflated information unavailable *at runtime*, unavailable *to
machine construction*, and unavailable *to the proof elaborator* — not equivalent
limitations, and ordinary Cook–Levin allows the reduction to depend on a fixed
verifier hardcoded into machine construction. `lean/probe-specialization.lean`
(green) tests the strongest form: σ register sized by opaque `c` (`Fin (c+1)`),
`Nat.rec`-unrolled program, trace by induction, no `decide` against `c`.
**Verdict: specialization FAILS for structural reasons** (§9.26). Concrete `c`
traces fine (Part A green); the inductive step fails two ways — (1) *freeze*:
`stepAux` terminates only at goto/halt, and the inner `Nat.rec` at opaque `c'`
never iota-reduces, so no configuration is ever produced; (2) *type variance*:
machines at `c` and `c+1` have different σ types, so IH instances cannot compose.
Third mechanism (source-level): `goto` reads only σ — phase-mirror designs
reintroduce both failures. Positive boundary: opaque parameters flow as *data*
(probe-stuck-terms green) but cannot drive control flow. §9.25's wall claim is
revised accordingly ("cannot drive computation" → "can drive data flow, not
control flow"); leg 4a remains blocked because the emission bound varies with
`w` through opaque polynomial evaluation `T w = vt.eval(|w| + B w)` — no fixed
tm adapts per-`w`. **Gate 2 (V-A) is now compelling per the owner's decision
process**; V-A preserves the specialized/uniform distinction at theorem level
(`f_{M_v}` still depends on fixed `M_v`) — it only relocates verifier data from
finite control to tape, forced by the machine model. The `NPComplete` shape
change remains an owner decision; M1 stays blocked until then.

**UPDATE 12 (2026-12-17, Gate 2 authorized — V-A obligation spec written):**
Owner approved Gate 2 evaluation of V-A subject to three conditions: preserve
the fixed-verifier theorem as a specialization; separate verifier-description
size from input size (poly in |w| for fixed v; joint bound only if uniformity
is claimed); preserve semantic equivalence. M1 remains on hold until the
obligations are written down — §9.27 is that writing: exact new `PolyTimeReducible`
shape (option R1: replace body, thread `v : Verifier L`, adapter `id →
verifierEncoding v`, NPComplete text unchanged), the tape encoding layout
(unary-prefixed q/start/accept/blank/δ-graph/coefficient blocks + LEN(w)-prefixed
w; v-prefix w-independent by design constraint), the fixed-verifier
specialization via `absorbAffineBound` (comp trick, opaque-constant-safe), the
joint bound chain (`Tpoly = verifyTime.comp (X + certBound)` evaluates to T w
exactly), an explicit **non-claim** of single-machine uniformity across
verifiers, round-trip obligation R1 (parse∘tmEncoding = id propositionally),
and the FinTM2 carry-vs-control design constraint documented as model-level
(per owner request, not generalized to all TM models). Four open questions
await owner sign-off (§9.27.J): R1 vs R2; unary coefficients now; Verifier
restructure deferred; M1′ authorization. Sorry baseline unchanged (6);
migration would remove :5300 (Cook_Levin inline → NP_reduces_to_SAT).

**UPDATE 13 (2026-12-17, M1′ stage 1 landed — criterion 1 delivered):**
Owner sign-off received: R1 (replace body), unary coefficients, Verifier
restructure deferred, M1′ authorized with the data-path acceptance criterion:
"The parser-and-builder machine must obtain verifier transition data from the
encoded input, not from verifier-specific finite-control construction."

- **`probe-tape-peel.lean` green (round 2).** Closed machine `peelTM` (no
  parameters) consumes an opaque-origin unary block `replicate q false ++
  [true] ++ rest` in exactly q+1 steps; trace by induction on the generating
  parameter. Validates the tape-peel mechanism V-A rests on: Gate 1's freeze
  does NOT apply because the opacity lives in tape data, not the program —
  iota exposure fires one layer per syntactic successor and the proof supplies
  each layer's constructor shape; no type variance (machine fixed). Opaque
  parameters enter as induction variables of general lemmas (§9.24
  uniform-family discipline applied to tape peeling).
- **`CookLevinBuilder.lean` M1′ section green (0 sorries).** Encoding per
  §9.27.B reusing PvsNP's codec primitives (`encLenUnary`, `encodeLenPref`,
  `readLenUnary`, and the fundamental peel spec `readLenUnary_encLenUnary_tail`
  :4749 — already proven there; no duplication). New: `encFinPos`, `dirBit`,
  `encDeltaEntry`, `encDeltaBlock` (finRange enumeration), `tmEncoding`,
  `polyCoeffBlock`, `verifierPrefix` (w-independent, M4′ absorption anchor),
  `verifierEncoding` (= prefix ++ encodeLenPref w; Classical.choose extraction
  per design constraint 4). Parser: `readBit`, `readDeltaEntry`, `readTMHeader`.
  Round-trips: **R1 entry level** (`readDeltaEntry_enc`: ∀ s sym, reading the
  encoded entry recovers exactly `(M.delta s sym)` components + untouched
  remainder — the owner's "reconstructed s b = M.delta s b over the enumerated
  domain"), header round-trip, coefficient-head round-trip.
- **Architecture notes.** (a) M0's `builderTM M cb vt` takes verifier data as
  construction parameters — pre-V-A design (§9.23 era). Under the acceptance
  criterion the production builder must be a CLOSED schema (peelTM pattern);
  M0's P0 input-handling mechanics survive (they touch only w), its
  parameterization is replaced by parsing in M2′/M3′. (b) Blocks written
  right-associated: left-assoc chains break `readLenUnary_encLenUnary_tail`'s
  syntactic match pattern during simp. (c) This mathlib's `List.flatMap` takes
  the function first. (d) `idxOf_finRange : (finRange k).idxOf i = i` pins
  enumeration positions for M2′ machine-side lookup.
- **Next (criterion 2):** machine-level parse phase — closed builder consuming
  `enc(v)` from tape, δ-table reconstruction into tape-resident working values,
  then the witness-consistent leg 4a retarget (`set M_v := Classical.choose
  v.simulates`). Sorry baseline unchanged (6, all in PvsNP).

**UPDATE 14 (2026-12-17, M2′a landed — criterion 2 stage 1, green round 1):**
- **`parseTM` — closed parse machine, no parameters.** Consumes the tmEncoding
  header from tape ∀ opaque SimpleTM: P0 peels q block → stack 1 markers; P1
  start position → stack 2; P2 accept position → stack 3; P3 blank bit →
  register; halt. The δ block + rest remain on stack 0 for the emission phase
  (M3′). `parseTM_steps` composes three ∀-quantified phase-loop lemmas (each an
  instance of the validated tape-peel mechanism) into one trace: step count
  `((1+(accept+1))+(start+1))+(q+1)`, final stacks = unary marker counters.
- **Index convention:** right-addend = front block. The composed iterate index
  is written so each `Function.iterate_add_apply` split isolates one phase's
  peel loop as the innermost application — no add_comm shuffles (M0 precedent
  confirmed: rw picks the root split deterministically even with nested adds).
- **Association lesson generalized:** tape terms must be normalized
  (`List.append_assoc`) before loop-lemma pattern matching; encoding blocks are
  defined right-associated for exactly this reason. One `hblank` cons-exposure
  rewrite bridges `[M.blank] ++ Z` to the P3 step lemma's `b :: t` pattern.
- **M2′b recon (δ-block consumption):** `List.finRange n = List.ofFn id`
  (`implicit_reducible`); `ofFn_zero`/`ofFn_succ` rewrite cleanly — cons
  exposure at succ shape is equationally available for the finRange induction.
  Design note: after peeling the head state's entry group, the remaining
  enumeration is `ofFn (Fin.succ)`-shaped, NOT `finRange n`-shaped — the M2′b
  trace lemma must generalize over enumeration tails (or use `ofFn_succ'`
  concat form + flatMap-concat lemmas). Per-entry unary-position peels
  instantiate `readLenUnary_encLenUnary_tail`/peel machinery at opaque
  `(M.delta s sym).1.val` — ∀-quantified, instantiation free.
- File state: CookLevinBuilder.lean 607 lines, 0 sorries; PvsNP baseline
  unchanged (6). Milestone-map header note added (§9.23 map marked superseded
  by §9.27 V-A staging).

**UPDATE 15 (2026-12-17, M2′b landed — criterion 2 FULLY proven, green round 2):**
- **`deltaTM` — closed δ-consuming machine.** Header P0–P3 (q/start/accept →
  marker stacks; blank consumed + register reset) then per-marker δ-pair
  consumption: D0 pops a stack-1 marker (empty → halt), peel_a/peel_b walk the
  two unary position blocks one iota layer per step, DA/DB consume the data
  bits. **`stepAux` chains pop/push/load — only branch/goto/halt terminate a
  step** — so each 2-bit data phase is ONE step.
- **Register discipline**: peels use head-carrying pop (branch reads σ);
  DA/DB use identity-f pops and DB ends with `load some false`, making the
  per-pair register invariant uniform (`some false`). Theorem B carries it as
  precondition AND postcondition; P3 loads the same constant so the δ phase
  always starts in the invariant state.
- **Theorem A** (`delta_pair_consume`): ∀ opaque positions/bits — one
  state-pair consumed in `pos1 + pos2 + 5` steps, index internally rewritten to
  nested right-addend form via omega.
- **Theorem B** (`delta_block_consume`): ∀ n and ∀ position/bit functions —
  the whole `flatMap … (finRange n)` block in `deltaSteps n` steps. Induction
  via cons decomposition `finRange (k+1) = 0 :: map Fin.succ (finRange k)`
  (`ofFn_succ` + `map_ofFn`); the ∀-quantified functions let the IH apply to
  compositions `∘ Fin.succ`. Marker ledger: `replicate (k+1) false ++ m =
  false :: (replicate k false ++ m)` leaves exactly one marker for the head
  pair.
- **Connection lemma**: `encDeltaBlock M = flatMap (deltaPairEnc at M.delta
  projections) (finRange q)` — ties the machine trace to M's ACTUAL δ data,
  pointwise encoder equality + funext under flatMap.
- **`deltaTM_steps`**: full pipeline ∀ opaque SimpleTM — header + entire δ
  block + halting detection in `(1 + deltaSteps q) + header` steps, ending
  halted with stack 0 = rest, marker stack drained, position counters intact.
  Proven as factored `hHeader`/`hDelta` compositions to keep each iterate
  chain single-top-application (bare `iterate_add_apply` rw is ambiguous on
  nested applications — factor instead of occurrence-selecting).
- **Round-2 fixes**: redundant `ext i; rfl` after `congr 1` (simp+congr had
  closed the function equality); `^(` vs `^[…]` bracket typos in two `have`
  statements ("Function expected" errors).
- **M3′ notes**: per-entry δ values are DISCARDED during traversal
  (identity-f pops) — the emission phase must preserve them (marker runs or
  register pairs) or re-read from a preserved copy. Polynomial-bound preview:
  positions are `Fin q` values (< q), so `deltaSteps q ≤ q·(2q+3)` — quadratic
  in q, absorbed by M4′'s affine bound anchored at `verifierPrefix`.
- State: builder file 1230 lines, 0 sorries; PvsNP baseline unchanged (6
  tactic sorries; a 7th loose-grep match is a comment mention at :6237).

**UPDATE 16 (2026-12-17, M3′ blocked at scoping — multiplication wall found; V-A′ proposed):**
- Owner "ready" → M3′ start triggered an obligation-level check of §9.27.D's
  Horner pipeline against FinTM2 operational semantics BEFORE machine code
  (UPDATE 10 governance: obligation-level findings precede machine work).
- **Finding (§9.28)**: in-machine unary multiplication of opaque values is not
  constructible — destructive pop forbids run duplication (`peek` cannot
  advance); producing an a·b-length run from O(a+b) input fuel exceeds any
  concrete-coefficient loop bound; binary shift-and-add hits the same wall
  (one fresh multiplicand copy per set bit). §9.27.D's "Horner-evaluate
  coefficients → T w tape counter" step is impossible as written. Diagnosis
  level: mechanism analysis against StackTuringMachine.lean:157-168 semantics,
  sibling of §9.25/§9.26; optional Gate-1-style confirmatory probe offered.
- **Proposed resolution — V-A′ derived-counter encoding**: the noncomputable
  encoder carries B w = certBound.eval |w| and T w = verifyTime.eval(|w| + B w)
  as `encLenUnary` blocks appended after the w region; the machine peels them
  with the validated peel mechanism (∀-family discipline). Coefficient blocks
  become dead weight (proposed removal, reversible). Honesty line: scalars
  precomputed in the encoder term (classical Cook–Levin does integer arithmetic
  outside TM construction); formula bit-structure remains machine-built.
  Condition 1 specialization survives via the §E comp trick; condition 3
  untouched.
- Revised milestones M3′a (δ preservation) / M3′b (w region + B/T peels) /
  M3′c-d (emission stages) / M4′ (bounds + migration) in §9.28.E. Nothing
  already built is affected: M1′/M2′a/M2′b mechanics all survive (§9.28.C).
- **Pending owner ruling** on the encoding-layout change + honesty line before
  any M3′ machine code. Docs-only turn; no Lean changes.

**UPDATE 17 (2026-12-17, owner ruling landed — probe green + V-A′ encoding implemented):**
- Ruling on §9.28.F: (1) V-A′ adopted, coefficient blocks dropped from
  `verifierPrefix`; (2) honesty line confirmed — proceed with Lean work;
  (3) wall probe commissioned.
- **Probe (`lean/probe-multiplication.lean`, green, 198 lines)**: the naive
  repeated-addition machine `naiveMulTM` traces via `native_decide` at
  (a,b) = (2,3) → output [T,T,T] in exactly 15 steps, and (3,2) → [T,T] in 16
  steps: the machine computes **b, not a·b** — first addition round exhausts
  the stored b-run, later rounds transfer nothing. Product claim REFUTED at
  concrete instances (stronger evidence class than Gate 1's frozen-attempt
  Part B). Sticking-point generalization + fuel argument documented in-file;
  §9.28.F carries the verdict addendum. Elaboration note: structure-field
  projections don't unfold during TC synthesis — stack indices/DecidableEq on
  projected fields route through ascribed defs (`resAt`/`labelAt`).
- **V-A′ encoding landed** in CookLevinBuilder.lean (green, 1267 lines):
  `certBlock v w = encLenUnary (v.certBound.eval w.length)`,
  `timeBlock v w = encLenUnary (v.verifyTime.eval (w.length + B w))`;
  `verifierPrefix` = tmEncoding only; `verifierEncoding` = prefix ++
  LEN-prefixed w ++ B block ++ T block; R1 lemmas `readCertBlock_enc` /
  `readTimeBlock_enc` (direct applications of `readLenUnary_encLenUnary_tail`).
  `polyCoeffBlock` + head lemma retained as reversible documentation.
- M3′ unblocked: next is **M3′a** (δ preservation — revise deltaTM's DA/DB
  phases to store entry bits on a storage stack) per §9.28.E.

**UPDATE 18 (2026-12-17, M3′a blocked at design stage — δ access-pattern wall):**
- Grounding for the preservation-format revision surfaced a structural finding
  before any machine code: emission references the δ table
  **3·T·(2T+n+1)·2q times** — cell-major (transitions = range T ×
  tablePositions, PvsNP.lean:3954), family-major within each cell (foldr-and
  over headLeaves ++ fromLeft ++ fromRight ++ [noHead], :1158-1195; every
  gadget enumerates all 2q entries). FinTM2 reads are destructive (§9.28.A,
  probe-confirmed): a single preserved copy serves exactly one scan.
- **§9.28.E's M3′a ("store entry bits on a storage stack") is invalidated** —
  preservation cannot serve repeated reads. Options in §9.29: (A) encoder-
  provided δ replication [mechanically clean; |enc| ~ T²·q² polynomial at
  v-constants; M3′a drops out entirely; honesty-line ruling required],
  (B) intra-cell buffering variant [constant factor only], (C)/(D) rejected
  boundary cases. Model-level framing: classical Cook–Levin assumes readable
  tapes; FinTM2's stack discipline is the outlier — §9.25/§9.26/§9.28 are one
  wall seen from three angles: no random access, no duplication.
- No machine code written (correct per governance: the preservation design
  depends on the ruling). Docs-only turn; commit follows.

**UPDATE 19 (2026-12-17, owner ruling landed — encoding revision implemented):**
- Ruling on §9.29.F: **(A) IN — encoder-provided δ replication, unbuffered
  first; (B) buffering deferred; (C)/(D) rejected.** Replicated δ data qualifies
  as *scalars*: the distinction is providing data vs providing computation — the
  machine still constructs indices, tags, skeletons, traversal, and clause
  emission. Three invariants preserved: honesty (data never precomputed
  computation), polynomial bound (explicit v-constant separation), operational
  fidelity (every emitted clause constructed by FinTM2 operations).
- **M3′a retired** (owner's explicit request, for proof history): its preservation
  assumption was invalidated by the operational semantics — destructive reads
  cannot serve repeated access — not because preservation itself was disproven.
- **Encoding revision landed green** (CookLevinBuilder.lean, 1452 lines, 0
  sorries): `simMachine`, `transitionCellCount = T·(2T+n+1)`,
  `emissionScanCount = 3·cells`, recursive `emissionCopiesAux` + `emissionCopies`;
  `verifierEncoding` = prefix ++ LEN-w ++ B ++ T ++ per-scan δ copies. R1
  extension: `emissionCopies_drop_scan` positional invariant (tape head at scan
  offset j·|δ| = one full δ block + remaining copies; deltaTM applies per copy).
- Size accounting with explicit separation (ruling condition 3):
  `verifierEncoding_length_bound ≤ c_v + (2n+1) + (B+1) + (T+1) + scan·q·(2q+4)`
  — q and the replication factor never hidden inside O-notation; per-copy bound
  `encDeltaBlock_length_bound` stated separately and multiplied through.
- Toolchain note: Lean 4 `Nat.add`/`Nat.mul` recurse on their second argument —
  `0+m`, `n+1+m`, `0*l` are stuck for variables; normalize via simp/omega, not rfl.
- Next: **M3′b** (setup-region consumption stages) per §9.29.F.

**UPDATE 20 (2026-12-17, M3′b landed — green round 1):**
- **`setupTM`** (CookLevinBuilder.lean :1479+, file now 1762 lines, 0 sorries):
  closed parameterless FinTM2, K := Fin 6, consuming the setup region after
  deltaTM's halt: `encodeLenPref w ++ encLenUnary B ++ encLenUnary T ++
  emissionCopies`.
- Phases: S0 LEN-w peel → n false markers (stack 1); S1 marker-driven w
  retention — one marker per bit, w preserved reversed (stack 4), exhaustion
  exits; S2 B-block discard peel (advance only); S3 T-block peel → T markers
  (stack 5), terminator halts. Total steps `(((T+1)+(B+1))+(n+1))+(n+1)`.
- **Stack design decision:** stacks 2/3 = deltaTM's inherited start/accept
  markers, untouched — Fin 6 over Fin 4/bStk so the M4′ composition handoff is
  correct by construction (Fin 4 would have clobbered the inherited markers).
- Pipeline theorem `setupTM_steps`: ∀ w, opaque B/T, inherited stacks, emission
  tail — halts with tape = emission copies (untouched for M3′c/d), w reversed
  on stack 4, T markers on stack 5. Index right-addend = front block convention
  maintained; three `iterate_add_apply` splits isolate S0/S1/S2 innermost.
- New induction shape in-file: `setup_s1_steps` inducts on `w` itself (marker
  run mirrors the bit list); retention ledger bridged via `List.reverse_cons` +
  append assoc.
- Honesty (§9.29.F invariant 1): every consumed datum encoder-provided; machine
  only peels, pushes, branches on concrete bits — no computation outsourced.
- No wall encountered: setup consumption is entirely validated mechanics
  (tape-peel instances + marker-driven loop); the §9.28/§9.29 walls were
  specific to in-machine arithmetic and repeated δ reads respectively.
- Next: **M3′c** — emission stages: initial gadget from preserved w + header
  counters, then transitions cells consuming δ copies via
  `emissionCopies_drop_scan` + deltaTM consumption lemmas.

**UPDATE 21 (2026-12-18, M3′c scoped — index-production architecture; ruling requested):**
- Grounding complete: variable-index structure (`cellIndex·cellSize + slot`,
  PvsNP :931-957), all five families' reference patterns (§9.30.A table),
  output discipline (`haltList`/`TM2OutputsInTime` — stack k₁ accumulator,
  Computable.lean :108-133), post-setupTM fuel inventory.
- **Fuel gaps found:** q (consumed by deltaTM's δ enumeration; NOT recoverable —
  entry count per copy = 2q requires q, circular), cellSize = q+3 strides,
  cross-row offset `width·cellSize = (2T+n+3)(q+3)` (product of sums), binary
  digit production (encNat format) unvalidated.
- **Not a §9.28-class wall:** emission is computable; every needed operation
  exists as validated primitives in composition. What's needed: (i) encoder
  scalar blocks for q/strides under the V-A′ honesty line, (ii) counter-
  representation ruling — route B (binary counter + ripple-carry, recommended;
  §9.23 fact 4's own answer with fuel source made explicit) vs route U-a
  (unary replicated product runs — dominated on mechanics and size),
  (iii) Gate-1-style ripple-carry probe before commitment.
- **Honesty-boundary question flagged for explicit ruling (E2):** encoder-
  computed binary stride patterns = scalar provision (precedents §9.28.F,
  §9.29) — the machine still constructs every index via addition and all
  skeleton/slot/branch mechanics. This is the architecture's closest point to
  §9.28's rejected in-machine multiplication; ruling should be explicit.
- Narrowest complete slice identified: **M3′c-1 = initial-gadget emission**
  (row 0 only — no cross-row refs; needs q fuel + binary counter + position
  enumeration from existing T/n fuel).
- Documented as §9.30 (g3-evaluator-design.md): family table, fuel inventory,
  route analysis, size preview with explicit v-constant/input-growth separation
  (owner mandate), decision points E1-E4.
- No code written this turn (docs-only, governance rhythm per §9.28/§9.29).
- Next: ruling → ripple-carry probe → M3′c-1.

**UPDATE 22 (2026-12-18, §9.30 ruling implemented — Gate-1 arithmetic probe GREEN):**
- Owner ruling recorded verbatim in §9.30.F: **E1 = B** (binary counter + stride
  patterns + ripple-carry); **E2 = IN** with explicit operand/result boundary —
  "The encoder may provide operands. It may not provide the results of the
  machine's computation." (No precomputed position sequences, reference indices,
  or completed offsets.); **E3 = q-only block** (`encLenUnary q`; machine derives
  cellSize = q+3 via validated stack ops); **E4 = deferred** to M3′c-2 (provisional
  preference: per-cell re-anchoring, no hidden encoder assistance; negative offsets
  must remain machine-derived).
- **New standing invariant (owner mandate):** "Representation assistance must not
  become computational assistance" — every encoding component classifiable as
  (1) input data, (2) fixed verifier-dependent scalar, or (3) replicated availability
  of input data; completed machine-derived results need separate justification.
- Authorized sequence: probe → M3′c-1 (initial gadget, row-zero-only) → M3′c-2
  (remaining families) → M4′ (bound assembly). Constraints: don't touch the formula,
  don't reopen M3′a, no representation optimization before c-1 is proven.
- **probe-addition.lean GREEN round 2** (0 sorries): addTM + subTM with wide
  register σ = Option Bool × Option Bool × Bool — full adder/subtractor as term-level
  functions inside push/load state functions (§9.23 fact 3 mechanism), no scratch
  stacks, no arithmetic case branching; Fintype synthesis resolves via
  Data.Fintype.Prod. All owner-listed Gate-1 cases pass via native_decide (11 pins):
  P1 single-bit carry (1+1=10), P2 multi-bit propagation (7+1=1000, carry chain
  bits 0–2), P3 max-width carry (7+7=1110 + carry-out), P4a clean borrow (4−1=3),
  P4b borrow chain (0−1, propagates all bits).
- Findings: step cost = n+2 per n-bit addition (exhaustion-detection step —
  round-1 hand-trace omitted it; native_decide caught it immediately via
  sums-true/halted-false split); bit order confirmed (LSB-first pushes land
  MSB-first at head = big-endian encNat List order — no reversal pass for
  per-index digits); E4's both options primitive-validated; E2 boundary holds
  structurally in the probe.
- Lesson recorded: deeply nested Stmt chains need explicit paren-depth accounting
  (round-1 extra `)` closed the match early → Missing-cases cascade).
- Next: **M3′c-1** — initial-gadget emission: encoding revision adding the q block
  per E3, q-fuel peel, T/n position enumeration, binary counter advance via the
  validated ripple-carry primitive, uniform trace lemmas.

**UPDATE 23 (2026-12-18, M3′c-1 authorization received + grounding caught a fuel gap — §9.31, ruling requested):**
- Owner authorized M3′c-1 as specified (no additional architectural changes) with two
  acceptance criteria: **A** trace correspondence — every emitted initial-family bit tied
  to its encodeFormula position, not merely correct final size; **B** fuel accounting —
  exhaustion-detection steps explicit in cost accounting, n+2 carried into M4′ visibly.
  Four findings recorded for carry-forward: wide register = responsibility separation
  (stacks manage operand availability, finite state performs local computation — do NOT
  generalize to unbounded state); output-correctness vs confirmed-termination is a
  standing testing convention; bit-order result removes reversal machinery (keep
  carry-out width extension explicit in trace lemmas); E2 now has constructive evidence.
- Grounding surfaced **the fuel gap**: the formula's n = |x₀| + B w = 2|w|+1+B (design
  doc :1727-1729), but setupTM S2 is a pure discard peel — B exists nowhere after
  setupTM. Initial-family region D is exactly B cells; W = 2T+n+1 needs it. §9.30's
  fuel table conflated n with |w| — corrected in §9.31.A. Fix identified: S2 retention
  variant (push marker per peeled bit; step count unchanged — transparent chaining).
- Grounding surfaced **the preservation theorem** (§9.31.B): consuming advancement
  destroys both operands; flip-restore recovers the counter but not the stride; copies
  reverse orientation and restoration consumes the copy; emission consumes its source.
  Per-cell stride fuel must come from encoder replication, machine-side regeneration
  (push-while-consuming retention makes unary runs survivable), or per-cell
  re-derivation — no fourth option within FinTM2 stack discipline.
- **Stride-fuel fork recorded (§9.31.D-E): R1** machine-side regeneration via
  increment-loop conversion + per-cell stride rebuild (E3-strict, O(W·q·log(Tq)) steps,
  heaviest new mechanics) **vs R2** encoder-replicated binary stride region (E1-literal
  "encoder supplies stride patterns", lightest machine, but encodes derived cellSize form
  W times against E3's letter). R3 hybrid rejected on inspection. Recommendation: R1.
- Decision points F1-F4 in §9.31.F: F1 route; F2 setupTM retention revision (Fin 7
  recommended — Fin 6 cannot hold {|w|-run, B-run, T-run} plus inherited markers);
  F3 blank-bit scalar block (class 2 under the standing invariant — new interface
  element, confirming for one-pass completeness); F4 acceptance-criteria mechanics
  (list equality + per-region prefix lemmas; exhaustion +1 as visible ledger terms).
- No machine code written; no encoding changes made pending ruling. Formula untouched;
  M3′a stays retired.

**UPDATE 24 (2026-12-18, §9.31 ruling implemented — encoding revision + Fin 7 setupTM + emission probe GREEN):**
- Owner approved F1=R1, F2=(i) Fin 7, F3=blank-bit block, F4=criteria mechanics ("go").
  Three parts landed (design doc §9.31.H):
- **Encoding revision**: `qBlock v = encLenUnary q` + `blankBlock v = [true] ++ [blank]`
  (delimiter-first — a bare bit is confusable with a unary terminator when blank = false)
  inserted between timeBlock and emissionCopies. Size bound extended with explicit terms
  `((simMachine v).q + 1) + 2`; the v-constant/input-growth separation survives term-by-term.
- **setupTM Fin 7 rewrite (F2-(i) literal)**: S0 → stack 6 ctrl markers; S1′ push-back
  retention keeps w reversed on stack 4 AND a fresh |w|-run on stack 1; S2 retains B on
  stack 6; step counts unchanged (n+1, n+1, B+1, T+1). Pipeline postcondition now holds
  BOTH runs at halt. Governance note recorded: an intermediate Fin 6 stack-reuse variant
  compiled green but deviated from the ruling — §9.31.F2's own analysis shows option (ii)
  is not viable without a scratch dance for |w| fuel. Caught at doc-sync, replaced before
  commit. "Green" is not "ruled."
- **`probe-emission.lean` GREEN round 1** (438 lines, 0 sorries): buildTM (unary→binary
  conversion — the V3 core that derives cellSize and offset patterns from preserved unary
  fuel without encoder replication of derived forms) + emitTM (the V1 emitting preservation
  pass). All 11 machine pins + 4 encoder cross-checks pass; the `haltStep` #eval harness
  confirmed every hand-traced step count on the first run (7/14/15/14/10).
- Probe-validated design corrections carried into assembly: unified both-pop loop (a tail
  label that re-pops loses digits — validated in both width directions); branch-duplicated
  preservation push (some-pops only — exact-width restore); carry-staleness discipline
  (caller resets at pass entry, combined with ret-setting load = zero extra steps);
  exact-width invariant load-bearing for lenFuel = bl(v); criterion B's exhaustion +1s
  visible in every pin count.
- **Criterion A atomic shape established**: pinned outputs are definitionally
  `encodeLenPref ∘ encNat` of the emitted values via PvsNP's own encoder definitions —
  machine-emitted segment = encoder-produced segment per bit, not merely final-list size.
- Next: M3′c-1 assembly (emitInitialTM bodies + trace-correspondence lemmas). Formula
  untouched; M3′a stays retired.

**UPDATE 25 (2026-12-18, M3′c-1 assembly grounding caught the walk-direction fork — §9.32, ruling requested):**
- Assembly grounding traced the emission target bit-exactly: `gadget_initial_partial` =
  foldr-and over `tablePositions T n` (k ∈ [0, 2T+n], i = k−T); region counts T +
  (2|w|+1) + B + **(T+1)** — right padding is T+1 cells, one more than the T-run fuel;
  the extra marker is machine-pushed layout arithmetic at the region boundary.
- **The fork**: the probe-established reversed-push convention (O head = first stream bit
  ⟺ push order = reverse of stream) forces cell processing in *reverse* k order — or a
  forward walk plus a final global drain-reversal. §9.30.D.3's "+(q+3) stride" assumed
  increment; reverse walk needs decrement (borrow mechanics, E4-deferred), forward walk
  needs the reversal pass + an x₀ orientation repair (stack 4 holds w reversed; forward
  symbol order needs w_0 first).
- **Route D1** (reverse walk, decrementing counter, O = S direct, natural x₀ alignment
  with stack 4) vs **Route D2** (forward walk, increment per E1=B literal, +x₀ repair
  pass, +global reversal pass). Recommendation: **D2** — keeps all arithmetic in the
  probe-validated addition-only class; extra passes O(linear), absorbed by M4′; reverse
  composition explicit in the trace lemma rather than hidden in decrement semantics.
- **Common sub-problem (both routes)**: each generic cell emits TWO var nodes (symIdx =
  headIdx + 1+q+b, b varying per cell in the x₀ region) from one counter value. Options:
  two parallel counters / retention passes / per-cell recompute via addition into scratch.
  Recommendation: **recompute** — route-neutral, simplest lemma surface.
- **G3**: the LEN-prefix terminator `t` between |w|-falses and w-bits in the x₀ walk:
  machine constant (layout knowledge, class 2 under the standing invariant) vs
  encoder-provided bit. Recommendation: **machine constant**.
- No machine code written this turn — docs-only per governance pattern (§9.28/§9.29/
  §9.30/§9.31 precedent). Formula untouched; M3′a stays retired. Milestone state:
  M0–M2′ ✓, V-A′ ✓, δ replication ✓, M3′b ✓ (fb64bc1), Gate-1 probes ✓ (2b3f8d7,
  e64ba87); M3′c-1 blocked at G1–G3 pending ruling.

**UPDATE 26 (2026-12-18, §9.32 ruling implemented — cell-cycle probe GREEN):**
- Ruling received: G1 = D2 (forward walk, addition-only), G2 = per-cell recompute
  ("explicitly prove that recomputation starts from the original cell counter, not an
  already advanced state"), G3 = machine constant. Two proof obligations carried into
  assembly: dual-index correspondence and output-order correspondence (exact foldr
  ordering, not merely correct clause collection).
- `probe-cellcycle.lean` landed (new file): the per-cell fused emission cycle in D2's
  raw-stream-order convention. ONE pass computes both sums (symIdx = C+c and advance =
  C+stride) from a single pop of the original counter digits — obligation 1's structural
  preview; the new counter drains from the advance-sum scratch, never an advanced state.
  **GREEN round 2**: all 11 machine pins + 3 encoder cross-checks pass, 0 sorries;
  haltStep confirms CC1 = 49, CC2 = 57, CC3 = 54 — exactly the hand-traced ledger terms
  (every loop exhaustion a visible +1, criterion B carried into M4′).
- Round 1 caught two defects before pins could mislead: (1) **orphaned restore phases** —
  FIN_C jumped straight to NEWCTR, making RESTORE_C/RESTORE_S unreachable; emission stayed
  correct but const/stride were never restored (the cycle couldn't run a second cell).
  haltStep's 41-vs-49 count exposed it; the label trace localized labels 5/6 as never
  visited. Lesson recorded in-file: suspect phase wiring before arithmetic when harness
  and hand-trace disagree. (2) **encLenUnary L has L+1 elements** — cc2/cc3 hand literals
  used encLenUnary 3 for L=4; the encoder cross-check pins caught it immediately
  (criterion A's two-path shape working as designed).
- Width invariant validated in all three directions: CC1 equal widths + double carry-out;
  CC2 sym-sum width extension (lenS = 5); CC3 pass-through (const exhausts first). RETAIN's
  unconditional H push is safe under c < stride ≤ headIdx; branch-duplicated Rc/Rs retention
  keeps restores exact-width (cc1_restored_const/stride pinned).
- Next increment: **the region walk** — fuel consumption (T markers, |w|-run, B-run),
  per-region symIdx sources (x₀ bits vs. blank bit vs. tt shape for region B), the i=0
  special cell (stateVar-start index from stack 2), x₀ orientation repair, T+1 right-padding
  marker, and the global drain-reversal pass (obligation 2's proof home). Formula untouched;
  M3′a stays retired.

**UPDATE 27 (2026-12-18, §9.33 — region-walk architecture spec, docs-only):**
- "Walk the region" authorized; grounding pass against PvsNP.lean:132-157/:931-960/:3925-3960/
  :4277-4300 and CookLevinBuilder.lean:276-350/:1483-1553 produced §9.33 (assembly spec).
  **No ruling requested** — every structural decision is forced by existing rulings (G1=D2,
  G2=recompute, G3=machine constant; E1–E4; F1=R1); the one behavioral edge case (|w|=0)
  resolves under E2's concrete-bit discipline and is flagged veto-able (§9.33.F.5).
- Target grounded exactly: `gadget_initial_partial = foldr and tt` over W = 2T+n+1 cells →
  raw stream = (skeleton tag [f,t,f] ++ cell unit) per cell, then base tt [t,f,f]; x₀ w =
  encodeLenPref w = [f×|w|, t] ++ w (so |x₀| = 2|w|+1, n = 2|w|+1+B); headIdx(k) = (k+1)(q+3)
  matches the probe counter progression exactly. Region decomposition with exact fuel map:
  L(T←TMARK) / A_special(1←RUNW entry pop + mode bit) / A_f(|w|−1←RUNW) / A_true(1←machine
  constant) / A_w(|w|←RFWD bits) / B(B←BRUN, tt shape) / R(T+1←TMARK2 + 1 machine marker).
- Key architecture decisions recorded: K := Fin ~26 (Fin 7 provably insufficient — the cycle
  working set alone is 11 stacks; handoff invariants preserved: frozen start/accept markers,
  emissionCopies tape residue untouched for M4′); Λ := WalkPhase := Fin ~90; region-B reduced
  cycle (no sym sum); prelude derives PF=bin(q+1)/PT=bin(q+2)/STR=bin(q+3) from qBlock via
  one conversion + three increment passes, P_sv=bin(1+s) from a copy of the frozen start-marker
  run; orientation repair = single WREV→RFWD drain; TMARK duplication rides the prelude.
- Staging (Gate-1 rhythm, each a standalone probe with haltStep + native_decide pins):
  P1 prelude → P2 region L → P3 region A (incl. special cell) → P4 region B → P5 region R +
  base tt + global reversal (criterion A atomic lemma at instance level; obligation 2's home).
- No machine code this turn — spec-first for an ~80-label machine, per the governance rhythm
  that produced §9.30/§9.31 before M3′b/M3′c-1 probes. Formula untouched; M3′a stays retired.

**UPDATE 28 (2026-12-18, P1 prelude probe GREEN):**
- "go" authorized P1; `probe-prelude.lean` lands (550 lines, 0 sorries, 16 native_decide
  pins, 3 machines). §9.33.E's P1 scope fully covered: pattern derivation + orientation
  repair + TMARK duplication.
- `derivePatternsTM` (Λ=Fin 22, K=Fin 8): Q markers → bin(q) via buildTM's LOOP/ADV/FIN/FLIP
  inlined, then three increment passes each parked by a two-pass copy (drain ACC→SCR, SCR
  dual-pushes pattern+ACC) → PF=bin(q+1), PT=bin(q+2), STR=bin(q+3). Addition-only (G1=D2);
  the §9.31 unified both-pop loop is load-bearing in every increment. haltStep: q=5→98,
  q=3→75, q=1→51. Pins verify exact-width LSB-first values across width-extension boundaries
  (7→8 at q=5; 3→4 at q=1/q=3) — the carry-out digit path is exercised, not assumed.
- `repairTM` (WREV→RFWD single drain-reverse = D2's first reversal pass) and `dupTM`
  (TMARK→TMARK2 two-pass copy preserving TMARK for region L) recombine validated idioms
  (buildTM FLIP; derivePatternsTM park). Edge pins: |w|=0 and T=0 drain to empty and halt.
- PSV derivation (§9.33.B step 7) deferred to P3 (special cell's consumer) — keeps P1 to its
  stated pin scope. No ruling consumed. Next increment: P2 region L (T cells, full cycle +
  CONST materialization). Formula untouched; M3′a stays retired.

**UPDATE 29 (2026-12-18, P2 region-L walk GREEN — and the stale-carry lesson):**
- "walk the region" authorized P2; `probe-regionl.lean` lands `regionLTM` (Λ=Fin 22, K=Fin 14)
  with 11 native_decide pins (count corrected in UPDATE 30 — this line said 12), 0 sorries. Composition was programmatic (extract cellCycleTM's
  body, retarget Fin 11→14 / Fin 18→22, rewire E10 exhaustion → DRIVER) + four walk-layer
  labels: MAT_A/MAT_B (two-pass CONST materialization from PAT, PAT preserved), DRIVER (TMARK
  pop; none → halt), SKELETON (foldr and-tag [f,t,f] → O before each cell unit).
- haltStep: T=2 blank=false → 119 (= MAT 8 + cell0 block 51 + cell1 block 59 + final DRIVER 1);
  blank=true → 119; T=0 edge → 9. At q=3 the region-L cells are exactly probe-cellcycle's CC1/CC2,
  so the blank=false pin reuses those streams verbatim: O = reverse(skel ++ unit₁₀ ++ skel ++
  unit₁₆). Final counter = bin(18) = headIdx(T) — the region-A handoff value. Criterion A's
  formula-level pin stays at P5 as staged; walk-layer contract is what P2 pins.
- **Round-1 defect (caught by content pins, invisible to step counts):** stale register carries.
  The fused cycle's carryS/carryC are loaded by COMPUTE and consumed by FIN/FIN_C but were never
  reset between cells — cell 0 ends with both true, poisoning cell 1's sums. cellCycleTM never
  exposed it (single cell per invocation); buildTM's LOOP had the reset and the cycle inherited
  its absence. Termination is carry-independent, so haltStep counts were exact while O and the
  counter handoff failed — the failure pattern (content pins red, const/TMARK/halted green)
  localized it in one inspection pass. Fix: NEWCTR exhaustion loads carries=false before goto E1 —
  cell-entry discipline inside the cycle, inherited by every variant (region-B reduced, special
  cell). Lesson recorded in §9.33.E: when composing a validated single-shot machine into a loop,
  audit cross-iteration register state; content pins are the detector, step counts are not.
- No ruling consumed; addition-only (G1=D2) throughout. Next increment: P3 region A (special cell
  + A_f + A_true + A_w incl. mode-bit entry pop, PSV derivation lands with its consumer).

**UPDATE 30 (2026-12-18, P3 region-A walk GREEN):**
- "testing PvsNP" resumed the M3′c-1 staging at P3; `probe-regiona.lean` lands
  `derivePSVTM` (Λ=Fin 7, K=Fin 6) + `regionATM` (Λ=Fin 56, K=Fin 22) with 19
  native_decide pins, 0 sorries, clean elaboration (`lake env lean`, exit 0, no
  warnings). The machines existed from the prior session's pass-1 work (eval harness
  green: A2/A1/A0 O-match + Ctr-match, PSV s=2); this increment adds the formal pin
  layer the Gate-1 rhythm requires.
- `derivePSVTM`: P_sv = bin(1+s) — preserving copy of START → PUSH_ONE → buildTM's
  validated chain. haltStep s=0→10 / s=2→29 / s=7→89; pins cover the 2^3
  width-extension boundary (bin(8) = [f,f,f,t]) and the frozen-stack invariant
  (START preserved at s=2/s=7).
- `regionATM`: special cell (C₀ two-pass copy, SV pass with FIN_SV carry reset —
  P2's stale-carry lesson generalized — three-node emission tail) + generic
  A_f/A_true/A_w via unified GENFUEL; MAT_SEL is CONST's sole writer (RESTORE_C
  drains to discard). haltStep |w|=2→424 / |w|=1→261 / |w|=0→107. The D-w0 mode-bit
  edge (§9.33.F.5) exercised at |w|=0: entry pop none → MODE=true → special-only
  stream, symIdx 23 vs 22 split grounded in x₀[0] and pinned at both values.
  Counter handoffs bin(48)/bin(36)/bin(24) = headIdx(7)/(5)/(3); RUNW + GENFUEL
  fully consumed (MAT_SEL exhaustion is the halt).
- Expected streams hand-computed from §9.33.A index arithmetic (symIdx = head+1+q+b,
  stride q+3=6, 2|w|+1 cells), cross-validated against machine output by the eval
  harness before pinning; pins formalize the agreement. A garbled config comment
  ("Ctr₀ = headIdx(0)…") corrected to bin(18) = headIdx(T), the region-L handoff.
- **Count correction:** P2 landed 11 pins, not 12 as UPDATE 29 + §9.33.E stated
  (re-derived by grep on the committed file); both docs corrected in place.
- No ruling consumed; addition-only (G1=D2). Next increment: P4 region B (reduced
  cycle, tt-shape segment pin).

**UPDATE 31 (2026-12-18, P4 region-B walk GREEN):**
- `probe-regionb.lean` lands `regionBTM` (Λ=Fin 15, K=Fin 12) — §9.33.C's reduced
  cycle transcribed from cellCycleTM with retargeting: FUSED_B pops Ctr+stride only
  (no CONST), RETAIN_B has no Rc branch, COMPUTE_B pushes SumC only (carryS dead,
  loaded false), FIN_C exit rewired RESTORE_C → RESTORE_S, B1++B2 (tt literal
  [t,f,f]) replace E1..E5, E6..E10 shared verbatim, E10 exhaustion → DRIVER (walk
  loop). main := DRIVER — no materialization pass (CONST is dead in region B), so
  B=0 degrades gracefully by construction (pop none → halt, O empty, counter
  untouched). 468 lines, 0 sorries, 11 native_decide pins, clean elaboration
  (`lake env lean`, exit 0, no warnings).
- haltStep: RB0→1 / RB2→105 / RB4→216. Per-cell ledger 6w+16+cd (w = counter width,
  cd = FIN_C carry digit) cross-validated against two ground truths: cellCycleTM CC1
  = 49 (cycle body only) and P2's pinned region-L block = 51 (= 49 + 2 wrapper).
- Instances ride P3's handoff: entry Ctr bin(48) = headIdx(7), stride 6, heads
  48/54 (RB2) and 48/54/60/66 (RB4 — cell 4 crosses the 2³ width boundary,
  exercising FIN_C's carry-out digit and lenH/H extension mid-walk). Expected
  streams machine-generated from the model that reproduces P3's pinned
  raStreamA0/A1/A2 exactly (51/127/209 bits) — grounding cross-validated against
  machine-checked output, not hand arithmetic. B2 = 56 bits, B4 = 114; final
  counters bin(60)/bin(72) LSB-first. Pins: O = reverse(stream), counter handoff,
  stride restored, BRUN consumed, halted label (RB0: empty-O + unchanged-counter).
- **Round-1 defect (caught by content pins, invisible to step counts — the P2
  stale-carry lesson recurring):** NEWCTR was transcribed from cellCycleTM, which
  lacks P3's carry reset at exhaustion. RB4's cell 3 fires FIN_C → carryC=true
  persists across the cell boundary → cell 4's bit-0 sum is poisoned (final counter
  bin(73) instead of bin(72)) while O and every step count stayed exact. Fix:
  NEWCTR exhaustion loads carries=false before goto B1 — regionATM's discipline,
  which UPDATE 29 explicitly prescribed for "every cycle variant (region-B reduced,
  special cell)". Scans unchanged (load+goto is one label visit). The recurrence
  confirms the failure signature UPDATE 29 recorded: content pins red, haltStep
  green — termination is carry-independent.
- No ruling consumed; addition-only (G1=D2). Next increment: P5 region R + base tt
  + global reversal (criterion A's atomic lemma at instance level).

**UPDATE 32 (2026-12-18, P5 region-R walk + base tt + global reversal GREEN):**
- `probe-regionr.lean` lands `regionRTM` (Λ=Fin 22, K=Fin 13) — shared full-cycle
  core 0–17 transcribed verbatim from cellCycleTM with exactly two rewirings:
  NEWCTR exhaustion carry-reset (P3/P4 discipline inherited; region R's cell 1
  fires FIN_C and must not poison cell 2) and E10 exhaustion → R_DRIVER (walk
  continuation instead of halt). Four walk-layer labels: R_DRIVER (TMARK2 pop;
  exhaustion → BASE_TT), BASE_TT (foldr base case [t,f,f] pushed in stream order —
  the last bits of the walk, §9.33.A), SKEL_R (skeleton and-tag before each cell),
  DRAIN (global drain-reversal per D2/UPDATE 25: pop O → push SCRATCH; exhaustion
  → halt). main := R_DRIVER. 470 lines, 0 sorries, 5 native_decide pins, clean
  elaboration (`lake env lean`, exit 0, no warnings).
- **Criterion A's atomic lemma lands**: `rr_criterion_a` pins final SCRATCH ==
  `encodeFormula (gadget_initial_partial probeTM 2 7 x0Probe)` with the real
  encoder as the native_decide-evaluated expected value — no intermediate literal
  for the R segment, base tt, or full stream. The pin doubles as an integration
  test: the O preload carries the P2⊕P3⊕P4 pinned streams (rlStreamFalse ++
  raStreamA2 ++ rbStreamB2 = 66+209+56 = 331 bits), so it fails if any prior
  segment literal disagrees with the encoder. Pre-machine scratch validation:
  `decide (encodeFormula (…) == full467)` = true in a standalone file; post-halt
  machine check `scratch-match=true` at haltStep 705.
- Instance chain — the four probes compose into exactly one full walk: T=2,
  w=[t,f], B=2, n=7, x₀=[f,f,t,t,f], W=12 cells. Handoffs exact: P2 ends bin(18),
  P3's A2 ends bin(48), P4's RB2 ends bin(60) = region R's entry Ctr. R cells
  i ∈ [n, n+T] → k = 9,10,11; heads 60/66/72, symIdx 64/70/76 (CONST=PF,
  blank=false). Cell 1 exercises both carry paths (sym sum 60+4 crosses 2⁶ → FIN;
  advance 60+6 crosses 2⁶ → FIN_C); cells 2–3 run width-7 with no carry-out.
  haltStep = 705 (pre-pin ledger predicted 701 — exhaustion-pop miscount of +4;
  scan authoritative, pins use 705). Other pins: counter handoff bin(78) LSB-first,
  TMARK2 consumed, O drained, halted label.
- Entry-state scope decisions (file header documents all three): CONST preloaded
  with PF (§9.33.C materializes at region entry; the MAT mechanism is P2-proven —
  this probe re-tests the maintenance half: RESTORE_C self-maintains across all
  3 cells, NOT P3's drain-to-discard variant); TMARK2 fuel preloaded with T+1=3
  markers (the B→R boundary push is WalkPhase assembly wiring, simulated here);
  O preloaded with reverse(priorSegment). Naming note: §9.33.E stages the pin as
  "final drained O" — under D2's raw-order convention O is the reverse accumulator
  and DRAIN yields the forward stream in SCRATCH; same content, exact stack names.
- Round-1 defects were both mechanical: a dropped paren in RETAIN (transcription
  from sed output; caught by a programmatic per-label paren-balance scan after the
  parser error position proved misleading) and pins written against the predicted
  N=701 before the scan returned 705. No architectural surprise — the first probe
  whose every cell mechanic was already pinned in P2/P3/P4.
- No ruling consumed; addition-only (G1=D2). **Staging P1–P5 complete.** Next per
  §9.33.D: WalkPhase assembly (single machine, region drivers chained over one Λ
  budget with initList re-indexing), then M3′c-2's remaining families.

**UPDATE 33 (2026-12-18, WalkPhase assembly grounding — §9.34 spec, docs-only):**
- Grounding caught four spec-vs-probe divergences before any machine code:
  (1) §9.33.D's Λ ≈85/Fin 90 estimate assumed one shared cycle copy; the probe
  census shows three full-core copies + region A's 38-label non-core body →
  honest ≈159, re-budgeted **Λ := Fin 168**. (2) §9.33.B step 2's blank
  "→ register" is impossible in the assembly — FUSED overwrites all three CCReg
  Option slots every cell, and no Fin 26 stack slot survives prelude → R-entry
  without multiplexing acrobatics → **K := Fin 27**, BLANK@26 dedicated.
  (3) §9.33.C's "shared core" single-copy reading would require unvalidated
  peek-dispatch mechanics at E10 → per-region retargeted copies instead (the
  P2→P3→P5 pattern). (4) RESTORE_C is region-variant: L/R restore (P2/P5),
  A discard (P3) — probes are ground truth over prose. D-A and D-C flagged
  veto-able; no ruling requested (§9.33.D delegates "exact layout settled in
  code").
- Entry-state contract verified end-to-end against production code: setupTM
  halt census → WalkPhase Fin 27 re-index map (sole move: B-run 6→7 BRUN);
  stack 2 = exactly s start markers (deltaTM peels terminators, :843) so the
  PSV derivation contract bin(s+1) holds; **stack 1 is empty underneath the
  |w|-run** because deltaTM's D0 exhausts its q markers one per state (:875) —
  the |w|=0 D-w0 edge preserves (ENTRY pop → none → MODE=true).
- Stack census peak-liveness verified on paper (§9.34.C): conversion and PSV
  phases peak at 4 working stacks; the SV-pass special-cell set
  {C0KEEP@5(TMARK reuse), SumSV, lenSV, MODE, SCR} + BLANK@26 fits Fin 27.
- Gap inventory: qBlock tape peel, blankBlock peel, and the blank-selection
  L/R entry materialization are the only unvalidated walk-layer mechanics
  (P2 parked PAT externally; P5 preloaded CONST). Staging: **P6 probe** (peels +
  blank selection, both blank values, ~Λ Fin 12) → **P7 WalkPhase assembly**
  (K=Fin 27 × Λ=Fin 168, staged section passes, scan-authoritative haltSteps,
  final pin = criterion-A encoder oracle on the pre-validated T=2/n=7/|w|=2/
  B=2 instance + counter bin(78) + fuel-consumption/frozen-intactness pins) →
  uniform trace lemmas (obligation 2, §9.30.D item 3 — the M3′c-1 completion
  criterion). No ruling consumed; addition-only (G1=D2).

**UPDATE 34 (2026-12-18, P6 tape peels + blank-selection GREEN):**
- **Ruling recorded**: D-A (per-region core copies), D-B (region-variant
  RESTORE_C), D-C (K := Fin 27, BLANK@26 dedicated), D-D (Λ := Fin 168), D-E
  (B→R boundary marker rides DRIVER_B's exhaustion chain) — all accepted
  without amendment; §9.34 architecture **frozen**, D-A/D-C not reopened
  without new contradictory probe evidence. Owner cost model: state-space +
  execution-steps + proof-obligations + preservation-invariants, not minimum
  representation size.
- `probe-blank.lean` lands `peelMatTM` (Λ=Fin 14, K=Fin 27 — WalkPhase census
  indices so P6's label bodies transcribe into P7 with zero re-indexing risk):
  qBlock peel → Q@8 (setupTM S0 idiom verbatim), blankBlock peel → BLANK@26,
  twin L-MAT/R-MAT clusters (SKEL_G pop/push-back branch on BLANK → two-pass
  copy PF or PT → CONST), CONST_DRAIN models the walk's handoff guarantee
  (A's discard-RESTORE_C + B's hands-off leave CONST empty at R entry). 360
  lines, 0 sorries, 8 native_decide pins, clean elaboration in one round
  (single harness type fix; per-label paren-balance scan pre-clean).
- haltStep = **28 for both blank values — the hand-traced ledger matched the
  scan exactly** (ledger prediction kept as header comment; scan remained
  authoritative before pinning; N_L=15 confirmed by the intermediate dump and
  pinned). Acceptance criteria all covered: both blank values; qBlock
  consumption (Q = [f,f,f], TAPE = residue only); blankBlock peeling (BLANK =
  [b], delimiter consumed); L+R materialization (CONST = selection at step 15,
  and again at 28 after the drain — R-MAT rewrites cleanly); native execution +
  halt pinned (label none at ^[28]); frozen-intactness (PF/PT preserved through
  both dual-pushes, SCR drained, BLANK survives two pop/push-back reads).
  §9.34.E gaps 1–3 closed.
- P7 remains a separate milestone: successful P7 execution is **not yet** a
  proof of uniform trace correspondence — the latter (obligation 2's uniform
  lemmas over WalkPhase) remains the M3′c-1 completion criterion. No ruling
  consumed beyond the recorded acceptance; addition-only (G1=D2).

**UPDATE 35 (2026-12-18, P7 pass-1 prelude GREEN):**
- `lean/probe-walkphase.lean` lands (commit `8fed2fe`): the full prelude —
  peels + conversion/parking + ACC_DRAIN + repair + dup + PSV derivation — as
  one machine (Λ=Fin 168, K=Fin 27, σ=CCReg with AddReg embedding), labels
  0–35. haltStep = **123 both blanks = ledger exactly** (peels 6 + conversion
  75 + drain 4 + repair 3 + dup 6 + PSV 29); conversion and PSV match their
  P1/P3 probe pins **exactly at step granularity** — the mechanical
  transcription is faithful, not merely content-correct. 618 lines, 0 sorries,
  10 native_decide pins (halt ×2, peels+seed ^[6], conversion exit ^[81] with
  residue capture, repair exit ^[88], dup exit + PSV seed ^[94], final content
  ^[123], frozen-intactness, blank=true invariance).
- **Correction #6** (caught by boundary scan before pinning): PARK_STR_B's
  copy-park idiom *restores* ACC (validated P1 behavior), leaving dead residue
  bin(q+3)@9 that collided with dup-SCR@9 — first scan run showed TMARK2/TMARK
  polluted to 5 bits. Explicit `ACC_DRAIN` (label 25) discards the residue;
  this also protects PSV-S@9 and region-A lenSV@9 from the same landmine.
  Prelude bases shift +1 (§9.35.D table updated: repair 26, dup 27–28, PSV
  29–35, downstream sections +1).
- **Correction #5 validated end-to-end**: repair slot swap WREV@4→RFWD@6 with
  TMARK2 retargeted to the freed @4 — RFWD=[t,f], TMARK2=TMARK=[f,f] pinned.
- **Seeding**: P1/P3 harness contracts ("init [false]") reproduced inside the
  machine via transparent pushes (+0 steps): PEEL_BLANK exit chain seeds
  ACC@9 := [false]; DUP_B exhaustion seeds P_acc@15 := [false]. Literal
  correction: bin(3) LSB-first = [t,t] (expected-value error caught against
  the machine's own advance chain).
- Pass 2 (+L) retargets PSV LOOP exhaustion to L-BRANCH(36). Completion
  criterion unchanged: pass-5 execution ≠ uniform trace correspondence.

**UPDATE 36 (2026-12-18, P7 pass-2 (+L) GREEN):**
- `lean/probe-walkphase.lean` extends (commit `01d5672`): region-L walk —
  selection cluster (P6 labels 3–7 → 36–40), CTR_SEED (new 159–160), L
  core/driver/skel (P2 labels 0–17/20/21 → 41–60). haltStep = **252 both
  blanks = exact ledger** (prelude 123 + cluster 9 + seed 8 + cell-0 51 +
  cell-1 59 + exit hop 2); cell counts match P2's probe ledger at step
  granularity. 999 lines, 0 sorries, 14 native_decide pins.
- **Correction #7** (caught on paper during grounding): the Ctr seeding gap —
  P2's probe mirror preloaded ctr=bin(q+3)=STR; no walk-spec section said where
  WalkPhase gets it (census 16–25 empty at entry; NEWCTR covers cells ≥1 only).
  Cycle arithmetic confirms bin(6) is the forced entry (stride add → bin(18)
  handoff = P2's pin). Fix: CTR_SEED, dupTM idiom verbatim — SEED_A drains
  STR@14→SCR@11, SEED_B dual-pushes SCR→(Ctr@17, STR@14) preserving STR for
  region A; placed between cluster exit and first FUSED.
- **Cell-0 carry discipline**: cell 0 inherits σ carries (NEWCTR's reset does
  not cover it); SEED_B's exhaustion arm resets c4/c5 := false via `load` —
  uniformity by construction (PSV's final carry varies with s), D-E pattern,
  zero new labels.
- **Verified**: Ctr chain bin(6)→bin(12)→bin(18); O@18 = reverse(P2 stream)
  both blanks (66 bits); CONST=selection restored per cell; TMARK consumed,
  TMARK2 intact; STR/PF/PT/PSV parked; frozen slots intact.
- Pass 3 (+A): DRIVER exhaustion already points at A-ENTRY(79) — P3's
  transcription of regionATM into labels 61–116 makes the frontier live with
  no new retargets. Completion criterion unchanged: pass-5 execution ≠ uniform
  trace correspondence.

**UPDATE 37 (2026-12-18, P7 pass-3 (+A) GREEN):**
- `lean/probe-walkphase.lean` extends (commit `78e8a74`): region-A walk — P3's
  regionATM labels 0–55 → 61–116 (CCReg-native verbatim, Fin 22→Fin 27 remap
  §9.35.B) + CONST_DRAIN_A(161) + GEN chain (162–166). haltStep = **680 both
  blanks = exact ledger** (prelude+L 250 + DRIVER hop 1 + drain 4 + region A
  424 + catchall 1); region A matches P3's ra2 pin at step granularity. 1569
  lines, 0 sorries, 18 native_decide pins.
- **Correction #8** (caught by scan): the census multiplexed MODE@20 and
  GENFUEL@21 onto @10 ("no label touches both") — but P3's generic cells
  REVISIT SKEL_G#2 after POST_S kills MODE; its presence-based dispatch reads
  GENFUEL bits as MODE presence → misroutes through the special path → early
  halt at 479 with fuel unconsumed. Census audit: no safe private slot exists
  (every candidate's lifetime overlaps ENTRY..POST_S). Fix: generic-context
  MF/MT copies + GEN_SKEL bypassing the dispatch — 5 slack labels,
  step-identical to P3. Audit rule generalized: multiplexed slots require
  reader/window enumeration, not label-disjointness (§9.35.J).
- **CONST_DRAIN_A** (correction #7-class): L's selection residue CONST=[f,f,t]
  must drain before A's materialization stacks on it — a non-empty tail makes
  the cycle iterate past Ctr exhaustion. ACC_DRAIN idiom, +4 steps; boundary
  pins ^[251]/^[255].
- **Verified**: Ctr handoff bin(48) = raCtrA2 (§9.34.E chain continues into
  pass-4 territory); O@18 = reverse(raStreamA2) ++ L residue (275 = 66+209 —
  §F's "P3's 209 bits" prediction confirmed); RUNW/GENFUEL/RFWD consumed; PSV
  consumed by the SV pass (final [] — entry-contract fact for passes 4–5);
  STR/PF/PT parked; TMARK2=[f,f] intact for R; TAPE residue + frozen slots
  untouched.
- UPDATE 36's "no new retargets" note is superseded: L-DRIVER exhaustion →
  CONST_DRAIN_A(161) → A-ENTRY(79); MAT_SEL materialization branches → GEN
  chain (true→164, false→162); POST_S/MAT_SEL exhaustions → B-DRIVER(130) =
  pass-4 frontier. Slack budget is now {167} only.
- Completion criterion unchanged: pass-5 execution ≠ uniform trace
  correspondence (obligation 2's lemma work remains the M3′c-1 finish line).

**UPDATE 38 (2026-12-18, P7 pass-4 (+B) GREEN):**
- `lean/probe-walkphase.lean` extends (commit `3b0c257`): region-B walk — P4's
  regionBTM labels 0–14 → 117–131 (reduced-B cluster verbatim, Fin 12→Fin 27
  remap; dead slots const/sumS/lenS/rc map harmlessly) + D-E boundary push on
  DRIVER(130) exhaustion (marker=true @TMARK2(4) + goto R-BRANCH(132)).
  haltStep = **785 both blanks** = exact ledger (679 prelude+L+A + 105 region B
  — P4's rb2 pin verbatim at step granularity + 1 catchall). 1743 lines, 0
  sorries, 21 native_decide pins. **Zero corrections** — first clean section
  landing since pass 1; §9.35.B/§E were right as written.
- Entry-contract audit: WalkPhase ^[679] ≡ cfgRB2 slot-by-slot (ctr=bin(48),
  stride=[f,t,t], brun=[f,f], σ clean — scan-confirmed). NEWCTR_B's own carry
  reset makes B self-disciplining; no correction #7-class recurrence. B is
  write-only on O, so the A/L residue stacks harmlessly underneath.
- **Verified**: Ctr handoff bin(60) = rbCtrB2 (§9.34.E chain continues to
  bin(78) in pass 5); O@18 = reverse(rbStreamB2) ++ A ++ L residue (331 =
  66+209+56 — §F's prediction confirmed); TMARK2=[t,f,f] boundary marker
  pinned ^[784]; BRUN consumed; H/lenH/SumC/Rs drained per cell.
- Converter lesson: a comment replacement searched ASCII "->" against the
  probe's Unicode "→" and silently no-opped — verify targeted string
  replacements actually matched; exit codes don't see silent no-ops (§9.35.K).
- Pass 5 (+R+reversal) is the final assembly pass: R-BRANCH(132) frontier,
  DRAIN SCRATCH slot decision (§G item 1), boundary marker value cross-check
  (§G item 2), and the **criterion-A encoder oracle** pin (encodeFormula ==
  full467). Completion criterion unchanged: pass-5 execution ≠ uniform trace
  correspondence.

**UPDATE 39 (2026-12-18, P7 pass-5 (+R+reversal) GREEN — WalkPhase complete at
instance level):**
- `lean/probe-walkphase.lean` final assembly (commit `bcc0dda`): R-MAT (P6
  peelMatTM 9–13 → 132–136, census-native slots, σ Option Bool→CCReg lift via
  the pass-2 `sigma_optionbool` idiom — correction #9, caught by first scan's
  45 type mismatches) + R section (P5 regionRTM 0–21 → 137–158; DRAIN SCRATCH =
  GENFUEL@10 per §G item 1). haltStep = **1498 both blanks** = exact ledger
  (784 + R-MAT 9 + region R 705 — P5's scan-authoritative count; PT instance did
  not diverge). 2049 lines, 0 sorries, 25 native_decide pins. **Machine complete:
  167 arms, labels 0–166 fully defined, zero undefined goto targets.**
- **Criterion-A atomic lemma pinned** (`wp5_oracle_false`): final SCRATCH@10 ==
  `encodeFormula (gadget_initial_partial probeTM 2 7 x0Probe)` (467 bits),
  native_decide on the assembled walk — obligation 2's proof home at instance
  level + integration test of the P2⊕P3⊕P4 pinned segments via the O preload
  (≡ rrPrior.reverse, 331 bits). Entry contract ^[793] ≡ cfgRR slot-by-slot;
  CONST materialized in-machine by the cluster for the first time.
- §G items resolved: **item 1** DRAIN SCRATCH = GENFUEL@10 (provably [] at
  ^[784], untouched by B and the cluster); **item 2** R_DRIVER branches
  presence-only → pass-4's boundary marker value stands, no revision.
- Ctr bin(78) completes the §9.34.E chain; CONST self-maintained (RESTORE_C);
  O drained; fuel consumed; TAPE residue + frozen slots intact. blank=true:
  structural pins only (PT-instance formula deliberately unpinned — P5 verified
  the PF instance).
- **Standing caveat unchanged**: pass-5 execution ≠ uniform trace correspondence
  — obligation 2's general lemma work remains the M3′c-1 finish line, along with
  the PT-instance oracle and whatever the verifier-repair chain still owes
  between WalkPhase and full CookLevin assembly.

**UPDATE 40 (2026-12-18, StreamModel.lean GREEN — obligation-2 model layer landed):**
- `lean/StreamModel.lean` (commit `592e8ad`) establishes the region-structured stream
  model per §9.36.I sequence step 2: generators smGenL/smGenA/smGenB/smGenR +
  composition law on PvsNP's own index functions (headVar/symVar/stateVar, t=0 row);
  walk-layer primitives with skeleton tags interleaved per §9.33.A (every cell carries
  two consecutive [f,t,f]: foldr-level + cell-internal). Unified smGenA formula
  subsumes the D-w0 degenerate case (mode bit = fuel-side shadow, no model branch —
  U-4 keeps StreamModel machine-free).
- **12 native_decide pins + 1 rfl**, scan `lake env lean` exit 0, zero errors/warnings;
  #eval prints L=66 A=209 B=56 R=133 full=467 — exact probe-ledger match, verified by
  per-cell hand arithmetic first. Anchor: full stream = encodeFormula(gadget_initial_partial)
  at the WalkPhase instance. Length regressions ×5. Edge equalities: D-w0 (|w|=0, n=3),
  |w|=1 (n=5). blank=true equality via structure update (U-2 model-side coverage —
  catches accidental blank-independence smuggled into a generator). **4 per-region
  encoder ties**: sub-foldr over tablePositions slices encodes to exactly genRegion ++
  baseTT (smSliceEnc on smSliceL/A/B/R) — generators tied to real gadget functions, no
  hand literals, region-localized failure detection.
- Corrections **#10** (map→List (List Bool) flattening trap: generator return type List
  Bool demands a flattening combinator at the definition site; error pointed at lambda
  bodies, not the missing flatten) and **#11** (`List.bind` absent in this core-only
  toolchain → PvsNP's own `List.flatMap` idiom, ×4 sites).
- DRAIN reversal law deferred to the correspondence layer: it is a statement about
  machine O-stack content vs model stream — needs both sides. Next: correspondence
  layer (step 4: machine O ≡ reverse(prefix), per-region machine≡stream lemmas), then
  termination/ledger-bound parallelization (step 5).

**UPDATE 41 (2026-12-18, correspondence layer GREEN — machine ≡ generators at instance level):**
- `probe-walkphase.lean` imports `StreamModel` (commit `bb5390f`; StreamModel is now a
  built lean_lib in lakefile.toml) — U-4's dependency direction PvsNP → StreamModel →
  WalkPhase correspondence is a real import graph. 9 corr pins; file at 34 native_decide;
  scan exit 0, zero errors/warnings, 3.9s.
- Pins: x0Probe ≡ smX0 bridge; L-exit O ties ^[251] both blanks (true via
  `{probeTM with blank := true}` structure update); A-exit ^[679]; R-MAT-entry ^[784]
  full prior-residue stack reverse(genB)++reverse(genA)++reverse(genL); prior
  decomposition rl++ra++rb ≡ genL++genA++genB (331 = 66+209+56, no machine run —
  localizes literal-vs-generator arithmetic); model anchor re-pinned at the real fixture
  (probeTM + x0Probe); DRAIN inversion both blanks: final MF@10 ≡ smFullStream.
- **U-2 finding**: `corr_drain_true` GREEN closes wp5_final_true's "unpinned by design"
  gap — CONST materialization (PF false / PT true) matches naive encoder instantiation
  via structure update. The ruling's "investigate PF/PT duality before fixing the
  quantification" now has an affirmative instance-level answer; the general theorem may
  quantify over blank with explicit CONST materialization (per-blank ledger obligation
  remains for the general proof).
- Three-way chain complete: machine ≡ literal (wp_*) ≡ generator (corr_*) ≡ encoder
  (sm_*), no gaps. Next: step 5 — termination + ledger upper bound (first proof-heavy
  layer: region induction over Λ=Fin168, K=Fin27 with the §9.33 fuel map).

**UPDATE 42 (2026-12-18, U-7 extraction session — AC-5a GREEN):**
- `lean/WalkPhase.lean` is now the canonical machine lib (commit `a5d876e`): verbatim move
  of probe lines 86–1583 (CCReg + full-adder helpers, walkPhaseTM : FinTM2 Λ=Fin168
  K=Fin27, wpStk census-slot map, ascribed *AtWP projections). Diff is exactly +1 import
  line −1498 block — zero semantic change (ruling qualification 3). haltStep/finalWP scan
  idioms and all instance literals/pins stay in the probe. Verification: lake build OK;
  standalone scan exit 0 zero output; probe re-scan exit 0, dump output byte-identical
  (haltStep 1498 both blanks); theorem count 33 before = after (pins preserved).
- `cfgWalkPhase` lands in the lib (commit `e13df8b`, ruling qualification 2) per the §I
  signature with one honest deviation: **residue is an explicit parameter** — its general
  form is deferred by §I's own B.3′ note (emissionCopiesAux at M3′c-2 signature
  finalization), and it is irrelevant to B.2/B.4 (never consumed below the peel point).
  Per-slot grounding: tape = encLenUnary M.q ++ [true, M.blank] ++ residue; runw =
  replicate |w| false; start = replicate M.start.val false (**count-driven consumption
  assumed — flagged for prelude cluster lemma confirmation**, U-3 discipline); accept = []
  (mirrors cfgWP, no consumer identified); wrev = reverse w; tmark = replicate T false;
  brun = replicate (n−(2|w|+1)) false (validity side condition lives in theorem hypotheses).
- Tie pins corr_cfg_tie_false/true GREEN as accessor conjunctions — structural Cfg
  equality is not decidable (function slot field; correction #13). Scope honesty: at this
  instance T = B = |w| = s = 2, so the pins catch construction drift but cannot distinguish
  the generalization rules; rule distinctness rests on the fuel-provenance audit (§I.2/§I.3)
  and machine-side consumption. Probe now at 36 native_decide.
- Correction #12: Lean 4 file grammar requires imports before the /-! module docstring
  (first WalkPhase build failed on placement; one cycle).
- **Standing constraint from the U-7 ruling** for step-5 proof work: the Ctr ledger is
  evidence of progress, not the termination argument — the lexicographic measure must
  independently establish well-founded descent, and the stride law + region-fuel consumption
  are proved as invariants, never assumed from the regression instance. 1498 is an anchor,
  not the theorem.

**UPDATE 43 (2026-12-21, Cook_Levin Part 2 collapse — UPDATE 12 migration executed):**
- `Cook_Levin`'s inline Part-2 construction (the ":5300" sorry UPDATE 12 sanctioned
  removing) is collapsed onto `NP_reduces_to_SAT`: the theorem is now term-mode
  `⟨SAT_in_NP, NP_reduces_to_SAT⟩`, moved below its dependency (end of file). The
  docstring records the migration; the old inline status paragraphs (partially stale —
  G5a since resolved via `pad_invariant`) are superseded by `NP_reduces_to_SAT`'s own
  §9.20f doc block.
- Standalone sorry count 6 → 5, attributed: `PolyTimeReducible.trans` (:232),
  `P_subset_NP.simulates` (:755), `InNP_union.simulates` (:805), `SAT_in_NP.simulates`
  (:5197), `NP_reduces_to_SAT` leg 4a (:6180). Build warnings ("declaration uses
  'sorry'") 6 → 5 — Cook_Levin no longer flagged directly.
- sorryAx baseline unchanged: `#print axioms Cook_Levin` = [propext, sorryAx,
  Classical.choice, Quot.sound] before and after — the axiom rides in through leg 4a.
  Inventory consolidation, not a discharge; critical-path walls unchanged (G3 for
  SAT_in_NP.simulates, G5b leg 4a for the reduction).
- Corrections in place: design-doc §9.18a table line citations re-derived (:231/:745/
  :785/:5135/:5229 → :232/:755/:805/:5197, Cook_Levin row replaced by the leg-4a row);
  README current-status leg-4a citation :6239 → :6180.
- Verification: `lake build PvsNP` green (EXIT=0); axiom sweep via scratch import,
  pre- and post-edit.

## TL;DR

The FinTM2 bridge is **not** the next blocker. `Verifier` in `lean/PvsNP.lean`
has no computability field, so `InNP` holds for *every* decision problem —
including non-computable ones. `NPComplete SAT` is therefore false as stated,
and `Cook_Levin` is unprovable until the definition is repaired. The bridge
work planned in the predecessor handoff is downstream of this fix.

**UPDATE (G1, same day):** Option B repair landed — `Verifier` now carries a
`simulates` field (SimpleTM + `acceptsInSteps` on `pairEncode`, bounded by
`verifyTime`), the NP block moved below the computation-table machinery,
`InNP_trivial` deleted. Build green; sorry count 2 → 5, all documented gaps.
Remaining: G3–G5 (G2 landed 2026-12-14, `db312ad`).

## Finding (machine-checked)

`lean/PvsNP.lean` contained `InNP_trivial` (removed by the G1 repair — it is
false under the strengthened definition): a 12-line proof that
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
| G1 | ✅ **DONE 2026-12-14** — strengthen `Verifier` (Option B field, reusing `verifyTime` as the time bound); `pairEncode` added; NP block moved below table machinery; consumers restated (`P_subset_NP`, `InNP_union`, `SAT_in_NP` get documented simulates sorries; `Cook_Levin` comment updated). `InEXP_NP_like` left weak ("neither" option) — its implication theorem stays valid, non-vacuous on the hypothesis side. Build green, 5 sorries | G0 | see as-built notes below |
| G2 | ✅ **DONE 2026-12-14** — `cookLevinFormulaPartial` + `gadget_initial_partial(_cell)`: prefix `x₀` fixed, certificate cells `[x₀.length, n)` free; `partialTail` row-0 reader; weakening/upgrade lemmas; `cookLevinCorrect_partial` (bidirectional correctness). Build green, no new sorries | G1 | see as-built notes below |
| G3 | Local formula-evaluator `SimpleTM` for `SAT_in_NP` (tree-walk on tape, polytime bound) | G1 | self-contained local work |
| G4 | Bridge completion: prove `simAccepts`/`simSoundness` in `SimpleTMToFinTM2.lean`, reconcile the two `SimpleTM` copies, wire `PvsNP` to import it | — | independent of G1–G3; can run in parallel |
| G5 | Reduction `f(w) = encodeFormula φ_w` + `TM2ComputableInPolyTime` via G4; close `Cook_Levin` | G2, G4 | final step |

### G1 as-built (deviations from the Option B sketch)

- **Field shape:** `simulates : ∃ M : SimpleTM, ∀ w c, verify w c ↔
  acceptsInSteps M (verifyTime.eval (w.length + c.length)) (pairEncode w c)` —
  reuses the existing `verifyTime` field as the time bound instead of a second
  polynomial; `verifyTime` is no longer decoration.
- **`pairEncode`:** `List.replicate |w| false ++ [true] ++ w ++ c` —
  self-delimiting header so any machine (and the G2 partial-input gadget) can
  recover the input/certificate boundary from `w` alone.
- **Structural move:** the whole NP complexity block (`Verifier`, `InNP`,
  `P_subset_NP`, union closure, open questions, side-question theorem) and
  `NPComplete` moved below `acceptsInSteps` — Lean has no forward references,
  and the field quantifies over `SimpleTM`. A pointer comment marks the old spot.
- **Sorries (5 total):** :218 `PolyTimeReducible.trans` (pre-existing),
  :732 `P_subset_NP.simulates` (G4 reverse bridge), :776 `InNP_union.simulates`
  (local TM composition missing), :4821 `SAT_in_NP.simulates` (G3 evaluator),
  :4893 `Cook_Levin` (G2+G5).
- **Union time bound:** kept as `vL.verifyTime + vM.verifyTime` (sequential
  composition) — the composition sorry will need exactly this budget.

### G2 as-built (deviations from the sketch)

- **Arbitrary prefix `x₀`, no separator:** the partial gadget fixes any
  prefix with `x₀.length ≤ n`; cells `[x₀.length, n)` are free. G5 recovers
  the input/certificate boundary from `pairEncode`'s self-delimiting header,
  so no `w # sep` is baked into the formula.
- **Match lemma not generalized:** `cookLevinCorrect_partial` (:4084) routes
  both directions through the existing full-width machinery. ⇒ upgrades via
  `gadget_initial_full_of_partial_tail` (:4018) — the certificate tail is
  `partialTail`, read off row 0 — then reuses `cookLevinCorrect`; ⇐ weakens
  the table assignment's initial gadget via `gadget_initial_partial_of_full`
  (:3967).
- **Body copied verbatim:** transitions/consistency/accept/headUniqueness are
  textually identical to `cookLevinFormula`'s, so components transfer by
  rewriting alone (width identity `(x₀ ++ partialTail …).length = n`).
- **Free-region discipline:** `gadget_symbolConsistency` still forces exactly
  one symbol variable per free cell, which is what makes `partialTail`
  well-defined (`partialTail_getElem_marked`).
- **Build state:** `lake build PvsNP` exit 0 (6673 jobs), commit `db312ad`
  (+297 lines). No new warnings; sorry count unchanged at 5 — post-G2 line
  numbers: :231 `PolyTimeReducible.trans`, :745 `P_subset_NP.simulates`,
  :785 `InNP_union.simulates`, :5123 `SAT_in_NP.simulates` (G3), :5221
  `Cook_Levin` (G5).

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

## Resolved: Option B + documented sorry (2026-12-14)

The clarify prompt timed out; proceeded with the recommended default. The
awkward `P_subset_NP` dependency (FinTM2→SimpleTM simulation) is now a
documented sorry (:732) folded into G4's scope. The Cook-Levin chain (G2–G5)
does not need `P_subset_NP`, so this does not block the critical path.

**UPDATE 44 (2027-01-01, repair-queue status audit — wave-2 campaign close-out):**
the Dec-15 repair queue is re-scoped against the current tree. **Two of its three
items are already discharged**: `SimpleTMToFinTM2` ships with zero sorries (discharge
landed 2026-12-17 — see `docs/lean/simpletm-to-fintm2-discharge-2026-12-17.md`; the
Dec-15 audit's line numbers 555/684/698 are stale) and `PositionalCompress`'s
`compress_reconstruct_aux_lossless` was discharged 2026-12-16. **The remaining item
is PvsNP G3**, whose standalone sorry count is exactly 5, all mapped:

| # | Site | Theorem | Missing infrastructure |
|---|------|---------|------------------------|
| 1 | :232 | `PolyTimeReducible.trans` | `TM2ComputableInPolyTime.comp` — mathlib has NO composition lemma for TM2 machines (verified: `Computability/TuringMachine/Computable.lean` contains zero `comp` declarations); the Wanted file cited in the comment is not vendored in the pinned checkout. **Isolated**: no downstream consumer of `.trans` exists in PvsNP.lean — discharging it unblocks nothing else. |
| 2 | :755 | `P_subset_NP` | FinTM2→SimpleTM simulation bridge. `BridgeInterop` (G4 wiring) covers SimpleTM↔BridgeTM eager/lazy equivalence only — the mathlib-FinTM2 direction does not exist. NOT on the Cook–Levin critical path (ledger's own note). |
| 3 | :805 | `InNP_union` | Sequential/branching composition of two SimpleTMs on `pairEncode` input (tag-bit dispatch between vL/vM machines). Local-model composition — the ledger's ripple list rates this "easier than mathlib's". |
| 4 | :5197 | `SAT_in_NP` (`?sim`) | G3 evaluator machine — architecture v2 designed in `docs/state/g3-evaluator-design.md` (§9.22 amendment: the lenPref and/or scheme was dead-ended; structural child delimiters re-established the round-trip family). Multi-session build. |
| 5 | :6180 | `NP_reduces_to_SAT` leg 4a (G5b) | TM2-computability of f = encodeFormula ∘ cookLevinFormulaPartial: formula-construction computability + poly-bound bookkeeping, routed through the same missing `TM2ComputableInPolyTime.comp`. Depends on #1's infrastructure. |

**Dependency order — CORRECTED same day (see UPDATE 45)**: the original ranking put
#3 first as "self-contained"; design doc §9.37 (2026-12-24 grounding, verified
against source) falsifies that label — :805 sits on an unresolved semantic question
(F4, tape-equivalence collision class) with a ruling request outstanding, and the
CookLevinBuilder milestone program (§9.23) makes leg 4a (#5) reachable WITHOUT the
mathlib comp lemma #1. Corrected order: #5 via CookLevinBuilder M3′→M4→M5 (most
machinery landed) → #4 (blocked on architecture decision, §9.17 standing order) →
#3 (blocked on F4 owner ruling) → #1/#2 (only if something needs them; #1's site is
isolated).

**Also recorded this pass**: the projection-convex wave-2 series closed at inc 6
(commit `a15b6f3`) — no interaction with G3, but it consumed the queue slot that
the Dec-15 audit had reserved for "SimpleTMToFinTM2 spec completion", which turned
out to be already done. Wiki repair-queue sentence corrected in the same pass
(`6b29cb3`).

**UPDATE 45 (2027-01-01, machinery inventory for a PvsNP hammer session):**
re-inventory of what exists per sorry site, ahead of any proof work.

- **:6180 leg 4a (G5b) — the attackable surface.** `lean/CookLevinBuilder.lean`
  (1815 lines, zero sorries) is a milestone-structured FinTM2 builder program per
  §9.23: M0 skeleton + P0 count phase (`count_steps`), M1′ encoding/parser
  round-trips (readDeltaEntry_enc, readTMHeader_enc, readPolyCoeffBlock_head,
  readCertBlock_enc, readTimeBlock_enc + length bounds), M2′a closed parse machine
  (`parseTM_steps`), δ-unrolled `deltaTM` (`deltaTM_steps`, `delta_block_consume`),
  and M3′ setup region (`setupTM_steps`, Fin 7 stacks — §9.29/§9.31 rulings
  implemented, commits dd728dd..e64ba87). Remaining: M3 emission loops (gadget
  families) → M4 assembly (`outputsFun`) → M5 discharge leg 4a. **The :6180 comment
  "routes through TM2ComputableInPolyTime.comp" is stale relative to the builder
  approach**: the builder is a SINGLE FinTM2 machine computing f directly, so no
  composition lemma is needed — #1 (:232) stays isolated and low-priority. House
  pattern established (delta-table defs → native_decide controls → formal lemmas,
  CookLevinControls precedent); rulings §9.29/§9.31 landed.
- **:5197 SAT_in_NP (G3 evaluator) — NOT a proof-hammer target yet.**
  `lean/G3Evaluator.lean` (1748 lines, zero sorries) carries the subroutine zoo
  (headerScanTM, incTM + carry lemma, zeroTestTM, copyTM, scanLenPrefTM,
  countLenPrefTM — shuttle-distance problem resolved R1′, layRulerTM — K5 resolved,
  consumeRulerTM — K1 resolved, bandWriteTM — K7 storage side, Tier-1 locality
  filters + pairEncode_local honesty guard). But the walls are documented NEGATIVE
  results: §9.14b information-flow wall (NR1 per-index fetch, NR2 monotone-fetch
  storage, NR3 dedup compare — preservation-vs-uniformity dilemma), K7 coupling
  trilemma {structure survival, navigability, comparability}, and §9.17's verdict:
  **coupling grind exhausted at fragment level**; standing order is "Rust simulator,
  then goal review" — an architecture decision point, not a Lean-proof target.
- **:805 InNP_union — blocked on F4 ruling (§9.37).** Provability as stated is
  UNDETERMINED: `pairEncode` keeps c raw, so under any blank choice two certificate
  strings agreeing after trailing-blank stripping are tape-indistinguishable, while
  `unionVerify` routes to opaque sub-verifiers whose verdicts along the collision
  class can be adversarial. Ruling options recorded in §9.37.F: padding-invariant
  hypotheses / encoding change (pairEncode frozen) / retire-or-restate. Note G5a's
  `Verifier.pad_invariant` field postdates some of the analysis but §9.37's grounding
  reads were verified against source on 2026-12-24 and concluded InNP does not supply
  what full invariance needs — treat the ruling as genuinely open, owner decision.
- **:232 / :755** — unchanged: isolated (no downstream consumer) / off critical path.

**Session recommendation**: hammer leg 4a via CookLevinBuilder M3 emission loops;
put the F4 ruling and the §9.17 architecture decision to the owner as separate
decisions; do not spend Lean effort on :805 or :5197 before those land.