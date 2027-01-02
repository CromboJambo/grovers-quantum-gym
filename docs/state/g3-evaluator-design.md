# G3 Evaluator Design — SimpleTM formula evaluator for `SAT_in_NP`

Status: **architecture v2** (supersedes the escape-encoded 3-pass proposal of 2026-06-14;
that proposal is retracted — see §0). Target: discharge the `?sim` sorry in
`SAT_in_NP` (`lean/PvsNP.lean:5130`), i.e. build

```
∃ M : SimpleTM, ∀ w c, SAT_verify w c ↔
  acceptsInSteps M (verifyTime.eval (w.length + c.length)) (pairEncode w c)
```

with `SAT_verify w c = decodeFormula w |> Option.map (eval under a(n) :=
getBitAt c (findFirstIdx n (varsIn f))) |>.getD false`.

---

## 0. What changed since v1, and why

v1 proposed an escape-encoded tape layout (`SS · esc(w) · FF · esc(c)` with
`esc(b) = [b, !b]`) and a three-pass machine (parse → first-occurrence indices
via unary marks → evaluate). Post-analysis retraction reasons:

1. **Escape encoding fixes the wrong problem.** It makes field boundaries
   structurally detectable, but `pairEncode` is *shared infrastructure*: every
   `Verifier` instance (`P_subset_NP`, `InNP_union`, `SAT_in_NP`) quantifies
   over the same global `pairEncode`. A SAT-specific layout would have to be
   smuggled into a generic encoding — illegal for other verifiers, and writing
   verifier answers into the encoding recreates exactly the trivialization the
   Cook–Levin repair plan eliminated. **Encodings stay frozen** (§1).
2. **v1's Pass B is circular.** "Store `idx_i` as a unary mark run" requires
   *producing* the number `idx_i` — which is the counting problem Pass B was
   supposed to avoid. Dead ends explored and rejected are recorded in §3 so
   future sessions don't re-walk them.
3. **A counting subroutine is unavoidable anyway** — for *correctness*, not
   just convenience (§2). Once counting exists, v1's self-delimiting acrobatics
   buy nothing, and the existing `0^p 1 w c` header (deliberately designed for
   the G2 partial-input gadget, `PvsNP.lean:672-678`) works as-is.

## 1. Decision: encodings are frozen

> **Amendment (2026-12-17):** this freeze was lifted for `encodeFormula` /
> `decodeFormulaCore` after the G5b boundary test (§9.22) showed the lenPref-at-and/or
> scheme produces 2^Θ(depth) output — leg 4a unprovable under it. The fix pass
> re-established the round-trip family with structural child delimiting (var keeps its
> lenpref'd index). `pairEncode` **stays frozen** per this section; the generality and
> blast-radius arguments below still govern it.

Do **not** modify `pairEncode`, `encodeFormula`, `decodeFormulaCore`, or any
encoding lemma. Reasons, in order of weight:

- **Generality**: `pairEncode` appears in every `Verifier.simulates` field; it
  cannot carry SAT-specific semantics (resolved bits, answers, formula-aware
  delimiters).
- **Blast radius**: ~15 proven round-trip lemmas (`decodeFormulaCore_consumes`,
  `decode_len_ge_encode`, the `encodeFormula`/`decodeFormula` inverse family,
  …) depend on the current lenPref scheme. Re-proving them buys nothing once
  §2's conclusion is accepted.
- **G2 intent**: the unary header `0^p 1` exists so the input/certificate
  boundary is determined by `w` alone (docstring at `PvsNP.lean:672`). The G3
  machine reuses it; it does not redesign it.

## 2. The counter subroutine is unavoidable — correctness argument

`encodeFormula` prefix-lengths every child **and every variable numeral** with
`encLenUnary m ++ …` (`PvsNP.lean:4253-4262`). `decodeFormulaCore` accepts only
if each child's encoding consumes *exactly* the `m` cells its lenPref declares,
and the whole input is consumed (strictness).

A machine that parses structurally — reading tags and recursing — but does
**not** verify lenPref values has a strictly larger acceptance set: on garbage
`w`, a structural parse can terminate "cleanly" at different offsets than the
declared lengths, accepting pairs where `SAT_verify w c = false`. That breaks
the ← direction of `simulates`. Therefore the machine must count every lenPref
it reads.

Once one counting primitive exists on scratch tape, it does triple duty:

| use | what is counted | bound |
|---|---|---|
| header scan | `p` (zeros before separator) → w/c boundary at `2p+1` | O(n) |
| lenPref skip/verify | child length `m`, numeral length | Σm = O(n²) |
| occurrence indexing | var-occurrence index `j` → address `c[j]` | O(k) per lookup |

## 3. Dead ends (do not re-explore)

- **Lockstep mark strips.** Writing one mark cell per var occurrence while
  traversing in preorder makes strip *position* = occurrence index without
  counting — true, and useful for first-occurrence *flags*. But it cannot
  address a position `c[j]`: walking a ruler of length `j` moves the head `j`
  cells *in the ruler*, not in the c region, and any "copy j as a unary run"
  step re-introduces the counting circularity. Explicit binary numbers on
  scratch (counter subroutine) are the only way to carry position information
  across head excursions.
- **Single-pass, no storage.** First-occurrence detection needs memory of
  earlier numerals; prefix-order `and`/`or` combining needs both children's
  values simultaneously. Neither is possible with finite control alone — at
  least one persistent scratch region (numeral strip or resolution table, plus
  a value/control stack) is required.
- **Answer smuggling.** Precomputing `SAT_verify w c` into `pairEncode` and
  having the machine read it: illegal (§0.1) and would collapse NP membership
  for every decidable problem. The machine must do real parse+evaluate work.

## 4. Budget finding: `verifyTime` must be raised when G3 lands

The current witness (`PvsNP.lean:5128-5130`) sets
`verifyTime := Polynomial.C 2 * Polynomial.X`, i.e. a budget of
`2·(|w| + |c|)` **steps**. An honest evaluator is Θ(n³) worst case:

- lenPref counting: O(n) lenPref reads × O(n) count each = O(n²);
- first-occurrence resolution: O(k) comparisons × O(numeral length) each,
  k ≤ n var occurrences → O(n³) with bit-carrying shuttle compares;
- c addressing: walk `c[j]`, j < k ≤ n, per var node → O(n²)…O(n·|c|).

No linear budget can host this. When the G3 machine lands, raise
`verifyTime` to a generous cubic-or-more polynomial (e.g. `(X + 2)^3`, or
`(X + 2)^4` if the step accounting runs tight) **inside the G3 increment**.
This is witness-internal: `?sound`/`?complete` never mention `verifyTime`, and
no downstream theorem consumes SAT_in_NP's time bound (`Cook_Levin` at :5198
is blocked on G3 itself).

## 5. Revised machine architecture

One `SimpleTM`, phase-based state space (`q` partitioned into named ranges;
state encodes *which region the head is in and what it is doing* — finite
control cannot store positions, only phase knowledge). Tape geometry: input at
positions `0 .. n-1` (`Config.initial` puts head at 0, `windowStart = 0`;
unbounded Int positions with blank extension on both sides —
`PvsNP.lean:260-320`).

Phases (each a state range with its own correctness lemma + step bound):

- **S1 counter**: binary counter cells on scratch; ops: init-zero, increment,
  zero-test, copy, decrement-walk (for "walk j cells" c addressing). Width
  bounded by the known input bound (§5.1).
- **S2 header scan**: walk right from 0 through `false` until `true`
  (separator); count `p`; w starts at `p+1`, c starts at `2p+1`. Malformed
  inputs cannot occur here (`pairEncode` always has the separator) — but the
  machine is only ever run on `pairEncode` tapes, so no reject path needed in
  S2.
- **S3 parser**: recursive structural parse of w with lenPref *verification*
  (parse child while counting consumed cells in a second counter; at child end,
  verify consumed == declared by decrementing both counters in lockstep).
  Strict top-level check: after the formula parse, head must sit exactly at
  c-start (`2p+1`). Any mismatch → reject-halt. On success, `|w| = p` is known
  and every quantity below is bounded by it (§5.1).
- **S4 occurrence resolution**: preorder walk of the formula; maintain a
  seen-numerals strip on scratch (delimited bitstrings); at each var
  occurrence, compare its numeral against all strip entries using the
  bit-carrying shuttle-compare pattern (§6); new numerals get appended with
  their first-occurrence index `j` (from the S1 occurrence counter) recorded as
  a binary number → resolution table Res.
- **S5 evaluation**: walk the formula tree again; at var nodes look up the
  numeral in Res, copy `j`, decrement-walk `j` cells from c-start, read the bit;
  combine per tree structure using a value/control stack on scratch (depth ≤
  #nodes ≤ |w|). Accept iff final value = true and S3's strict check passed.

### 5.1 Why bounds are safe

After S3, `p = |w|` is known to the machine (the parse consumed exactly p
cells). Var occurrences satisfy `k ≤ p/4` (each var node ≥ 4 encoded cells:
tag + lenPref(≥1) + numeral(≥1)), and every c address satisfies `j < k`. So no
counter ever needs more than ~log₂(p)+2 cells, and no walk exceeds p steps in
any phase — all polynomial in `n = |w| + |c|` as required.

### 5.2 OPEN: scratch organization (the hard remaining design item)

Persistent regions (numeral strip, Res, value stack) must survive head
excursions, but finite control cannot remember *where* they are, and the tape
has no end-marker (blank = `false` = input zero bits; walking right from any
anchor cannot detect "past the input"). Candidate schemes, none yet chosen:

- **A. Unary-length-prefixed regions** left of origin: region = `0^len 1 ++
  content`; lengths counted by S1 at write time. Works when the length is known
  before writing (per-occurrence resolution entries: yes; total strip length:
  no).
- **B. Escape-encoded scratch**: content escaped so a distinguished pattern
  (e.g. `TT`) never occurs inside it; that pattern serves as region terminator/
  sentinel. Doubles space, adds unescape logic, but is robust and local.
- **C. Recompute-don't-store** wherever the cubic budget allows: e.g.
  first-occurrence checks by re-parsing the w-prefix with bit-carrying
  compares instead of storing a numeral strip — shrinks storage to just the
  stack.
- **D. Header reuse**: once S2 has counted `p`, header cells `0..p-1` are
  dead space and can host scratch (e.g. the stack), with origin-finding via a
  reserved marker cell at position 0 (phase discipline: never overwritten).

First implementation session should prototype the simplest viable combination
(likely C+D or B) **and validate it with native_decide controls before writing
formal proofs** — see §7.

## 6. Proof strategy notes

- `acceptsInSteps M T w = ∃ table, validTable M T w table`
  (`PvsNP.lean:655-664`): rows are pinned by δ (row 0 = `Config.initial`, each
  next = `step` of previous), final row accepting. Forward direction exhibits
  the trajectory; backward direction recovers phases from the pinned rows.
- Each subroutine's correctness lemma has the shape: "on tape shape X, in phase
  state P at position i, after exactly k steps: state P′, position i′, scratch
  contents Y" — proved by induction on k with `Config` window bookkeeping
  (existing helpers: `Config.step_head`, `getElem!_take_set_drop_ne`,
  `expandToInclude` branch lemmas).
- **Bit-carrying shuttle compare**: string equality of two tape regions with one
  head — state encodes one carried bit + phase; head physically visits both
  cells in sequence, compares, advances. This is the pattern for every
  numeral/strip comparison in S4/S5.
- `stepN` is **noncomputable** (`PvsNP.lean:3197`) — trajectory controls in
  test files must iterate computable `Config.step` via a fold (see §7), never
  `native_decide` on `stepN` directly.

## 7. Increment plan + control methodology

House epistemology (from `lean/CookLevinControls.lean`): brute-force controls
*suggest* correctness, never prove it — but they catch broken gadgets before
formal induction wastes effort on them. Every subroutine lands as: delta-table
definition → native_decide controls on tiny instances → formal lemmas.

- **G3.0 (landed this session)**: `lean/G3Evaluator.lean` — header-scan phase
  machine (S2 alone) + computable `runSteps` harness + positive/negative
  controls. Establishes file, phase-state pattern, control harness. Build:
  `cd lean && lake env lean G3Evaluator.lean`.
- **G3.1 (landed)**: counter subroutine S1 prototypes in `lean/G3Evaluator.lean` —
  `incTM` (ripple binary increment) carrying the **first formal lemma**
  `incTM_increment` (all-inputs correctness, proved through the carry invariant
  `incTM_carry`), plus `zeroTestTM` and `copyTM` prototypes. All three machines
  carry native_decide controls on tiny instances (5 increment, 4 zero-test, 2 copy);
  the increment controls run before the formal proof leans on the δ table. Geometry:
  `incTM`'s δ never references tape positions, so increment correctness is
  layout-independent and transfers to any §5.2 base once an approach phase positions
  the head (G3.5). Standalone file (not a `lean_lib` target, per CookLevinControls
  convention); check with `lake env lean G3Evaluator.lean` — zero errors, zero warnings.
- **G3.2**: parser S3 with lenPref verification; control: machine's parse
  acceptance ↔ `decodeFormula w ≠ none` on small instances.
- **G3.3**: scratch organization decision (§5.2) + resolution S4.
- **G3.4**: evaluator S5 (stack discipline) + end-to-end controls:
  acceptance ↔ `SAT_verify w c` on exhaustive small instances.
- **G3.5**: step-bound assembly ≤ raised `verifyTime`; wire into
  `SAT_in_NP.simulates`; then `Cook_Levin` (:5198) unblocks.

Control harness pattern (computable, since `stepN` is noncomputable):

```lean
def runSteps (M : SimpleTM) (tape : BitString) : ℕ → Config M
  | 0 => Config.initial M tape
  | T + 1 => (runSteps M tape T).step M
```

(a definitional twin of `stepN`, bridged by `runSteps_eq_stepN` in
`lean/G3Evaluator.lean`).

## 8. Session log

- **2026-06-14 (v2)**: architecture corrected per §0; encodings frozen; counter
  unavoidability established (§2); Pass B circularity + dead ends recorded
  (§3); budget finding (§4); scratch organization flagged OPEN (§5.2).
  G3.0 header-scan milestone landed in `lean/G3Evaluator.lean`.
- **2026-12-14 (G3.1)**: counter subroutine landed. `incTM` ripple increment + first
  formal lemma `incTM_increment` (all-inputs correctness via carry invariant
  `incTM_carry`); `zeroTestTM`/`copyTM` prototypes; native_decide controls for all
  three (11 total), zero errors/warnings. Scratch organization (§5.2) remains OPEN but
  does not block G3.1 — increment correctness is layout-independent. Next: G3.2 parser
  with lenPref verification.
- **2026-12-17 (G3.2a)**: design investigation landed (§9): decoder leniency
  finding (child remainders are discarded — §2 overstated strictness), exact-match
  requirement analysis, monotonicity → destructive-marking legality, marking-based
  navigation pattern, and the shuttle-distance problem for scratch counters (open;
  blocks counter-based counting; candidates R1–R4 recorded). First concrete step:
  `scanLenPrefTM` terminator walker with consumed-cell marking + 4 native_decide
  controls. Next: G3.2b counting machinery (resolve §9.5 first), then window-bounded
  tag dispatch.
- **2026-12-17 (G3.2b)**: shuttle-distance problem RESOLVED (§9.5 R1′, milestone
  §9.9): `countLenPrefTM` burn-down shuttle counter — binary lenPref value into a
  sentinel-framed scratch counter via boundary detection only; width-parameterized
  with overflow rejection; Python-prototype-first method (exact step counts +
  hand-checked trace before transcription); 10 native_decide controls, zero
  errors/warnings. Next: numeral skip / decrement-walk on the counter, then
  window-bounded tag dispatch.
- **2026-12-17 (G3.2c)**: first deployment-geometry controls (§9.7): `countLenPrefTM`
  on real `pairEncode w c` tapes *is* S2 — counter = p, head at w-start, header
  net-restored, tail intact; 5 controls green (one assertion bug caught by
  native_decide: miscounted tail cells on the overflow tape — pairEncode =
  header ++ separator ++ w ++ c). Blind-skip
  problem, two-counter lockstep knot, negative-cell preload constraint, and
  fixed-width scaling recorded in §9.10. Next: prototype the lockstep validator
  or the skip restructuring pass.
- **2026-12-17 (G3.2d design pass)**: skip-restructuring investigation (§9.11),
  user-directed over the lockstep validator. Code-verified scope facts: fixed TM
  (`∃ M ∀ w c`, :703) kills input-scaled state; SAT_verify reads only `c[0..D)`
  (first-occurrence indexing, varsIn not deduped); numerals need no Nat decoding.
  Impossibility core proved for "walk exactly n cells" (three-resource argument);
  erasure-is-counting corollary: R1′ counting destroys its unary clock by
  construction. Four reusable navigability fragments (N1–N4) and four knots
  (K1–K4) inventoried; three candidate architectures (R-A single-pass eval,
  R-B header-ruler sweep, R-C skip-in-compare) mapped with blocking relations.
  Next: N2 ruler-laying prototype machine, then K1/K3 paired resolution.
- **2026-12-17 (G3.2e)**: N2 ruler-laying machine `layRulerTM` landed (§9.12):
  6 states, one header mark per event via leftward excursions over the TRUE-sea
  invariant, peek-before-consume sentinel halting; ruler grows right-to-left
  with no countdown. 6 controls green on first elaboration (Python prototype
  caught a pass-through bug pre-transcription). New knot K5 recorded: marker
  survival under structural parse (exact resume points vs TRUE-sea chaining).
  Next: K5 design pass, then K1/K3 paired resolution for the fetch sweep.
- **2026-12-17 (K5 resolved)**: §9.13 — post-parse laying composition. Parse
  leaves FALSE markers at var-tag starts + sentinel breadcrumb at `[2p-1..2p]`;
  the laying phase is `layRulerTM` on the post-parse tape, δ unchanged. Geometry
  proofs: var nodes ≥ 6 cells → tag starts ≤ 2p-5, markers ≥ 6 apart, sentinel
  separated by ≥ 3 TRUE cells. 5 composition controls green (incl. marker at the
  last legal tag-start cell). New knot K6: dedup/Res integration (ruler counts
  occurrences; semantics need distinct count + numeral→index mapping). Next:
  K1/K3 paired resolution for the fetch sweep, then K6.
- **2026-12-17 (G3.2f)**: K1 RESOLVED, fetch sweep BLOCKED (§9.14).
  `consumeRulerTM` landed: erase-and-peek chain consumes a gap-augmented ruler
  with purely local exhaustion detection; the approach recognizes the gap as
  the unique length-1 false run with finite memory (single rightward walk).
  The gap cell is load-bearing — on layRulerTM's contiguous ruler, marks +
  separator merge into one TRUE run and no consumption discipline works from
  cell 0. 5 controls green (Python prototype caught a separator-erasing
  pass-through bug pre-transcription; step counts m≥1 → p+m+3, m=0 → 2p+1).
  Negative result (§9.14b): per-index c access (K2/K4), monotone-fetch bit
  storage (K3 in universal form: preservation-vs-uniformity dilemma), and
  distant-region dedup compare (K6) are all blocked for one-head fixed-TM —
  the information-flow wall. Next: architecture decision on §9.14c (diagonal
  scratch band / K7), layRulerTM gap variant (§9.14d).
- **2026-12-17 (K7 pass)**: §9.15 — diagonal band validated on storage+reading
  (bits persist at computable positions, chain-readable in index order); K7
  reduces to structure-bit coupling, blocked as a trilemma {structure survival,
  navigability, comparability} — pick two, the third dies. Obligation-level
  review: no fallback exists — pre-repair trivialization was proved false and
  fixed; `simulates` is ∃ over SimpleTM at a fixed bound; verifyTime = 2X
  already flagged too tight (§4). The wall is semantic: dedup requires string
  equality on tape-resident data with one head. Options: grind coupling (thin),
  bank+harden (Rust simulator), or higher-level goal review.
- **2026-12-17 (relocation question)**: §9.15f/g + §9.16 — grid-tour image
  analyzed as braid construction; single-position principle and locality filter
  recorded as standing design rule; valuation analogy tested (wall is
  representation-invariant). Relocation question answered: interleaving moves
  the pairing cost, never removes it — and encoding-side relocation
  (answer-embedding) would trivialize `simulates`; loophole verified LIVE
  (pairEncode appears only in three sorry'd simulates obligations). Encoding
  honesty = local derivability. Tier-1 landed green: `validTable_head_bound`
  (reachability costs steps) + `pairEncode_local_ctrl` (honesty instance
  control); universal `pairEncode_local` **proved** (Tier-1b: region splits
  with explicit if-reduction hypotheses, witness-form offset split, self-proved
  indexing helpers; three iterate-against-residuals cycles); uniform lower
  bound = Tier-2 research-grade.
- **2026-12-17 (coupling grind)**: §9.17 — `bandWriteTM` landed (K7 storage
  side, §9.15a queued): reads each c bit, deposits it Δ=3 behind the head;
  3 controls green on first elaboration (Python prototype first); mixed-bit
  control's four flips distinguish deposition from pass-through. Exact-T
  execution — halting discipline deferred to assembly's certificate-format
  decision. Final coupling pass under the locality filter: combination still
  dies on both candidate shapes (numeral↔rank correspondence unbounded in
  state; merged-record writes have non-local pairing operand). **Coupling
  grind verdict: exhausted at fragment level.** Next per standing order: Rust
  simulator, then goal review.
- **2026-12-17 (Rust cross-validation, phase 2 start)**: `src/g3_machines.rs`
  landed — independent Rust ports of `bandWriteTM` + `layRulerTM` with all 9
  Lean control assertions mirrored as cargo tests; **9/9 green first run**.
  Divergence note in `simple_tm.rs` clarified: two Lean `Config.step` variants
  exist (SimpleTMToFinTM2 lazy / PvsNP eager); Rust matches PvsNP exactly.
  Remaining 7 machines queued for porting.
- **2026-12-17 (Rust cross-validation, phase 2 complete)**: all 9 G3 machines
  now ported — `headerScanTM`, `incTM`, `zeroTestTM (W)`, `copyTM`,
  `scanLenPrefTM`, `countLenPrefTM (W)`, `consumeRulerTM` joined the landed
  pair, plus tape helpers `gapLayTape`/`postParseTape` and all remaining
  control mirrors: **54/54 cargo tests green first run** (full lib suite
  577/577). Notable transcriptions: countLenPrefTM's parameterized
  ripple/transit/find chain (branch-for-branch from the Lean if-chain, incl.
  the state-decrementing transit walk), zeroTestTM's W-parameterized scan,
  and Nat-truncating tape geometry (`p - m - 1` via saturating_sub;
  `i ≥ p - 2` as `i + 2 ≥ p`). Two independent implementations now agree on
  every control: exact step counts, head positions, state values, and tape
  cells across all 54 Lean control theorems (one-to-one with the cargo tests).
  Phase 2 (harden) done; next per standing order: goal review.
- **2026-12-17 (goal review)**: §9.18 — sorry inventory (5 in PvsNP.lean),
  critical-path map, and stale-doc correction (G4 core theorems discharged +
  audited; only SimpleTM-copy reconciliation and bridge import remain). Key
  findings: `Cook_Levin` Part 1 is `exact SAT_in_NP` (G3 on critical path),
  but Part 2 splits out as a standalone theorem provable now via G5 (bridge
  ready); option (ii) occurrence-indexed certificates would dissolve K6 and
  narrow K7 to evaluation-combining, pending an honesty-criterion audit.
  Standing order complete: coupling grind → Rust simulator → goal review.

## 9. G3.2 design investigation (2026-12-17)

### 9.1 Decoder leniency — correction to §2

Code-verified against `decodeFormulaCore` (`PvsNP.lean:4361`): the and/or case
decodes each child window with `decodeFormulaCore encF k` and **discards the
remainder** (`some (f, _)`, `:4387`). A child window is accepted as long as *a
parseable formula starts at its head* — trailing bits inside the declared window
are ignored. §2's phrasing "each child's encoding consumes exactly m cells"
overstates strictness. What *is* strict:

- **Top level**: `decodeFormula` requires full consumption (`rem.isEmpty`, `:4416`).
- **var**: the lenPref must be readable within the current stream (terminator
  present, `n ≤ rest.length` — else `readLenPref` returns none), and `n ≥ 1`
  (`decNat [] = none`, so a zero-length numeral is rejected).
- **not**: open-ended — the child's structural parse determines the extent; no
  window, no length check.
- **and/or**: child windows are exactly the declared m cells; length checks
  *inside* a child are relative to that window (`readLenPref` checks against the
  window remainder, since the child is decoded as an independent stream).

Footnote: `decodeFormulaCore`'s `budget` parameter never decreases at any
recursive call site (vestigial); recursion terminates on BitString structure
(suffix/take are strictly shorter), not on the budget.

Consequence for S3: the machine must replicate *window-relative* parsing, not
merely "count and compare totals". The §2 lockstep sketch (consumed == declared)
suffices only for top-level strictness; nested windows need per-read bound
checks against the active window end.

### 9.2 Exact-match requirement + a concrete divergence

`SAT_in_NP.simulates` is an iff over **all** `pairEncode` tapes: machine
acceptance must equal `{pairEncode w c : SAT_verify w c = true}` exactly. Two
wrong extremes, both with concrete counterexample tapes:

- **Unbounded structural parsing** (ignore lenPref values, just recurse on tags)
  accepts strictly more than the decoder — §2's argument stands.
- **Absolute window enforcement** (a lenPref read inside a child must stay
  within the *parent tape's* extent rather than the child window) also diverges:
  take an `and` tape whose child1 window contains a `var` node whose lenPref
  terminator lies *past* child1's declared length, inside child2's territory.
  The decoder rejects (`readLenUnary` exhausts `encF` → none); a machine that
  keeps reading into child2's cells finds the terminator there and accepts.

Hence S3 must track the **active window bound** during descent: every lenPref
read inside a window must find its terminator (and full numeral) within that
window, while the top-level check is consumption of exactly the w region.

### 9.3 Monotonicity → destructive marking is legal

The parse pass is monotonic: tag reads, lenPref counting, numeral skips, and
window jumps all advance rightward, and nothing re-reads consumed cells —
and/or resumption happens at the *declared* window end, not at the structural
parse end (trailing garbage inside a window is discarded by the decoder too).
Therefore the machine may overwrite consumed `false` cells (e.g. mark them
`true`) without losing information: this resolves the escape-symbol problem
(§5.2 option B) *locally*, by consumption order, with no alphabet extension.

Caveats: only rightward walks over consumed/discarded territory may mark;
approach phases that cross unconsumed input must not write; window jumps must
mark cells they jump over (they are discarded remainder — keeping the marked
region contiguous is what makes §9.4 navigation work).

### 9.4 Marking-based navigation pattern

With the marking discipline (§9.3), boundary detection needs no position
arithmetic while scratch stays pristine (blank = `false`):

- **Walking left** from any consumed position: cells behind are all marked
  `true`; the first `false` cell encountered is the boundary between the
  consumed region and pristine scratch/input (i.e. cell −1 on a negative-offset
  scratch layout).
- **Walking right to resume**: "first `false`" locates the first unconsumed
  cell *only when that cell's original bit is `false`*. If the resumption target
  holds an original `true` (tag bits do), pure marking cannot signal the
  boundary. Candidate fixes for G3.2b: pre-marking one cell ahead (marked region
  extends to current+1, with state-discipline bookkeeping), storing the return
  position on scratch (needs §9.5 machinery), or phase restructuring so excursions
  start/end at positions knowable from declared lengths alone.

This pattern works **only while scratch regions are pristine**: binary counter
bits written into scratch include `false`s that masquerade as boundaries. Before
mixing marked navigation with scratch counters, either keep counters in a
sentinel-framed region or commit to a §5.2 layout.

### 9.5 The shuttle-distance problem (RESOLVED by R1′ — see §9.9)

Incrementing a scratch counter per consumed cell requires the head to physically
visit the counter's LSB cell. `incTM` avoids the issue only because its head
starts *adjacent* to its counter (cell 0 next to the LSB at −1). During a parse
walk, the distance from the current position to a fixed negative-offset counter
grows unboundedly, and finite control cannot know it — so a naive "shuttle left,
increment, shuttle back" loop has no terminating condition. Candidate resolutions:

- **R1 — unary counting by marking**: the count is the *length of the marked
  run*; comparing two lengths = lockstep walking of two marked regions (the §2
  "lockstep" idea, but over unary runs navigated via §9.4). No binary arithmetic;
  costs O(m) per comparison instead of O(m·W).
- **R2 — pre-laid ruler**: write a unary ruler on scratch during setup (fixed
  distance from start); unresolved: tying input positions to ruler positions
  still needs distance knowledge.
- **R3 — §5.2 option D (header reuse)**: after S2 counts p, header cells are dead
  space at *known offsets from the separator*; shuttle distances become bounded
  by p (a known number). Likely the eventual answer — this couples G3.2 to G3.3.
- **R4 — two-pass verification**: verify lenPref values by re-walking the same
  region with lockstep marking instead of storing counters during the first pass.

**Resolution R1′ (landed in G3.2b)**: keep the *binary* counter but frame it with
a pristine sentinel cell and place its LSB exactly one step from the sentinel.
Every shuttle leg then ends at a *detectable* boundary instead of a computed
distance: leftward legs stop at the sentinel (`false`), rightward target search
stops at the first `false` (leftmost erased ruler cell = target+1), and the
return-from-ripple distance is the carry depth, which finite control tracks in
states. The count loop's termination is detected physically: when cell 0 reads
`false` (all ruler erased), a walk-right-until-`true` halts on the still-present
terminator. Cost O(m·W); overflow (m ≥ 2^W) diverts to reject. See §9.9.

### 9.6 Window-bound tracking and the frame stack

and/or resumption is always at the declared window end, and not-chains propagate
completion without creating a boundary — so per-level state is just (bound,
which-child-am-I). But a nested and/or parent must remember its pending declared
lengths across child parses: that is a **frame stack**. For instance-bounded
depth D the frames fit in finite control (prototype-acceptable); unbounded
nesting needs the §5.2 stack. Top-level strictness (head at w-end = 2p+1) needs
p as a number — same comparison machinery as §9.5.

### 9.7 Tape convention for parser controls

Standalone raw tapes have **no detectable end** (blank = `false` collides with
input zeros), so no machine can check "consumed exactly the input" on them.
Parser controls must therefore run on `pairEncode w c` tapes, where S2's header
count p gives the w region extent [p+1, 2p+1) — this also matches deployment
(`simulates` quantifies over `pairEncode`). The G3.2a walker milestone is
insensitive to tape ends (it halts on the first `true`, and bounded-run controls
cover the no-terminator case), so raw tapes remain fine there.

### 9.8 G3.2a milestone (landed)

`scanLenPrefTM`: terminator walker + marker — walks right from cell 0 over
`false` cells, marking each consumed zero `true`; halts-accepting on the first
original `true`. Validates: (a) halt position = index of first `true`;
(b) marking discipline (consumed region all-`true`, marking stops at the
terminator); (c) bounded-run behavior on terminator-less tapes. Four
native_decide controls. Counting/verification machinery (resolve §9.5 first) is
G3.2b; window-bounded tag dispatch after that.

### 9.9 G3.2b milestone (landed) — burn-down shuttle counter

`countLenPrefTM (W : ℕ)`: produces the binary value `m` of a lenPref field
`0^m 1` in a scratch counter, using only boundary detection (§9.5 R1′).
Geometry: lenPref zeros `[0..m)`, terminator at `m`; pristine sentinel at −1;
counter bits at −2..−(W+1) (LSB at −2, carry ripple leftward — mirror of
`incTM`). One cycle per zero: find target (walk right until first `false` =
target+1, step left), erase it, walk left to sentinel, mirror-ripple increment
(carry depth in states; overflow → reject), transit right the state-known
distance back. Termination: cell 0 reads `false` ⇒ exhaustion ⇒ walk right
until the still-present terminator ⇒ accept with counter = binary `m`.

Method note: the δ table was prototyped and traced in Python first (exact step
counts + a hand-checked m=3 cycle trace), then transcribed; all 10 controls
(m=0,1,2,3,5,7 accepts with counter-bit assertions, junk-untouched, overflow
reject at W=3 and W=1, no-terminator loop) passed on first Lean elaboration of
the corrected proof structure (`if h :` bindings so omega sees branch
conditions; `by omega` not `by decide` for open-term Fin bounds).

Contract caveat carried into G3.2c: the primitive assumes the region left of
the lenPref is fully marked (contiguous marked run down to the sentinel) — on
real `pairEncode` tapes that includes the S2-marked header and erased separator;
parser assembly must maintain the invariant (§9.3). Next: numeral skip /
decrement-walk using the counter, then window-bounded tag dispatch (§9.6 frame
stack stays prototype-bounded for now).

### 9.10 G3.2c investigation — blind-skip problem and assembly knots (2026-12-17)

**(a) S2 = `countLenPrefTM` on `pairEncode`.** The header is `0^p 1` with the
separator as terminator, so the landed counter machine *is* phase S2: pass 1
halts exactly at the separator, no burn-down cycle crosses it, and the post-state
is counter = p, head at `p+1` (w-start), header cells net-restored to `false`
(mark → erase round-trips), separator and `w ++ c` tail bit-for-bit intact.
Five controls on real `pairEncode` tapes landed (first §9.7-compliant ones);
trajectory identity with the standalone instances was Python-verified first —
the machine never reads past the separator, so step counts carry over exactly.

**(b) The blind-skip problem.** A var node is `000 ++ lenPref(encNat n)` and
the lenPref value *is* the numeral length, so after reading a var's lenPref the
parser must consume exactly m cells; S5 likewise needs "decrement-walk j cells
from c-start" (§5). With one head and a tape counter at fixed negative offsets,
per-cell decrement requires visiting the LSB, and every return path from the
numeral region crosses either unmarked arbitrary bits or a uniform `false` run
(erased ruler) with no stopping point — the return-distance wall of §9.5 again,
now in reverse. Escape hatches and their costs:

- **State-encoded countdown** (value in finite control): works for controls,
  but not viable for the fixed simulating TM over unbounded inputs — the state
  space grows with ~log₂(p), and M is fixed before the input is known.
- **Marking-based skip**: destroys the numeral bits S4/S5 must re-read; only
  viable if Res/strip entries copy the bits first — couples to §5.2 layout.
- **Algorithm restructuring** so no blind walk is ever needed (e.g., Res
  entries carrying enough data that S5 never looks up c-bits by walking) —
  open question, worth a design pass before any skip machine is built.

**(c) Two-counter lockstep knot.** S3's real validation need (§5: "verify
consumed == declared by decrementing both counters in lockstep") requires two
sentinel-framed counters. Sequential R1′ counts collide: after counting field A
(ruler erased), field B's leftward legs discover the erased-terminator boundary
instead of sentinel −1, and a re-mark pass restores the boundary but leaves
counter B's LSB no longer one step from any discoverable edge. Candidate fixes
to Python-prototype next session: re-mark pass + fixed-distance transits,
chained counters with gap sentinels, or field-order swap. Related constraint:
**negative cells cannot be preloaded in controls** (the initial window starts at
0, blank extends left) — machines must build counter state from unary tape
fields themselves, and controls can only exercise positive-cell behavior plus
machine-constructed counters.

**(d) Fixed-width scaling.** W = 3 rejects p ≥ 8 (overflow control). §5.1 wants
~log₂(p)+2 counter cells, but the simulating TM is fixed before the input is
known. Candidates: multi-word counters, or a machine family indexed by size if
the `simulates` quantification permits — check what `SAT_in_NP.simulates`
actually ranges over before committing.

**Next**: G3.2d = Python-prototype of the two-counter lockstep validator (§9.10c)
or the skip restructuring pass (§9.10b), depending on which unblocks S3 assembly
first; window-bounded tag dispatch after that.

### 9.11 Skip-restructuring design pass (G3.2d, 2026-12-17)

User-directed choice: attack §9.10b before the lockstep validator. Result of the
pass: the blind-walk problem is mapped rigorously — it is not one knot but a
family, with proven sub-mechanisms and an inventoried failure set. No machine
was landed; the deliverable is the design-space map below.

**Scope facts (code-verified this session):**

- `simulates : ∃ M : SimpleTM, ∀ w c` (`PvsNP.lean:703`) — ONE fixed TM for all
  inputs. Any state encoding that scales with input size (countdown values,
  carried numerals) is dead on arrival for the assembly, regardless of how
  convenient it is for controls.
- `SAT_verify` (`PvsNP.lean:4449`): var `n ↦ c[findFirstIdx n (varsIn f)]`;
  `varsIn` is preorder and NOT deduplicated; the certificate is indexed by
  first-occurrence position. The machine therefore reads only the contiguous
  prefix `c[0..D)`, D = number of distinct numerals ≤ k ≤ p/4 (§5.1).
- Numerals need NO Nat decoding anywhere machine-side: dedup is string equality
  (§6 bit-carrying compares); `encNat` arithmetic never appears in the machine.
  This kills a whole class of feared machinery (binary adders for decode).
- Var node = `000 ++ lenPref(encNat n)`; the lenPref value IS the numeral
  length, so parse must consume exactly k cells per var (numeral skip), and S5
  needs `c[j]` addressing. **These are the same primitive**: "walk/consume
  exactly n cells over arbitrary data, n available only as a binary tape
  counter at fixed negative offsets."

**Impossibility core.** A per-step stopping event over arbitrary data needs one
of three resources, and each is unavailable:

1. *Tape cells on the path* — arbitrary bits carry no intrinsic boundary;
   marking creates per-cell events but marks do not say when to stop.
2. *Counter visits* — decrement/increment requires an LSB visit per cell; every
   return path from deep in c (or unconsumed w) crosses unnormalized data with
   no discoverable boundary. Leftward legs over destructively-marked regions
   ARE navigable (§9.4, N1 below); rightward legs into arbitrary territory are
   not.
3. *Finite state* — forbidden by the fixed-TM quantification for input-scaled
   values.

**Corollary (erasure-is-counting).** R1′ counting cannot preserve its ruler:
target discovery requires a uniform processed/unprocessed contrast, and
processing flips cells; a non-mutating cycle is physically indistinguishable
from the next, so no terminating count exists without mutation. After counting,
only the binary remains at fixed negative offsets — the unary clock is destroyed
by construction, not by accident. Any architecture retaining per-element
addressing inherits the wall.

**Navigability results that DID fall out (reusable fragments):**

- **N1**: from any position in destructively-marked consumed w, a leftward walk
  finds separator (TRUE) then the header FALSE boundary with fixed offset to
  the write frontier — excursions parse→scratch are navigable without distance
  knowledge.
- **N2**: a scratch ruler can be laid during parse at one mark per event via
  N1 + TRUE-run frontier discovery, with NO countdown: D-length structures grow
  incrementally and never need D known in advance. (This is §3's "strip position
  = occurrence index" made navigable.)
- **N3**: right-to-left processing chains via "walk left until first false" when
  processed cells are uniform and distinct from unprocessed ones.
- **N4**: normalize-on-read makes the visited prefix of c uniformly TRUE,
  enabling leftward excursions from depth in c — for the first excursion only;
  chaining is blocked by unread-cell arbitrariness (K2).

**Knot inventory** (every candidate architecture dies on at least one):

- **K1 exhaustion detection**: a Bool tape cannot simultaneously support
  moving-front discovery and exhaustion-boundary discovery over the same run —
  consumed/unprocessed contrast collides with run/end contrast at the far edge.
  Exhaustion without counting requires a sentinel distinguishable from both
  countdown cells and boundary cells; no arrangement found.
- **K2 c-region chaining**: a monotone rightward sweep chains by stepping (no
  frontier discovery needed), but any excursion that stores data behind the
  front and must return forward re-introduces blind walks.
- **K3 storage-vs-uniformity**: storing fetched bits into countdown/ruler cells
  destroys the uniformity front discovery depends on; separate storage revives
  K2's return problem.
- **K4 input-dependent transits**: fixed-distance returns of length D (or k)
  need the distance in state ✗ fixed TM.

**Candidate architectures:**

- **R-A single-pass evaluation** (merge S3/S4/S5 into one preorder parse;
  destructive w marking; value stack on scratch): eliminates the S5 re-walk
  phase entirely and is a prerequisite for N1–N3. Does not by itself solve skip
  or addressing — var numeral consumption still happens during parse.
- **R-B header ruler + monotone fetch sweep**: ruler laid via N2 during parse;
  post-parse, one sweep consumes the ruler as a physical countdown while reading
  `c[0..D)` monotonically. Blocked on K1 (exhaustion), K3 (bit storage), K2
  (chaining vs storage). Most promising direction; K1/K3 must be resolved as a
  pair (candidate: two-region header layout with sentinel gap + deferred
  bit-write pass — unproven, needs its own design session).
- **R-C skip folded into compare traversal**: first-occurrence compares already
  visit numeral cells physically, so the skip could ride along for free. Blocked
  on carrying numeral bits across strip visits (state ✗ K4) or navigating back
  to numeral cells per entry pass (✗ K2).

**Recommended next prototype**: a standalone N2 machine — parse stub over a
`pairEncode` tape that lays one header mark per simulated first-occurrence event
via leftward excursions. It is the load-bearing new mechanism, and its
navigability claims are control-testable today on deployment geometry (§9.7).
If N2 machines cleanly, attack K1/K3 resolution as a paired design problem
before building any sweep; the lockstep validator (§9.10c) remains queued
behind that decision.

### 9.12 N2 ruler-laying machine `layRulerTM` (G3.2e, 2026-12-17)

The recommended prototype landed: 6 states, no width parameter, 6 native_decide
controls green on first elaboration (Python-prototype-first method — the first
δ draft had a pass-through bug in qLeftWalk that erased cells instead of
preserving them; caught in the prototype before Lean).

**Design insight that made it work**: the event walk visits every w cell and
consumes each `false` event cell by writing `true`, so the *visited* region is
a uniform TRUE sea by construction — both excursion legs (out to the header,
back to the next event) are navigable by boundary discovery with no distance
knowledge. Peek-before-consume (qPeek reads x+1 before touching x) gives a
clean halting condition: an adjacent-false pair anywhere = sentinel → accept
untouched.

**Cycle structure**: qEnter walks header `false`s, steps into w at the
separator; qScan walks right, `false` cell = event → peek; qPeek: `false` at
x+1 → sentinel/accept, `true` → step back; qBackL consumes x (write `true`);
qLeftWalk crosses the TRUE sea → separator → header write frontier (first
`false`), lays a mark, turns right, resumes. Post-state: ruler = m marks at
`p-m .. p-1` (m = # of `false` cells in w), w region normalized all-`true`,
separator/c/sentinel untouched. Controls pin step counts (p=3→30, p=5→54,
p=0→6, no-events→15, p=6 edges→45, p=7→68), ruler positions, and tail
integrity.

**Contract restrictions** (mechanism prototype — recorded honestly): events are
original `false` cells of w with no two adjacent; c is an all-`true` prefix
followed by the sentinel pair. What this does NOT yet validate:

- **K5 (new knot): marker survival under structural parse.** Real parse marks
  consumed cells destructively and detects events *structurally* (tag position),
  not by scanning for `false` cells; an excursion per structural event must
  return to the exact resume point, which the TRUE-sea chaining does not
  provide (return-walk lands at the first `false`, skipping unmarked `true`
  cells that structural parse cannot skip). Candidate directions: re-anchor via
  separator + structural replay from w-start per excursion (O(p) per event —
  within §4 budget but unproven), or a marking discipline that preserves
  structural positions. Open.
- **General termination**: the sentinel pair is a control-tape crutch; the
  assembled machine needs an end-of-w signal that does not depend on tape
  construction (related to K1 exhaustion).
- **Dedup/strip integration**: one mark per *event* here; real S4 needs one
  mark per *distinct numeral* (dedup via §6 compares before marking) — the
  compare machinery's own navigation is untouched by this milestone.

**Next**: K5 design pass (how structural parse and excursion-laying compose),
then K1/K3 paired resolution for the fetch sweep (§9.11). The lockstep
validator (§9.10c) stays queued behind that decision.

### 9.13 K5 RESOLVED — post-parse laying composition (G3.2e controls, 2026-12-17)

K5 asked how structural parse and excursion-laying compose, given that
TRUE-sea chaining returns to "first `false`" while structural parse must resume
at exact cells. The resolution dissolves the question: **parse never lays marks
via excursions at all.** Instead:

1. **Parse-side discipline** (R-A single-pass): consumed cells are marked
   destructively `true`, *except* each var-tag-start cell, which parse rewrites
   to a FALSE **marker** after reading the tag bit (legal — the bit is already
   consumed). After the strict check halts with head at c-start (2p+1), parse
   writes the halting sentinel via a fixed-distance breadcrumb: step left
   twice, write FALSE-FALSE at `[2p-1..2p]`, step right twice. No position
   knowledge needed — the breadcrumb is 5 steps from where the strict check
   already leaves the head.
2. **The laying phase IS `layRulerTM`** run on the post-parse tape: TRUE sea
   with isolated FALSE markers → its validated chaining consumes each marker,
   lays one ruler mark at `p-m..p-1`, and halts at the sentinel pair. δ
   unchanged — FALSE events now come from parse discipline instead of original
   data.

**Geometry proofs** (encoding-level, no machine assumptions): a var node is ≥ 6
cells (tag 3 + lenPref ≥ 2 + numeral ≥ 1), so tag starts sit at cells ≤ 2p-5;
markers are therefore ≥ 6 apart and the sentinel (at 2p-1..2p) is separated
from the nearest possible marker by ≥ 3 TRUE cells. The p=1 separator-collision
edge is moot: no well-formed formula is that short, and parse rejects malformed
w before the breadcrumb ever runs. Post-lay invariants: ruler = m marks at
`p-m..p-1`, w region all-TRUE except the untouched sentinel pair, c intact.

**Region disjointness** (assembly sketch): counter bits live at negative cells
(S2's sentinel framing), the ruler grows in the header `[p-m..p-1]`, markers and
sea occupy w, c is untouched until the fetch phase — no phase interferes with
another's storage. Pipeline order: S2 count → parse (+ strict check) →
breadcrumb → laying → [K6/fetch].

**Controls**: 5 native_decide controls on `postParseTape` geometry green on
first elaboration — two markers at min-var-node spacing (p=12, 51 steps), single
marker (p=8, 23), no markers (p=6, 13), marker at the LAST legal tag-start cell
2p-5 (p=6, 19 — closest legal sentinel approach), interior marker (p=12, 39).
An earlier invalid test case (marker at w-pos 3 for p=6) violated the ≤ 2p-5
bound and misbehaved as predicted — the geometry proof is load-bearing, and the
controls now pin it.

**K6 (new knot): dedup/Res integration.** The ruler counts var *occurrences*
(one marker per tag start), but SAT_verify's semantics need `c[first-occurrence
index]`: distinct count D for the fetch range, and a numeral→index mapping (Res)
for evaluation. Parse marks numeral cells destructively, so dedup cannot happen
post-hoc from w; doing it during parse needs the §6 compare machinery navigated
against a growing strip (its own storage/navigation problem). Candidates:
(i) dedup during laying via strip compares on scratch (strip layout undecided —
§5.2); (ii) occurrence-count ruler + per-occurrence fetch with first-occurrence
indexing deferred to evaluation (requires random access back into fetched bits —
K3 again); (iii) two-pass parse (first pass records numerals to a strip, second
pass dedups). Open — this is the next design problem after K1/K3.

**Next**: K1/K3 paired resolution for the fetch sweep (ruler consumption as
countdown + bit storage), then K6. The lockstep validator (§9.10c) remains
queued behind that decision.

### 9.14 K1 RESOLVED + fetch-sweep negative result (G3.2f, 2026-12-17)

The K1/K3 paired-resolution pass split cleanly: **K1 (exhaustion detection) is
resolved and landed** as `consumeRulerTM`; **K3 (bit storage) and per-index c
access are proved blocked** for the R-B sweep as specified. The resolution
forced a ruler-geometry change; the negative result forces an architecture
decision (§9.14c).

#### 9.14a K1 resolution — erase-and-peek chaining on gap-augmented geometry

The exhaustion problem (§9.11) was: a sweep consuming one ruler mark per fetch
cycle must detect "no marks remain" without position knowledge, and long
discovery walks overshoot into negative cells at exhaustion. Resolution:
**never take a long walk.** Consumption is an erase-and-peek chain — at mark
cell u: erase (write FALSE), step left, read u-1: TRUE → next mark, continue;
FALSE → exhaustion, accept. O(1) work per mark, purely local signal.

The chain needs a start position and a uniform FALSE region to its left, which
forces **gap-augmented ruler geometry**: marks at `p-m-1..p-2`, FALSE gap at
`p-1`, separator at `p`. On layRulerTM's contiguous ruler (marks at
`p-m..p-1`) no discipline works from cell 0: left-to-right chaining peeks into
the separator (TRUE) and eats it; right-to-left chaining cannot find its start
because marks + separator + sea merge into one TRUE run with no discoverable
right end. With the gap, the approach is a single rightward walk recognizing
the gap as the **unique length-1 false run** (unwritten header and mark runs
are uniform; sentinel is length 2): finite-memory pattern states — qC reading
TRUE confirms the gap (T-F-T), qC reading FALSE means false-run ≥ 2 after a
true run = sentinel → m = 0, accept untouched. Two leftward transit steps land
on the rightmost mark; chain consumption follows.

**Landed**: `consumeRulerTM`, 6 states, 5 native_decide controls green on
first elaboration (p=8/m=1, p=8/m=3, p=6/m=0 sentinel-reject, p=12/m=2, empty-c
edge). Exact step counts from the Python prototype: m ≥ 1 → `p + m + 3`, head
ends at `p-m-1`; m = 0 → `2p + 1`, head at `2p+1`. The first δ draft erased the
separator on gap confirmation (pass-through bug) — caught by the prototype,
second consecutive session where prototyping caught a write-value error before
Lean.

#### 9.14b Negative results — the information-flow wall

Every construction for the remaining sweep/dedup requirements reduces to one of
two forbidden primitives: **blind walks over arbitrary data** (input-dependent
distance with no discoverable boundary) or **state storage of unbounded values**
(fixed TM, `∃ M ∀ w c`). Enumerated:

- **NR1 — per-index fetch access (K2/K4).** A sweep cycle that consumes mark j
  and fetches `c[j]` needs the head at c-start + j. Reaching c-start is
  navigable (disciplined crossing of gap/sentinel, fixed distances), but the
  j-step leg from c[0] to c[j] has no boundary signal — c bits are arbitrary,
  normalize-on-read only helps behind the head. Counting j requires unbounded
  state. Blocked.
- **NR2 — monotone fetch cannot store (K3, universal form).** A chained walk
  through `c[0..t)` can read bits but not persist them: writes ahead corrupt
  unread data, writes behind are NR1 round-trips, state holds one bit. The
  exhaustion count t = D also needs a co-located countdown — impossible because
  the fetch path is occupied by input data (marks cannot be laid inside c).
- **NR3 — dedup compare shuttling (K6).** Comparing numeral n against a strip
  entry requires alternating visits to two arbitrary-data regions at
  input-dependent distance: per-bit shuttle = NR1; carrying the numeral in
  state = unbounded. The universal form of K3 is the **preservation-vs-
  uniformity dilemma**: preserving numerals for comparison breaks discovery
  walks (holes are arbitrary); normalizing them destroys the values. Escape
  encoding cannot fit in-place (delimiter-free content of equal length =
  identity); diagonal copies collide across occurrences. Blocked.
- **NR4 — corollary.** Any architecture in the ruler/marker family must deliver
  bit values to evaluation without per-index access (NR1), persistent storage
  during a monotone walk (NR2), or distant-region compare (NR3). Bits must be
  consumed immediately by a walk that also has tree context — but tree context
  post-parse is destroyed and pre-parse the bits are not yet fetchable (D
  unknown until dedup completes). The ordering conflict is real, not an
  artifact of the strip-based dedup design.

No free lunch via abstract existence either: `simulates` pins M to the fixed
polynomial bound `verifyTime.eval` (PvsNP.lean:703), so "some machine decides
it" reproduces the construction requirement — poly-time decidability of
SAT_verify *is* the content being proved.

#### 9.14c Revised direction — diagonal scratch and K7

The one navigable way to create persistent structure during a walk is
**fixed-offset local writes**: at frontier cell x, write to cell x−Δ for
machine-constant Δ (transit = Δ states, cf. incTM carry pattern). This admits
a **diagonal scratch band**: as parse consumes w cell x, it writes one derived
bit into consumed sea at x−Δ — a band growing behind the parse frontier,
navigable by chaining, never colliding with unread data (targets are always
behind the head). One record cell per consumed cell; open questions: fitting
node-type records (6 types need ≥ 3 bits), dedup state, and the bit-delivery
problem into a band-based evaluator.

**K7 (new knot): bit delivery to evaluation.** Given NR1–NR4, how does a
var occurrence's certificate bit reach the evaluating walk? Candidates:
(i) diagonal-band records + a second structure walk that reads bits from band
cells at fixed offset (band layout must survive laying/consumption phases);
(ii) streaming evaluation fused into parse with speculative fetch and deferred
correction (no known correction mechanism — dedup ordering blocks it);
(iii) abandon in-tape evaluation for a reduction to a different obligation
(no known polynomial-bound reduction exists). K7 is the central open problem;
K6 folds into it (dedup state also needs band-resident storage).

#### 9.14d Assembly work items

1. **layRulerTM gap variant**: leftward excursion skips the first header false
   after the separator (one added state: "ignore first header cell"), so marks
   land at `p-m-1..p-2` with gap preserved; subsequent frontier discovery works
   unchanged (skip-gap discipline applies per excursion). Re-control needed.
2. **Pipeline update**: S2 count → parse (+ strict check) → breadcrumb →
   laying (gap variant) → consumption (`consumeRulerTM`) → [K7 architecture].
3. **Budget re-check (§4)**: consumeRulerTM adds O(p + m) steps; the diagonal-
   band evaluator's cost model is not yet written — verifyTime must absorb it.

### 9.15 K7 design pass — diagonal band half-solved; coupling is the wall (2026-12-17)

User's mental model of the diagonal idea: *"escaping thru the corner then peek
in every direction."* Mapped onto primitives: **corner** = a region boundary
crossed with finite-state discipline (separator crossing, sentinel crossing,
gap detection); **peek** = local pattern recognition at junction-adjacent
cells (consumeRulerTM's T-F-T). Both are real and load-bearing. The pass below
validates the diagonal band on both ends, reduces K7 to a single remaining
blocker, and states that blocker as a trilemma.

#### 9.15a Diagonal band: storage works, reading works

- **Storage (band writer)**: a walk at cell x carries one bit in state (1 bit
  — finite ✓), transits Δ left (Δ states, machine constant ✓), writes to
  current−Δ, transits back. Targets are always *behind* the head, so they
  never collide with unread data; deposition is navigable because the offset
  is from the head's position, not an absolute anchor. (Machine not yet
  landed — queued as the next concrete step if the diagonal line continues.)
- **Reading**: band cells hold b_j at position (c-start + j) − Δ — computable
  from c-start (discoverable) plus a constant. A chained walk starting at
  c-start−Δ reads b_0..b_{L−1} in order, one cell per step. **Bits are
  chain-readable in index order.** For j ≥ Δ the band overlaps already-read
  then-dead c cells — safe (overwritten only after being read).

So the diagonal idea is half-solved: persistent bit storage at computable
positions plus sequential reading both work with proven primitives. What they
do not do is couple bits to tree structure — that is K7 proper.

#### 9.15b The trilemma

The evaluator requires three properties simultaneously; SimpleTM geometry
permits only two:

1. **Structure survival** — tree context must exist when bits are needed.
2. **Navigability** — walks must terminate on discoverable boundaries, which
   requires uniform regions (TRUE sea), which requires destructive marking.
3. **Comparability** — dedup requires comparing numerals against a strip of
   earlier numerals.

Pick any two and the third dies: {1,2} → marking destroys numerals, so dedup
has nothing to compare (post-hoc) — K6 as originally posed. {1,3} → preserved
numerals are arbitrary-bit holes; discovery walks stop at them randomly, and
comparing hole-to-hole requires shuttling at input-dependent distance (NR3).
{2,3} → normalized/marked w is navigable and comparable only if comparison
shuttles — which NR1/NR3 forbid. The ordering conflict is the same trilemma
in temporal form: dedup → D → fetch → bits; structure dies at the end of the
dedup pass; no walk survives to use both.

#### 9.15c Coupling variants tried and failed

- **Compile-to-bytecode during parse**: writing resolved operands at fixed
  offsets from *future* fetch positions requires being at those positions
  while reading structure — distant fixed-offset writes from a moving source
  are NR1 (only head-relative offsets work).
- **Readiness-order evaluation** (evaluate as bits arrive in index order):
  the bit walk has no tree context; structure is unbounded in state.
- **Fetch walk reads record band while crossing w-zone**: parse could deposit
  one record cell per consumed cell at x−Δ (same deposition primitive), but
  carrying the tree in state to couple records with bits is unbounded.
- **Preservation + reverse-parse compare**: leftward chained walking through
  preserved structure is navigable (structural dispatch works in reverse),
  but comparing each earlier numeral against the current one still requires
  simultaneous access to both strings — shuttling (NR3).
- **Negative-zone universal scratch**: reachable via normalized-header
  leftward walks, but deposition there mid-parse needs exact resume — see
  T1/T2 below.
- **Moving value stack** (stack cells re-laid at fixed offset from head each
  step): shifting the stack as the head advances is a per-cell shuttle of
  depth-many cells; budget would allow it (O(p²)) but navigation does not —
  the head cannot be at old and new stack positions simultaneously.

#### 9.15d Newly flagged: fused-parse resume (T1/T2)

- **T1**: mid-parse excursions require exact resume; TRUE-sea chaining gives
  only marker-landing; markers-in-w and uniform sea are mutually exclusive
  with full structural coverage (and/or/tt/ff tag starts carry no marker, so
  "walk right until first false" stops at arbitrary unread cells). K5's
  no-mid-parse-excursion discipline was therefore *forced*, not chosen.
- **T2**: countLenPrefTM's return navigation was validated on header-edge
  geometry (G3.2c), where walk-right-to-terminator lands exactly at w-start.
  For mid-w lenPref reads inside a fused parse, the landing point is not the
  resume point. Must be checked against §5/§9.6 before any parse-fusion
  assembly — this is a navigation gap that exists independently of K7.

#### 9.15e Options

- **(A) Keep grinding coupling.** Remaining unexplored ideas are thin: every
  construction reduces to cross-zone deposition (NR1) or the trilemma. The
  band-writer machine could still land as a validated fragment.
- **(B) Bank and harden.** Rust reference simulator + property tests over the
  δ tables (controls pin specific instances only); prototype-caught bugs are
  now 2-for-2, so infrastructure value is real. Does not advance the sorry.
- **(C) Obligation-level review.** Check what Cook_Levin actually consumes
  from `simulates` and whether the repair plan has a sanctioned fallback
  (weaker bound, restructured theorem) if the constructive evaluator is
  infeasible in this model. Cheap (doc/code reading); could reframe everything.

Lean: (C) first — it is cheap and decides whether (A) is worth more swings;
(B) is the right banking move either way.

#### 9.15f The grid image — braids, the single-position principle, and one lever

User's follow-up image: head movement as a grid tour `A1, B2, A2, B1` — an
*interleaved* visit of two tracks. On a 1D tape that order requires
`pos(A1) < pos(B2) < pos(A2) < pos(B1)`: track B stored reversed and physically
interleaved with track A — a **braid**. Analysis:

- **Braids can only be created by walks that deposit both operands adjacently
  at write time.** Reading operand X next to operand Y requires the head to
  read Y while writing X — possible iff Y is *local* (under the head or at a
  head-relative constant offset).
- **The diagonal band is exactly such a braid** — and this is why storage and
  reading worked (§9.15a): the copied operand `c[j]` is under the head at
  write time, the target is head-relative. Grid motion is realizable precisely
  when one operand is local.
- **Single-position principle** (crisp form of the wall): a SimpleTM step reads
  exactly one cell. Every pairing of two positions decomposes into legs plus
  local work; legs between input-determined positions are input-scaled with no
  discoverable interior, and pre-interleaved layouts require simultaneous reads
  of both operands. All three required pairings — dedup (numeral ↔ strip),
  fetch countdown (c[j] ↔ mark j), evaluation (bit ↔ occurrence node) — have
  exactly one local operand: deposition works, comparison/consumption does not.
- **Clarification on certificate indexing**: `complete` builds
  `c := map (fun n => a n) (varsIn f)` — occurrence-indexed, length k, and
  `SAT_verify` reads at *first-occurrence positions* `{findFirstIdx n vs}`, a
  subset of `[0..k)` that need not be a contiguous prefix (e.g. occurrences
  [A,B,A,C] reads c[0], c[1], c[3]). The earlier "reads only c[0..D)" framing
  was an upper-bound simplification; over-fetching all k bits covers the read
  set, and the ruler already counts k.
- **One real lever surfaced**: the certificate format is ours to choose (the
  Verifier is an existential structure). A *self-delimiting* certificate —
  e.g. escaped assignment bits (each bit b → pair (b, ¬b), so `TT` never occurs
  in content) plus a `TT` terminator — gives the fetch walk a discoverable end
  signal and removes the need for any countdown during fetching. Scope is
  honest: it fixes fetch exhaustion only; dedup (K6) and coupling (K7) are
  untouched, and the change ripples through `SAT_verify`, the completeness
  witness, soundness, and `certBound` (needs +1 slack).

Conclusion unchanged: the grid image sharpens the trilemma into a step-level
principle but does not dissolve it. The band remains the one navigable braid;
everything it cannot compare remains walled.

#### 9.15g Operation vs medium — the valuation analogy and the locality filter

User's question: *"Is the interleaving itself the operation, or is the
relationship between the two tracks the operation?"* Answer in three levels:

1. **Semantic level (the operation)**: the relationship — equality, pairing,
   relative displacement. What the proof demands.
2. **Physical level (the medium)**: interleaving — the trajectory/layout that
   would give a device access to the relationship.
3. **Step level (the constraint)**: one cell read per step — which decides
   when interleaving is realizable, namely only under locality.

The relationship is accessible only through interleaving; interleaving is
realizable only under locality; hence relationships with non-local operands are
inaccessible. **The relationship is the operation; interleaving is its only
physical form.** Every landed primitive obeys this: consumeRulerTM's gap
detection, layRulerTM's boundary discovery, and the band's deposition all
compute relationships exclusively between *local* cells.

**Valuation analogy** (`v_p(a/b) = v_p(a) − v_p(b)`): a cross-track
relationship decomposed into two independent local computations combined
semantically. What transfers to SimpleTM: (1) local invariant computation
while bits are under the head — real; (2) deposition at head-relative offsets
(the band) — real. What breaks: **the combination step.** Valuations combine
because results are small numbers that fit in state; string equality would
require a *perfect* invariant — injective on unbounded-length numerals — which
cannot fit fixed-width state (pigeonhole: any fixed W-bit hash has colliding
numeral pairs, and those are valid instances; the adversary picks the
collision). Tape-stored hashes (unbounded width) still require cross-track
comparison of the invariant blocks — same wall, new clothing. **The wall is
representation-invariant: no encoding into small local quantities dissolves
it, because comparing those quantities is itself a cross-track operation.**

**Navigation resonance** (cf. the three_observers station, Archimedean vs
p-adic): the tape rewards *relational* navigation — head-relative offsets,
the band's form — and punishes *absolute* addressing (NR1: walking to
input-scaled coordinate j from an arbitrary origin). "How does position change
relative to another track" is exactly the question-form a one-position-per-step
device can answer, provided the tracks are physically interleaved at write
time. Reachability ≠ addressability: the machine reaches cells only through
trajectories; it cannot teleport to coordinates.

**Standing design rule — the locality filter.** Every proposed mechanism must
name which operand is local at each write/compare step. If neither operand of
a required pairing is local, reject the mechanism before prototyping. This
filter kills bytecode compilation, readiness-order evaluation, moving value
stacks, and perfect-hash dedup in one line each — and it is cheap enough to
apply to any future image before spending a session on it.

### 9.16 The relocation question — answer-embedding loopholes and encoding honesty (G3.3 prep, 2026-12-17)

User's challenge: *"Does interleaving eliminate the cost of comparing two
tracks, or does it relocate that cost into the construction of the interleaved
representation?"*

**Answer: it relocates.** Two branches:

- **Branch 1 (the TM builds the braid)**: §9.15f already showed braid
  construction requires reading both operands at write time — the pairing cost
  moves into construction, unsolved. Same non-local problem, new location.
- **Branch 2 (the encoding builds the braid/answer)**: the Lean-side encoder
  is free and unbounded — relocation formally succeeds, but it **trivializes
  `simulates`**. Verified in code: `pairEncode` appears *only* in three
  `simulates` obligations (SAT_in_NP :5133; the trivial-verifier G4-bridge
  :743; InNP_union G1-composition :783) — all currently `sorry`, and no proved
  statement pins its definition. An answer-embedding redefinition (placing
  `SAT_verify w c` at a discoverable cell) plus a one-state reader discharges
  SAT_in_NP's `simulates` for any classically poly-time-decidable `verify` —
  and SAT_verify *is* classically poly-time computable, so this is not
  hypothetical. It restores the pre-repair trivialization ("without it every
  problem was in NP" — the `Verifier.simulates` docstring's own words) through
  the back door of the encoding definition.

**Honesty criterion: local derivability.** Every tape cell equals a positional
constant or exactly one input bit at an offset fixed by position and lengths;
no cell depends on global computation over the inputs. Cheater argument:
answer-embedding cannot satisfy an analogous property — fix `w`, vary `c`
across inputs with different answers; any fixed offset reads a constant bit
while the answer flips.

**Tier-1 landed (G3Evaluator.lean, elaboration green):**

- `validTable_head_bound`: `|head_t| ≤ t` in any valid computation table —
  *reachability costs steps*; the formal core of "legs consume budget"
  (generalizes the tableau-specific bound at PvsNP.lean:2276).
- `pairEncode_local_ctrl`: instance control pinning the cell decomposition
  (header/separator/w/c regions + length) — catches accidental redefinitions.
- Already in PvsNP.lean: `Config.tapeAt_step` (the single-position principle
  as a theorem: only the old head position changes per step) and
  `Config.step_head` (±1 movement).

**Tier-1b landed**: universal `pairEncode_local` proved green (0 errors, 0
warnings). The earlier stall was blind scripting against a live goal state;
iterating against error-reported residuals closed it in three cycles. The
working proof: region case-splits with *explicit* if-reduction hypotheses
(`hmlt`/`hnm` — simp cannot derive them from inequalities alone), witness-form
offset split (`i − |w| = m + 1` via an omega-proved anonymous constructor),
and self-proved cons/append indexing helpers (`hz`, `hs`, `happ`) so no
toolchain lemma names are guessed. One linter lesson recorded: Lean's
"`try` can be removed" means *replace `try t` with `t`*, not delete the line —
the w-region case initially regressed when the whole tactic was dropped.

**Tier-2 (research-grade, not this session)**: the uniform lower bound — no
fixed SimpleTM decides string equality at unbounded distance within poly
steps (adversary/diagonalization argument). This would upgrade the wall from
"every construction we tried fails" to a theorem, and is the right place to
cash out the user's `L_r(h_t)` neighborhood formalization at scale.

**The streaming-equality caveat, accounted for explicitly.** The qualification
that fixed-width fingerprints are ruled out but "multiple passes, external
storage, and specially structured inputs change the computational model" is
correct — and none of the three changes the step-level principle:

- *Multiple passes*: each pass still reads one cell per step (`tapeAt_step`);
  pairing requires co-visitation of both operands' cells. Passes amortize
  work; they cannot manufacture simultaneous access.
- *External storage*: in this model that is the tape itself — §9.15g already
  accounted for tape-stored hashes (comparing stored invariants is itself a
  cross-track operation).
- *Specially structured inputs*: structure on *derived* data is ours to
  control (bands, rulers) but must be built locally — the filter applies;
  structure on *input* data is not promised (pairEncode blocks are sequential,
  uninterleaved), and the blank-collision argument in SAT_verify's docstring
  (:4433) shows the repo already reasons about what machines can distinguish
  from tape functions. Local derivability is the systematic version of that
  instinct.

**Scope note**: all G3 wall analysis (§9.14b, §9.15) was done against honest
block-concatenation encodings — those negative results stand as-is. The
honesty formalization adds the guard that prevents "solving" G3 by cheating,
and it is a precondition for any P-vs-NP claim resting on this formalization:
the representation must not contain the computation it is supposed to verify.

### 9.17 Band-write fragment — deposition validated, combination still walled (2026-12-17)

The coupling-grind phase landed its last queued concrete artifact: **`bandWriteTM`**
(G3Evaluator.lean), the storage side of the diagonal-band idea (§9.15a's queued
"machine not yet landed"). 12 states, Δ=3 fixed, 3 controls green on first
elaboration (Python prototype first — step counts and tape assertions exact).

**The machine.** A walk over the c region that reads each bit at its source
cell x and deposits it at x−Δ: qRead branches on the bit into L_T/L_F transit
chains (the bit rides in the state alphabet), W overwrites the target, R transit
returns to the next source cell. 7 steps per bit; budget T = 2p+1+(2Δ+1)·L.

**Controls.** All-true contract (sea flips at cells 6..8 prove W writes the
carried bit), mixed c=[T,F,T,F,T] (four flips — 6:F→T, 8:F→T, 9:T→F, 10:F→T —
catch bit-loss bugs in transit that all-true cannot), and L=3 boundary (targets
entirely inside the sea zone). Exact-T execution throughout: halting discipline
requires an end-of-c signal, which requires the certificate-format decision
(§9.15f self-delimiting lever) — a false stopper is indistinguishable from
false data bits while qRead must cycle on both. The `accept` field is vestigial
for this fragment; halting lands at assembly.

**Locality-filter audit.** Every write head-relative (W at x−Δ after exactly Δ
left steps from the read position); transit states pass through writing the read
value back, so the single-position principle holds by construction. The fragment
is filter-compliant — and it is the *only* filter-compliant shape for pairing:
§9.15f's braid analysis says braids are creatable exactly by walks depositing
both operands adjacently at write time, which is what W does.

**Final coupling pass under the filter (the grind verdict).** Two instantiations
of the deposition primitive remain unlanded but filter-compliant as fragments:
structure-record deposition during parse (same shape, record content instead of
c bits) and band-readback (chain-walk the deposited cells). The *combination* —
structure records + fetched bits at one navigable position — dies under the
filter on both candidate shapes: a merging walk must carry the numeral↔rank
correspondence in state (unbounded ✗), or traverse both zones writing merged
records whose pairing operand is non-local at write time (✗). The §9.15c
trilemma is unchanged. **Coupling grind verdict: exhausted at the fragment
level.** Deposition validated on both sides independently; combination has no
filter-surviving candidate. Per the standing order, next phase: Rust simulator
(harden), then goal review.

### 9.18 Goal review — sorry inventory and critical-path map (2026-12-17)

The standing order's third phase: enumerate what remains, what consumes it,
and where the sanctioned paths are. Code-verified against PvsNP.lean at HEAD.

#### 9.18a Sorry inventory (5 in PvsNP.lean — re-derived 2026-12-21 post-migration)

| Line | Goal | Blocker | Cook-Levin critical path? |
|------|------|---------|---------------------------|
| :232 | `PolyTimeReducible.trans` | mathlib `proof_wanted` (`TM2ComputableInPolyTime.comp`) | no — pre-existing, upstream-blocked |
| :755 | `P_subset_NP.simulates` | FinTM2→SimpleTM reverse bridge does not exist | no — documented, folded into G4 scope; Cook-Levin chain does not need it |
| :805 | `InNP_union.simulates` | local TM composition (run two SimpleTMs sequentially) | no — self-contained, scoped, untouched |
| :5197 | `SAT_in_NP.simulates` (G3) | evaluator assembly; K6/K7 walls (§9.14–§9.17) | **yes** — `Cook_Levin` Part 1 is literally `exact SAT_in_NP` |
| :6180 | `NP_reduces_to_SAT` leg 4a (G5b) | builder TM2-computability; §9.27 V-A staging | yes — the reduction wall (`Cook_Levin` Part 2 collapsed onto this theorem 2026-12-21, repair-ledger UPDATE 43; its inline sorry is gone) |

#### 9.18b Stale-doc correction: G4 is half-discharged

`cooklevin-verifier-repair.md` (2026-12-14) says "Remaining: G3–G5", but the
discharge audit (`simpletm-to-fintm2-discharge-2026-12-17.md`) proves G4's core
theorems — `simOneStep`/`simAccepts`/`simSoundness` — with zero sorries and a
clean axiom closure `[propext, Classical.choice, Quot.sound]`. What remains of
G4 (verified still true at HEAD):

- **Reconcile the two `SimpleTM` copies**: PvsNP.lean:250 and
  SimpleTMToFinTM2.lean:56 both still exist (drift risk the repair plan flags).
- **Wire PvsNP to import the bridge**: PvsNP.lean imports mathlib only — no
  `SimpleTMToFinTM2` import.

Both are scoped, low-risk plumbing that unblocks G5.

#### 9.18c Critical-path restructuring: split Cook_Levin Part 2 out

`Cook_Levin : NPComplete SAT` is a conjunction whose parts are independent:
Part 1 (SAT ∈ NP) is blocked by G3/K7; Part 2 (∀ L ∈ NP, L ≤p SAT) is blocked
by G5 alone. **Part 2 can be stated and proved as a standalone theorem now**
(e.g. `NP_reduces_to_SAT`), which isolates G3 as the sole remaining blocker of
the full conjunction and converts an open-ended wall into a bounded work item.

G5's shape (from the :5229 TODO comment): M_v comes free from the `simulates`
field; f(w) = `encodeFormula (cookLevinFormula M_v (T w) w)`; correctness via
`cookLevinCorrect` + verifier properties. The open piece is step 3 —
`TM2ComputableInPolyTime` for the *construction* of f. The bridge proves
simulation correctness, not constructibility: building the tableau formula
needs its own machine (simulate M_v step-by-step, emit rows) and its own design
pass. This is representation plumbing in the same spirit as G4 — no new logic.

#### 9.18d K7 strategic options after the grind verdict

- **(i) Self-delimiting certificate format** (§9.15f lever): escaped assignment
  bits + TT terminator gives the fetch walk a discoverable end. Fixes fetch
  exhaustion only; K6/K7 untouched. Ripples through SAT_verify, completeness
  witness, soundness, certBound (+1 slack).
- **(ii) Occurrence-indexed certificate + encoding-side interleaving** (new
  observation from this review): if the certificate is indexed by var
  *occurrence* and bits are placed at fixed offsets from their tags in the
  encoding, then (a) dedup vanishes — **K6 dissolves**; (b) the braid condition
  (§9.15f: one operand local at write time) is satisfied by the *encoding*, not
  by TM construction; (c) local derivability still holds in substance — every
  cell remains exactly one input bit at a position-fixed offset, no computed
  content — but the honesty criterion needs a refinement distinguishing
  *structural relocation* (legitimate encoding-side permutation of input bits)
  from *answer-embedding* (computing SAT_verify's output into a cell). That
  audit is a precondition. What survives of K7 narrows to one question:
  **evaluation combining under unbounded tree depth with one head and fixed
  state** — the moving-stack variant died (§9.15c), stationary header stacks
  hit T1's resume wall, and stack-in-state is unbounded. Narrower, not solved.
- **(iii) Tier-2 uniform lower bound** (§9.16): prove no fixed SimpleTM decides
  string equality at unbounded distance within poly steps. Upgrades the walls
  from "every construction we tried fails" to a theorem; discharges no sorry;
  research-grade. Right place to cash out the L_r(h_t) formalization at scale.
- **(iv) G3 assembly as specified**: exhausted at fragment level (§9.17); no
  filter-surviving candidate for the combination step.

#### 9.18e Recommended sequencing

1. **G4 wiring** (reconcile SimpleTM copies, import bridge into PvsNP) — scoped
   plumbing, unblocks G5, zero research risk.
2. **Split Part 2 out** as `NP_reduces_to_SAT` + G5 design pass on the
   construction machine — concrete progress while K7 is open.
3. **Option (ii) honesty audit** — cheap (encoding-level theorem work), and it
   decides whether the only K6-dissolving candidate is legitimate before any
   machine work; if it audits clean, K7 narrows to evaluation combining.
   **LANDED 2026-12-17 (§9.21): audits clean — verdict + exclusion theorem in
   G3Evaluator.lean.**
4. :231 and :745 stay as documented upstream/scope gaps; :785 (union
   composition) is queued behind the above as independent scoped work.

The Rust cross-validation (phase 2, commit `13b7bdd`) hardens everything the
assembly will consume: all 9 machines and 54 controls now have two agreeing
implementations, so machine-level transcription bugs are excluded as a failure
mode for whatever assembly path is chosen.


### 9.19 G4 wiring — bridge reconciliation landed (2026-12-17)

Sequencing item 1 from §9.18e: reconcile the two `SimpleTM` copies and wire
PvsNP to the audited bridge. Landed in three moves, all builds green.

#### 9.19a Namespacing (SimpleTMToFinTM2.lean)

The bridge's definition block (`BitString` … `Config.step_eq_stepWith`, incl.
`List.setELEM`) is now inside `namespace BridgeTM`; the ~1800-line proof body
keeps its short names via a file-local `open BridgeTM`. The stale header
docstring ("simOneStep … not yet proved") was corrected to point at the
discharge audit. Full bridge target rebuild: green, axiom baseline unchanged.

#### 9.19b Transport layer (PvsNP.lean, `namespace BridgeInterop`)

The two `Config.step` definitions differ only in window materialization:
PvsNP's is EAGER (expands to include the post-move head; matches Rust
`src/simple_tm.rs` and the table machinery), the bridge's is LAZY (its proofs
were built around a disjunctive head invariant). They cannot be merged without
re-proving one side, so the section proves observational equivalence instead:

- `headDirMap` / `toBridgeTM` (an `abbrev` — reducibility matters for rw
  matching at implicit transparency) + `toBridgeTM_delta`: machine isomorphism.
- `BridgeExpand_of_{inWindow,left,right}` branch lemmas, then
  `BridgeTapeAt_expandToInclude`: expansion never changes a position's symbol
  (mirror of PvsNP's own preservation suite; the bridge's dependent ifs need
  `dite_eq_left/right`, and its left branch normalizes `windowStart + rel = pos`).
- `BridgeWriteAt_pos_inWindow` / `BridgeTapeAt_writeAt_{self,ne}`: setELEM via
  `SimpleTMSim.setELEM_eq_take_drop` + PvsNP's take/drop indexing helpers.
- `BridgeStep_{state,head}` / `BridgeTapeAt_step`: step projections through
  `step_eq_stepWith`.
- `RunEquiv` (state ∧ head ∧ pointwise tape agreement) + `runEquiv_step` +
  `run_equiv`: by induction over `Function.iterate`, the eager and lazy runs of
  the same machine agree on everything observable at every step.

House-pattern controls: `ctrlTM` (flip-and-walk-left / preserve-and-walk-right,
accept unreachable) run 8 steps in both worlds; native_decide pins state
agreement, head agreement, and tape agreement at positions −4…4. The machine
deliberately walks the head negative — left expansion exercised in both worlds.

#### 9.19c Verification

- `lake build` (all libs): green; PvsNP re-elaborates with the bridge import.
- Sorry count unchanged at 5; zero inside BridgeInterop.
- G3Evaluator, CookLevinControls: elaborate clean against rewired PvsNP.
- debug_goals.lean: open line fixed (`BridgeTM` added); its two remaining
  errors are pre-existing stub debt (`exact ⟨rfl, sorry, sorry, sorry⟩` lines
  from the stepAux exploration era), not namespacing fallout. Non-build file.
- ScratchRT2.lean's `open PvsNP` references a namespace that does not exist —
  stale before this change; untouched.

#### 9.19d What G5 now has (and what it still needs)

Landed: any PvsNP machine M transports (`toBridgeTM`) into the audited bridge,
and `run_equiv` guarantees bridge simulation results about M's runs describe
the same observable run the table machinery uses.

Still open for G5 (documented in-section):
1. `acceptsInSteps ↔ iterate-isAccepting` — PvsNP's acceptance is table-shaped
   (`ComputationTable` = List of configs, forced rows); bridging to the
   iterate form `simAccepts` consumes needs List.getElem! row-uniqueness
   plumbing. Orthogonal to eager/lazy equivalence.
2. The Part 2 split (`NP_reduces_to_SAT`) and the construction-machine design
   pass (§9.18e item 2).


### 9.20 G5 design pass — Part 2 anatomy after the plumbing (2026-12-17)

Session deliverables: (1) the G5 plumbing block landed in PvsNP.lean (proved,
zero new sorries); (2) the discovery that G2 is already resolved; (3) a Part 2
anatomy with the remaining walls precisely named.

#### 9.20a Landed: acceptance transport (`G5Plumbing` in PvsNP.lean)

- `range_map_getElem!` — indexing a map over `List.range`, via
  `getElem!_eq_getElem?_getD` + `getElem?_map` + `getElem?_range`.
- `validTable_eq_iterate` — forced rows: row `i` of any valid table is the
  configuration after `i` steps (induction through the step relation).
- `acceptsInSteps_iff_iterate` — table form ↔ iterate form; the backward
  direction constructs the table as `(List.range (T+1)).map (step^[·] init)`.
- `acceptsInSteps_bridge` — PvsNP-world acceptance within T steps implies the
  transported machine's lazy bridge run is accepting at step T: exactly the
  input shape `simAccepts` consumes (up to `SimpleTMSim.foldr_step_replicate`).
- Controls: `quickAcceptTM` witnesses both directions independently (hand-built
  valid table vs. native_decide iterate evaluation), plus the bridge transport
  firing on the same data.
- Verification: `lake build PvsNP` green; sorry count unchanged at 5;
  G3Evaluator + CookLevinControls elaborate clean.

#### 9.20b Discovery: G2 already resolved

`cookLevinCorrect_partial` (PvsNP.lean:4085, proved): satisfiability of
`cookLevinFormulaPartial M T n x₀` ⟺ ∃ tail `s` with `|s| = n − |x₀|` and
`acceptsInSteps M T (x₀ ++ s)`. This is exactly the partial-input formula the
repair plan listed as an open gap — it landed without a status update (the same
staleness pattern §9.18b found in the repair plan itself). The Cook_Levin
docstring was corrected in place.

The alignment with `pairEncode` is exact: `pairEncode w c = false^|w| ++ [true]
++ w ++ c`, so `x₀ := false^|w| ++ [true] ++ w` fixes the question and the tail
*is* the certificate region.

#### 9.20c Part 2 anatomy — chain legs with status

Target: `PolyTimeReducible L SAT` = ∃ f, TM2ComputableInPolyTime f ∧ ∀ w,
L w = SAT (f w). With B(w) := certBound.eval |w| and x₀(w) as above:

| Leg | Statement | Status |
|-----|-----------|--------|
| 1 | L w ↔ ∃ c, \|c\| ≤ B(w) ∧ verify w c | provable from `v.sound` + `v.complete` |
| 2 | … ↔ ∃ c, acceptsInSteps M_v (eval(\|w\|+\|c\|)) (pairEncode w c) | provable from `v.simulates` (rcases the ∃ — G1 repair made M_v hypothesis-given) |
| 3 | … ↔ ∃ s, \|s\| = B(w) ∧ acceptsInSteps M_v T(w) (x₀ ++ s) | `cookLevinCorrect_partial` ✓ + padding alignment — **G5a open** |
| 4 | … ↔ SAT (f w), with f TM2ComputableInPolyTime | formula side ✓ via G2; computability assembly — **G5b open** |

Time-bound note: fixing the tail length at B(w) makes the exact time bound
`verifyTime.eval (|w| + |s|) = T(w)` match the formula's parameter — no
monotonicity of `acceptsInSteps` in T is needed in either direction, *given* a
resolution of G5a. (`acceptsInSteps` requires acceptance exactly at row T, not
within T — worth remembering if any future leg needs slack.)

#### 9.20d G5a — certificate padding / bound enforcement (the real wall)

> **Status (landed, `cc2f665`):** resolved by **candidate 2** (padding-invariance
> field). `Verifier.pad_invariant : verify w c ↔ verify w (c ++ false^k)` was added;
> `SAT_verify` satisfies it because `getBitAt` reads positionally and defaults
> out-of-range reads to `false`, and all three Verifier instances carry the field.
> The (⇒) wall is discharged — see leg D of the landed split (§9.20f).

The (⇐) direction is clean: a satisfying tail `s` of length B(w) yields
`verify w s` via `simulates` backwards (exact time match), then `v.sound` gives
L w. The (⇒) direction walls: `v.complete` produces a *short* certificate
`|c| ≤ B(w)`; the fixed-length-tail formula needs a length-B tail `s` with
`verify w s`. Padding `c` to length B changes the certificate, and nothing in
the Verifier structure ties `verify w c` to `verify w (pad c)`.

Candidate resolutions (design decision needed before the split theorem is
pasted):

1. **Fixed-length certificates**: strengthen `Verifier.complete` to produce
   `|c| = B(w)` exactly. Contained statement change; ripples into every
   Verifier instance and the `simulates` usage sites.
2. **Padding-invariance field**: add `verify w c ↔ verify w (pad c)` to the
   structure. Preserves `complete`; adds a hypothesis burden to every
   Verifier instance (defensible as "canonical verifier form").
3. **Variable-length tails**: handle `≤ B` certificates inside the encoding —
   self-delimiting or occurrence-indexed certificate regions (§9.18d option
   (ii) territory). Largest work, but dissolves the wall without touching the
   Verifier definition, and connects to the K6-dissolution thread.

Recommendation: decide between 1 and 2 first (cheap, unblocks the split); keep
3 as the research-grade path if/when the occurrence-indexed audit (§9.18e
item 3) lands anyway.

#### 9.20e G5b — TM2-computability assembly for f

f(w) = `encodeFormula (cookLevinFormulaPartial M_v T(w) (|x₀ w| + B w) (x₀ w))`.
The obligation shape is `TM2ComputableInPolyTime (fun w => w) (fun w => w) f`
(per PolyTimeReducible's usage). Notes:

- The construction is a bounded syntactic iteration over M_v's δ table and
  T(w) — f's output does not require simulating M_v's run.
- `TM2ComputableInPolyTime.comp` is a mathlib `proof_wanted` (PvsNP.lean:226–230,
  the :232 sorry): if f's construction routes through composition of partial
  computables, that upstream gap bites directly.
- What the G4/G5 plumbing discharges here: any sub-argument phrased as "M_v's
  run is TM2-computable" now has a bridge-backed path —
  `acceptsInSteps_bridge` → `simAccepts` (via `foldr_step_replicate`) → FinTM2
  computation chain. The remaining assembly is formula-construction computability
  + polynomial-bound bookkeeping, not simulation transport.

#### 9.20f Proposed split — LANDED as `NP_reduces_to_SAT`

> **Status (landed):** `NP_reduces_to_SAT : ∀ L, InNP L → PolyTimeReducible L SAT` is
> proved in `PvsNP.lean`. Legs A–D (formula ↔ tail-acceptance ↔ verified-tail ↔ `L w`)
> are fully discharged via `cookLevinCorrect_partial` + `v.simulates` + G5a's
> `pad_invariant`. Two facts make leg C line up: `pairEncode w s = x₀ w ++ s` holds
> definitionally, and fixing `|s| = B w` makes the exact time bound match — note the
> landed `T w := verifyTime.eval (|w| + B w)` (matching `simulates`'s bound exactly),
> not the skeleton's `|x₀ w| + B w`. Only **leg 4a** (G5b TM2-computability of f)
> remains, as a documented sorry. The skeleton below is historical.

```lean
theorem NP_reduces_to_SAT : ∀ L, InNP L → PolyTimeReducible L SAT := by
  intro L hL
  rcases hL with ⟨v, _⟩
  obtain ⟨M_v, h_sim⟩ := v.simulates
  -- f(w) := encodeFormula (cookLevinFormulaPartial M_v (T w) (|x₀ w| + B w) (x₀ w))
  --   where x₀ w := false^{|w|} ++ [true] ++ w,
  --         B w := v.certBound.eval |w|,
  --         T w := v.verifyTime.eval (|x₀ w| + B w)
  -- Leg 1: sound+complete; Leg 2: h_sim; Leg 3: cookLevinCorrect_partial
  --   + G5a resolution (padding/bound alignment); Leg 4: G5b assembly.
  sorry
```

Deferred deliberately: the skeleton's leg-3 shape depends on the G5a decision
(option 1 vs 2 vs 3 changes what "certificate" means mid-proof). Splitting
before that decision would bake in a guess — the same anti-pattern §9.17
warned about for machine assembly.

### 9.21 Item-3 honesty audit — option (ii) verdict (2026-12-17)

Sequencing item 3 from §9.18e, executed as ordered: decide whether the
occurrence-indexed certificate encoding (option (ii), §9.18d) is *legitimate*
under the honesty criterion (§9.16) before any machine work touches it.

**Verdict: legitimate.** The audit landed two-sided and fully machine-checked
(`G3Evaluator.lean`, item-3 block after `pairEncode_local`; zero new sorries):

#### 9.21a The distinction being enforced

§9.16's criterion — every tape cell equals a positional constant or exactly one
input bit at an offset fixed by position/lengths — has two failure modes that
it must separate:

- **Structural relocation**: the encoding permutes *where* input bits sit.
  Legitimate iff each cell still reads exactly one input bit at a
  position-fixed offset. This is what option (ii) claims to be.
- **Answer-embedding**: the encoding computes the verifier's *output* into a
  cell. Cheating: it trivializes `simulates` by moving the work into the
  representation (§9.16's exclusion argument).

#### 9.21b The layout and its controls

`occInterleave : BitString → BitString → BitString` — the canonical option-(ii)
layout: pairwise interleave `[tag₀, bit₀, tag₁, bit₁, …]`, truncating at the
shorter stream (the layout never invents content). Controls per house episteme:
truncation semantics and concrete projection decomposition under
`native_decide`; extent `(occInterleave t b).length = 2 · min |t| |b|` proved
by induction. Out-of-range cells get a **kernel-level** control (`rfl`), not
`native_decide`: out-of-range `l[i]!` *panics* on the compiled path even when
the equation is rfl-provable (toolchain lesson, §9.21f).

#### 9.21c Positive side: relocation satisfies local derivability

- `occInterleave_get_even`: in-range cell `2j` equals exactly the tag stream's
  bit `j`.
- `occInterleave_get_odd`: in-range cell `2j+1` equals exactly the bit
  stream's bit `j`.
- `occInterleave_past_end`: cells past `2 · min |t| |b|` are positional
  constants (blank default).

Proof shape: induction on the tag stream generalizing the bit stream; index
trichotomy (`rcases`); two-cell peel for the tail step. Every cell is a source
position fixed by `(i, |t|, |b|)` — the criterion's positive side holds with no
escape hatch.

#### 9.21d Negative side: answer-embedding is excluded

`pairEncode_no_answer_embedding`: given a verify that is **not determined by
any single certificate position** (hypothesis: for every `w, c, q` there is a
variant `c'` agreeing with `c` at `q` but flipping the answer — SAT_verify's
shape), then no fixed cell `i` of `pairEncode w c` equals `verify w c` for all
inputs.

Proof: contradiction schema (agreeing cells + differing answers refute any
embedding) instantiated over a region analysis with `w := [false]` fixed. The
header/separator/w-regions compute directly (`simp [pairEncode]` — cells are
positional constants there); the c-region reads `c[i − 2|w| − 1]!` via
`pairEncode_local`, and the hypothesis flips the verify *at the source
position* while the cell value stays put. The argument is encoding-agnostic:
it transfers verbatim to `occInterleave` (any locally derivable encoding),
since locality fixes each cell's source position independently of the answer.

The honest case survives deliberately: a verify that IS a projection of one
input bit satisfies no non-projection hypothesis, and reading an input bit is
not cheating — computing the output into the representation is. That is the
criterion's line, now with machine-checked teeth on both sides.

#### 9.21e What this decides (and what it doesn't)

- Option (ii) is cleared for machine work **as structural relocation**. It does
  not dissolve the comparison wall (§9.16 stands: interleaving relocates
  comparison cost, it does not eliminate it) — the coupling grind remains the
  work, and K7's evaluation-combining question is untouched by this audit.
- What changes is the *auditability* of future encoding proposals: they now get
  checked against a proved template (positive: relocation lemmas; negative:
  exclusion schema) instead of re-argued from scratch. The §9.18d candidate
  that "dissolves K6" dissolves it only in the honest sense — the relationship
  becomes locally readable, not free.

#### 9.21f Toolchain lessons (this block's development)

1. Out-of-range `l[i]!` panics under `native_decide` (`List.get!Internal
   invalid index`) even when rfl-provable → kernel-level controls for those.
2. `rcases` on Nat presents succ chains (`j + 1 + 1`), not `j + 2` — bridge
   facts must be stated in the presented syntax or they won't match.
3. `simp at h` closes the goal when a hypothesis simplifies to False (already
   recorded); trailing tactics then hit "no goals".
4. Rewriting an `ite` condition with `rw` breaks the Decidable motive
   ("motive is not type correct") → case-split on the condition instead.
5. Mixing simp-normalized hypotheses (`.getD false` form) with notation goals
   (`[i]!`) causes pattern-match failures; prefer one full `simp` carrying all
   facts over manual form-matching across hypothesis/goal boundaries.

### 9.22 G5b boundary test — the serialization contract is exponential in formula depth (2026-12-17)

**Context.** G5b = TM2-computability of the reduction function `f` in
`NP_reduces_to_SAT` (leg 4a, the isolated sorry at PvsNP.lean:6090). Owner
constraint: treat G5b as a boundary test, not just another proof obligation.
Cross-validation route C ran first: an independent Rust port of the Lean formula
builder + serializer (`src/cook_levin_formula.rs`, 7 unit tests green) against
Lean `#eval` on tiny instances (`G5Plumbing.quickAcceptTM`, T=1 n=2 and T=2 n=3).

**Result: the Lean side cannot materialize its own output.** `#eval` of
`encodeFormula (cookLevinFormulaPartial qaTM 1 2 [false,true])` was OOM-killed
(exit 137, ~50s). Component probes (tablePositions, single gadget_transition,
initial gadget, transitions list) all construct fine; the blowup is in
`encodeFormula`.

**Root cause (exact).** A Nat-arithmetic size model — no BitString materialization —
reproduces the measurement to the bit: `gadget_transition(0,0)` encodes to
**25,185,693 bits**. The culprit is `encodeLenPref` at and/or nodes:
`lenpref(L) = 2L+1` (unary length prefix + payload), so **every and/or node doubles
each child's encoded size** → encoded size is exponential in tree depth. Chain probe
(right-nested and-chains, depths 0–8): `[3, 23, 63, 147, 315, 655, 1335, 2695, 5415]`
— doubling per level.

| Instance | Current scheme (exact) | Proposed fix (exact) |
|---|---|---|
| gadget_transition(0,0) | 25,185,693 bits | 1,726 bits |
| f1: T=1, n=2 | 6,612,524,113 bits (≈160–210 GB as List Bool → the OOM) | 11,783 bits |
| f2: T=2, n=3 | 38,121,010,946,865 bits | 41,325 bits |
| f3: T=4, n=8 | 3.4×10⁴⁶ bits | 212,918 bits |

**The formalization already knew.** `formulaSize` bakes the doubling into its
definition (`and f g => 1 + 2*fs f + 2*fs g`, docstring: "double their children's
sizes to account for the length-prefix overhead"). `encodeFormula_size_bound`
(≤ 20·formulaSize) is honestly proved — but *vacuous for polynomiality*: what G5b
needs is size polynomial in |w|, and formulaSize is 2^Θ(depth). The
`cookLevinReduction` docstring claim "each clause has constant size" is **false**
under the current scheme, and the leg-4a comment ("the remaining work is
formula-construction computability + polynomial-bound bookkeeping") understates the
wall: the remaining work includes fixing the serialization contract itself.

**Verdict on G5b.** Leg 4a (TM2ComputableInPolyTime f) is **unprovable under the
frozen encoding** — a poly-time TM cannot write 2^Θ(poly(|w|)) output bits. This is
not a TM2-machinery gap; no amount of assembly work reaches a polynomial bound on an
exponential-size output.

**Fix sketch (minimal, preserves the scheme's spirit).** Drop `encodeLenPref` from
the and/or cases of `encodeFormula`: children are already structurally self-delimiting
(every node starts with a 3-bit tag; var keeps its lenpref'd `encNat` index, which is
the only unbounded-length field). Decoder and/or cases parse children directly from
the remainder stream instead of `readLenPref`. `formulaSize` un-doubles → the size
bound becomes genuinely linear. Post-fix sizes are linear in node count × log(maxVar)
(table above).

**Cost.** §1 freezes `encodeFormula`/`decodeFormulaCore`; its rationale ("re-proving
them buys nothing") is invalidated by this wall — leg 4a cannot be stated provable
without re-proving the ~15-lemma round-trip family (`decodeFormulaCore_consumes`,
`decode_len_ge_encode`, the encode/decode inverse family). Induction structure of
those proofs survives; length arithmetic simplifies (lenpref disappears from and/or
cases). `pairEncode` stays frozen — tape encoding, separate concern. The Rust port
mirrors the current scheme faithfully and gets the fixed scheme in the same pass.

**Status — fix pass executed (2026-12-17).** Owner unfroze `encodeFormula`/`decodeFormulaCore`;
`pairEncode` stays frozen (§1 amendment). Landed in `lean/PvsNP.lean`: lenPref dropped from
and/or children — grammar position delimits them; var keeps its lenpref'd `encNat` index (the
sole unbounded-length field, so every var node remains self-delimiting). Round-trip family
re-established via three new prefix-stability lemmas (`readLenUnary_append_of_some`,
`readLenPref_append_of_some`, `decodeFormulaCore_append_right` — structural analogues of
`readLenPref_encodeLenPref_tail`); induction structure survived, length arithmetic simplified
as predicted. Elaboration green; sorry count unchanged (same legs: G3 `SAT_in_NP`, Cook_Levin
`h_reduction`, G5b leg 4a).

**Measured post-fix (Lean `#eval`, exact):** f1 = 11,783 bits (3,681 trues), f2 = 41,325
(12,156), f3 = 212,918 (61,605) — matches the size-model predictions to the bit. Pre-fix:
6.6×10⁹ / 3.8×10¹³ / 3.4×10⁴⁶.

**Rust port mirror + cross-validation:** `src/cook_levin_formula.rs` updated to the fixed
scheme; full bit-level diff of f1 (Lean dump ↔ Rust `serialize`) = **zero differing positions
over 11,783 bits**. Permanent pins: crossval tests assert size + trues + head48/tail48 for
f1/f2/f3 against Lean output (module 11/11 green; crate-wide 588/588).

**G5b verdict update.** Leg 4a (`TM2ComputableInPolyTime f`) is now statable as provable —
output size is linear in node count × log(maxVar), polynomial in |w|. TM2 assembly proceeds
against this contract. Cross-validation artifacts: `src/cook_levin_formula.rs` (committed),
probes in scratch (`probe-postfix.lean`, `probe-size.lean`, `probe-size2.lean`).

### 9.23 G5b leg 4a — builder machine architecture (2026-12-17)

The obligation, exactly: after `obtain ⟨M_v, h_sim⟩ := v.simulates` in
`NP_reduces_to_SAT`, the sorry at PvsNP.lean:6239 requires
`∃ _h : TM2ComputableInPolyTime (fun w => w) (fun w => w) f, True` where

```
f w = encodeFormula (cookLevinFormulaPartial M_v (T w) ((x₀ w).length + B w) (x₀ w))
B w = v.certBound.eval w.length        T w = v.verifyTime.eval (w.length + B w)
x₀ w = false^{|w|} ++ [true] ++ w      n   = 2|w| + 1 + B w
```

`BitString = List Bool` is an abbrev, so both alphabets are `Bool` with
`Equiv.refl` equivalences — one direct construction. mathlib's
`TM2ComputableInPolyTime.comp` (proof_wanted, Computable.lean:232) is **not** on this
path; it serves `PolyTimeReducible.trans` (:232 sorry), a separate gap off the
critical path. Architecture checkpoint: `lean/probe-tm2-arch.lean` (commit 251bd0b,
non-production) — its header documents every validated proof mechanic.

**Key architectural facts:**

1. **Parameterized machine.** `builderTM` takes `(M_v, certBound, verifyTime)` as
   parameters — all concrete in context post-`obtain`. Type-level roles (mathlib
   `FinTM2`, Computable.lean:43): **K** indexes the stacks (`k₀`/`k₁` pick input/
   output), **Λ** is the function-label type (`m : Λ → Stmt Γ Λ σ` — one program per
   label; `goto : σ → Λ` dispatches on internal state), **σ** is the finite register
   bundle. Unbounded counters (|w|, T, n, t, i) are tape-resident bit lists, never σ
   fields; σ holds only finite data (buffered bits, carry flags, and — for δ unrolling —
   `(q, s)` pairs with `Fin M.q` a legitimate `Fintype` since M is a concrete parameter).
   `HeadDir` derives `DecidableEq` (PvsNP :247) ✓.
2. **Incremental bit emission** (owner recommendation, validated against the defs).
   `encodeFormula` is a preorder traversal with 3-bit tags; `cookLevinFormulaPartial`
   is a right-nested and-chain of five fold subtrees (initial_partial, transitions,
   consistency, accept, headUniqueness), so the output bitstream is generated by
   nested counters (phase, t, i/k, q, s) emitting fixed clause skeletons with
   index holes. Is emission efficiently computable? **Yes** — the ordering is
   counter-definable and every emitted pattern is a deterministic function of
   (M data, current counter values); the cost concentrates in M2's binary-index
   arithmetic, which is ripple-carry over tape-resident unary counters (bit length
   polynomial).
3. **δ unrolling.** `gadget_transition` (t,i) = foldr-and over
   `[headLeaves(q,s), fromLeft(q,s), fromRight(q,s), noHead]` for `q ∈ Fin M.q`,
   `s ∈ {true,false}` (:1158). Per-(q,s) clause skeletons branch on
   `δ(q,s).direction` (`transArriveFromLeft/Right` :1040-1122) and place consequent
   vars at (t,i±1), (t+1,i). Mechanism: σ carries the current `(q, s)` registers;
   emitted bits are computed at term level inside the `push`/`peek`/`pop`/`load`
   state functions (`Stmt` constructors take arbitrary functions — `M_v.delta` is a
   concrete term in context); `goto : σ → Λ` and `branch : σ → Bool` dispatch on them.
   No label explosion needed; proofs stay uniform in q (no hardcoded case counts).
4. **Counter layer.** |w| → B (Horner evaluation of certBound; unary multiplication
   = repeated addition) → T (same routine on verifyTime at |w|+B) → n, width =
   2T+n+3, cellSize = q+3. Index counters advance by strides: +cellSize per i-step
   within a row, +width·cellSize per t-step (`cellIndex` :938, `headVar/stateVar/
   symVar` :947-957); `encNat` binary big-endian emission (:4284) = ripple-carry
   addition over the binary counter representation.
5. **Stack layout** (probe-validated mechanics, extended to four stacks):
   0 = input w (destructively consumed), 1 = output accumulator, 2 = count markers /
   work scratch, 3 = preserved w (P0 copies each bit while counting, since stack 0 is
   popped). Phases (Λ labels): P0 count |w|; P1 evaluate B; P2 evaluate T; P3 build
   x₀ + n/width setup — note the initial gadget's tail region reads w bits in forward
   order while stack 3 holds them reversed, so P3 reverses through stack 2 (prefix
   region `i < |w|` is all-false and needs no read; free region unconstrained,
   :3925/:4010); P4–P8 emit the five conjunct subtrees in encodeFormula order (the
   and-tag interleaving is a fixed pattern); P9 drain to output stack + halt with
   haltList-exact config.
6. **Time bound.** steps ≤ C·outputLen + arithmetic overhead; outputLen ≤
   20·formulaSize φ (`encodeFormula_size_bound`, PvsNP :4350, proved ✓);
   formulaSize φ = O(q²·T·(2T+n)) — polynomial in |w| because T and B are
   polynomial evaluations. `time` := explicit `Polynomial ℕ` assembled from
   certBound/verifyTime natDegrees (M5 bookkeeping).

**Milestones:**

- **M0** skeleton: `builderTM` type + phase enum + stack layout; one-step lemmas for
  trivial phases (probe patterns). Scratch: `lean/CookLevinBuilder.lean`, checked via
  `lake env lean` against the cached PvsNP olean (`import PvsNP` verified working).
- **M1** counter primitives: length count; unary addition; Horner polynomial eval
  with unary multiplication (one lemma parameterized by the polynomial — reused for
  B and T); step-bound lemmas by list/counter induction with accumulator
  generalization (probe `drain_steps` shape).
- **M2** index emission: encNat binary + encodeLenPref unary of computed indices;
  validate against `#eval` pins on small instances — machine-generated pins, full
  byte diff (fix-pass cross-validation discipline).
- **M3** gadget emission loops: five families in order; per-family correctness
  lemmas tying emitted bits to `encodeFormula` of the corresponding fold lists.
- **M4** assembly: `outputsFun : ∀ w, TM2OutputsInTime builderTM w (some (f w))
  (time.eval w.length)` — step-count induction over w.
- **M5** discharge :6239; sorry count 6 → 5; doc sync (UPDATE 9 + status here).

**Risks:** O(q²) δ case-analysis elaboration cost (mitigate: uniform Fin-level
automation, omega/rcases patterns from the probe); polynomial eval is the most
tedious primitive (unary-multiplication traces); numeral/transparency hazards are
documented in the probe header (flip-bind lemma form, explicit `TM2.step`/`stepAux`
simp args, no bare-numeral rewrites in iterate positions).

**Research boundary:** closing leg 4a discharges the computability leg of
`NP_reduces_to_SAT`; it does **not** establish P = NP. Separate obligations remain:
`SAT_in_NP` (:4795, needs the G3 evaluator machine) and `PolyTimeReducible.trans`
(:232, mathlib proof_wanted).

### 9.24 G5b leg 4a — the opacity wall and the uniform-family resolution (2026-12-17)

Obligation-level pass triggered by M0 landing (CookLevinBuilder commit 5466217).
§9.20e scoped leg 4a as "formula-construction computability + polynomial-bound
bookkeeping"; that scoping **underestimated a structural wall**. Recorded here
before more machine-building, per the obligation-level-pass convention.

**The obligation, exactly.** `PolyTimeReducible` (local, PvsNP.lean:178) demands
`∃ _h : TM2ComputableInPolyTime (fun w => w) (fun w => w) f, True`. With
`ea = eb = id` on `BitString = List Bool`, the alphabet type is forced
(`αΓ = Bool`) and `TM2ComputableAux` provides **no parameter channel**: the
machine's entire input is `w` on stack k₀ (`Computable.lean:171-186`). Meanwhile
`f w = encodeFormula (cookLevinFormulaPartial M_v (T w) (…) (x₀ w))` with
`B w = v.certBound.eval |w|`, `T w = v.verifyTime.eval (|w| + B w)`, and in
`NP_reduces_to_SAT` the verifier is `rcases`'d — `M_v`, `cb`, `vt` are **opaque**
terms in context.

**The wall.** A concrete `stepAux` run cannot:
1. enumerate opaque polynomial coefficients — nothing on the tape holds them, and
   pushing a unary counter of length `cb.eval |w|` requires iterating an opaque ℕ;
2. branch against opaque bounds — `branch (fun st => decide (st.c = M.q))` is a
   stuck term for symbolic bounds; evaluation chains cannot proceed through it;
3. know when to stop emitting — the formula's length depends on `T w`, `M.q`.

So **no machine can be exhibited from opaque parameters alone**, and the naive
reading of leg 4a ("build the machine inside the sorry's proof context") is dead.
This is not a tactic problem; it is an obligation-shape problem.

**Resolution: prove computability as a uniform family, then specialize.** The
target theorem becomes
`∀ (M : SimpleTM) (cb vt : Polynomial ℕ) (w : BitString), TM2OutputsInTime (builder M cb vt) (initList-ish w) (some (bits of f_{M,cb,vt} w)) (time.eval |w|)`
with `builder`, `time` ranging over terms that *mention* the parameters. Under
the ∀, each parameter is a rigid variable: case-splitting/induction on its
inductive structure (Nat zero/succ, List nil/cons, Finset empty/insert for
polynomial support via destructuring `cb`) proceeds exactly as for concrete
values — opacity dissolves because proofs never need the *value*, only the
*structure*. `NP_reduces_to_SAT` then specializes the proved ∀ at opaque
`M_v/cb/vt` — specialization is opacity-free. **Precedent in-repo:**
`simAccepts {M : SimpleTM} {w} {n}` (SimpleTMToFinTM2.lean:1865) already proves
acceptance for an arbitrary machine by `induction' n with k ih generalizing …`;
the bridge file carries 12+ such generalized inductions over symbolic step counts.

**Design constraints on the builder (binding for M1–M4):**
1. Every loop is driven by a tape-resident counter built incrementally; induction
   carries the counter state (the `count_steps` pattern — P0 already conforms).
2. Every branch compares only against values that reduce after case-splitting on
   inductive structure — never bare opaque terms.
3. Emitted bits may be *stuck arithmetic terms* (index expressions over symbolic
   t/i/q); the target `eb (f w)` carries identical terms, so output equality is
   established by induction and term matching, **not** reduction to literals.
4. `time : Polynomial ℕ` may mention cb/vt/M-derived terms; the bound proof is
   monotonicity bookkeeping over exact step counts (§9.23 fact 4).

**Variant inventory (rejected alternatives):**
- *V2 extended input* (bounds precomputed on the tape): dead — `B`/`T` are not
  computable from `w`, so no provider exists; and `ea = id` is forced anyway.
- *V3 drop the computability conjunct*: guts `PolyTimeReducible`; the
  NP-completeness meaning (:918 consumer) depends on it. Rejected.
- *V4 constrain `Verifier` bounds to an "explicitly computable" form*: moves the
  wall into the structure, does not remove it; rejected for now.
- *Route through mathlib `TM2ComputableInPolyTime.comp` (:232 proof_wanted)*:
  inherits an upstream sorry — not a discharge. Off critical path (serves
  `PolyTimeReducible.trans`, separate gap).

**Mechanism risk → RESOLVED (probe green, 2026-12-17).** `lean/probe-stuck-terms.lean`
elaborates clean (zero errors/sorries) in two rounds. Validated:
(a) stuck Bool values flow through `push`/`peek`/`pop` without reduction —
`stepAux` conses `f v` unconditionally (StackTuringMachine.lean:158); the toy
emitter's loop lemma `emit_steps` accumulates `decide (k = 0)` under induction
with `k` rigid (count_steps pattern, generalized accumulator + `rep_succ_append`);
(b) term-level matching against the real encodings closes by normalization —
`encodeFormula`/`encNat`/`encodeNatAux` unfold to expected stuck shapes at
symbolic indices (B1/B3), and different arithmetic expressions under `decide`
normalize equal (B2/B4: `(j+2)%2 = 1` vs `j%2 = 1`). Fatal-when-stuck points
confirmed as exactly `branch` (`cond`) and `goto` (label must reduce for the
next `M l`). **M3 caveat:** δ-dispatch via `goto` requires labels computed from
σ registers with incrementally-built concrete structure — never bare symbolic
bounds. No open mechanic risk remains for M1; fallback variants V2–V4 stay
rejected unless M3 hits an unanticipated wall at the owner level.

**M1 proceeds under uniform discipline**: counter primitives proven as ∀-statements
over symbolic counts with generalized accumulators from day one; Horner evaluation
structured as Finset-support induction over destructured `cb`; emission correctness
lemmas ride on B3-style successor-shape unfolding of `encNat`/`encodeNatAux`.

### 9.25 G5b leg 4a — the obligation-shape wall: M1's premise defect (2026-12-17)

**The wall.** §9.24's uniform-family discipline resolves opacity on the *proof*
side — under `∀ (M cb vt w)` the parameters are rigid variables and loop lemmas
are proved by induction over symbolic iteration counts, then instantiated at
opaque witnesses. It does **not** resolve *data availability*. M1's Horner
milestone ("unary multiplication, one lemma parameterized by the polynomial")
presupposes the machine can evaluate opaque polynomials during execution. It
cannot:

- Pushing a unary counter of length `c = cb.coeff k` requires iterating `c`.
  The loop's termination branch is `cond (decide (...))` against an opaque Nat —
  stuck at `branch` (StackTuringMachine :162); `goto` labels computed from it are
  equally stuck (:163). Probe-confirmed fatal points, now with no way around.
- σ registers cannot hold coefficients (σ is finite; coefficients are unbounded
  and opaque), and `initList` fills only stack k₀ — under `ea = fun w => w`
  (`PolyTimeReducible` :178) the *only* data that ever reaches the machine is
  `w`'s bits. Coefficient values have no channel into execution.
- Emission loop bounds derive from `formulaSize φ` with φ built over
  `List.range T × tablePositions T n` (PvsNP :3952-3960) — the same opaque
  quantities, stuck the same way.

**Corroboration.** mathlib has zero non-trivial uses of `TM2ComputableInPolyTime`
— only `idComputableInPolyTime` and `inhabitedTM2ComputableInPolyTime` exist in
the entire library (verified by grep over `.lake/packages/mathlib`). The
predicate is underdeveloped for any function class beyond identity, and the
repo's own composition obligation (`comp`, :232) is an upstream `proof_wanted`.
This is consistent with the wall being structural, not a proof-engineering gap.

**Consequence.** Leg 4a as scoped — machine computes `f` from `w` alone while
`f` depends on opaque verifier data — is **not provable**. Since
`Cook_Levin : NPComplete SAT` (:5269) quantifies over every `InNP` verifier,
the defect blocks the headline theorem under the current definitions. The M1
milestone list in §9.23 must be replanned against a changed obligation shape;
building counter primitives against the old shape would be work on a false
premise.

**Variant inventory:**

- **V-A (recommended): extended-input uniform family.** Redefine the
  computability conjunct so the machine receives `verifierEncoding v w` — a
  term-level bitstring assembled from `v`'s fields (unary `M.q`, δ-table blocks,
  `certBound`/`verifyTime` coefficient blocks, then `w`). The builder parses
  verifier data into working counters at runtime; every loop becomes
  tape-driven; Horner reads coefficients off the tape. **Legs 1–3 are untouched**
  (`f` and the equivalence `∀ w, L w = SAT (f w)` never mention computability);
  only `PolyTimeReducible` (:178) / `NPComplete` (:917) change shape — e.g.
  `∃ (v : Verifier L) (f), TM2ComputableInPolyTime (verifierEncoding v) id f ∧ …`.
  This is the pattern every Cook–Levin formalization in the literature uses:
  the reduction reads the machine from its input tape. Cost: new parse phases in
  the builder (M1 scope grows — header parse, w-region extraction, coefficient
  block reads); `NPComplete` semantics shift from "computable from `w`" to
  "uniformly computable given verifier data on tape" — still polynomial-time for
  each fixed `v` (bounds are polynomial in `|w| + |enc(v)|`). All mechanics stay
  within probe-validated territory (tape-driven loops, stuck pushes, term
  matching); the §9.24 δ-dispatch caveat applies unchanged.
- **V-B: drop the computability conjunct.** `∃ f, ∀ w, L w = SAT (f w)` — pure
  logical reducibility. Rejected: the polynomial-time content *is* the theorem;
  `NPComplete` becomes meaningless.
- **V-C: specialize to concrete verifiers.** State Cook–Levin only where
  verifier data is explicit and hardcodable in the program. Rejected: opaque
  witnesses are exactly what `InNP` provides; cannot cover `∀ M, InNP M`.
- **V-D: oracle-TM infrastructure** (relative computability with an oracle tape).
  Rejected as overengineering: mathlib has nothing to build on, and V-A achieves
  the same data availability with existing machinery.

**What survives of M1 under V-A.** P0 count ✓ (landed, `count_steps`). Unary
successor/addition/transfer primitives remain valid — tape-driven loops under
the probe-validated mechanics. Horner evaluation is rebuilt to read coefficients
from tape blocks instead of opaque parameters: same ∀-statement induction
discipline, with data availability solved. The decision below gates which shape
M1 is built against.

**Decision required (owner-level).** V-A changes `NPComplete`'s definition —
consumed at :918 and proved at :5269. Precedent in this repo: definition changes
of this weight are owner decisions (G1 Option B repair; the `pad_invariant`
field). **No M1 machine work proceeds against either obligation shape until
this is resolved.**

### 9.26 G5b leg 4a — Gate 1 specialization probe: verdict FAILS structurally (2026-12-17)

**Owner pushback on §9.25 (accepted).** §9.25 conflated three distinct kinds of
information unavailability: (a) unavailable at *runtime*, (b) unavailable to
*machine construction*, (c) unavailable to the *proof elaborator*. These are not
equivalent limitations. The ordinary Cook–Levin theorem allows the reduction to
depend on a fixed verifier — verifier data may be hardcoded into machine
construction rather than arriving on the input tape. Before changing `NPComplete`
(V-A), Gate 1 must test whether construction-time parameter encoding works in
FinTM2: "a finite-control counter whose number of states depends on an opaque
natural parameter," traced by induction without `decide` or runtime branching on
that parameter.

**Probe.** `lean/probe-specialization.lean` (green, zero sorries; the failed
attempt is preserved verbatim in-file as documentation). Design: `countTM c`
with σ register = `Fin (c+1)` (state space sized by the parameter at
construction — `Fin.fintype` resolves for opaque `c`), program = `Nat.rec`-
unrolled layers of `load dec; push marker`, constant motive, base = `halt`, no
`goto` (the whole program executes within one `stepAux` traversal).

**Results.**

- **Part A (green baseline):** at concrete `c = 3` the unrolled program traces
  fully in one `step` — three decrements, three markers, syntactic termination.
  Construction-time encoding works when the parameter is iota-reducible. This
  is what "the machine's construction already knows the parameter" buys.
- **Part B base (green):** `c = 0` traces to the halt configuration.
- **Part B inductive step (FAILED — two independent structural mechanisms,
  both visible in the recorded goal dump):**
  1. **Freeze.** `simp only [countTM, cntProg]` unfolds exactly one iota layer;
     the program becomes `load dec (push f (Nat.rec halt ... c'))` and the inner
     `Nat.rec` at opaque `c'` never reduces. `stepAux` terminates only at
     `goto`/`halt` (StackTuringMachine :157-164), so no configuration is ever
     produced; the LHS cannot equal an explicit halt configuration.
  2. **Type variance.** The ih concerns `countTM c'` with σ = `Fin (c'+1)`; the
     goal machine `countTM (c'+1)` has σ = `Fin (c'+2)`. Configurations have
     different types — `EvalsToInTime` instances cannot compose across the
     induction. Any construction that sizes σ or Λ by the opaque parameter hits
     this; any construction that keeps types fixed cannot reference the
     parameter in control flow.

**Third mechanism (source-level, not separately probed).** `goto f, v, S =>
⟨some (f v), v, S⟩` (:163) computes the next label from σ only — the current
phase is invisible to `goto`. The phase-mirror design (Λ = `Fin (c+1)`,
decrement via goto) requires mirroring the phase into a register sized by c,
reintroducing mechanisms 1 and 2; and `m`'s dispatch on opaque Λ values freezes
at the match for the same reason as mechanism 1.

**Positive boundary (what works — probe-stuck-terms, green).** Opaque parameters
may flow as *data*: pushed values and stuck terms carried through load/push,
with traces proved by induction on tape structure (`emit_steps`). The parameter
never drives control flow; it rides along. Gate 1's answer to the owner's
question is therefore nuanced: FinTM2 constructions **can** encode opaque
coefficients into finite control as data, but **cannot** make them
control-relevant — iteration counts driven by opaque parameters freeze, and
parameter-sized state spaces break induction chaining.

**§9.25 wall claim, revised.** The original formulation ("opaque coefficients
cannot drive computation") was too broad — §9.25 proved only that *runtime
branching* against opaque values sticks. The corrected statement: opaque
coefficients can drive *data flow* but not *control flow* in FinTM2, for the
three mechanisms above. This refinement does not rescue leg 4a: the emission
bound `formulaSize φ(w)` varies with `w` through `T w = vt.eval(|w| + B w)` —
an opaque polynomial evaluation. `tm` is fixed before `∀ w`, so construction-
time unrolling cannot adapt per-`w`, and generating a tape counter of that
length requires evaluating the opaque polynomial (frozen by mechanism 1).
W-dependent bounds are tractable only when w-derivable (`|w|`-driven tape fuel,
`count_steps` pattern); opaque-evaluation-derived bounds are not.

**Gate status.** Gate 1: resolved — specialization FAILS for structural reasons
(verified empirically, not merely argued). Gate 2 (V-A): now compelling per the
owner's decision process — verifier data and coefficient counts must arrive on
the input tape to be control-relevant. Note V-A does **not** collapse the
specialized/uniform distinction at the theorem level: `f_{M_v}` still depends on
the fixed `M_v` (`ea = verifierEncoding v w` mentions `v`); V-A only relocates
where `M_v`'s data must be available to the machine — tape, not finite control.
That relocation is forced by this machine model, not chosen. Gate 3 (theorem
semantics review): not reached; V-A's `NPComplete` shape change remains an
owner decision (§9.25 "Decision required" stands).


### 9.27 V-A obligation specification — Gate 2 deliverable (pending owner approval, 2026-12-17)

**Authorization.** Owner approved Gate 2 evaluation of V-A subject to three
conditions: (1) preserve the fixed-verifier theorem as a specialization;
(2) separate verifier-description size from input size — poly in |w| for fixed
v, explicit joint bound only if uniformity is claimed; (3) preserve semantic
equivalence φ_{M_v,w} ∈ SAT ⟺ M_v accepts w. M1 is on hold until the
obligations are written down and the definition says exactly what will be
proved. This section is that writing. **No PvsNP.lean definition changes until
owner approval.**

**A. Current definitions (grounded inventory).**

- `BitString = List Bool` (:32); `HeadDir = {L, R}` (:244);
  `pairEncode w c = replicate |w| false ++ [true] ++ w ++ c` (:680, frozen).
- `SimpleTM` (:251): `q : ℕ`, `start/accept : Fin q`, `blank : Bool`,
  `delta : Fin q → Bool → (Fin q × Bool × HeadDir)`.
- `Verifier L` (:691): `verify`, `certBound`, `verifyTime`,
  `simulates : ∃ M : SimpleTM, ∀ w c, verify w c ↔ acceptsInSteps M
  (verifyTime.eval (|w|+|c|)) (pairEncode w c)`, `sound`, `complete`,
  `pad_invariant`. `InNP L := ∃ _v : Verifier L, True` (:722).
- `PolyTimeReducible L L'` (:178): `∃ f, (∃ _h : TM2ComputableInPolyTime
  id id f, True) ∧ ∀ w, L w = L' (f w)`. **The `∃ _h …, True` wrapper is
  load-bearing**: `TM2ComputableInPolyTime` has data fields (`tm : FinTM2`)
  so it is Type-valued; the wrapper makes the conjunct a Prop. Any V-A
  rewrite must preserve the pattern.
- `NPComplete L := InNP L ∧ ∀ M, InNP M → PolyTimeReducible M L` (:918).
- `TM2ComputableInPolyTime ea eb f` (Computable.lean:171): fields `tm`,
  alphabet equivs, `time : Polynomial ℕ`, and
  `outputsFun : ∀ a, TM2OutputsInTime tm (…ea a…) (some (…eb (f a)))
  (time.eval (ea a).length)`. **Key structural fact: the time bound is
  evaluated at `(ea a).length` — the encoded input length.** Under V-A with
  `ea = verifierEncoding v`, the joint |v|+|w| accounting falls out of the
  existing structure; no new bound machinery is needed for condition 2's
  shape.

Consumer inventory (blast radius of a body rewrite):

| Site | Status under V-A |
|---|---|
| `PolyTimeReducible.trans` (:219) | comp conjunct already sorry (:232, mathlib proof_wanted); pattern-matches old body → restate, keep sorry; V-A transitivity needs adapter-composition design — not required for the headline |
| `NPComplete` (:918) | text unchanged under option R1 |
| `Cook_Levin` part 2 (:5294) | inline sorry (:5300) → becomes `exact NP_reduces_to_SAT L hL` (removes one sorry) |
| `NP_reduces_to_SAT` (:6221) | the hardness engine: extracts `M_v` from `v.simulates`; `f w = encodeFormula (cookLevinFormulaPartial M_v (T w) ((x₀ w).length + B w) (x₀ w))` with `T w = verifyTime.eval(\|w\| + B w)`, `B w = certBound.eval \|w\|`, `x₀ w = replicate \|w\| false ++ [true] ++ w`. Legs 1–3 + formula-side leg 4 PROVEN (:6241+); only leg 4a computability sorry (:6239) |

Sorry baseline (6): :232 trans-comp, :755/:805 P_subset_NP simulates gaps,
:5197 SAT_in_NP simulates gap (G3), :5300 Cook_Levin inline, :6239 leg 4a.

**B. Representation: `verifierEncoding`.**

```lean
noncomputable def tmEncoding (M : SimpleTM) : BitString
noncomputable def polyCoeffBlock (p : Polynomial ℕ) : BitString
noncomputable def verifierEncoding (v : Verifier L) (w : BitString) : BitString
```

Layout (length prefixes unary with `true` terminator; self-delimiting by
structure):

| Block | Content | Size |
|---|---|---|
| q | unary q | q+1 bits |
| start, accept | unary positions in Fin q | 2(q+1) bits |
| blank | 1 bit | 1 |
| δ table | enumerate `(Finset.univ : Finset (Fin q)).toList`; per state s, per symbol b ∈ {false,true}: next-state unary position, written symbol 1 bit, direction 1 bit (L=0, R=1) | ~q(q+5) bits |
| certBound coeffs | unary natDegree; then `coeff i` unary for i ≤ natDegree | degree/coeff-dependent |
| verifyTime coeffs | same | same |
| LEN(w) | unary \|w\| + terminator | \|w\|+1 |
| w | raw bits | \|w\| |

Design constraints (load-bearing):

1. **v-prefix is w-independent.** All v blocks precede the w region; total
   length c_v does not depend on w. Required for condition 1's bound
   absorption (§E) and clean joint accounting.
2. **δ is enumerated, not abstracted.** `delta` is a function; the tape
   carries its graph over the full domain (q×2 entries). The machine reads
   entries positionally — no functional dispatch at runtime.
3. **Unary coefficients for now.** c_v is constant for fixed v and absorbed
   into time' via comp; binary encoding is only needed if a uniformity claim
   across verifiers is made later (§F) — deferred, not claimed.
4. **Witness consistency.** `verifierEncoding` extracts M via
   `Classical.choose` from `v.simulates`. The `NP_reduces_to_SAT` proof must
   `set M_v := Classical.choose v.simulates` (instead of an opaque `obtain`
   witness) so f's formula and the machine's parsed table reference the same
   SimpleTM term. Round-trip obligation R1 (§G) connects the sides
   propositionally.

**C. New definition shape — option R1 (replace body; recommended).**

```lean
noncomputable def PolyTimeReducible (L L' : DecisionProblem) : Prop :=
  ∃ (v : Verifier L),
    ∃ (f : BitString → BitString),
      (∃ _h : TM2ComputableInPolyTime (verifierEncoding v) (fun x => x) f, True) ∧
      ∀ w, L w = L' (f w)
```

- `NPComplete` (:918) text unchanged.
- The equivalence conjunct `∀ w, L w = L' (f w)` is syntactically identical
  to current — condition 3 holds by construction.
- f's type is unchanged (`BitString → BitString`): the reduction still maps
  w ↦ φ bits; only the machine's input adapter changes from `id` to
  `verifierEncoding v`.
- Alternative R2 (parallel `PolyTimeReducibleEnc`/`NPCompleteEnc` alongside
  the old): rejected — two NPCompletes is worse for the headline, and the old
  body is unprovable anyway (§9.26); keeping it live misleads. The old
  statement's mathematical content survives via §E.

**D. What leg 4a becomes.** The :6239 sorry retargets from
`TM2ComputableInPolyTime id id f` to
`TM2ComputableInPolyTime (verifierEncoding v) id f`. Everything else in the
proof is untouched. Machine obligation: parse c_v bits → reconstruct M_v's
table as tape-resident working values → Horner-evaluate certBound/verifyTime
coefficients at n = |w| → compute T w as a tape counter → emit formulaSize φ
bits driven by that counter (Mechanism 1 — probe-validated tape-driven loops)
→ output `encodeFormula φ`.

**E. Condition 1 — fixed-verifier specialization.**

Classical content: for each fixed verifier, a reduction f_v with semantic
equivalence and running time polynomial in |w| alone (constant depending on
v). Recovery:

```lean
theorem absorbAffineBound (time : Polynomial ℕ) (a b : ℕ) :
    ∃ time', ∀ n, time.eval (a + b * n) ≤ time'.eval n :=
  ⟨time.comp (Polynomial.C a + Polynomial.C b * Polynomial.X), fun n => by
    rw [Polynomial.eval_comp]⟩  -- (C a + C b * X).eval n = a + b*n

theorem cookLevin_fixed_verifier (v : Verifier L) :
    ∃ (f : BitString → BitString) (time' : Polynomial ℕ),
      (∃ _h : TM2ComputableInPolyTime (verifierEncoding v) (fun x => x) f, True) ∧
      (machine time on w absorbed: ≤ time'.eval |w| via absorbAffineBound with
        a = c_v, b = 2 — input length is c_v + 2|w| + 1) ∧
      ∀ w, L w = SAT (f w)
```

- The comp trick works for opaque c_v: eval lemmas compute
  `(C a + C b * X).eval n = a + b*n` definitionally; no case analysis on the
  constant. Monotonicity reparametrization (|enc| = c_v + 2n+1 vs c_v + n):
  eval is monotone in the argument for ℕ-coefficient polynomials — exact
  mathlib name to confirm at M4'; fallback: prove by natDegree induction.
- **Reading (i) vs (ii).** The specialization recovers bound absorption —
  running time poly in |w| with the v-dependent constant folded into time' —
  exactly the classical theorem's complexity content. It does NOT claim a
  machine taking w alone with enc(v) hardcoded into finite control: that is
  Gate 1's failed direction (§9.26), and the classical theorem never needed
  it either — "hardcoded in finite control" ≡ "available to construction",
  and FinTM2's only channel for control-relevant data of opaque size is tape.

**F. Condition 2 — complexity accounting + uniformity non-claim.**

Joint bound chain (all term-level over opaque fields):

- `B := certBound`; `Tpoly := verifyTime.comp (X + B)` — then
  `Tpoly.eval n = verifyTime.eval (n + certBound.eval n) = T w` exactly
  (`eval_comp`). The nested opaque evaluation is a single polynomial term.
- Machine steps(n) ≤ P(c_v, n, Tpoly.eval n) for an explicit arithmetic
  expression P derived from the formulaSize structure (parse ~linear in c_v;
  emission ~ formulaSize φ = O(T · width · q²)).
- A dominating `r : Polynomial ℕ` exists term-level via comp/scale/add over
  the opaque pieces — repo precedent: `polyTimeCompositionBound` (:192)
  builds r = p + q.comp(p+1) for exactly this kind of domination.
- `outputsFun`'s bound `time.eval ((ea a).length)` IS the joint bound by
  definition; the work is constructing `time` to dominate P.

**Explicit non-claim (owner's subtlety).** NPComplete's hardness conjunct
quantifies machines per-language: `∀ M, InNP M → ∃ v, ∃ f, ∃ machine …`. The
time polynomial may depend on v. We do NOT claim a single machine schema with
a single time polynomial working across arbitrary verifier descriptions (the
stronger uniformity result). Upgrading to that would require (a) binary
coefficient encoding so |enc(v)| is polynomial in v's description size, and
(b) a single r dominating all v jointly. Deferred; not needed for the
headline; claimed nowhere in this spec.

**G. Condition 3 — semantic equivalence + round-trip obligation R1.**

- f's definition (:6229) unchanged; equivalence conjunct syntactically
  identical; Steps A/B/C (:6241+) untouched; legs 1–3 library
  (`tableAssignment_satisfies_*`, `cookLevinCorrect_partial`, …) never
  mentions adapters — untouched.
- New obligation **R1 (round-trip):** for all M : SimpleTM, parsing the δ
  block of `tmEncoding M` reconstructs delta propositionally:
  `reconstructed s b = M.delta s b` for all s, b (funext over the enumerated
  domain; proved by list-structure induction over the enumeration —
  probe-stuck-terms territory, green). This connects machine-parsed tape data
  to proof-side M_v in outputsFun's output-equality obligation. R1 is a lemma
  about arbitrary M (no opacity): encoding builds blocks from M's fields,
  parsing reads them back; equality is structural.

**H. FinTM2 design constraint (model-level, owner-requested documentation).**

Recorded independently of the Cook–Levin work: **FinTM2's Stmt/stepAux
semantics impose a carry-vs-control distinction.** Opaque data can be carried
through execution (push/load/peek on stuck terms — probe-stuck-terms green)
but cannot determine control flow: iteration driven by opaque parameters
freezes stepAux (termination only at goto/halt; Nat.rec/match/decide on
opaque terms never iota-reduces), and parameter-sized state spaces break
induction chaining (§9.26 mechanisms 1–3). This is a **FinTM2-specific**
design constraint — not generalized to all Turing machine models (a model
with recursive step semantics or explicit program parameters could differ;
mathlib's zero non-trivial `TM2ComputableInPolyTime` instances suggest none
has been built). Practical rule for future FinTM2 work: parameter-dependent
iteration must route through tape fuel (counters constructed from
input-derivable data) or concrete literals — never through opaque Nat
control.

**I. Revised milestone plan (approved 2026-12-17; M1′ stage 1 landed — see
repair ledger UPDATE 13: probe-tape-peel green, encoding + parser round-trips
green in CookLevinBuilder.lean).**

Maps to the owner's architecture diagram (parser → transition table +
coefficients → tape-driven builder → φ(v,w) → equivalence + bound):

- **M1′ parser primitives**: unary block reads, LEN scans, δ-table
  reconstruction into tape-resident working values, coefficient-block reads;
  plus R1 round-trip. All probe-validated mechanics (tape-structure
  induction).
- **M2′ Horner from tape**: evaluate certBound/verifyTime coefficients at
  n = |w| → T w as a tape counter. Extends count_steps to opaque-coefficient
  fuel read from tape — data availability solved by the encoding, routing
  around the original §9.25 wall.
- **M3′ formula emission**: emit formulaSize φ bits driven by the parsed T
  counter (Mechanism 1); δ-dispatch constraints read positionally from the
  reconstructed table (§9.24 caveat applies unchanged).
- **M4′ bound bookkeeping**: construct time dominating P;
  absorbAffineBound specialization theorem; migration steps (R1 body swap,
  trans restatement, Cook_Levin part 2 := NP_reduces_to_SAT).
- Expected sorry delta after migration: :5300 removed; baseline 6 → 5 until
  leg 4a lands.

**J. Open questions for owner.**

1. R1 (replace body — recommended) vs R2 (parallel definitions)?
2. Unary coefficients now, binary only if uniformity is claimed later — agree?
3. Verifier restructure (explicit `tm : SimpleTM` field replacing the
   ∃-witness `simulates`) — deferred (recommended: keeps Verifier frozen per
   "legs untouched") or done now (eliminates Classical.choose from the
   encoding, cleaner long-term)?
4. Authorization to proceed with M1′ upon sign-off of this spec?


### 9.28 The multiplication wall and the V-A′ derived-counter resolution (2026-12-17, diagnosis — pending owner ruling)

**Trigger.** M3′ scoping pass against §9.27.D's pipeline ("Horner-evaluate
certBound/verifyTime coefficients at n = |w| → compute T w as a tape counter").
An obligation-level check of the Horner step against FinTM2's operational
semantics (StackTuringMachine.lean:157-168) found a resource-level wall —
sibling to §9.25 (control-flow freeze) and §9.26 (specialization failure), but
distinct: those were about *branching* on opaque values; this is about
*producing* runs of opaque length. Per UPDATE 10 governance, the finding is
recorded before machine code.

**A. Operational facts (all verified against mathlib source / green repo code).**

1. `push k f q` passes the register through unchanged (`stepAux q v …`) —
   pop→push→branch chains into ONE step (transfer + decision). Validated in
   M2′b green code (DA/DB phases).
2. `pop k f q` is destructive: stack := tail, register := f v head?. Empty
   pop → none (`delta_d0_halt` pattern).
3. `peek k f q` reads the head non-destructively but cannot advance: repeated
   peek sees only the head bit. Traversing a run of length L requires L pops —
   consuming it. **There is no duplication operation.**
4. One step = one chain terminating at the first branch/goto/halt: at most one
   decision per step; loop bodies between decisions have concrete push/pop
   counts fixed at construction time.

**B. The wall.** Unary multiplication of two opaque values a, b (producing a
stack run of length a·b) is not constructible in FinTM2:

- Every copy of a run consumes it (fact 3). Producing k copies requires k
  disjoint sources; sources are input bits or previously produced runs.
- Producing a run of length N requires N push events; variable-count production
  requires loops; loop termination is detectable only via stack-empty or
  branching on concrete popped bits. A loop fueled by an input run of length L
  iterates at most L times (self-produced fuel requires pushes, which require
  further loops — bottoming out in the same constraint).
- Hence no closed FinTM2 uniformly produces a·b bits from input fuel of size
  O(a + b) for opaque a, b. Each Horner step `acc := acc·x + cᵢ` requires
  exactly such a product (a run of length acc·x from runs of length acc, x).
- Binary does not escape: ripple-carry *addition* of tape-resident binary
  numbers is legal (branch on concrete bits; fuel = operand runs), but
  shift-and-add multiplication needs one fresh copy of the multiplicand per set
  bit of the multiplier — copying consumes — same wall for multi-bit
  multipliers.
- Corroboration (consistent, not proof): mathlib has zero non-trivial
  `TM2ComputableInPolyTime` instances (UPDATE 10); §9.23's "unary multiplication
  = repeated addition" was never stack-level validated.

**Status of the claim**: structural diagnosis at the level of §9.25 (mechanism
analysis against operational semantics), not a formal impossibility theorem. An
optional Gate-1-style confirmatory probe (naive repeated-addition Horner
attempt; expected to stick for the documented reason) is available on owner
request.

**C. What survives (validated mechanics — nothing already built is affected).**

- Peel-driven iteration over opaque-length INPUT blocks: M1′/M2′ green —
  ∀-family induction treats opaque lengths as induction variables. This is
  §9.25 mechanism 1's sanctioned solution: tape fuel.
- Transfer with register read (pop→push chains): M2′b green.
- Binary ripple-carry on concrete popped bits: legal by facts 1/4 (not yet
  built; available for index arithmetic if emission needs it).
- Term-level computation inside Stmt state functions for *data* values
  (δ-dispatch from tape-resident table entries) — §9.23 item 3, unchanged.

**D. Resolution V-A′ — derived-counter encoding.** The encoder
`verifierEncoding` is a noncomputable term-level mathematical function
(Classical.choose-based), not an algorithm. It may precompute derived scalars
and carry them as self-delimiting unary blocks; the machine peels them
(validated mechanism). Revised layout:

```lean
noncomputable def verifierEncoding (v : Verifier L) (w : BitString) : BitString :=
  tmEncoding (Classical.choose v.simulates)          -- unchanged (δ table)
    ++ encodeLenPref w                               -- unchanged (LEN(w) ++ w)
    ++ encLenUnary (v.certBound.eval w.length)       -- B block   (new)
    ++ encLenUnary (v.verifyTime.eval (w.length
         + v.certBound.eval w.length))               -- T block   (new)
```

- `verifierPrefix` loses the two coefficient blocks under V-A′ (dead weight:
  nothing evaluates them in-machine any more); removal is reversible if a later
  stage wants them as documentation.
- Further derived scalars (n = |x₀| + B w, width, cellSize, stride constants)
  can be appended additively as the emission design (M3′c+) discovers needs —
  blocks are self-delimiting; start minimal (B, T).
- R1-style round-trip: `readLenUnary_encLenUnary_tail` (PvsNP :4749, green)
  recovers each counter propositionally.

**Legitimacy.** Classical Cook–Levin computes T w = poly(|w|) with integer
arithmetic outside the TM construction; V-A′ places that scalar arithmetic in
the noncomputable encoder term because FinTM2 cannot host opaque arithmetic.
The machine still does the real work: parse the δ table, preserve entries and
w, peel counters, drive emission loops with peeled fuel, emit gadget structure
with δ-dispatched clauses. **Honesty line: scalars (B, T, n, strides)
precomputed; formula bit-structure machine-built.**

Condition 1 (fixed-verifier specialization) survives: for fixed v,
|enc(v,w)| = c_v′ + 2|w| + B w + T w + O(1), with B/T polynomial in |w| at
v-constants — time' absorbs constants via the §E comp trick; machine steps
≤ time.eval(|enc|), dominated by emission ~ formulaSize φ =
O(q²·T·(2T+n)) (§9.23 item 6) via composition over opaque pieces
(`polyTimeCompositionBound` precedent, PvsNP :193).

**E. Revised milestone plan (pending ruling).**

- **M3′a — δ preservation**: revise deltaTM's DA/DB phases to STORE entry bits
  (written symbol, direction, next-state position run) on a storage stack
  instead of identity-discarding them; extend trace lemmas. (UPDATE 15 note;
  prerequisite for emission's δ-dispatch.)
- **M3′b — w region + derived counters**: consume/preserve w (builderTM P0
  pattern, green at M0); peel B/T blocks with ∀-family peel traces. Small —
  proven mechanics only.
- **M3′c — emission stage 1**: initial gadget family (row-0 x₀ constraints) +
  index patterns; validate against #eval pins (§9.23 M2 discipline).
- **M3′d — emission stages 2–5**: transition gadgets (δ-dispatch from the
  preserved table), consistency/accept/head-uniqueness families, output drain
  to k₁.
- **M4′ — bound bookkeeping + migration**: time polynomial via comp/scale over
  opaque pieces evaluated at |enc|; R1 body swap (`PolyTimeReducible` with
  `ea = verifierEncoding v`); trans restatement; Cook_Levin part 2 :=
  NP_reduces_to_SAT.

**F. Owner decision points — RESOLVED (ruling 2026-12-17).**

1. **V-A′ ruling**: ADOPTED — derived-counter blocks (B, T) in
   `verifierEncoding`; coefficient blocks DROPPED from `verifierPrefix`
   (`polyCoeffBlock` + R1 head lemma retained as reversible documentation).
2. **Honesty-line confirmation**: CONFIRMED — encoder precomputes derived
   scalars; machine builds formula structure. Proceed with Lean work.
3. **Confirmatory probe**: RUN — `lean/probe-multiplication.lean` (green,
   198 lines). Verdict below.

**Probe verdict (§9.28 confirmation, 2026-12-17).** The naive repeated-addition
machine `naiveMulTM` (fuel markers from the a-block; per-marker addition round
transferring the stored b-run to the result) traces green at two concrete
instances via `native_decide`:

- (a,b) = (2,3): halts after exactly 15 steps with result run [T,T,T] — length
  3 = b ≠ 6 = a·b.
- (a,b) = (3,2): halts after 16 steps with result [T,T] — length 2 = b ≠ 6.

The machine computes `b`, not `a·b`: the first addition round exhausts the
stored b-run; every later round transfers nothing (empty-pop → none → immediate
exit). Unlike Gate 1's Part B (well-typed but frozen), the ∀-family product goal
is outright FALSE — refuted at concrete instances, a stronger evidence class.
Elaboration note recorded in the probe: structure-field projections
(`naiveMulTM.K`, `naiveMulTM.Λ`) do not unfold during TC synthesis; stack-index
literals and DecidableEq on projected fields must route through ascribed
projection defs (`resAt`, `labelAt`).

Wall CONFIRMED empirically for the strongest naive form; the §9.28.B fuel
argument covers the variants. V-A′ implementation landed same day: `certBlock`/
`timeBlock` + revised `verifierPrefix`/`verifierEncoding` + R1 lemmas
(`readCertBlock_enc`, `readTimeBlock_enc`) in CookLevinBuilder.lean, green.


### 9.29 The δ access-pattern wall — emission references the table T·(2T+n+1) times; single preserved copy insufficient (2026-12-17, diagnosis — pending owner ruling)

**Status:** M3′a blocked at design stage during grounding for the
preservation-format revision (§9.28.E). No machine code written. The finding
changes the encoding's shape — a theorem-level artifact that stretches the
confirmed honesty line — so it goes to the owner before implementation, per
the §9.25/§9.28 governance pattern.

#### A. Finding: reference counts are cell-major and family-major

The M3′a preservation design (§9.28.E: "store entry bits on a storage stack")
assumed emission could consult the δ table repeatedly from one preserved copy.
Grounding against PvsNP.lean shows the assumption is false under FinTM2's
destructive semantics:

- **Cells**: the transitions family is `(List.range T).flatMap (fun t =>
  (tablePositions T n).map (fun i => gadget_transition M T n t i))` —
  PvsNP.lean:3954 (`cookLevinFormulaPartial`), identically :1267
  (`cookLevinFormula`). `tablePositions T n` has length 2T+n+1 (:132-133).
  Cell count = **T·(2T+n+1)**.
- **Entries per cell**: every `gadget_transition M T n t i` (:1158-1195)
  enumerates all (q,s) ∈ states × symbols — **2q entries** — as a conjunction
  over three clause families: `transHeadLeaves` (conclusion slot selected by
  s′ = written symbol), `transArriveFromLeft` / `transArriveFromRight`
  (:1039-1088; skeleton selected by d = direction; the non-fixed branch's
  conclusion slot selected by q′ = next-state position).
- **Family-major bit order**: each cell's gadget is `foldr and tt
  (headLeaves ++ fromLeft ++ fromRight ++ [noHead])`; `encodeFormula`
  traverses the right-nested and-tree in list order. Emission cannot fuse the
  three families into one pass per entry without buffering.

Total δ references: **3 · T·(2T+n+1) · 2q reads** (unbuffered), each needing
(s′, d[, q′]) as runtime values to select skeleton branches and slot offsets
in emitted variable indices. The other formula families are δ-free:
`gadget_consistency` (:1253-1258) is per-cell uniqueness; `gadget_accept`
uses the parsed accept position; initial/headUniqueness likewise. The
transitions family is the sole δ consumer — and it consumes everything.

#### B. Why one preserved copy cannot serve repeated reads

The §9.28 operational facts apply with full force:

- `pop` destroys; `peek` cannot advance (head-only); no duplication exists
  (§9.28.A-B, empirically confirmed by probe-multiplication.lean).
- σ registers are concrete-finite at construction (closed machine): they can
  carry the current entry's bits within a pass, never all entries across cells.
- Tape below the head is consumed; no rewind operation exists.

Therefore each cell's scan consumes its copy: unbuffered emission needs
**3·T·(2T+n+1) copies** of the δ table; intra-cell buffering (fragment
staging) reduces this to **T·(2T+n+1)** but adds LIFO parity fiddling
(fragments pop reversed; restoration moves or O(k²) rescans — still
polynomial). A single preserved copy serves exactly one scan. M3′a as scoped
in §9.28.E is therefore insufficient, not merely suboptimal.

**Model-level framing:** classical Cook–Levin constructions assume a readable
tape — heads move, cells are re-readable at will. FinTM2's stack discipline is
the outlier; that is why mathlib carries zero non-trivial
`TM2ComputableInPolyTime` instances. This is the same constraint class as
§9.25 (opacity), §9.26 (specialization freeze), §9.28 (multiplication): a
machine-model artifact, not a proof bug. The three walls are one wall seen
from three angles: *FinTM2 has no random access and no duplication.*

#### C. Options

**(A) Encoder-provided δ replication — mechanically clean; recommended.**
`verifierEncoding` carries one δ-block copy per cell scan (unbuffered: 3 per
cell; buffered: 1 per cell). Size: each copy is O(q²) bits (per state, two
entries with unary position runs < q), so |enc| ≈ 3·T·(2T+n+1)·O(q²) —
polynomial in |w| at v-constants ✓ Condition 1 survives; the M4′ bound
actually gets cleaner (emission steps ~ formulaSize φ become linear-ish in
|enc| instead of dominating a tiny encoding). Emission consumes copies
sequentially via validated peel mechanics; branching on popped concrete bits
is legal control flow (§9.27.B constraint 2 preserved: positional reads, no
runtime function dispatch). **M3′a's preservation drops out entirely** — tape
copies serve emission directly; parse still consumes copy #0 to advance
(M2′b machinery reused unchanged). Honesty question for the ruling: replicated
δ data must count as "scalars" under the confirmed line. The machine still
builds every variable index (from counters), every tag, every skeleton branch,
the whole tree traversal; replication is data *availability*, not structure —
the same principle as V-A itself ("verifier data arrives on tape to be
control-relevant"), with the replication factor forced by the access pattern.

**(B) Intra-cell buffering variant.** Fragment staging cuts 3× → 1× per cell
but adds parity fiddling (see §B). Same ruling question as (A); a
constant-factor optimization only, viable later if |enc| accounting demands it.

**(C) Encoder-provided emitted fragments — rejected.** Pre-encoding clause
skeletons/indices crosses the honesty line outright: the machine would build no
formula structure. Not viable under the confirmed line.

**(D) Formula change / legs 1–3 reopen — rejected by §9.27.G.** The proven
legs never mention the adapter; changing φ or f invalidates that constraint
and re-opens settled work.

#### D. Revised milestones if (A) is ruled

1. ~~M3′a (δ preservation)~~ — **dropped**; no preservation revision needed.
2. Encoding revision: `verifierEncoding` layout with per-cell δ copies +
   B/T blocks; R1 lemmas extended to the replicated region (positional reads,
   same mechanics).
3. M3′b/c/d proceed per §9.28.E with emission reading tape copies directly.
4. **Open design item (no ruling needed yet):** index-arithmetic
   representation for emission — unary counters + concatenation strides handle
   opaque strides legally; conversion to `encNat` index form is M3′c design
   work that interacts with the replication factor.

#### E. Owner decision points

1. **(A) ruling**: accept encoder-provided δ replication (~T²·q² bits,
   polynomial at v-constants) under the honesty line? Recommended — the only
   mechanically clean route within the confirmed constraints (§9.29.C).
2. If (A): unbuffered first (3 copies/cell, simplest mechanics) or buffered
   (1 copy/cell, parity fiddling)? Unbuffered recommended; buffering is a
   later constant-factor optimization.
3. Noted for M3′c planning: stride/index representation (unary counters vs
   encoder stride blocks) — design work, not a ruling gate.

**F. Owner ruling — RESOLVED (2026-12-17): (A) IN, unbuffered first; (B) deferred; (C)/(D) rejected.**

Ruling rationale: replicated δ data qualifies as *scalars* under the established
honesty line. The distinction is between **providing data** and **providing
computation**. Option A provides: concrete δ values, one copy per required cell
scan — no precomputed transition results, no precomputed clause outputs, no
precomputed traversal or machine structure. The machine still performs the
actual work: constructs indices and tags; builds the transition skeleton;
traverses the encoded structure; consumes δ values sequentially; branches on
the concrete bits; emits the resulting clauses. *"Replication changes data
availability, not computational responsibility. The encoder supplies enough
material to make the computation possible; it does not perform the computation
on the machine's behalf."*

**Buffering deferred** — start unbuffered: simplest operational semantics; no
LIFO parity bookkeeping; the preservation argument becomes unnecessary; keeps
the machine's actual work visible. *"Don't optimize the access pattern before
establishing that the revised construction works."* Buffering remains a later
optimization that does not change the underlying construction.

**Preserved invariants (ruling condition 3):**

| Invariant | Requirement |
|---|---|
| Honesty | Replication supplies data, never precomputed computation. |
| Polynomial bound | Encoding size remains polynomial in (T,n), with verifier-dependent constants. |
| Operational fidelity | Every emitted clause must still be constructed by FinTM2's machine operations. |

**Size-accounting requirement (ruling condition 3, explicit):** distinguish the
polynomial in (T,n) from constants depending on the fixed verifier v; `q`, or
the replication factor hidden inside an O(q²), must not silently become an
input-dependent constant. Implemented as `verifierEncoding_length_bound`
(CookLevinBuilder.lean): the bound reads c_v + (2n+1) + (B+1) + (T+1) +
emissionScanCount·q·(2q+4), where c_v = |tmEncoding M_v|, B = certBound.eval n,
T = verifyTime.eval(n+B) are v-constants / v-polynomials at fixed v; the
per-copy bound q·(2q+4) (`encDeltaBlock_length_bound`) is stated separately and
multiplied through — q never hides inside the replication factor.

**Architectural consequence (owner):** *random access is not the same thing as
information availability.* FinTM2 doesn't need random access if its input
encoding supplies the necessary information in the order the computation
consumes it — a legitimate change in representation, not necessarily a change
in computational power. The honesty boundary lives here: if the encoder starts
arranging information according to the answers the machine is supposed to
compute, that crosses from data replication into computation outsourcing.

**M3′a retirement (owner's explicit request, for proof history):** M3′a ("store
entry bits on a storage stack") is **retired because its preservation assumption
was invalidated by the operational semantics — not because preservation itself
was disproven.** Preservation remains valid machinery (the validated peel /
transfer lemmas stand); it simply cannot serve emission's repeated-read access
pattern (§9.29.A-B). The retirement is a scoping fact about one milestone, not
a refutation of a technique.

**Implementation landed same day (green, 0 sorries, CookLevinBuilder.lean 1452 lines):**
- `simMachine v = Classical.choose v.simulates` (factored out; `SimpleTM.start : Fin q` forces 0 < q).
- `transitionCellCount v w = T·(2T+n+1)`; `emissionScanCount v w = 3·transitionCellCount` (unbuffered: three family scans per cell).
- `emissionCopiesAux δ k` — recursive concatenation so the positional drop structure unfolds definitionally; `emissionCopies v w = emissionCopiesAux (encDeltaBlock M_v) (emissionScanCount v w)`.
- `verifierEncoding v w = verifierPrefix ++ encodeLenPref w ++ certBlock ++ timeBlock ++ emissionCopies` — setup region then emission region; consumption order matches formula family order (the initial gadget consumes the w region first).
- R1 extension: `verifierEncoding_eq_setup_copies` (setup/emission split, rfl); `emissionCopies_drop_scan` — at scan offset j·|δ| the tape head is exactly one full δ block followed by the remaining copies; deltaTM's consumption lemmas apply to each copy in turn. Supporting first-principles lemmas: `drop_compose`, `drop_append_length`, `drop_emissionCopiesAux`.
- Size accounting: `encDeltaEntry_length_bound` (entry ≤ q+2), `encDeltaBlock_length_bound` (block ≤ q·(2q+4)), `length_emissionCopiesAux`, `verifierEncoding_length_bound` (explicit separation per ruling condition 3).
- Toolchain note recorded in-file: Lean 4's `Nat.add`/`Nat.mul` recurse on their *second* argument — `0 + m`, `n + 1 + m`, `0 * l` are stuck for variables; arithmetic normalization goes through simp/omega, never rfl.

**Next: M3′b** — machine stages consuming the setup region after parse (LEN-w peel → n; w-region retention for the initial gadget; T-block peel → transitions fuel; B-block handling), per §9.28.E as revised by this ruling.

**M3′b addendum (landed same day, green round 1):** `setupTM` — closed
parameterless machine, K := Fin 6 — consumes the setup region in
`(((T+1)+(B+1))+(n+1))+(n+1)` steps: S0 LEN-w peel → n markers; S1
marker-driven w retention (reversed, stack 4); S2 B-block discard peel; S3
T-block peel → T markers (stack 5). Stacks 2/3 carry deltaTM's inherited
start/accept markers **untouched** — Fin 6 chosen over Fin 4/bStk specifically
so the M4′ composition handoff is design-correct from the start. Pipeline
theorem `setupTM_steps`; new induction shape: S1 inducts on `w` itself (the
marker run mirrors the bit list), ledger bridged via `List.reverse_cons`. See
UPDATE 20.

### 9.30 Index-production architecture for emission (M3′c scoping) — 2026-12-18

**Status:** Scoping complete; architecture ruling requested. This is NOT a
§9.28-class wall — emission is computable and every needed operation exists as
validated primitives in composition. What grounding surfaced: (i) fuel gaps
after setupTM, (ii) a counter-representation choice with encoding-size and
honesty-boundary implications, (iii) two unvalidated composite mechanics.

#### A. Grounded facts

**Variable-index structure** (PvsNP :931-957):

- `posOffset T i = (i + T + 1).toNat` ∈ [1, 2T+n+1] for in-range i
- `cellIndex T n t i = t·width + posOffset T i`, width = 2T+n+3
- `headVar = cellIndex·cellSize`; `stateVar = cellIndex·cellSize + 1 + j.val`;
  `symVar = cellIndex·cellSize + 1 + q + b`; `cellSize = q + 3`
- Emitted form: var node = `000 ++ encLenUnary(|encNat n|) ++ encNat(n)` —
  big-endian binary (:4277-4294, :4303-4304)

**Family reference table** (`cookLevinFormulaPartial` :3952-3960):

| Family | Rows referenced | Per-cell content | Notes |
|---|---|---|---|
| initial_partial | 0 only | sym, head, state(start) | no cross-row refs — narrowest slice |
| transitions (t < T) | t, t+1 | 2q clauses × ~6 vars + noHead | every conclusion crosses rows |
| consistency (t ≤ T) | single row per clause | stateUniqueness q² ordered pairs + symbolConsistency | j₂<j₁ pairs → negative offsets |
| accept | T only | head, state(accept) | single row |
| headUniqueness (t ≤ T) | single row per clause | atLeastOne + ~width²/2 exclusions | ascending pairs — positive strides |

**Output discipline** (Computable.lean :108-133): `TM2OutputsInTime` =
`EvalsToInTime` from `initList` (input on stack k₀) to `haltList` (output list
on stack k₁). setupTM's stack 1 (drained n-markers) is the natural output
accumulator; drain-reversal at halt (P9 pattern, §9.23 fact 5).

**Fuel inventory after setupTM halts:**

| Quantity | Status | Source |
|---|---|---|
| T | ✓ markers | stack 5 (S3) |
| n | ✓ re-countable | peel stack-4 w bits into a counter |
| start/accept positions | ✓ markers | stacks 2/3 (inherited, untouched) |
| δ copies | ✓ on tape | emissionCopies region |
| **q** | ✗ missing | consumed by deltaTM's δ enumeration; NOT recoverable — entry count per copy = 2q requires q (circular); δ positions ns.val < q but no reliable max |
| **cellSize = q+3 strides** | ✗ missing | derived from q |
| **width·cellSize cross-row offset** | ✗ missing | product of sums (2T+n+3)(q+3) |
| **binary digit production** | ✗ unvalidated | encNat-format conversion mechanics |

#### B. The three sub-problems

**B.1 q fuel.** Every stride and slot computation touches q (cellSize = q+3;
symVar slot 1+q+b). No recovery path from remaining tape/stacks (§9.29
replication covers δ data, not q). → The encoder must provide q as a scalar
block — admissible under the V-A′ honesty line ("encoder precomputes scalars").
Format options: `encLenUnary q` (machine peels into markers; cellSize run =
peel + push 3 more ✓ cheap) or direct `encLenUnary (q+3)` stride runs.

**B.2 Stride architecture / counter representation.** The index value must
exist in emit-ready form at every reference point. Two candidate
representations:

- **Route U (unary counter)** — rejected, recorded for completeness: index as
  marker run; strides append runs; emission then requires unary→binary
  conversion per reference (repeated halving ≈ O(N) steps × log N halvings ≈
  O(T·q·log) per index — dominated), and cross-row offsets need product-scale
  replicated runs (~O(q²T²w) encoding bits). Loses on both mechanics and size.

- **Route B (binary counter + ripple-carry)** — recommended: the counter is a
  bit stack holding the actual variable-index value; advances are ripple-carry
  additions of stride patterns; emission = digit reversal (LSB-first
  accumulation → big-endian output; validated reversal pattern) + length prefix
  maintained alongside. Stride patterns are log-scale blocks
  (|width·cellSize| ≈ log₂(T·q)+2 bits); per-use replication is O(R·log(Tq))
  ≈ formula scale ✓. Unvalidated primitive: ripple-carry addition over stacks —
  composed of validated primitives (pop/push/branch on concrete bits),
  probe-worthy Gate-1 style. This is §9.23 fact 4's own answer ("encNat binary
  big-endian emission = ripple-carry addition over the binary counter
  representation"), now with the fuel source made explicit.

  **Honesty-boundary question (ruling requested):** stride patterns are
  encoder-computed products (width·cellSize in binary). Precedents: §9.28.F
  "encoder precomputes scalars, machine builds structure"; §9.29 ruling
  "replication changes data availability only" + invariant "the machine still
  constructs indices". Reading: geometric constants are scalars; the machine
  still performs every addition (index construction) and all skeleton/slot/
  branch mechanics. Explicit confirmation requested that binary stride patterns
  sit on the scalar side of the line — this is the architecture's closest point
  to §9.28's rejected in-machine multiplication, so the ruling should be
  explicit rather than inferred.

  **Fallback if pattern provision is rejected (route U-a):** unary product runs
  replicated per row jump — all-additive mechanics, no ripple-carry, but
  encoding ~O(q²T²w) and the per-emission conversion cost stands. Dominated but
  sound; kept as the conservative option.

**B.3 Binary production / encNat.** Route B makes emission natural (counter
digits ARE the output format; reversal for big-endian). Two mechanics flags:

- **Negative offsets:** consistency's stateUniqueness enumerates ordered pairs
  j₁≠j₂ including j₂<j₁ → subtraction (borrow mechanics) or re-anchoring
  (emit from a per-cell base with positive offsets). Design-level resolution;
  mechanics exist either way.
- **Dir-conditional patterns:** fromLeft/fromRight conclusions branch on δ dir
  bits — skeleton/stride pattern blocks may need L/R variants; the encoder-block
  ↔ machine-program correspondence must be exact (R1-style positional invariant
  per block region, §9.29 pattern).

#### C. Size accounting preview (owner mandate: explicit separation)

Candidate encoding additions under route B, v-constants vs input growth
separated:

- q block: `encLenUnary q` — q+1 bits, one-shot (v-constant).
- Stride pattern blocks: log₂(T·q)+O(1) bits each; replication count = emission
  use count ≤ R = O(max(q², w²)·T·w′), w′ = 2T+n+1 — input-dependent growth,
  bounded at formula scale already licensed by `encodeFormula_size_bound`
  (20·formulaSize, proved ✓).
- No product-scale unary runs under route B (route U-a's ~O(q²T²w) recorded for
  comparison).

Full accounting with explicit per-block bounds lands with the encoding revision
implementing the ruling (UPDATE 19 discipline maintained: q and replication
factors stay visible, never hidden inside O-notation).

#### D. Recommended sequence

1. **Ruling** on E1-E4 below.
2. **Probe:** ripple-carry addition over stacks, Gate-1 style — small-instance
   pins via `native_decide` (pattern + carry chains; borrow case if negative
   offsets are chosen). Mirrors probe-multiplication discipline: concrete
   instances, refutation-friendly, before full commitment.
3. **M3′c-1:** initial-gadget emission (row 0 only — no cross-row refs): q-fuel
   peel, position enumeration from T/n fuel, binary counter advancing by the
   +(q+3) stride, per-cell emission with reversal + length prefix; uniform
   trace lemmas tying emitted bits to `encodeFormula` of the initial family,
   pins validating mechanics.
4. **M3′c-2:** transitions family (cross-row strides per ruling) + consistency
   + accept + headUniqueness families.
5. **M4′:** bound assembly — emission step cost O(R·log) ripple-carry + skeleton
   pushes, absorbed into the affine bound anchored at verifierPrefix (UPDATE 19
   accounting).

#### E. Decision points

- **(E1)** Route B (binary counter + encoder stride patterns + ripple-carry) vs
  route U-a (unary replicated product runs)? **Recommend B.**
- **(E2)** Honesty boundary: are encoder-computed binary stride patterns
  "scalar provision" (admissible) or "computation outsourcing" (reject → U-a)?
  Precedent analysis in B.2; explicit ruling requested.
- **(E3)** q block format: `encLenUnary q` (machine derives cellSize) vs direct
  `encLenUnary (q+3)` runs? **Recommend the former** (one block; derivation is
  validated push mechanics).
- **(E4)** Negative-offset resolution for stateUniqueness pairs: borrow
  mechanics vs per-cell re-anchoring? Design-level — defer to M3′c-2 unless a
  preference exists.

No machine code written this turn; no encoding changes made pending ruling.
Milestone state: M0–M2′ ✓, V-A′ ✓, §9.29 replication ✓, M3′b ✓ (fb64bc1);
M3′c blocked at the architecture ruling per governance pattern (§9.28.F,
§9.29.F precedent).

#### F. Owner ruling (2026-12-18) — RESOLVED; Gate-1 probe GREEN

**E1 = B (APPROVED).** Binary counter + stride patterns + ripple-carry.
"Output is already binary. Introducing unary product runs would create an
unnecessary representation conversion whose cost is paid repeatedly." The
approved structure: encoder supplies stride patterns → machine initializes its
counter → machine performs ripple-carry addition → machine derives positions →
machine emits big-endian `encNat` digits. "This preserves the distinction
between supplying constants and performing arithmetic."

**E2 = IN, with an explicit boundary.** Encoder-provided stride patterns are
admissible under the existing honesty standard:

| Encoder provides | Machine performs |
|---|---|
| Binary representation of stride constants | Counter initialization |
| Replicated scalar data | Ripple-carry addition |
| Fixed parameters derived from the formula dimensions | Position enumeration |
| Input encoding material | Slot construction and branching |

"The machine must not receive precomputed position sequences, reference
indices, or completed offsets. **The encoder may provide operands. It may not
provide the results of the machine's computation.**" Rationale: multiplication
is precisely where the temptation to move computational work into the encoding
becomes strongest. "Don't prohibit useful representation choices. Prohibit
outsourcing the operation being analyzed."

**E3 = q-only block (APPROVED).** `encLenUnary q`; the machine derives
cellSize = q+3 via already-validated stack operations. Avoids duplicating
derivable information, keeps the encoding interface smaller, makes the machine
responsible for the derived quantity, preserves one-shot verifier-constant
separation.

**E4 = DEFERRED to M3′c-2.** No commitment to borrow mechanics before the
positive-offset construction is established. Provisional preference: per-cell
re-anchoring, provided it introduces no hidden structural assistance from the
encoder. Negative offsets must remain machine-derived, not supplied as
completed references.

**New standing invariant (owner mandate):** *"Representation assistance must
not become computational assistance."* Every supplied encoding component must
be classifiable as one of: (1) input data; (2) fixed verifier-dependent scalar;
(3) replicated availability of input data. Anything representing a completed
machine-derived result needs separate justification. This gives future design
decisions a consistent test instead of reopening philosophical debate per
representation choice.

**Authorized sequence:** Gate-1 arithmetic probe (single-bit carry, multi-bit
propagation, max-width carry, borrow preliminary) → M3′c-1 initial gadget
(row-zero-only emission, q-fuel peel, T/n position enumeration, binary counter
+ reversal emission, uniform trace lemmas) → M3′c-2 remaining families
(transitions, cross-row offsets, negative-offset resolution, uniqueness
families) → M4′ bound assembly (polynomial bound without collapsing verifier
constants and input-dependent growth). Constraints: don't touch the formula,
don't reopen M3′a, don't optimize the representation before c-1 is proven.

**Probe verdict: GREEN** (`lean/probe-addition.lean`, round 2, 0 sorries).
addTM + subTM with wide register σ = Option Bool × Option Bool × Bool — full
adder/subtractor as term-level functions inside push/load state functions
(§9.23 fact 3's mechanism): no scratch stacks, no arithmetic case branching.
All owner-listed cases pass via native_decide: P1 single-bit carry (1+1=10),
P2 multi-bit propagation (7+1=1000, carry chain bits 0–2), P3 max-width carry
(7+7=1110 + carry-out extends width), P4a clean borrow (4−1=3), P4b borrow
chain (0−1, flag propagates all bits). Findings: step cost n+2 per n-bit
addition (exhaustion-detection step — round-1 hand-trace omitted it;
native_decide caught it immediately); bit order confirmed (LSB-first pushes
land MSB-first at head = big-endian encNat List order, no reversal pass for
per-index digits); E4's both options primitive-validated; E2 boundary holds
structurally in the probe. See UPDATE 22.

### 9.31 M3′c-1 grounding: fuel gap, preservation theorem, stride-fuel fork (2026-12-18)

Status: **BLOCKED at design ruling.** Grounding for the authorized M3′c-1
(initial-gadget emission) surfaced one factual gap and two structural facts.
No machine code written; no encoding changes made pending ruling. Governance
pattern per §9.28.F / §9.29.F / §9.30.M3′c precedent.

#### A. The fuel gap (factual, fix identified)

The reduction target (this doc :1727-1729, :2108):

    f w = encodeFormula(cookLevinFormulaPartial M_v (T w) ((x₀ w).length + B w) (x₀ w))
    x₀ w = false^{|w|} ++ [true] ++ w        n = |x₀ w| + B w = 2|w| + 1 + B w

The initial family's position range is tablePositions T n with
W = 2T+n+1 = 2T+2|w|+B+2 positions, and per-position branches read:
i < 0 → symVar(blank); 0 ≤ i < |x₀| → symVar(x₀[i]); |x₀| ≤ i < n → tt;
i ≥ n → symVar(blank). Region decomposition (all marker-fueled sequential
loops — no numeric comparisons needed):

| Region | Positions | Count | Fuel |
|---|---|---|---|
| A: i < 0 | k ∈ [0,T) | T | stack-5 T-run |
| B0: i = 0 | k = T | 1 | first x₀ bit + start markers (stack 2) |
| B′: 0 < i < \|x₀\| | k ∈ (T, T+\|x₀\|) | 2\|w\| | x₀ source stack (fuel + bits) |
| D: \|x₀\| ≤ i < n | — | **B** | **B markers — NOT PRESERVED** |
| E: i ≥ n | k ≥ T+n | T+1 | T-run copy + 1 |

Total: T + 1 + 2|w| + B + (T+1) = W ✓.

**The gap:** setupTM S2 is a pure discard peel (CookLevinBuilder.lean:1506,
"B-block discard peel (advance only)"). After setupTM halts, B exists nowhere.
Region D fuel and the W total both need it. §9.30's fuel inventory row
"n ✓ re-countable from stack-4 w bits" conflated n with |w| — wrong:
n = 2|w|+1+B.

**Fix identified (surgical, step-count preserving):** S2 retention variant —
push a false marker per peeled B bit instead of discarding. The pop/branch/push/goto
chain stays ONE step per bit (transparent chaining, §9.23 fact 2), so
setupTM_steps' S2 = B+1 count is unchanged; only the postcondition changes
(stack holds B markers at halt). Stack-1 home is free at S2 time (S0 peeled
LEN-w into it; S1 consumed those markers as fuel). If the |w|-run must also be
preserved (for x₀ falses — see C below), Fin 6 forces a choice: either K grows
to Fin 7 for setupTM (mechanical lemma churn across setup_s*_lemmas + sStk) or
S1 switches to push-back retention (pop marker → use → push back, still 1
step/bit) freeing stack 5's schedule — both viable; ruling F2 below.

#### B. The preservation theorem (structural)

Grounding the emission loop exposed a hard constraint on persistent counters:

1. **Consuming advancement destroys both operands.** Ripple-carry addition
   (probe-validated) pops digits from counter C and stride S, pushes sums to R.
   After one pass, C and S are empty.
2. **Flip-restore recovers C but not S.** Draining R back into C restores the
   counter (LSB-first ✓) — validated pattern — but S stays consumed.
3. **Stack copies reverse orientation; restoration consumes the copy.** A
   drain-copy of S produces an MSB-first copy (wrong for consumption); restoring
   the original from the copy empties the copy. Two stacks cannot both survive a
   consuming operation plus restoration.
4. **Emission consumes its source.** Full-digit emission drains the counter;
   after emission the value exists only in the output accumulator (buried,
   inaccessible). Nonzero-offset emission permanently advances C unless a
   preserved copy exists — and subtraction mechanics do not exist (negative
   offsets are E4-deferred precisely because they're hard).

Consequence: **per-cell stride fuel must come from one of exactly three
sources** — encoder replication, machine-side regeneration from a preserved
non-consumable source, or per-cell re-derivation at O(q·log) cost. There is no
fourth option within FinTM2 stack discipline. (The wide-register finding does
not help: σ is finite by constraint; multi-bit stride cannot live in registers.)

One escape hatch exists and is probe-relevant: **push-while-consuming
retention** — when consuming a unary run as fuel, simultaneously push each
consumed marker onto a restore stack; after the loop, drain restore-stack back.
The run survives at O(length) extra steps per use. All markers in a run are
identical (false), so orientation is irrelevant for unary runs ✓. This makes
machine-side regeneration viable where naive consumption would not be.

#### C. What emission needs from data (complete inventory)

| Need | Value | Source | Status |
|---|---|---|---|
| q | state count | E3 block (encLenUnary q) | encoding revision pending |
| M.blank bit | symVar slot for i<0 / i≥n | **nowhere after setupTM** — header consumed it | NEW scalar block needed (invariant class 2: fixed verifier-dependent scalar ✓ admissible under the standing invariant test, but a new interface element) |
| x₀ bits | region B′ | stack-4 w (reversed) + constants | buildable: drain stack 4 → source (w bits), push true, push \|w\| falses — **but \|w\|-run was consumed by S1**; falses need fuel → re-count or S1 retention variant |
| start.val | B0 stateVar offset | stack-2 markers ✓ | inherited; unary→binary via increment loop (one-shot, O(start·log)) |
| T | region A/E fuel | stack-5 ✓ | inherited; region E needs a second T-run → push-while-consuming retention or encoder replication |
| B | region D fuel + W | **discarded by S2** | fix A above |
| n = 2\|w\|+\|x₀... | region boundary bookkeeping | derived additively from preserved runs | no numeric comparison needed if regions are sequential loops ✓ |

Note the x₀ construction subtlety: source stack must pop as
x₀[0], x₀[1], … — built by pushing in reverse (w bits first from draining
stack 4, then true, then |w| falses on top). The falses' fuel is the only
missing piece.

#### D. The stride-fuel fork (ruling required)

Per-cell base advancement B(k+1) = B(k) + (q+3) consumes its operands (B.1).
Three routes, exactly matching the preservation theorem's escape hatches:

**Route R1 — machine-side regeneration (E3-strict).** Encoder supplies only
the q block. Machine builds bin(q+3) once at phase start via increment loop
(consume unary run one marker at a time, each = one validated +1 advancement
with flip-restore; new composite but assembled entirely from probe-validated
primitives). Per cell: rebuild the stride pattern from the preserved q-run via
push-while-consuming retention (O(q·log(Tq)) steps/cell), then one emitting
advancement. Total O(W·q·log(Tq)) steps — polynomial, M4′-absorbable. No new
encoding components beyond q + blank. Heaviest new mechanics: increment-loop
conversion, tail-phase advancement (operand width mismatch — stride shorter
than counter for late cells; term-level full-adder extension with b := false),
flip-restore cycles.

**Route R2 — encoder-replicated stride patterns (E1-literal).** E1=B's approved
text says "Encoder supplies stride patterns"; E2's table row 1 admits "binary
representation of stride constants." Encoder supplies a replicated region: W
copies of bin(q+3) (~log₂(q+3)+1 bits each; total W·(log q+2) bits — negligible
against emissionCopies' ~T·W·q² scale). Machine advances with the probe-validated
primitive directly: lightest machine (no conversion, no retention tricks),
O(W·log(Tq)) steps. **Tension with E3's letter:** "No reason to encode both q
and q+3" — R2 encodes the derived quantity's binary form W times. The q block
would still be needed for… nothing under R2 (symVar offsets could also be
replicated patterns or machine-derived from replicated stride − 3 ✗ no
subtraction). R2 makes E3's q-block vestigial or redundant — that is the
architectural smell to rule on.

**Route R3 — hybrid: machine derives once, encoder replicates the derived
pattern.** Machine builds bin(q+3) once (increment loop, one-shot O(q·log q));
encoder supplies W copies of… no — encoder cannot supply what it does not
know without computing cellSize itself ✗. R3 collapses into R2 with extra
steps. **Rejected on inspection** — recorded for completeness.

#### E. Cost comparison (for the ruling)

| | R1 (machine regen) | R2 (encoder stride region) |
|---|---|---|
| New encoding components | q block + blank bit | q block?? + blank bit + W×bin(q+3) region |
| E3 compliance | strict | letter violation (encodes derived cellSize form) |
| §9.29 precedent | n/a | replicated scalar data — admissible class |
| New machine mechanics | increment-loop conversion, tail phase, retention cycles | tail phase only |
| Steps | O(W·q·log(Tq)) | O(W·log(Tq)) |
| M4′ bound impact | polynomial ✓ (q is verifier constant) | polynomial ✓ (tighter) |
| Honesty optics | machine does all derivation | encoder supplies operands per cell — E2 boundary holds (operands, not results) but the "machine derives positions" clause of E1=B weakens |

Both routes preserve the standing invariant ("representation assistance must
not become computational assistance"): under R2 the encoder supplies operand
patterns, the machine still performs every addition and emits every digit.
The difference is where bin(q+3) comes from and how much new mechanics the
machine carries.

#### F. Decision points (owner ruling requested)

**F1 — Stride-fuel route: R1 or R2?** R1 keeps E3 strict and puts all
derivation in-machine at O(W·q·log) cost; R2 is mechanically lightest and
follows E1's literal "encoder supplies stride patterns," but encodes the
derived cellSize form W times against E3's letter. Recommendation: **R1** —
the standing invariant's spirit and E3's explicit "machine derives cellSize"
both point machine-side, and O(W·q·log(Tq)) is polynomial with q a fixed
verifier constant (M4′ absorbs it; the bound need not be tight). But R2 is
defensible on E1's literal text — owner's call.

**F2 — setupTM retention revision.** Region D needs B preserved; x₀ falses need
|w| (or a re-count); region E needs a second T-run. Options:
(i) Fin 7 for setupTM: S2 retains B on stack 6, S1' push-back retains |w|-run
on stack 1, S3 keeps T on stack 5 — mechanical lemma churn (~50-80 lines),
step counts unchanged (push-back/push-marker chains stay 1 step/bit).
(ii) Stay Fin 6: S2 retains B on stack 1 (free at S2 time); |w|-run re-counted
at emission start by draining stack 4 into markers… ✗ destroys w data — NOT
viable without a scratch dance; region E's second T-run via push-while-consuming
retention during region A ✓ viable. Net: (ii) works only if x₀ falses get fuel
another way — e.g., blank-bit block carries |x₀|… no, that's input-derived ✗.
Actually (ii) variant: S1' push-back on stack 1 (|w|-run retained), S2 retains B
on stack 5 (free until S3), S3 retains T on… stack 1 is taken by |w| ✗ — Fin 6
cannot hold {|w|-run, B-run, T-run, start, accept, w-reversed} plus tape and
working stacks simultaneously. **Recommendation: (i) Fin 7** — the churn is
mechanical and the stack budget is honestly sized. (Emission stage itself needs
more stacks than setupTM regardless — Fin ~12-14 for C/D-counters, offset slot,
restore scratch, output accumulator, lenFuel, x₀ source, fuel runs — noted for
M4′ composition contract.)

**F3 — blank-bit scalar block.** Initial family emits symVar(blank) for i < 0
and i ≥ n positions. M.blank is consumed with the header; emission needs it as
data. Proposal: single-bit block (or encLenPref'd 1-bit list) adjacent to the q
block, classified under the standing invariant as class 2 (fixed
verifier-dependent scalar). Admissible by the owner's own test, but it is a new
interface element — confirming here so the encoding revision is ruled complete
in one pass.

**F4 — acceptance-criteria mechanics (no ruling needed, recording for trace).**
Criterion A (trace correspondence) will be stated as list equality
emitted-bits = encodeFormula(gadget_initial_partial M T n x₀) under the
reversed-push extraction convention, plus per-region prefix decomposition
lemmas (region j's bits occupy computed stream offsets — uniform in region
index). Criterion B (fuel accounting) will carry exhaustion steps explicitly:
every advancement/peel loop contributes (iterations + 1) with the +1 visible
as a separate ledger term, per the n+2 probe finding — no silent absorption.

#### G. Milestone state

M0–M2′ ✓, V-A′ ✓, §9.29 replication ✓, M3′b ✓ (fb64bc1), Gate-1 probe ✓
(2b3f8d7). M3′c-1 blocked at F1-F3 pending ruling. Formula untouched; M3′a
stays retired; no representation optimization beyond what the ruling selects.

#### H. Ruling implemented (2026-12-18) — encoding revision + Fin 7 setupTM + emission probe GREEN

Owner approved F1=R1, F2=(i) Fin 7, F3=blank-bit block, F4=criteria mechanics
("go"). Implementation landed in three parts:

1. **Encoding revision** (`CookLevinBuilder.lean`): `qBlock v = encLenUnary q`
   and `blankBlock v = [true] ++ [blank]` (delimiter-first; a bare bit would be
   confusable with a unary terminator when blank = false) inserted between
   timeBlock and emissionCopies in `verifierEncoding`. Size bound extended with
   explicit terms `((simMachine v).q + 1) + 2` — the v-constant/input-growth
   separation of §9.29.F invariant 2 is preserved term-by-term.

2. **setupTM Fin 7 rewrite (F2-(i) literal)**: K := Fin 7; S0 peels LEN-w into
   stack 6 (ctrl); S1′ consumes ctrl markers while retaining w reversed on
   stack 4 AND pushing a fresh marker onto stack 1 — the |w|-run preservation
   home (push-back retention; pop/pop/push/push/goto chain stays 1 step/bit);
   S2 retains B markers on stack 6 (free again after S1′ drains it); S3
   unchanged. Step counts unchanged: n+1, n+1, B+1, T+1. Pipeline postcondition
   now holds BOTH runs at halt: |w|-run stack 1 (region-A fuel), B-run stack 6
   (region-D fuel). New ledger shape: `rep_false_succ_append` applied to the
   retained run; lesson recorded — this mathlib's default simp set does not
   normalize `replicate (n+1)`, so `List.replicate_succ`/`List.cons_append`
   must be passed explicitly.

   **Governance note (proof history):** an intermediate implementation used Fin 6
   with stack-1 reuse (B markers on the drained n-marker stack). It compiled
   green but deviated from the F2 ruling — and §9.31.F2's own analysis shows
   option (ii) is not viable without a scratch dance for |w| fuel (draining
   stack 4 destroys w data; Fin 6 has no free restore stack). Replaced with the
   literal Fin 7 layout before commit. The deviation was caught at doc-sync,
   not by the compiler — recorded because "green" is not "ruled."

3. **`probe-emission.lean` GREEN round 1** (438 lines, 0 sorries): validates
   the two new M3′c-1 composites before assembly.
   - `buildTM` (V3 core — unary→binary conversion): consume a marker run one at
     a time; each marker = one validated +1 advancement of an accumulator
     initialized to [false]. Pins: bin(1) @ 7 steps, bin(2) @ 14.
   - `emitTM` (V1 core — emitting preservation pass): advance C by P while
     pushing sums → O, ORIGINAL C digits → preservation stack (some-pops only),
     digit count → lenFuel; termination = both pops none in the same iteration;
     carry-out digit + reversed length prefix; restore C ← preservation.
   - Pins: E1 C=bin(6)+offset bin(2)→8 @ 15 steps; E2 passthrough→6 @ 14;
     E3 cell-0 edge (C=[f], S=bin(3)) @ 10 — the w_S > w_C direction.
   - `haltStep` #eval harness confirmed ALL hand-traced counts on the first
     run (7/14/15/14/10) — the probe-multiplication debug loop, formalized.
   - **Encoder cross-checks (criterion A atomic shape):** pinned output lists
     are definitionally `encodeLenPref ∘ encNat` of the emitted values using
     PvsNP's own encoder definitions (`e1/e2/e3_target_is_encoder_output`,
     plus `encNat 0 = [false]`). Machine-emitted segment = encoder-produced
     segment per bit, not merely final-list size.

   Design corrections the probe validated (carried into emitInitialTM):
   - **Unified both-pop loop** replaces separate main/tail labels: a tail label
     that re-pops loses the digit popped by the previous iteration when one
     operand exhausts first. Validated in BOTH width directions (E1: w_C > w_S;
     E3: w_S > w_C with no preservation push).
   - **Branch-duplicated preservation:** the P-stack push happens only when C's
     pop yielded `some` — unconditional pushes would append spurious falses and
     corrupt exact-width restore.
   - **Carry staleness discipline:** σ.carry must be false at pass entry;
     callers reset it (in emitInitialTM: one combined `load` setting ret and
     carry — zero extra steps via transparent chaining). buildTM resets in its
     LOOP body before each advancement.
   - **Exact-width invariant is load-bearing:** every operand stack holds
     exact-width binary (MSB = 1); then lenFuel = bl(v) exactly (max-width side's
     MSB guarantees v ≥ 2^(max-1); carry-out accounts for v ≥ 2^max). Cell 0's
     C = [false] is the only non-exact-width state, and there the pattern side
     is max-width.
   - **Criterion B discipline:** every loop's termination is a visible
     pop-returns-none iteration; pin counts carry those +1s explicitly (E1
     decomposition in the probe verdict block). M4′ absorbs them as ledger
     terms, not informal constants.

Next: M3′c-1 assembly — emitInitialTM bodies (region loops, skeleton tag pushes,
x₀ source construction from stack 1/stack 4 fuel, q-peel into cellSize = q+3 via
buildTM, blankSlot consumption), then the trace-correspondence lemmas tying each
emitted initial-family bit to its encodeFormula position. Formula untouched;
M3′a stays retired.

### 9.32 M3′c-1 assembly grounding: the walk-direction fork (2026-12-18)

Status: **BLOCKED at design ruling.** Assembly grounding for the authorized
M3′c-1 traced the emission target bit-exactly and surfaced a structural fact
no existing ruling covers. Per governance pattern (§9.28.F, §9.29.F, §9.30.F,
§9.31.F precedent), no machine code written against unresolved architecture.

#### A. The target, traced exactly

`gadget_initial_partial M T n x₀` (PvsNP.lean:3945) = `foldr and tt` over
`(tablePositions T n).map cell`. With `tablePositions T n = range (2T+n+1)
map (k ↦ k−T)` (PvsNP:132), the formula's encoding stream is:

    S = A₀ C₀ A₁ C₁ … A_{W−1} C_{W−1} TAIL,  W = 2T+n+1
    A_k = [f,t,f] (and-tag),  TAIL = [t,f,f],  C_k = enc(cell_k)

Each cell (`gadget_initial_partial_cell`, PvsNP:3925) = `and symClause
headClause`:

| region (by i = k−T) | count | symClause | headClause |
|---|---|---|---|
| i < 0 (left pad) | T | var(symVar blank) | not(var headVar) |
| 0 ≤ i < \|x₀\| | \|x₀\| = 2\|w\|+1 | var(symVar x₀[i]) | i=0: and(var headVar, var stateVar start); else not(...) |
| \|x₀\| ≤ i < n | B | tt | not(var headVar) |
| i ≥ n (right pad) | **T+1** | var(symVar blank) | not(var headVar) |

Region counts: T + (2\|w\|+1) + B + (T+1) = 2T+n+1 ✓. Note the right-padding
region is **T+1** cells, not T — the T-run (stack 5) covers left padding
exactly; one extra marker must be machine-pushed at the region boundary
(layout arithmetic, class-2 honest).

Variable indices (PvsNP:931-958): `headVar = cellIndex·cellSize`,
`symVar = headVar + 1 + q + b`, `stateVar s = headVar + 1 + s.val`, with
`cellIndex(0, i) = posOffset T i = k+1` and `cellSize = q+3`. So per cell the
machine needs **two digit sequences** from one counter value: headIdx and
symIdx = headIdx + (1+q+b), where b varies per cell in the x₀ region.

Fuel sources at setupTM halt: stack 5 = T-run, stack 6 = B-run, stack 1 =
|w|-run, stack 4 = w **reversed** (head = w_last), stacks 2/3 = start/accept
unary markers (deltaTM P1/P2 peeled `encFinPos M.start` / `encFinPos
M.accept` — the stateVar-start index needs start.val, available as unary on
stack 2 ✓). blankBlock sits at the tape head after setup (qBlock consumed by
the cellSize derivation pass first).

#### B. The fork: reversed-push convention forces a walk-direction choice

The probe-established convention (probe-emission verdict 3): O list head =
first stream bit ⟺ push order = **reverse of stream**. Cell processing order
is therefore either reverse-k or forward-k-with-a-final-reversal:

**Route D1 — reverse walk, decrementing counter.** Process k = W−1 … 0.
Counter decrements by stride (q+3) per cell via borrow ripple-carry
(probe-addition P4a/P4b validated borrow propagation as a primitive).
- O = S directly; no reversal passes.
- x₀ region consumes stack 4 in NATURAL orientation (pop order = w_last…w_0
  = reverse stream order of x₀ symbols ✓✓) — the M3′b reversed preservation
  aligns exactly with the reverse walk.
- Costs: (a) borrow mechanics committed now — E4 deferred that commitment
  ("don't commit to borrow mechanics before positive-offset construction is
  established"), though E4's scope was stateUniqueness negative offsets, not
  counter maintenance; (b) per-cell multi-node emission from a destructive
  counter: each cell emits var(symIdx) then var(headIdx) segments (rev order);
  the counter must survive across cells → push-while-consuming retention +
  rebuild passes (3-4 width-w passes per cell, orientation flips managed by
  convention); (c) decrement termination is fuel-driven ✓ (no borrow edge).

**Route D2 — forward walk, incrementing counter.** Process k = 0 … W−1.
Counter increments by stride (q+3) per cell via faSum/faCarry ripple-carry
(E1=B literal; probe-addition validated; no borrow commitment).
- Push order = stream order ⟹ O = reverse(S) at halt; a final global
  drain-reversal pass (O(|S|) steps, once) yields S. Trace lemma carries the
  reverse composition explicitly (criterion B visible).
- x₀ region needs orientation repair: forward symbol order is [f×|w|, t,
  w_0…w_{last}]; stack 4 gives w_last first ✗ → one drain-reverse of stack 4
  at region start (O(|w|) steps, once; stack 4 consumed — c-2 impact: whether
  transition gadgets need row-0 x₀ data is a c-2 grounding question).
- The LEN-prefix terminator `t` between the |w|-falses and w-bits: machine
  constant (layout knowledge of encodeLenPref's scheme — same class as the
  cellSize +3), or encoder block (new interface element, needs ruling).
- Costs: (a) two extra passes (x₀ repair + global reversal); (b) the
  multi-node problem is identical to D1's (symIdx/headIdx from one counter —
  same retention machinery); (c) initial counter value q+3 materialized by
  buildTM conversion of (q markers + 3 machine-pushed layout markers) ✓.

**Common sub-problem (both routes): multi-node emission.** A generic cell
emits two var nodes whose indices differ by a per-cell constant c = 1+q+b.
Options: (i) two parallel counters (symIdx tracks headIdx + c; in the x₀
region c varies with b → ±1 adjustments at symbol flips — decrement-by-1 is
borrow territory even in D2); (ii) single counter + per-cell retention passes
(rebuild-after-drain, orientation managed by convention); (iii) recompute
symIdx = headIdx + c per cell via a fresh ripple-carry addition into scratch
(O(w) per cell, no second counter). All constructible; (iii) is simplest and
route-neutral.

#### C. Decision points

- **(G1)** Route: **D1** (reverse walk, decrement, O = S direct, natural x₀
  orientation, borrow committed for counter maintenance) vs **D2** (forward
  walk, increment per E1=B literal, +x₀ repair pass, +global reversal pass,
  O = reverse(S) then repaired). Recommendation: **D2** — it keeps every
  arithmetic operation in the probe-validated addition-only class (E1=B
  literal, no new borrow commitment), the two extra passes are O(linear) and
  absorbed by M4′, and the trace lemma's reverse composition is explicit
  rather than hidden in decrement semantics. D1's natural x₀ alignment is
  real but does not outweigh committing E4-deferred mechanics before
  positive-offset construction is established.
- **(G2)** Multi-node emission strategy: (i) two parallel counters / (ii)
  retention passes / (iii) per-cell recompute via addition into scratch.
  Recommendation: **(iii)** — route-neutral, simplest lemma surface, O(w) per
  cell absorbed by M4′.
- **(G3)** LEN-prefix terminator `t` in the x₀ region walk (D2): machine
  constant (layout knowledge — class 2 under the standing invariant, like
  cellSize's +3 and the right-padding extra marker) vs encoder-provided bit
  (new interface element). Recommendation: **machine constant** — encodeLenPref's
  scheme is fixed structure the emission machine targets, not verifier data.

No machine code written this turn. Formula untouched; M3′a stays retired.
Milestone state: M0–M2′ ✓, V-A′ ✓, §9.29 replication ✓, M3′b ✓ (fb64bc1),
Gate-1 probes ✓ (2b3f8d7, e64ba87); M3′c-1 blocked at G1-G3 pending ruling.

#### H. Ruling record + implementation status (2026-12-18)

Owner ruling: **G1 = D2** (forward walk, increment-only arithmetic), **G2 =
per-cell recomputation**, **G3 = machine constant**. Key phrases: "D2 preserves
the arithmetic contract already established by Gate 1. I would not introduce a
second arithmetic regime just to obtain a more natural traversal order." / "The
two reversal passes are not architectural defects. They're representation
costs." G2 requirement (verbatim): "explicitly prove that recomputation starts
from the original cell counter, not an already advanced state. That distinction
belongs in the local trace invariant."

**Two proof obligations before declaring c-1 complete:**
1. **Dual-index correspondence**: headIdx and symIdx both derive from the same
   original counter value, including variable b in the x₀ region.
2. **Output-order correspondence**: the final reversal produces exactly the
   required foldr ordering — "A correct set of clauses in the wrong list order
   is not necessarily the same encoding."

Architectural observation (owner): the recurring pattern of paying for explicit
transformations rather than hiding complexity inside machine semantics —
addition instead of unvalidated subtraction, reversal instead of assumed
traversal order, recomputation instead of synchronized state, machine-derived
constants instead of encoder assistance. "More expensive in some local
operations, but substantially easier to audit."

Implementation status (**RESOLVED 2026-12-18 — `probe-cellcycle.lean` GREEN
round 2**): the per-cell fused cycle is validated — both sums (symIdx = C+c
and advance = C+stride) computed from ONE pop of the original counter digits
(obligation 1's structural preview), with D2's raw-stream-order emission
convention (digits reach O MSB-first via scratch stacks; final global
reversal is the walk layer's business). Width invariant
c = 1+q+b < q+3 = stride ≤ headIdx(k) makes the fused loop's all-none
termination exact and RETAIN's unconditional H push safe; operand retentions
stay branch-duplicated (emitTM lesson #2). Harness-confirmed counts: CC1 = 49,
CC2 = 57, CC3 = 54 — exactly the hand-traced ledger terms. Round 1 caught two
defects: (1) orphaned restore phases — FIN_C jumped straight to NEWCTR, making
RESTORE_C/RESTORE_S unreachable (emission stayed correct but const/stride were
never restored; haltStep's 41-vs-49 count exposed it, the label trace localized
labels 5/6 as never visited — wiring-before-arithmetic lesson); (2) encLenUnary
L has L+1 elements — cc2/cc3 hand literals used encLenUnary 3 for L=4, caught
immediately by the encoder cross-check pins. Region walk (fuel consumption,
i=0 special cell with stateVar-start index from stack 2, x₀ orientation repair,
T+1 right-padding marker, global reversal = obligation 2's proof home) is the
next increment.

---

## §9.33 — Region-walk architecture (M3′c-1 assembly spec)

Grounded 2026-12-18 against PvsNP.lean:132-157, :931-960, :3925-3960,
:4277-4300 and CookLevinBuilder.lean:276-350, :1483-1553. Status: **spec — no
ruling requested**. Every structural decision is forced by existing rulings
(G1=D2, G2=recompute, G3=machine constant; E1–E4; F1=R1); the one behavioral
edge case (|w|=0) resolves under E2's concrete-bit branching discipline and is
flagged veto-able in §9.33.F.5.

### A. Target — exact stream structure

`gadget_initial_partial M T n x₀ = List.foldr BoolFormula.and BoolFormula.tt
(cells)` over W = 2T+n+1 cells (k-th cell: i = k−T). Expanding foldr with base
tt, the raw stream is: for each k ∈ [0, W): **skeleton tag [f,t,f] ++
enc(cell_k)**, then the **base tt literal [t,f,f]**. Each cell_k =
and(symClause_k, headClause_k) carries its own internal tag [f,t,f]:

- Generic cell (i ≠ 0): `[f,t,f] ++ varNode(symIdx) ++ [f,f,t] ++
  varNode(headIdx)` — the unit probe-cellcycle validated.
- Region-B cell (x₀.length ≤ i < n): symClause = tt → `[f,t,f] ++ [t,f,f] ++
  [f,f,t] ++ varNode(headIdx)`.
- Special cell (i = 0): headClause = and(headVar, stateVar) → `[f,t,f] ++
  varNode(symIdx₀) ++ [f,t,f] ++ varNode(headIdx₀) ++ varNode(stateVar_start)`.

Indices (row 0): headIdx(k) = (k+1)(q+3) — the probe counter's C_{k+1} =
C_k + stride progression exactly; symIdx = headIdx + 1 + q + b; stateVar_start
= headIdx(0) + 1 + s with s = start.val. Tag bits confirmed against
encodeFormula (PvsNP :4298-4305): var=[f,f,f], not=[f,f,t], and=[f,t,f],
tt=[t,f,f].

Instantiation (NP_reduces_to_SAT, PvsNP :6231): T = verifyTime.eval(|w|+B w),
n = |x₀ w| + B w, **x₀ w = replicate |w| false ++ [true] ++ w = encodeLenPref
w**, so |x₀| = 2|w|+1. Region decomposition with fuel map:

| Region | i range | Count | symClause | Driver fuel |
|--------|---------|-------|-----------|-------------|
| L (left pad) | [−T, −1] | T | var(symVar(blank)) | TMARK (T markers) |
| A_special | {0} | 1 | var(x₀[0]) | RUNW entry pop + mode bit |
| A_f | [1, \|w\|−1] | \|w\|−1 | var(false) | RUNW (remaining) |
| A_true | {\|w\|} | 1 | var(true) | machine-constant transition |
| A_w | [\|w\|+1, 2\|w\|] | \|w\| | var(w[i−\|w\|−1]) | RFWD bits (driver + source) |
| B (tt) | [2\|w\|+1, n−1] | B | tt | BRUN (B markers) |
| R (right pad) | [n, n+T] | T+1 | var(symVar(blank)) | TMARK2 + 1 machine marker |

Total: T + (2|w|+1) + B + (T+1) = 2T+n+1 = W ✓. The x₀ prefix bits [f×|w|, t]
were consumed by setupTM S0/S1′; their count survives as RUNW and the w bits
as WREV→RFWD. The special cell's symbol b = x₀[0] is false when |w| ≥ 1, true
when |w| = 0 (x₀ = [t]) — detected by the region-A entry pop (§9.33.F.5).

### B. Pattern derivation (prelude)

Frozen binary patterns derived in-machine from qBlock fuel (R1/E3-strict):

1. Peel qBlock (encLenUnary q) → Q stack (q markers); terminator dropped.
2. blankBlock peel: pop [true] delimiter, pop [blank] bit → register (class-2
   fixed verifier-dependent scalar).
3. Conversion (buildTM inlined): consume Q one marker per +1 advancement of ACC
   (init [false]) → bin(q) LSB-first exact-width after q advancements.
   O(q·log q).
4. Three increment passes with two-pass-copy parking: bin(q) →+1→ park
   **PF = bin(q+1)**; →+1→ park **PT = bin(q+2)**; →+1→ park **STR =
   bin(q+3)**. Each increment = ADV loop (S slot [true]) + FIN carry-out +
   FLIP drain-back; each park = two-pass copy (ACC→scratch, scratch→park+ACC
   dual-push) O(log q).
5. Orientation repair: drain WREV → RFWD (single pass, |w| steps); RFWD head =
   w₀ (forward) — D2's "stack 4 reversal at x₀ start".
6. TMARK duplication: two-pass copy TMARK → TMARK2 (2T+1 steps). Region L
   consumes TMARK; region R consumes TMARK2 + one machine-pushed marker at the
   B→R boundary (= T+1 cells; G3 layout arithmetic, UPDATE 25).
7. PSV derivation for the special cell: copy stack-2 run (s markers) →
   scratch; push 1 machine marker; convert (s+1 increments) → **P_sv =
   bin(1+s)**. stateVar_start = C₀ + P_sv via the special cell's SV pass.

PF/PT are the b=false/b=true const patterns; STR is the stride for every cell.
Region L/R blank-selected const = PF or PT by the blank bit — materialized into
the CONST slot at region entry (two-pass copy from the selected pattern).

### C. Per-cell mechanics and cycle variants

The cellCycleTM fused cycle (18 labels) inlines as the shared core for
symVar-shaped cells (L, A_f, A_true, A_w, R): FUSED/RETAIN/COMPUTE/FIN/FIN_C/
RESTORE_C/RESTORE_S/NEWCTR/E1..E10. Per-cell driver wrapper: pop region fuel →
branch exhaustion (→ next region) / some → [materialize or select CONST] →
goto FUSED; after NEWCTR the E-chain emits and E10's exhaustion gotos the next
region's driver instead of halt.

CONST discipline: every region materializes CONST at entry (per-cell for A_w)
from frozen patterns via two-pass copy; the cycle's Rc retention maintains
CONST across cells within a region. STR is parked once, maintained by Rs
retention across all cells.

Region-B reduced cycle (tt shape — no sym sum): FUSED_B pops Ctr + stride only;
RETAIN_B pushes H/lenH (+Rs); COMPUTE_B pushes SumC only + carryC; shares
FIN_C/RESTORE_S/NEWCTR/E6..E10 with the full cycle; emission tail B1 (and tag)
++ B2 (tt literal) replaces E1..E5.

Special cell (i=0) extended cluster: FUSED_S = full FUSED + C0KEEP retention
(second copy of C₀ digits); after FIN/FIN_C an SV pass drains C0KEEP + P_sv →
SumSV (+ lenSV markers, carry-out via FIN_SV); extended emission: E1..E5 (sym
node) ++ and tag ++ head node (var tag, lenH drain, t, H digits) ++ stateVar
node (var tag, lenSV drain, t, SumSV digits). C0KEEP/P_sv/SumSV/lenSV reuse
freed prelude indices; live only during the special cell.

A_w per-cell CONST selection: pop one RFWD digit → register holds b (driver +
source in one pop); branch on b → two-pass copy PF or PT into CONST slot
(O(log q) per cell — pattern width, not w); goto FUSED. E2-compliant: the
machine branches on concrete bits; symbol values are class-1 data.

### D. Stack budget and invariants

**K := Fin 26** (working title; exact layout settled in code). Classes:

- Fuel/input (re-indexed from setupTM halt via initList): 0=TAPE, 1=RUNW,
  2/3=frozen start/accept markers, 4=RFWD (post-repair WREV), 5=TMARK,
  6=TMARK2, 7=BRUN.
- Prelude working (freed after prelude, reused): Q, ACC, FLIPR, SLOT = 8–11.
- Parked patterns: 12=PF, 13=PT, 14=STR; PSV on a freed index.
- Cycle working (live throughout the walk): CONST, Ctr, O, H, SumS, SumC,
  lenH, lenS, Rc, Rs = 16–25.
- Special-cell working + copy scratch: reuse freed prelude indices.

Invariants (M4′ handoff): stacks 2/3 never popped — frozen across the walk;
TAPE's emissionCopies residue never consumed by the initial family (later
families' fuel); O + parked patterns survive to halt for the final drain.

**Fin 7 is provably insufficient**: the cycle working set alone (11 stacks)
exceeds it, plus 7 fuel/input stacks. K extension is forced, not chosen; the
handoff convention (per-machine K with initList re-indexing, as deltaTM Fin 4 →
setupTM Fin 7 already does) accommodates it. **Λ := WalkPhase := Fin 90**
(working title): prelude ≈ 30, shared cycle 18, special cluster ≈ 16, region
drivers/materialization ≈ 12, reduced-B ≈ 5, reversal/halt ≈ 4.

### E. Step-cost classes (criterion B) and staging

Prelude: O(q·log q) conversion + O(log q) increments/parks + O(|w|) repair +
O(T) duplication + O(s·log s) PSV. Per-cell: probe-validated cycle cost (CC1
shape = 49 at width 3; generally O(width) per phase, every exhaustion a visible
+1). Region overhead: O(log q) materialization per entry, O(log q) per A_w
cell. Global: base-tt push (3 steps) + final drain O→scratch (L_total+1 steps).

Total class **O(W · (q + log q + log T))** — inside R1's authorized
"O(W·q·log(Tq))".

Staging — each stage a standalone probe file with haltStep harness +
native_decide pins (Gate-1 rhythm):

- **P1 prelude**: pattern derivation + orientation repair + TMARK duplication.
  Pins: PF/PT/STR = bin values for concrete q; RFWD forward order; TMARK2.
- **P2 region L**: T cells, full cycle + CONST materialization. Pin: O segment
  = encodeFormula left-padding segment (skeleton tags + cells), reverse conv.
- **P3 region A**: special cell + A_f + A_true + A_w incl. mode-bit entry pop.
  Pins against x₀-derived segments for concrete w.
- **P4 region B**: reduced cycle. Pin against tt-shape segment.
- **P5 region R + base tt + global reversal**. Pin: final drained O = full
  initial-family segment of encodeFormula(cookLevinFormulaPartial ...) —
  criterion A's atomic lemma at instance level; obligation 2's proof home.

**P1 status (2026-12-18): GREEN.** `probe-prelude.lean` (550 lines, 0 sorries)
lands all three P1 passes as standalone machines with 16 native_decide pins:
`derivePatternsTM` (Λ=Fin 22, K=Fin 8 — Q → bin(q) via buildTM's chain inlined,
then three increment + two-pass-copy-park passes → PF/PT/STR), `repairTM`
(WREV→RFWD drain-reverse), `dupTM` (TMARK→TMARK2 two-pass copy, TMARK
preserved). haltStep counts: q=5 → 98, q=3 → 75, q=1 → 51; repair 4 (+1 empty);
dup 8 (+2 empty). Pins cover exact-width LSB-first values across width-extension
boundaries (7→8 at q=5, 3→4 at q=1/q=3) and the |w|=0 / T=0 edges. PSV
derivation (§9.33.B step 7) deferred to P3, where the special cell consumes it —
keeps P1 to its stated pin scope. No ruling consumed; addition-only (G1=D2)
throughout. Next: P2 region L.

**P2 status (2026-12-18): GREEN.** `probe-regionl.lean` lands `regionLTM`
(Λ=Fin 22, K=Fin 14) with 11 native_decide pins (count corrected 2026-12-18 —
UPDATE 29 said 12; tooling re-derivation on the committed file shows 11). Composition was programmatic:
cellCycleTM's 18-label body extracted verbatim and retargeted (Fin 11→14 stacks,
Fin 18→22 labels) with one routing change (E10 exhaustion → DRIVER), plus four
walk-layer labels — MAT_A/MAT_B (two-pass CONST materialization from PAT, PAT
preserved), DRIVER (TMARK pop; none → halt), SKELETON (foldr and-tag [f,t,f] →
O before each cell unit). haltStep: T=2 blank=false → 119 (= MAT 8 + cell0 block
51 + cell1 block 59 + final DRIVER 1); blank=true → 119; T=0 edge → 9. Pins:
O = reverse(skel ++ unit₁₀ ++ skel ++ unit₁₆) for blank=false — the two cell
units are probe-cellcycle's CC1/CC2 streams verbatim (q=3 makes region L cells
exactly those cycles); symIdx 11/17 units hand-computed for blank=true; final
counter = bin(18) = headIdx(T), the region-A handoff value; CONST/PAT restored,
TMARK consumed. Walk-layer contract pinned here; criterion A's formula-level pin
against encodeFormula stays at P5 as staged.

**P2 round-1 defect — stale carries (the lesson).** First pin run: O and counter
handoff failed while const-restored / TMARK-consumed / halted passed and step
counts were exact. Cause: the fused cycle's register carries are loaded by
COMPUTE and consumed by FIN/FIN_C but were never reset between cells — cell 0
(CC1 shape) ends with carryS=carryC=true, poisoning cell 1's first COMPUTE
iteration and every subsequent sum digit. cellCycleTM never exposed this (single
cell per invocation); buildTM's LOOP carried a per-increment reset that the cycle
inherited as an absence. Two properties made it invisible to step-count checks:
termination is carry-independent (allNone pops, not carries), so haltStep counts
were unchanged; only content pins caught it. Fix: NEWCTR exhaustion now loads
carries=false before goto E1 — cell-entry discipline placed inside the cycle so
every variant (region-B reduced, special cell) inherits it. Generalized lesson:
when composing a validated single-shot machine into a loop, audit register state
that persists across iterations; content pins, not step counts, are the detector.

**P3 status (2026-12-18): GREEN.** `probe-regiona.lean` lands two machines with 19
native_decide pins, 0 sorries, clean elaboration (`lake env lean`, exit 0):
`derivePSVTM` (Λ=Fin 7, K=Fin 6 — P_sv = bin(1+s): preserving copy of START →
PUSH_ONE → buildTM's LOOP/ADV/FIN/FLIP; haltStep s=0→10 / s=2→29 / s=7→89, with
the 2^3 width-extension boundary (bin(8)) and the frozen-stack invariant (START
preserved, never consumed) pinned) and `regionATM` (Λ=Fin 56, K=Fin 22 — special
cell with extended cluster: C₀ two-pass copy, SV pass whose FIN_SV resets carries
before exiting (P2's stale-carry lesson generalized to the SV path), three-node
emission tail; then generic A_f/A_true/A_w cells driven by a unified GENFUEL stack
with MAT_SEL as CONST's sole writer — RESTORE_C drains Rc to discard, since P2's
self-maintaining CONST does not survive PF/PT alternation). haltStep: |w|=2 → 424,
|w|=1 → 261, |w|=0 → 107. The D-w0 mode-bit edge (§9.33.F.5) is exercised, not
assumed: the |w|=0 entry pop returns none → MODE=true → special-only stream with
symIdx 23 (x₀ = [t] so b=true) vs 22 for |w|≥1 — the split grounded in §9.33.A's
symVar formula and pinned at both values. Counter handoffs bin(48)/bin(36)/bin(24)
= headIdx(7)/(5)/(3) at stride q+3=6 over 2|w|+1 cells; RUNW and GENFUEL fully
consumed (MAT_SEL's exhaustion IS the halt). Expected streams hand-computed from
§9.33.A index arithmetic and cross-validated against machine output by the pass-1
eval harness before pinning; the pins formalize the agreement (machine == reverse
of hand-computed stream, exact counter, halted label). Walk-layer contract pinned
here; criterion A's formula-level pin stays at P5 as staged. Next: P4 region B.

**P4 status (2026-12-18): GREEN.** `probe-regionb.lean` (468 lines, 0 sorries)
lands `regionBTM` (Λ=Fin 15, K=Fin 12): §9.33.C's reduced cycle — FUSED_B pops
Ctr+stride only, RETAIN_B without the Rc branch, COMPUTE_B pushes SumC only
(carryS dead), FIN_C rewired to RESTORE_S, B1++B2 (tt literal) replacing E1..E5,
E6..E10 shared with NEWCTR's cell-entry carry reset, E10 exhaustion → DRIVER walk
loop. main := DRIVER (no materialization — CONST is dead in region B), so B=0
degrades gracefully by construction. haltStep: RB0→1 / RB2→105 / RB4→216; per-cell
ledger 6w+16+cd cross-validated against CC1=49 (standalone) and P2's block=51
(+wrapper). Instances ride P3's handoff (entry Ctr bin(48) = headIdx(7), stride
6): heads 48/54, plus 60/66 for RB4 — cell 4 crosses the 2³ width boundary
(FIN_C carry digit + lenH/H extension mid-walk). Expected streams machine-generated
from the model that reproduces P3's pinned A0/A1/A2 exactly; 11 native_decide pins
formalize machine == reverse(stream), counter handoff bin(60)/bin(72), stride
restored, BRUN consumed, halted. Round-1 caught the stale-carryC recurrence
(cellCycleTM's NEWCTR lacks P3's reset; RB4 cell 3's FIN_C poisoned cell 4's bit-0
sum — content pins red, step counts exact); fixed by inheriting regionATM's
discipline as UPDATE 29 prescribed. Next: P5 region R + base tt + global reversal.

**P5 status (2026-12-18): GREEN — staging P1–P5 complete.** `probe-regionr.lean`
(470 lines, 0 sorries) lands `regionRTM` (Λ=Fin 22, K=Fin 13): shared full-cycle
core 0–17 verbatim from cellCycleTM with exactly two rewirings — NEWCTR exhaustion
carry-reset (P3/P4 discipline) and E10 exhaustion → R_DRIVER (walk continuation) —
plus four walk-layer labels: R_DRIVER (TMARK2 pop; exhaustion → BASE_TT), BASE_TT
(foldr base case [t,f,f] pushed in stream order, §9.33.A), SKEL_R (skeleton
and-tag), DRAIN (global drain-reversal per D2/UPDATE 25: pop O → push SCRATCH;
exhaustion → halt). main := R_DRIVER. The four probes compose into exactly one
full walk: T=2, w=[t,f], B=2, n=7, x₀=[f,f,t,t,f], W=12 cells; P2 ends bin(18),
P3's A2 bin(48), P4's RB2 bin(60) = region R's entry Ctr. R cells k=9,10,11:
heads 60/66/72 (symIdx 64/70/76 via CONST=PF, blank=false); cell 1 exercises both
carry paths (sym 60+4 and advance 60+6 each cross 2⁶ → FIN + FIN_C), cells 2–3 run
width-7. haltStep = 705 (ledger predicted 701; scan authoritative). Entry-state
scope: CONST preloaded PF (MAT mechanism P2-proven; RESTORE_C self-maintenance
re-tested across all 3 cells — NOT P3's drain-to-discard), TMARK2 preloaded T+1=3
(boundary push is assembly wiring), O preloaded reverse(priorSegment) = the three
pinned literals verbatim (66+209+56 = 331 bits). **Criterion A's atomic lemma
lands**: `rr_criterion_a` pins final SCRATCH == `encodeFormula (gadget_initial_
partial probeTM 2 7 x0Probe)` — native_decide evaluates the real encoder as the
expected value; no intermediate literal for R/base-tt/full stream, and the pin is
an integration test of the prior segments (pre-validated in scratch:
`decide (encodeFormula (…) == full467)` = true before the machine existed). 5 pins:
criterion A, counter bin(78) LSB-first, TMARK2 consumed, O drained, halted. Naming
note: §9.33.E stages the pin as "final drained O" — under D2's raw-order convention
O is the reverse accumulator and DRAIN yields SCRATCH = forward stream; same
content, exact stack names. Next per §9.33.D: WalkPhase assembly (single machine,
region drivers chained over one Λ budget with initList re-indexing), then M3′c-2's
remaining families.

### F. Decisions recorded (no new ruling requested)

1. **K extension (Fin ~26)**: forced — Fin 7 provably insufficient (§9.33.D).
   Handoff invariants preserved (frozen stacks, tape residue).
2. **Region-B reduced cycle** over full+discard: fewer wasted steps, exact tt
   semantics. Engineering judgment under G2.
3. **A_w per-cell CONST copy O(log q)**: inside G2's "O(w) per-cell cost is
   acceptable" — actually cheaper (pattern width, not w).
4. **TMARK duplication O(T)** rides the prelude: linear, ⊆ W budget; region R's
   T+1 uses the machine-pushed boundary marker (G3 / UPDATE 25 authorized).
5. **D-w0 (|w|=0 edge case)** — flagged, veto-able: x₀ = [t] → special cell
   b=true, RUNW/RFWD empty, region A = special cell only. Resolution: the
   region-A entry pops RUNW once — some → mode bit false (special b=false,
   |w|≥1 path); none → mode bit true (special b=true, skip to region B). σ
   gains a Bool mode register; the special cluster reads it for CONST selection
   (E2 concrete-bit branching). The machine stays total over all inputs.
   Alternative: an explicit |w| ≥ 1 precondition with lemma-side case split —
   rejected because it leaves emitInitialTM partial; the mode bit costs ~4
   labels and keeps the machine total.
6. **emissionCopies untouched**: the initial family consumes nothing from it;
   M4′ hands the tape residue to the transition/consistency families.

## §9.34 WalkPhase assembly spec (grounding, 2026-12-18)

Status: **spec — no ruling requested.** §9.33.D delegates "exact layout settled
in code" for both K and Λ; every decision below is forced by probe-validated
discipline (P1–P5, 62 pins) or flagged veto-able. **Ruling 2026-12-18: D-A–D-E
accepted without amendment — architecture FROZEN; D-A and D-C are not reopened
without new contradictory probe evidence.** Owner cost model for the decision:
state-space + execution-steps + proof-obligations + preservation-invariants,
not minimum representation size — a smaller machine with more complicated
semantics can be the worse construction. Grounded against
CookLevinBuilder.lean:234-236 (tmEncoding), :280-296 (qBlock/blankBlock/
verifierPrefix), :334-350 (verifierInput layout), :838-843 + :875 (parseTM/
deltaTM halt census), :1485-1558 (setupTM doc + body), and the probe label
census (P1: Λ Fin 22+1+2; P2: Fin 22; P3: Fin 7+56; P4: Fin 15; P5: Fin 22).

### A. Entry-state contract (setupTM halt → WalkPhase), verified end-to-end

Re-index map Fin 7 → Fin 27 (initList convention per §9.33.D, as deltaTM →
setupTM already does):

| setupTM halt | WalkPhase | Content (verified source) |
|---|---|---|
| 0 TAPE | 0 TAPE | head = qBlock ++ blankBlock ++ emissionCopies (:1514 "remain untouched for M3′c-1"; residue never consumed by the initial family) |
| 1 RUNW | 1 RUNW | \|w\| false markers — **empty underneath**: deltaTM's D0 exhausts stack 1's q markers one per state (:875), so S1′'s push-back run is the only content. The \|w\|=0 edge preserves: ENTRY's pop returns none → MODE=true (D-w0, §9.33.F.5) |
| 2 START | 2 START | s = M.start.val falses — terminator peeled by deltaTM P1/P2 (:843 `List.replicate M.start.val false`); PSV source, frozen |
| 3 ACCEPT | 3 ACCEPT | accept markers, frozen (M4′ handoff) |
| 4 WREV | 4 RFWD | retained w reversed; prelude repairTM converts in place (§9.33.B step 5) |
| 5 TMARK | 5 TMARK | T markers (region-L fuel); slot frees at L exhaustion → C0KEEP reuse (§C) |
| 6 B-run | **7 BRUN** | B markers — the sole index move (setupTM S2's ctrl home) |

TMARK2@6 does not exist at setupTM halt — prelude dupTM creates it (§9.33.B
step 6). The PSV source contract verifies end-to-end: stack 2 holds exactly s
markers → derivePSVTM (|START| = s, +1 machine marker) → P_sv = bin(s+1) ✓
§9.33.B step 7 as written; the preserving copy (CP_A/CP_B) respects the frozen
stacks invariant. σ at entry: CCReg = (none, none, none, false, false) — every
probe's initialState; carries start false (P2 cell-entry discipline).

Probe entry configs = synthetic census mirrors (P1–P5 pattern); the
theorem-level composition chain deltaTM → setupTM → WalkPhase over
haltList/initList is M4′ plumbing.

### B. Four spec-vs-probe corrections caught on paper (before machine code)

1. **Λ undercount.** §9.33.D's ≈85 estimate assumed one shared cycle copy
   ("shared cycle 18"). The probe census shows the assembled walk needs three
   full-core copies (D-A) and region A's non-core body is 38 labels (P3 Λ=56
   total), not "special cluster ≈16 + drivers ≈12". Honest total ≈159 →
   **Λ := Fin 168** (census + slack; working-title latitude per §9.33.D).
2. **BLANK cannot ride σ.** §9.33.B step 2's "→ register" is impossible in the
   assembly: FUSED overwrites all three CCReg Option slots every cell, so no
   σ slot survives L→A→B→R. And no Fin 26 stack slot survives prelude → R-entry
   without multiplexing acrobatics: RUNW@1 live until A_f exhaustion; RFWD@4
   live until POST_S; TMARK@5 live until L exhaustion, then C0KEEP reuses it;
   PSV@15 live until the SV pass; prelude working 8–11 are all claimed by the
   special-cell peak (the SV loop needs {C0KEEP, SumSV, lenSV} simultaneously
   with MODE and SCR). Fix: **K := Fin 27**, BLANK@26 dedicated — zero
   interference with §9.33.D's census for 0–25. Veto-able fallback: piggyback
   BLANK on the TAPE@0 head above the emission residue using SKEL_G's proven
   pop/push-back idiom (no K extension; new coupling to the residue stack).
3. **"Shared core" → per-region copies.** §9.33.C's single-copy reading
   ("inlines as the shared core … E10's exhaustion gotos the next region's
   driver") is only compatible with one copy via peek-dispatch at E10 — new
   unvalidated mechanics (dispatch cascade, σ-slot management mid-dispatch,
   ~4–8 steps/cell tax). The probe-validated pattern is retargeted exits: P2,
   P3, and P5 each rewired E10's exhaustion to their own driver. **D-A: three
   full-core copies** (L/A/R) — zero new mechanics, zero per-cell step tax;
   the Λ cost is absorbed by Fin 168.
4. **RESTORE_C is region-variant.** §9.33.C's "the cycle's Rc retention
   maintains CONST across cells within a region" holds for L/R (restore
   variant — P2/P5 validated) but not for region A: MAT_SEL requires CONST
   empty before each per-cell re-materialization, so RESTORE_C drains Rc to
   discard (P3 validated; the pass-1 round-3 defect). **D-B: L/R cores =
   restore variant; A core = discard variant** (P3 verbatim). Probes are
   ground truth over prose.

### C. Stack census (K := Fin 27) — peak liveness verified on paper

- 0–7 fuel/input per §9.33.D (+ BRUN re-index); BLANK@26 dedicated (D-C).
- Parked patterns: PF@12, PT@13, STR@14; PSV@15 (derived prelude step 7,
  consumed by the SV pass).
- Cycle working @16–25 verbatim §9.33.D: CONST, Ctr, O, H, SumS, SumC, lenH,
  lenS, Rc, Rs.
- Prelude working / special-cell working + copy scratch — time-multiplexed over
  {8,9,10,11} plus TMARK@5 reuse:
  - Conversion/parking phase: Q@8, ACC@9, FLIPR@10, SLOT@11 (§9.33.D's list);
    PARK passes write @12–14. Peak = 4 ✓.
  - PSV derivation phase: FUEL@8, S@9, R@10, TMP@11; P_acc output parks at
    @15. Peak = 4 ✓ (START@2 preserved by CP_A/CP_B).
  - Special-cell peak (SV pass): C0KEEP@5 (TMARK slot — free after L
    exhaustion), SumSV@8, lenSV@9, MODE@10, SCR@11. Simultaneous set
    {C0KEEP, PSV@15 draining, SumSV, lenSV} + MODE + BLANK@26 all fit ✓.
  - Post-POST_S: GENFUEL@10 (MODE dead); the AW two-pass copy reads RFWD@4 →
    GENFUEL via SCR@11; MAT_SEL loop reads GENFUEL@10, PF/PT@12/13, CONST@16.
  - Region R: DRAIN's SCRATCH reuses a freed slot (SumSV@8 or GENFUEL@10 —
    settled in code).

### D. Decisions settled in code (veto-able flags on D-A and D-C)

- **D-A** Per-region full-core copies (L restore / A discard / R restore) +
  P4's reduced-B cluster verbatim. Cost: 54 core labels vs the estimate's 18,
  absorbed by Λ Fin 168. Benefit: zero new mechanics, no dispatch step tax,
  RESTORE_C variants naturally separated — no register-state coupling (the
  stale-audit surface class that bit P2 and P4).
- **D-B** RESTORE_C discipline per region (§B.4): L/R restore, A discard.
- **D-C** K := Fin 27 with BLANK@26 (§9.33.B step 2 corrected: "→ register"
  becomes "→ stack slot"; σ cannot hold across cells).
- **D-D** Λ := Fin 168; census ≈159: prelude section ≈36 (qBlock peel ~2,
  blank peel ~2, conversion+parking 22 verbatim P1, repair 1, dup 2, PSV
  derivation 7 verbatim P3), region L ≈25 (core 18 + blank-selection MAT ~5 +
  DRIVER + SKELETON_L), region A = 56 (P3 verbatim; POST_S and MAT_SEL
  exhaustion retargeted → DRIVER_B), region B = 15 (P4 verbatim; DRIVER
  exhaustion → boundary push + R entry), region R ≈27 (blank-selection MAT ~5
  + core 18 + R_DRIVER/BASE_TT/SKEL_R/DRAIN).
- **D-E** The B→R boundary marker rides DRIVER_B's exhaustion chain (push one
  marker@TMARK2 → goto R-entry MAT): G3 layout arithmetic, no new label. T=0
  degrades gracefully — TMARK2 = [] + 1 = [t] → exactly 1 R cell; region L at
  T=0 exhausts immediately → A entry (P2-validated).

### E. Gap inventory (unvalidated mechanics)

Validated across P1–P5 (62 pins): conversion/parking, orientation repair,
TMARK duplication, PSV derivation, the full cycle in three variants, reduced-B,
special cluster + SV pass + SE tail, GENFUEL/MAT_SEL, driver/skeleton idioms,
BASE_TT, DRAIN, the counter handoff chain bin(18)→bin(48)→bin(60)→bin(78), and
the |w|=0 / T=0 edges.

Unvalidated (assembly-new):

1. qBlock tape peel → Q markers (setupTM S0 idiom composed with marker push —
   both halves validated in production code, the composition is new).
2. blankBlock peel → BLANK@26 park (new; trivial two-pop with delimiter
   branch, unprobed).
3. Blank-selection L/R entry materialization: P2 parked PAT externally and P5
   preloaded CONST — the selection branch itself was never probed. ~5 labels ×
   2 regions.
4. E10→driver retargeting across three core copies (pattern validated ×4;
   mechanical, but the paren-balance scan discipline applies per P5).

### F. Staging

- **P6 probe — tape peels + blank mechanics** (~Λ Fin 12): entry tape =
  encLenUnary(q) ++ [t]++[b] ++ residue; peel qBlock → Q (pin: q markers,
  terminator dropped), peel blankBlock → BLANK@26 (pin: bit parked, delimiter
  consumed), then the L-entry materialization branches on BLANK (pop/push-back)
  → two-pass copy PF or PT → CONST. Pins at both blank values (CONST exact-width
  content + haltStep), residue untouched. Closes gaps 1–3 at probe scale;
  Gate-1 rhythm (haltStep scan before any pin).
- **P7 — WalkPhase assembly**: single machine K=Fin 27 × Λ=Fin 168, built in
  staged section passes within one file (prelude+PSV+blank → +L → +A → +B →
  +R+reversal), each pass gated by haltStep scan + content pins against the
  probe-validated outputs before the next section lands (P3's multi-round
  pattern; scan authoritative over ledger — P5's +4 lesson). Final pin set:
  criterion-A encoder-oracle lemma on the pre-validated instance (T=2, n=7,
  |w|=2, B=2, x₀=[f,f,t,t,f], W=12; scratch-verified `decide (encodeFormula (…)
  == full467)` = true), counter bin(78) LSB-first, TMARK/TMARK2/BRUN/RUNW
  consumed, frozen stacks 2/3 intact, TAPE residue untouched, halted.
- **Then**: uniform trace lemmas (obligation 2) — proofs over WalkPhase tying
  emitted bits to encodeFormula uniformly across instances; the M3′c-1
  completion criterion (§9.30.D item 3). M3′c-2's families then consume the
  emissionCopies residue.

### G. Corrections log (within §9.33.D's delegation)

§9.33.B step 2 ("→ register" → BLANK@26 stack slot); §9.33.C ("shared core" →
per-region copies; RESTORE_C prose → region-variant discipline); §9.33.D (K
Fin 26 → Fin 27; Λ Fin 90/≈85 → Fin 168/≈159 census). No ruling consumed —
all decisions forced by probe-validated discipline or delegated layout
latitude; D-A and D-C flagged veto-able. Addition-only (G1=D2) throughout.

## §9.35 P7 assembly plan (grounding, 2026-12-18)

Status: **passes 1–5 GREEN (`8fed2fe`, `01d5672`, `78e8a74`, `3b0c257`,
`bcc0dda`) — WalkPhase COMPLETE at instance level; criterion-A atomic
lemma pinned (wp5_oracle_false); corrections #5–#9 validated end-to-end;
no ruling requested** (layout
latitude delegated by §9.33.D "exact layout settled in code"; D-A/D-C untouched
— K stays Fin 27, per-region copies stay). Grounded against the probe bodies
themselves: P1 repairTM/dupTM/derivePatternsTM (σ-shape census), P2 regionLTM
(MAT_A/B entry-once flow, SKELETON_L→FUSED loop, core never touches PAT@12),
P3 layout header + derivePSVTM shape, P4/P5 layout headers, §9.33.B–D.

### A. Correction #5 — repairTM cannot convert "in place" at @4; slot swap resolves it at zero K cost

§9.34.A's entry contract says stack 4 = "RFWD (post-repair WREV); prelude
repairTM converts in place". **Impossible as written**: P1's repairTM is a
drain-reverse — `pop @0 → push @1` per bit — which requires source ≠ target
(pop-then-push on one stack is the identity; reversal needs a second buffer,
and σ holds one bit). Verified against the pinned body (rp_forward:
WREV=[t,t,f] → RFWD=[f,t,t], 4 steps).

**Resolution — slot swap using entry-empty @6**: the entry contract re-indexes
setupTM's B-run 6→7 (BRUN), so **@6 is empty at WalkPhase entry**. Repair
targets WREV@4 → RFWD@6 (@4 empties); dupTM then retargets TMARK2 to the freed
**@4** (source TMARK@5 preserved, scratch = a freed prelude working slot).

Liveness proof sketch (no collision anywhere):
- @6 (RFWD) lives repair → POST_S/AW. The SV-pass peak claims {C0KEEP@5,
  SumSV@8, lenSV@9, MODE@10, SCR@11} + PSV@15 draining + BLANK@26 — @6
  untouched ✓. Region L/B/R never read w ✓. After AW consumes RFWD, @6 is
  dead; nothing needs it at R entry ✓ (so BLANK's §9.34.B.2 argument stands —
  D-C unaffected).
- @4 (TMARK2) lives dup → R entry (boundary marker push appends there per
  D-E). Nothing else claims @4 in between: region L core never touches w
  slots; A/B don't read TMARK2 ✓. T=0 edge: dup of empty TMARK@5 → TMARK2@4
  = [] + boundary marker = 1 R cell ✓ (P1 du0_empty validated).

Consequences for §9.34 tables: entry contract row "4 WREV | 4 RFWD" becomes
"4 WREV → drained by repair → TMARK2@4 after dup; 6 empty-at-entry → RFWD";
§9.34.C's "AW reads RFWD@4" becomes @6; D-E's boundary push targets @4.

### B. Per-section stack remaps (probe index → WalkPhase census)

- **Prelude conversion (P1 derivePatternsTM, K Fin 8)**: Q@0→8, ACC@1→9,
  S@2→11 (SLOT), R@3→10 (FLIPR), PF@4→12, PT@5→13, STR@6→14, SCR@7→**10
  shared with R** — liveness: ADV and PARK never overlap (P1 label order
  QLOOP/ADV/FIN/FLIP per increment, then PARK_A/PARK_B), so peak stays 4 ✓
  (§9.34.C's census).
- **Repair (P1 repairTM, K Fin 2)**: WREV@0→4, RFWD@1→**6** (correction #5).
- **Dup (P1 dupTM, K Fin 3)**: TMARK@0→5, TMARK2@1→**4**, SCR@2→9.
- **PSV derivation (P3 derivePSVTM, K Fin 6)**: FUEL→8, S→9, R→10, TMP→11,
  P_sv output→15; input START@2 read-only (CP_A/CP_B preserving copy). Exact
  probe-index map settled from the body at transcription.
- **Region L (P2 regionLTM, K Fin 14)**: Ctr@0→17, CONST@1→16, O@2→18, H@3→19,
  SumS@4→20, SumC@5→21, lenH@6→22, lenS@7→23, Rc@8→24, Rs@9→25, STR@10→14,
  TMARK@11→5. PAT@12 and SCR@13 **drop** — PAT is replaced by the blank-
  selection cluster (PF/PT@12/13 are the sources; P6's dual-push preserves
  them for region A's MAT_SEL), and the cluster's scratch is @11. P2's core
  labels 0–17 never touch PAT@12 (grep-verified: only MAT_A/MAT_B bodies do) ✓.
- **Region A (P3 regionATM, K Fin 22)**: 0→17, 1→16, 2→18, 3→19, 4→20, 5→21,
  6→22, 7→23, 8→24, 9→25, 10→14 (STR), 11→1 (RUNW), 12→12 (PF ✓), 13→13 (PT
  ✓), 14→**6** (RFWD — correction #5), 15→15 (PSV ✓), 16→5 (C0KEEP = TMARK
  slot, free after L exhaustion), 17→8 (SumSV), 18→9 (lenSV), 19→11 (SCR),
  20→10 (MODE), 21→10 (GENFUEL — time-multiplexed with MODE: POST_S kills
  MODE, births GENFUEL; no label touches both. **Correction #8 (§J): the
  multiplexing is UNSAFE as stated** — P3's generic cells REVISIT SKEL_G#2
  after POST_S, and its dispatch reads @10 expecting "MODE absent"; it meets
  GENFUEL bits instead and misroutes the cell through the special path. Fix:
  generic-context materialization chain (GEN_MF_A/GEN_MF_B/GEN_MT_A/GEN_MT_B/
  GEN_SKEL, labels 162–166) bypasses SKEL_G's dispatch entirely; MODE keeps
  @10 for the special-cell path only).
- **Region B (P4 regionBTM, K Fin 12)**: 0–9 as region L's cycle map, 10→14
  (stride), BRUN@11→7.
- **Region R (P5 regionRTM, K Fin 13)**: 0–9 as above, STR@10→14, TMARK2@11→
  **4** (correction #5), SCRATCH@12→freed slot (SumSV@8 or GENFUEL@10 —
  settled in code per §9.34.C).

### C. σ unification (AddReg / Option Bool bodies under CCReg)

WalkPhase σ := CCReg = (c1, c2, c3, c4, c5), initialState (none, none, none,
false, false) — §9.34.A's entry σ. **Embedding: AddReg (x?, y?, carry) ↦
(c1, c2, c4)**; c3/c5 stay untouched during the prelude (the cycle's FUSED
overwrites c1–c3 every cell; cell-entry discipline starts carries false).

P1's σ-op shapes are already nearly CCReg-compatible (right-nested tuples
align): set-x? `(fun s h => (h, s.2.1, s.2.2)` type-checks as-is under CCReg
(= set c1 := h, keep tail) ✓; set-y? `(fun s h => (s.1, h, s.2.2)` likewise ✓.
Only two shapes need translation:
- carry-as-Bool reads `s.2.2` → `s.2.2.2.1` (4 instances of `(fun s => s.2.2)`
  + any inline uses; elaboration is the backstop).
- carry-reset builds `(fun s => (s.1, s.2.1, false)` →
  `(fun s => (s.1, (s.2.1, (s.2.2.1, (false, s.2.2.2.2)))))` (set c4 := false,
  preserve c3/c5).
Option Bool bodies (repair/dup): pop cont `(fun _ h => h)` → `(fun s h =>
(h, s.2))`; branch/push matches on σ → match on `s.1` (P2's MAT idiom verbatim).
PSV derivation (AddReg, 25 σ-refs): same rules as P1.

### D. Λ allocation (Fin 168; section bases keep probe-relative numbering)

| Section | Base | Range | Labels | Source |
|---|---|---|---|---|
| peels | 0 | 0–2 | 3 | P6 labels 0–2 (stacks already census-indexed) |
| conversion/parking | 3 | 3–24 | 22 | P1 derivePatternsTM 0–21 + 3 |
| ACC_DRAIN | 25 | 25 | 1 | new — correction #6 (§H): discard dead residue bin(q+3)@9 |
| repair | 26 | 26 | 1 | P1 repairTM |
| dup | 27–28 | 27–28 | 2 | P1 dupTM 0–1 + 27 |
| PSV derivation | 29 | 29–35 | 7 | P3 derivePSVTM 0–6 + 29 |
| L selection MAT | 36–40 | 36–40 | 5 | P6 labels 3,4,5,6,7 (branch+PF/PT clusters) |
| L core+driver+skel | 41 | 41–60 | 20 | P2 0–17→41+, 20→59, 21→60 |
| A section | 61 | 61–116 | 56 | P3 regionATM 0–55 + 61 (verbatim) |
| B section | 117 | 117–131 | 15 | P4 regionBTM 0–14 + 117 (verbatim) |
| R selection MAT | 132–136 | 132–136 | 5 | P6 labels 9,10,11,12,13 |
| R section | 137 | 137–158 | 22 | P5 regionRTM 0–21 + 137 |
| CTR_SEED | 159–160 | 159–160 | 2 | new — correction #7 (§I): dupTM idiom STR@14→Ctr@17 + cell-0 carry reset |
| CONST_DRAIN_A | 161 | 161 | 1 | new — correction #7-class (§J): discard L selection residue CONST@16 before A's materialization stacks on it |
| GEN chain | 162–166 | 162–166 | 5 | new — correction #8 (§J): generic-context MF/MT copies + GEN_SKEL bypassing SKEL_G dispatch |

Used: 167 (0–166); slack {167} — single label ✓ Fin 168. Matches §9.34.D-D's
≈159 census +2 CTR_SEED +1 CONST_DRAIN_A +5 GEN chain. (Pass-1 revision:
ACC_DRAIN inserted at 25, prelude sections after conversion shift +1 —
correction #6, §H. Pass-2 revision: CTR_SEED takes slack 159–160 — 36–60 fully
committed by the L sections; correction #7, §I. Pass-3 revision: CONST_DRAIN_A
161 + GEN chain 162–166 — corrections #7-class and #8, §J; slack is now {167}
only, the budget for passes 4–5's own corrections.)

### E. Exit retarget map (the only semantic surgery; all pattern-validated ×4)

- PARK_STR_B exhaustion: halt → **ACC_DRAIN (25)** (correction #6, §H);
  ACC_DRAIN exhaustion → repair (26).
- repair exhaustion: halt → dup DUP_A (27). DUP_B exhaustion: halt →
  **seed P_acc@15 := [false]** + PSV CP_A (29).
- PSV exhaustion: halt → L-BRANCH (36) — pass-2 retarget; pass-1 frontier = halt.
- L-PF_B / L-PT_B exhaustion: P6's CONST_DRAIN → **CTR_SEED_A (159)**
  (correction #7, §I — supersedes the original CONST_DRAIN→L-DRIVER plan:
  Ctr@17 needs in-machine seeding before the first FUSED). SEED_B exhaustion
  → **carry reset c4/c5 := false + L-DRIVER (59)** (rides the exhaustion
  chain, D-E pattern; P2's entry σ contract for cell 0). The CONST_DRAIN was
  a probe fixture; the real handoff guarantee is region A's own
  discard-RESTORE_C + MAT_SEL discipline, P3 verbatim.
- L core E10 exhaustion → L-DRIVER (59): **unchanged from P2** ✓.
- L-DRIVER exhaustion: halt → **CONST_DRAIN_A (161)** → A-ENTRY (79) — the L
  selection residue CONST@16=[f,f,t] must drain first (correction #7-class,
  §J): region A's MF/MT materialization PUSHES onto CONST, and a non-empty
  tail makes the cycle iterate past Ctr exhaustion (allNone requires all three
  empty) → garbage cells. ACC_DRAIN idiom verbatim, +4 steps |residue|=3.
- A section: P3 verbatim except correction #8 (§J): MAT_SEL's materialization
  branches enter the GEN chain (bit true → GEN_MT_A(164), false → GEN_MF_A(162))
  instead of the shared MF_A/MT_A; POST_S (89) and MAT_SEL (116) exhaustions →
  **B-DRIVER (130 = 117+13)** — pass-4 frontier (label 130 undefined until B
  lands, so the catchall halts there).
- B-DRIVER exhaustion: halt → **boundary push @TMARK2(4) + goto R-BRANCH
  (132)** — rides the exhaustion chain, no new label (D-E). Marker value per
  D-E text (= true); cross-check P5 driver's value-sensitivity at transcription
  (P4 header says fuel values are irrelevant — P2 TMARK discipline).
- R-MAT exits → P5's harness-entry label; R section final exhaustion → halt.

### F. Build order and gating (§9.34.F's staged passes, one file)

`lean/probe-walkphase.lean`, sections landed in order, each gated by haltStep
scan + content pins against the probe-validated outputs before the next lands:
1. **Prelude** (peels + conversion + ACC_DRAIN + repair + dup + PSV): ✅ **GREEN
   `8fed2fe`** — 10 pins, haltStep=123 ledger-exact, conversion/PSV step counts
   match P1/P3 probe pins exactly (§H).
2. **+L**: ✅ **GREEN `01d5672`** — 14 pins, haltStep=252 ledger-exact, O@18 =
   reverse(P2 stream) both blanks, Ctr chain bin(6)→bin(12)→bin(18) (§I).
3. **+A**: ✅ **GREEN `78e8a74`** — 18 pins, haltStep=680 ledger-exact, O@18 =
   reverse(raStreamA2) ++ L residue (275 = 66+209 bits), Ctr handoff bin(48) =
   P3's raCtrA2 (§J).
4. **+B**: ✅ **GREEN `3b0c257`** — 21 pins, haltStep=785 ledger-exact, O@18 =
   reverse(rbStreamB2) ++ A ++ L residue (331 bits), Ctr handoff bin(60) =
   rbCtrB2, D-E boundary marker pinned (§K). Zero corrections.
5. **+R+reversal**: ✅ **GREEN `bcc0dda`** — 25 pins, haltStep=1498 ledger-exact
   both blanks; **criterion-A atomic lemma pinned** (`wp5_oracle_false`: final
   SCRATCH@10 == encodeFormula oracle); §G items 1–2 resolved (§L). One
   correction (#9): σ lift on R-MAT — caught by scan, fixed same pass.

Per-pass discipline: per-label paren-balance scan before elaboration (P5);
scan-authoritative step counts; content pins two-way (machine output vs
probe-pinned literals). A successful pass-5 execution is **not yet** uniform
trace correspondence — that remains obligation 2's lemma work (§9.30.D item 3,
owner distinction preserved in UPDATE 34).

### G. Settled-in-code items (flagged, not blocking)

1. DRAIN SCRATCH slot: SumSV@8 vs GENFUEL@10 (both freed by R time) — pick at
   transcription, pin the choice.
2. Boundary marker value (true per D-E text vs false per TMARK discipline) —
   settle against P5's driver body; both count identically under exhaustion
   branching unless P5 branches on value (grep at transcription).
3. P5 harness-entry label = R-section entry after R-MAT (confirm from body).
4. derivePSVTM's exact probe-index → census map (K Fin 6 layout header read at
   pass-1 transcription).

### H. Pass-1 results and correction #6 (2026-12-18, commit `8fed2fe`)

**Pass 1 (prelude) GREEN**: `lean/probe-walkphase.lean`, 618 lines, 0 sorries,
10 `native_decide` pins, `lake env lean` exit 0 with zero warnings. haltStep =
**123** at both blanks = ledger exactly: peels 6 + conversion 75 + ACC_DRAIN 4
+ repair 3 + dup 6 + PSV 29. The conversion and PSV sections match their P1/P3
probe pins **exactly at step granularity** (75 / 29) — the mechanical
transcription is faithful, not merely content-correct.

**Correction #6 (caught by boundary scan before pinning)**: PARK_STR_B's
copy-park idiom **restores** ACC (validated P1 behavior; §B had assumed
drain-only), leaving dead residue bin(q+3)@9 after conversion. The first scan
run showed the consequence: dup-SCR@9 picked up the residue and DUP_B
dual-pushed 5 bits (2 TMARK + 3 residue) onto TMARK2@4/TMARK@5 — garbage in
both. **Fix**: explicit `ACC_DRAIN` (label 25) between conversion and repair
discards the residue (STR@14 holds the copy; nothing downstream needs it).
This also protects PSV-S@9 and region-A lenSV@9 (§B) from the same landmine.
Prelude bases shift +1: repair 26, dup 27–28, PSV 29–35; all downstream
section bases shift +1 (§D table updated in place).

**Seeding (harness contracts)**: P1/P3 were validated with their accumulators
preloaded `[false]` ("init [false]", §9.33.B); WalkPhase enters with working
slots empty, so the machine seeds them itself via transparent pushes (+0
steps): PEEL_BLANK's exit chain seeds ACC@9 := [false] before QLOOP; DUP_B's
exhaustion arm seeds P_acc@15 := [false] before CP_A. The first increment
consumes the seed digit (no residue — pinned at ^[6]/^[81]/^[94]).

**Literal correction**: bin(3) LSB-first = **[t,t]** (3 = 11b), not [f,t,f] —
a pass-1 expected-value error caught by re-derivation against the machine's
own advance chain (bin(1)=[t] → bin(2)=[f,t] → bin(3)=[t,t], all correct).
The P_sv pin uses [t,t].

**G item 4 resolved**: derivePSVTM probe map confirmed from body = {FUEL@0→8,
P_acc@1→15, S@2→9, R@3→10, START@4→2, TMP@5→11}; CP_A/CP_B's σ shapes
`(fun s h => (h, s.2))` are already CCReg-native (no translation needed).

**Converter audit**: residual `s.2.2` occurrences are all verified set-x?/
set-y? passthrough constructions (conversion ×19 = 15+4 per §C census; PSV
×4); arm headers unique, range 0–35; halt retargets: PARK_STR_B→ACC_DRAIN(25),
ACC_DRAIN→repair(26), repair→DUP_A(27), DUP_B→seed+CP_A(29); PSV LOOP
exhaustion kept as the pass-1 frontier (pass 2 retargets it to L-BRANCH(36)).

### I. Pass-2 results and correction #7 (2026-12-18, commit `01d5672`)

**Pass 2 (+L) GREEN**: 999 lines, 0 sorries, 14 `native_decide` pins,
`lake env lean` exit 0 with zero warnings. haltStep = **252 both blanks** =
exact ledger: prelude 123 + L-MAT cluster 9 + CTR_SEED 8 + cell-0 cycle 51 +
cell-1 cycle 59 + final DRIVER→A-ENTRY(79)→catchall hop 2. Cell/cycle counts
match the P2 probe ledger **exactly at step granularity** (DRIVER 1 + SKELETON
1 + CC1 49 / CC2 57).

**Correction #7 (caught on paper during grounding — a fifth unverified
mechanic §9.34.E's inventory missed)**: the Ctr seeding gap. P2's probe mirror
preloaded `ctr = bin(q+3) = STR`, and the cycle arithmetic confirms it is the
forced entry value (SumC := faSum(Ctr, STRIDE, c5); NEWCTR rebuilds Ctr from
SumC — so entry bin(6) + stride bin(6)/cell × 2 → exit bin(18), matching P2's
handoff pin). But no walk-spec section says where WalkPhase gets it: census
16–25 are empty at entry and NEWCTR's rebuild only covers cells ≥ 1. STR@14 is
the only bin(q+3) source in-machine. **Fix**: `CTR_SEED` (labels 159–160,
slack allocation — 36–60 fully committed), dupTM idiom verbatim: SEED_A drains
STR@14→SCR@11 (reverse); SEED_B drains SCR@11→dual-push(Ctr@17, STR@14)
(reverse-of-reverse = original order into both; STR preserved for region A).
Placement between cluster exit and first FUSED: PF_B/PT_B exhaustion →
SEED_A(159); SEED_B exhaustion → carry reset + L-DRIVER(59).

**Cell-0 carry discipline**: cell 0 inherits σ carries from PSV residue —
NEWCTR's per-cell reset does not cover it, and a poisoned c4/c5 would corrupt
the first COMPUTE (the P2 round-1 defect class). This instance's PSV happened
to leave c4=c5=false (scan-confirmed), but the final carry varies with s, so
SEED_B's exhaustion arm carries an explicit `load` reset — uniformity by
construction, not instance luck. D-E pattern: rides the exhaustion chain, zero
new labels.

**Verified content (all native_decide)**: Ctr chain bin(6)→bin(12)→bin(18)
(stride add per cell; handoff [f,t,f,f,t] = P2's pin); O@18 =
reverse(P2 stream) both blanks (66 bits, widths match — skel++unit₁₀++skel++
unit₁₆ / unit₁₁/unit₁₇); CONST = selection materialized by the cluster and
RESTORE_C-restored per cell; TMARK consumed (TMARK2 intact for region R);
STR/PF/PT/PSV parked; TAPE residue + frozen slots intact.

**MAT_A/MAT_B exclusion validated**: P2's labels 18/19 were hardcoded
PAT→CONST materialization; the P6 cluster is the selection-driven version of
the identical two-pass-copy idiom (+ branch label). Converter confirmed the L
core never touches PAT@12/SCR@13 (zero unmapped-index warnings).

**Converter audit**: 63 arm headers unique, range 0–160; σ rules — lmat ×5
OptionBool (pop-cont ×1, match-on-sigma ×2–3 each), lcore CCReg-native verbatim
(no translation); retargets — PSV LOOP→L-BRANCH(36), PF_B/PT_B exhaustion→
SEED_A(159), DRIVER exhaustion→A-ENTRY(79) (pass-3 frontier: label 79 is
undefined until P3 transcribes the A section, so the catchall halts there).

**Ledger note**: hand-computed prediction was ≈251; the scan says 252 and the
committed decomposition above sums exactly — scan authoritative, all content
pins match P2 literals.

**Assembly pitfall (recurring)**: `cat` of the three parts without `printf
'\n'` separators concatenates the last line of one part with the first of the
next (`cindef walkPhaseTM`) — pass-1's assembly had the separators; pass-2's
first reassembly dropped them. One-line fix, zero semantic impact, but it cost
a full elaboration cycle to find.

### J. Pass-3 results and correction #8 (2026-12-18, commit `78e8a74`)

**Pass 3 (+A) GREEN**: 1569 lines, 0 sorries, 18 `native_decide` pins,
`lake env lean` exit 0 with zero warnings. haltStep = **680 both blanks** =
exact ledger: prelude+L 250 + DRIVER-exit hop 1 + CONST_DRAIN_A 4 + region A
**424** (P3's ra2 pin verbatim — the transcription is faithful at step
granularity) + catchall hop at B-DRIVER(130) 1. The prediction was right on
the first post-fix run: **arm=step semantics confirmed** (each step executes
one arm invocation; self-loop gotos re-enter the same label), and the GEN
chain is step-identical to P3's SKEL_G#2 path.

**Correction #8 (caught by scan — a multiplexing lifetime defect)**: §B had
mapped MODE@20 and GENFUEL@21 both onto census @10 ("time-multiplexed; no
label touches both" — true per probe label). But P3's generic cells **revisit
SKEL_G#2** (MF_B/MT_B exhaustion → SKEL_G), whose dispatch reads @10 expecting
"MODE absent" (POST_S killed it) to fall through to the generic core. After
POST_S births GENFUEL into @10, the revisit meets GENFUEL bits: `some(b)` →
misroute through CC_A's special path. The first scan showed the consequence —
generic cell #1 ran the special spine a second time (Ctr drained twice, SV
pass re-entered), then POST_S#2 consumed a GENFUEL bit as MODE=true and took
the |w|=0 exit → early frontier halt at 479 with 2 GENFUEL bits unconsumed.

**Census audit — no safe private slot exists**: every candidate was checked
against lifetimes overlapping ENTRY..POST_S: @0 TAPE frozen; @1 RUNW overlaps
(the BF_A drain happens during the GENFUEL build); @2/@3/@7 frozen; @4 TMARK2
must survive A intact for region R's D-E boundary push; @5 C0KEEP and @8/@9
SumSV/lenSV are written by the SV pass inside the special spine (MODE would be
clobbered); @6 RFWD is drained by AW right after POST_S; @11 SCR is transient
per materialization; @12–17 parked/live; @19–25 cycle working, live per cell;
@26 BLANK frozen. The census is genuinely packed — §C's {8,9,10,11}
multiplexing was forced, and the SKEL_G revisit is what breaks the @10 choice.

**Fix**: generic-context materialization chain at slack labels 162–166 —
GEN_MF_A(162)/GEN_MF_B(163)/GEN_MT_A(164)/GEN_MT_B(165) are verbatim copies of
MF_A/MF_B/MT_A/MT_B with exhaustion targets retargeted, and GEN_SKEL(166) =
SKEL_G minus the dispatch (and-tag [f,t,f] → O@18, then goto FUSED(61)
directly). MAT_SEL's materialization branches now enter the GEN chain (true →
164, false → 162); the shared MF_A/MF_B/MT_A/MT_B + SKEL_G#1 serve the special
cell only. 5 labels, zero new mechanics, step-identical to P3.

**Audit rule generalization**: "no label touches both" is insufficient for
shared slots. The correct criterion: **for every multiplexed slot, enumerate
all readers and their execution windows; a reader that revisits during the
other lifetime's window meets its content.** Presence-based dispatches are the
dangerous case — they cannot distinguish "my bit" from "the other tenant's
bit". (§I's entry-contract audit rule catches preloads with no in-machine
source; this is its mirror: sources whose slot gets reused under a revisiting
reader.)

**CONST_DRAIN_A (161, correction #7-class)**: the L selection residue
CONST@16=[f,f,t] (blank-dependent) must drain before A-ENTRY — region A's
MF/MT materialization pushes onto CONST, and a non-empty tail makes the cycle
iterate past Ctr exhaustion (allNone requires Ctr+CONST+STRIDE all empty) →
garbage cells. ACC_DRAIN idiom verbatim (+4 steps |residue|=3); boundary pins
^[251] residue intact / ^[255] A-ENTRY with CONST=[] pinned both ways.

**Verified content (all native_decide)**: Ctr handoff **bin(48) = raCtrA2** —
the §9.34.E chain bin(18)→bin(48) lands exactly on P3's pin, continuing into
pass-4 territory; O@18 = reverse(raStreamA2) ++ L residue at both blanks
(275 = 66 + 209 bits — §F's "P3's 209 bits" prediction confirmed); RUNW,
GENFUEL/MODE slot @10, and RFWD@6 fully consumed; PSV@15 consumed by the SV
pass (final []) — an entry-contract fact for passes 4–5; STR/PF/PT parked
intact; TMARK2=[f,f] intact for region R; TAPE residue untouched; frozen
slots 2/3/7 intact; CONST=[] and label=none at halt.

**O accumulation semantics (flagged, not blocking)**: region A is write-only
on O (census: pop ×0, push ×45), so the final O@18 = X_A ++ L-residue
concatenation — regions stack in emission order with the earliest region at
the tail. Whether the halt-state artifact needs a reorder/copy-out for the
Cook-Levin formula layout is a P8/G3 question; behaviorally irrelevant to A's
execution (nothing reads O mid-walk).

**Entry-contract facts for pass 4 (B), from the final dump**: Ctr=bin(48)
LSB-first [f,f,f,f,t,t]; CONST=[]; TMARK2=[f,f]; RUNW=[]; @10=[]; RFWD@6=[];
PSV@15=[]; STR=[f,t,t], PF=[f,f,t], PT=[t,f,t] parked; BLANK frozen per
instance; TAPE residue [f,t,f]; TMARK@5=[] (C0KEEP drained by RESTORE_S).

**Harness notes**: the pass-2 ^[252] final pins were retargeted to ^[251] as
L-exit boundary pins (the machine no longer halts at 252); wpDumpLine was
dropped accidentally when replacing the scan block (one wasted cycle — check
that helper definitions live inside replaced regions); a stale pin survived
the first restructure because the replacement slice ended at the next
docstring — verify by error-count, not by edit success.

### K. Pass-4 results (2026-12-18, commit `3b0c257`) — zero corrections

**Pass 4 (+B) GREEN**: 1743 lines, 0 sorries, 21 `native_decide` pins,
`lake env lean` exit 0 with zero warnings. haltStep = **785 both blanks** =
exact ledger: prelude+L+A 679 + region B **105** (P4's rb2 pin verbatim —
step-granularity faithful) + catchall hop at R-BRANCH(132) 1. The prediction
was exact on the first run. **First clean section landing since pass 1**: no
corrections, no new labels — §9.35.B's B remap and §E's retarget map were
right as written.

**Entry-contract audit (the pass-4 gate)**: WalkPhase ^[679] ≡ P4's cfgRB2
slot-by-slot — label 130≡13, σ = (none,none,none,false,false) exactly
(scan-confirmed; A's E-chain/NEWCTR discipline exits clean), ctr=bin(48)=
raCtrA2 ✓, const=[] ✓ ("CONST is dead" in B per P4's header), stride=[f,t,t]
✓, brun=[f,f] ✓ (frozen slot 7 intact through A). The O@18 residue (275 bits)
is harmless: **B is write-only on O** (push ×8 labels, pop ×0 — same census
discipline as A), so the final artifact stacks B above A above L.

**No carry reset needed at the boundary**: NEWCTR_B(122) carries its own
per-cell `load` reset (c4/c5 := false on exhaustion) — P4 generalized P3's
cell-0 discipline into the region itself. Cell 0 of B inherits σ from A's
exit, which the scan shows is exactly initialState. The correction #7-class
landmine does not exist here; verified rather than assumed (scan ^[679] sig).

**D-E boundary implemented**: DRIVER(130)'s exhaustion `halt` → push
marker=true @TMARK2(4) + goto R-BRANCH(132). Pinned at ^[784]: TMARK2=
[t,f,f], BRUN=[], Ctr=bin(60), O.len=331, label=132 (undefined → catchall
halts at ^[785]). The marker-value cross-check against P5's driver body
(§G item 2: true per D-E text vs false per TMARK discipline) remains a
pass-5 task; both values count identically under exhaustion branching unless
P5 branches on value.

**Verified content (all native_decide)**: Ctr handoff **bin(60) = rbCtrB2** —
the §9.34.E chain bin(18)→bin(48)→bin(60) lands on P4's pin, continuing to
bin(78) in pass 5; O@18 = reverse(rbStreamB2) ++ reverse(raStreamA2) ++ L
residue at both blanks (331 = 66+209+56 — §F's "B2 segment (56 bits)"
confirmed); BRUN consumed ([] at halt); H/lenH/SumC/Rs drained per cell by
E8/E10/NEWCTR_B/RESTORE_S_B (scan shows the digit-by-digit drains at ^[780]–
^[782]); STR/PF/PT parked; TMARK2 carries the boundary marker; TAPE residue +
frozen slots 2/3 intact; CONST/MODE-GENFUEL slot empty.

**Converter audit**: 140 arm headers unique, range 0–166; B_SMAP total on
Fin 12 (dead slots const@1/sumS@4/lenS@7/rc@8 map harmlessly to census
16/20/23/24 — never touched); renumber base +117 (Fin 15 → Fin 168); sole
undefined goto target = 132 (pass-5 frontier). **One cosmetic converter bug**:
the DRIVER comment replacement searched ASCII "->" against the probe's Unicode
"→" and silently no-opped — the retarget itself was unaffected, but silent
no-ops are invisible to exit codes. Rule: verify every targeted string
replacement actually matched (grep the output), don't trust absence of errors.

**Pass-5 scope reminder** (§F item 5): R-BRANCH(132) goes live with P5's
regionRTM transcription; DRAIN SCRATCH slot decision (§G item 1: SumSV@8 vs
GENFUEL@10 — both freed by R time); boundary marker value cross-check; final
pin = **criterion-A encoder oracle** (`encodeFormula (gadget_initial_partial
probeTM 2 7 x0Probe)` == full467 stream), counter bin(78), TMARK/TMARK2/BRUN/
RUNW consumed, frozen 2/3 intact, TAPE residue untouched, halted. A successful
pass-5 execution is still **not** uniform trace correspondence (obligation 2).

### L. Pass-5 results (2026-12-18, commit `bcc0dda`) — WalkPhase complete at instance level

**Pass 5 (+R+reversal) GREEN**: 2049 lines, 0 sorries, 25 `native_decide`
pins, `lake env lean` exit 0 with zero errors. haltStep = **1498 both blanks**
= exact ledger: prelude+L+A+B 784 (incl. D-E boundary hop) + R-MAT cluster 9
(P6 ledger verbatim: branch 1 + PF drain 4 + dual-push 4) + region R **705**
(P5's scan-authoritative count — entry contract ^[793] ≡ cfgRR slot-by-slot).
The PT instance did **not** diverge (provisional pin correct — a scan fact, not
a derivation: FIN's carry branches happened to take identical paths for PF/PT
on this instance).

**Criterion A — the atomic lemma (`wp5_oracle_false`)**: after region R +
BASE_TT + global drain-reversal, the final SCRATCH (GENFUEL slot @10) equals
the real encoder's output on the concrete instance:
`encodeFormula (gadget_initial_partial probeTM 2 7 x0Probe)` (467 bits),
native_decide on the assembled walk. This is obligation 2's proof home at
instance level and the integration test of the P2⊕P3⊕P4 pinned segments
carried in the O preload (≡ P5's rrPrior.reverse, 331 bits). **Standing
caveat unchanged**: pass-5 execution ≠ uniform trace correspondence — the
general lemma work remains the M3′c-1 finish line.

**§G item 1 resolved — DRAIN SCRATCH = GENFUEL@10.** Provably [] at ^[784]
(pinned by wp_a_exit and wp_rmat_entry), untouched by B (remap audit: no B
slot maps to census 10) and untouched by the R-MAT cluster (uses @11/@12/@13/
@16 only); R core touches @10 solely via DRAIN's push (R_SMAP[12]=10).
SumSV@8 rejected: state never verified until now (SV-pass residue — dumped in
the pass-5 scan for the record).

**§G item 2 resolved — boundary marker value-insensitive.** R_DRIVER(155)
branches on presence only (`match s.1 with | none => true`); popped values go
to σ.1 and are overwritten by the cycle's FUSED. Pass 4's boundary push
(marker=true per §9.34.D-D) stands as-is; no revision needed.

**Entry contract ^[793] ≡ cfgRR**: label 155≡18; σ = initialState exactly —
the cluster's exhaustion pop (`(fun s h => (h, s.2))` idiom) resets σ.1 to
none on the exit step; ctr=bin(60); **CONST materialized in-machine by the
cluster** (first time the walk produces CONST itself rather than inheriting a
preload — PF drain → SCR → dual-push restores CONST=[f,f,t] while preserving
PF, scan ^[786]–^[792]); o=reverse(rrPrior) 331 bits; stride=[f,t,t]; fuel
presence-identical ([t,f,f] vs rrFuel [f,f,f] — value-insensitive per item 2);
scratch=[] (§G item 1). → region R transfers at exactly P5's 705 steps.

**One correction (#9): σ lift on R-MAT.** P6 peelMatTM declares σ := Option
Bool (the blank bit *is* the register); its continuations (`(fun _ h => h)`,
`(fun st => match st with …)`) are Option-Bool-shaped. First scan: 45 type
mismatches ("h has type Option Bool but is expected to have type CCReg").
Fix: apply `sigma_optionbool` (the pass-2 L-MAT idiom, convert.py) to arms
9–13 — lifts continuations into CCReg (.1 slot). Second scan clean. **Lesson:
check every source machine's σ declaration before renumbering** — census-native
K does not imply σ-compatible; the L-MAT precedent existed in convert.py and
was still forgotten once.

**Verified content (all native_decide)**: Ctr = bin(78) completes the §9.34.E
chain bin(18)→bin(48)→bin(60)→bin(78); CONST self-maintained through cells
(RESTORE_C drains Rc→CONST per cell; =wpPF at halt); O drained ([] — DRAIN
reverses all 467 bits into SCRATCH; scan shows O.len 7→0 with MF growing in
lockstep at ^[1490]–^[1494]); TMARK2 fuel consumed; STR restored; TMARK/BRUN/
RUNW consumed; TAPE residue [f,t,f] + frozen START/ACCEPT intact; BLANK
survives both pop/push-back reads; halted at ^[1498].

**blank=true scope**: structural completion only — halt/fuel/O-drain/ctr
bin(78) (y-independent: the SumC/carryC chain never reads CONST)/CONST=wpPT
pinned. SCRATCH content (the PT-based formula) deliberately unpinned: P5
verified the PF/criterion-A instance only; a PT-instance oracle would need its
own encoder pin (out of M3′c-1 scope).

**Machine complete**: 167 arms, labels 0–166 fully defined, **zero undefined
goto targets** — first time the census is closed. Λ=Fin 168 slack: {167} still
unused. DRAIN(158)'s exhaustion halt stays as the machine's terminal (criterion
A end state).

**What pass 5 does NOT settle** (M3′c-1 remainder): uniform trace correspondence
(obligation 2's general lemma — the oracle pin is instance-level), the PT-instance
formula pin, and whatever the verifier-repair chain still owes between WalkPhase
and the full CookLevin assembly. The design note for that remainder is §9.36.

### 9.36 Obligation-2 design note — uniform trace correspondence (M3′c-1 completion criterion)

Status: **docs-only design note; no Lean changes, no interface changes, no formula
changes. RULINGS RECORDED 2026-12-18: U-1–U-6 approved, no vetoes — qualifications
and the U-3 audit closure in §9.36.I.** Objective: make the
first general-proof session productive — settle the theorem's shape, the stream-model
architecture, and the consumption surface on paper before any Lean statement is
written, so no session is spent discovering we proved the wrong theorem.

Grounding reads for this note (all verified against source, 2026-12-18):
`PvsNP.lean:691` (Verifier structure), `PvsNP.lean:3925/3945` (gadget_initial_partial_
cell / gadget_initial_partial), `PvsNP.lean:132` (tablePositions), `PvsNP.lean:4284–
4308` (encNat / encodeLenPref / encodeFormula), `CookLevinBuilder.lean:228–350`
(encDeltaBlock / simMachine / qBlock / blankBlock / emissionScanCount / emissionCopies
/ tape-layout theorem), `probe-cellcycle.lean:457` (cellStreamGen + three encoder
cross-check pins), §9.30.D items 3–4 (M3′c-1/M3′c-2 scope), §9.33.F ("Then: uniform
trace lemmas"), probe-walkphase.lean's 25 pins.

#### A. Fixed machine facts vs instance parameters

WalkPhaseTM is **fixed**: Λ = Fin 168 (labels 0–166 defined, slack {167}), K = Fin 27,
σ = CCReg, slot map frozen (TAPE@0 … BLANK@26; GENFUEL/MODE@10 multiplexed, now also
DRAIN SCRATCH per §9.35.L), section bases frozen (prelude 0–35, L-MAT 36–40, L-core
41–60, A 61–116, B 117–131, R-MAT 132–136, R 137–158, seed 159–160, drain-A 161,
GEN 162–166). What varies across instances is the **entry configuration** — stack
contents and lengths derived from (M, T, n, x₀) — and therefore the step ledger.

Structural laws verified arithmetically on the instance (T=2, n=7, |w|=2, B=2,
x₀=[f,f,t,t,f], W=12, q=3):

| Law | Instance check | Source anchor |
|---|---|---|
| W = 2T + n + 1 (table width) | 2·2+7+1 = 12 ✓ | `tablePositions` = range(2T+n+1) mapped to k−T |
| B = n − \|x₀\| (free certificate cells) | 7−5 = 2 ✓ | symClause tt branch, x₀.length ≤ i < n |
| R fuel = T + 1 (right-padding cells, i ≥ n) | 3 markers ✓ | TMARK2 = T copied ++ boundary 1 |
| stride = bin(q+3) | bin(6) ✓ | P2 PAT literals; RESTORE_S discipline |
| CONST = PF or PT = bin(q+1) / bin(q+2) LSB-first | bin(4)/bin(5), width 3 each ✓ | R-MAT dual-push; P5 rrConstPF |
| Ctr chain bin(18)→bin(48)→bin(60)→bin(78) | ✓ pinned | §9.34.E; NEWCTR advance-by-stride |

**Warning (instance conflation, U-3):** the instance has T = B = 2. Which parameter
drives B's cell count — T or n−|x₀| — is **not disambiguated by this instance**. The
stream-model extension must settle it from prelude derivation + region-B entry
contract before generalizing. Same discipline applies to every "coincidental"
equality in the ledger.

#### B. Theorem statement shape (proposed signatures — NOT Lean yet)

Three claims, deliberately separate (conflating them recreates the one-enormous-
theorem failure mode):

**B.1 Instance validity + derived entry config.**

```lean
-- proposed; exact predicate settled by U-1
def WalkInstanceValid (M : SimpleTM) (T n : ℕ) (x₀ : BitString) : Prop :=
  M.q ≥ 1 ∧ x₀.length ≤ n ∧ …   -- minimal set making the walk's derivations total

def cfgWalkPhase (inst : WalkInstanceValid) : walkPhaseTM.Cfg := …
-- derived from (M, T, n, x₀): TAPE layout = qBlock ++ blankBlock ++ emissionCopies
-- head; PF/PT/STR/Ctr seeds per the laws in §A; BLANK@26 = M.blank via peel.
```

U-1 note: `gadget_initial_partial` itself is total (tablePositions/symVar/headVar are
total functions), so validity is driven by the **walk's** derivations (Fin q
inhabitation for start/accept; PF/PT widths; B ≥ 0), not the encoder's.

**B.2 Claim 1 — termination (separate from output).**

```lean
theorem walk_terminates (inst : WalkInstanceValid) :
    ∃ k, isHalted (iterateWalk inst k) := …
-- path: driver/fuel exhaustion + per-region stack-drain discipline; does NOT
-- require the stream correspondence. Cheapest claim; proves first.
```

**B.3 Claim 2 — output correspondence (obligation 2 proper).**

```lean
theorem walk_output_correspondence (inst : WalkInstanceValid) :
    scratchAtWP (iterateWalk inst (ledger inst)) =
      encodeFormula (gadget_initial_partial M T n x₀) := …
-- routes through the stream-model layer (§C): machine ≡ region streams ≡
-- encoder segments. The instance anchor is wp5_oracle_false (regression, §E).
```

> **Ruling amendment (2026-12-18, §9.36.I):** the general theorem carries TWO
> distinct output obligations — B.3 (SCRATCH formula equality) and B.3′ (TAPE
> residue preservation, signature in §9.36.I). Neither substitutes for the other;
> only SCRATCH needs formula equality.

**B.4 Claim 3 — step ledger as a function.**

```lean
def ledger : WalkInstanceValid → ℕ   -- closed form OR upper bound (U-5)
theorem walk_ledger (inst : WalkInstanceValid) :
    haltStep walkPhaseTM (bound inst) (cfgWalkPhase inst) = some (ledger inst) := …
-- M4′ (§9.30.D item 5) needs the O(R·log) bound for assembly accounting;
-- an upper bound suffices for M4′, closed form is optional polish.
```

**B.5 Blank handling — PF/PT duality.** Upstream match **verified**:
`gadget_initial_partial_cell`'s symClause reads `M.blank` for padding cells (i < 0
and i ≥ n), and P5's rrConstPF comment ties CONST materialization to it ("blank =
false → symClause var(false)"). So a general blank parameter with explicit CONST
materialization (user preference, §9.36 ruling U-2) **matches the upstream
interface**. But one fact must not be smuggled:

> **Ledger blank-invariance is an instance fact, not established structure.** The
> scan showed haltStep 1498 for both blanks at q=3 — because PF=bin(4) and PT=bin(5)
> happen to share width 3. For general q the widths can differ (q=6: PF=bin(7) is
> 3 bits, PT=bin(8) is 4 bits), and CONST width feeds cell iteration counts. The
> general theorem must either carry a per-blank ledger `ledger inst blank`, prove a
> width-equality lemma under validity, or quantify blank=false with PT as regression
> only. **Proposed default: per-blank ledger (safe), width lemma later if M4′ needs
> it.** Veto-able.

PT-instance formula pin: **retained as concrete regression** (user direction, U-6
settled) — structural pins only, no encoder oracle for the PT variant in M3′c-1.

#### C. Stream-model extension architecture

```
WalkPhaseTM  ⟷  region streams  ⟷  cell streams  ⟷  encodeFormula
(machine)      (genL/genA/genB/genR   (cellStreamGen    (BoolFormula
                + DRAIN reversal)       — EXISTS)         recursion)
```

The three-way correspondence is already the probe idiom: P1's
`cc{1,2,3}_stream_is_encoder_output` pins tie machine output (= reverse of stream)
to encoder segments per bit, "not merely per size" (cellStreamGen docstring). The
general layer extends that pattern upward:

**C.1 Generators.** `cellStreamGen (h off : ℕ)` exists and is encoder-tied
(`varNode v = [f,f,f] ++ encodeLenPref (encNat v)` builds on PvsNP primitives).
To build: `genL`, `genA`, `genB`, `genR` — region-level generators over the
segment parameters, each pinned against its instance literal (rlStream*, raStreamA2,
rbStreamB2, R emissions) as regression **before** any general proof. Note the
regions are NOT uniform cellStreamGen compositions: B's reduced cluster emits tt
literals for free cells (B2 replaces E2..E5), A's generic cells emit and(symVar,
not(headVar)) nodes, L/R carry blank-dependent structure. Each generator mirrors
its region's emission shape; the shared vocabulary is varNode/encodeLenPref/tags.

**C.2 Region ↔ segment mapping (hypothesis — U-3 confirmation task).** Anchors:
forward stream = L ++ A ++ B ++ R (rrPrior composition, §9.35.L); tablePositions
order = left padding (−T..−1), symbol prefix (0..|x₀|−1), free middle (|x₀|..n−1),
right padding (n..n+T). Proposed mapping: **L ↔ left padding, A ↔ symbol prefix,
B ↔ free middle (tt cells ✓), R ↔ right padding (fuel T+1 ✓, CONST = symVar(M.blank)
✓)**. Arithmetic anchors all check on the instance; the full confirmation (per-cell
widths, head-clause placement at i=0) is the first task of the stream-model session.
**Audit CLOSED 2026-12-18 (§9.36.I finding 1): mapping confirmed against §9.33.A's
spec table — A decomposes into four sub-regions (A_special/A_f/A_true/A_w); genA
must mirror that decomposition.**

**C.3 Composition + reversal laws.**

```lean
theorem fullStream_eq (inst) : genL inst ++ genA inst ++ genB inst ++ genR inst
    = encodeFormula (gadget_initial_partial M T n x₀)   -- forward order
-- machine side: O@18 at region-k boundary = reverse(prefix genL..gen_{k-1})
-- DRAIN law: SCRATCH@10 = reverse(O stack) — pinned at instance level (§9.35.L).
```

**C.4 Pins are regression, never assumptions.** Every instance literal (66/209/56/
467-bit streams, bin chain values, 1498 ledger) validates the generators; none may
appear in a general theorem statement or proof obligation. The §E classification
table is the enforcement artifact.

#### D. Integration-surface checklist (answers from source reads)

1. **What does M3′c-2 consume from `emissionCopies`?** The tape-side artifact:
   `emissionCopies v w = emissionCopiesAux (encDeltaBlock (simMachine v))
   (emissionScanCount v w)` — k repetitions of the δ-block; tape layout theorem:
   fullTape = qBlock ++ blankBlock ++ emissionCopies. M3′c-2's transition families
   ride CookLevinBuilder's positional lemmas (`drop_emissionCopiesAux`,
   `emissionCopies_drop_scan`). WalkPhase's role is **preservation**: its prelude
   peels exactly qBlock ++ blankBlock; TAPE@0 residue must survive intact (pinned,
   wp5_final_*). M3′c-2 does not consume WalkPhase's SCRATCH output.
2. **What representation does the interface expect?** `gadget_initial_partial :
   SimpleTM → ℕ → ℕ → BitString → BoolFormula`, a foldr-and over per-cell
   `and(symClause, headClause)` with symVar/headVar/stateVar indices (M,T,n,t,i);
   `encodeFormula : BoolFormula → BitString` then encodes the tree. WalkPhase's
   artifact is the **BitString after encodeFormula** — equality at bit level.
3. **Complete output list, residue stack, or both?** **Both, distinct surfaces:**
   SCRATCH@10 = complete forward formula stream (formula side → B.3 theorem);
   TAPE@0 residue = emissionCopies remainder below the peel point (tape side →
   M3′c-2 preservation lemma). The output theorem matches surface 1; surface 2 is
   a separate intactness statement (already instance-pinned).
4. **Ordering/reversal exposed in the interface?** Not explicitly: ordering lives
   in tablePositions list order, consumed by foldr. The machine's internal reversal
   (O accumulates reversed; DRAIN reverses to forward) must cancel out — B.3 states
   SCRATCH = encodeFormula(...) with **no** residual reverse. That cancellation is
   itself a lemma (C.3), not an interface property.
5. **Fuel/config invariants surviving handoff?** Consumed: TMARK, TMARK2, BRUN,
   RUNW, RFWD (M4′ boundary accounting depends on full burn — pinned). Frozen:
   START@2, ACCEPT@3. BLANK@26 survives pop/push-back reads. CONST self-maintained
   through R (RESTORE_C); STR restored. Handoff artifacts = SCRATCH + TAPE residue;
   everything else is workspace.

#### E. Pin classification (instance/general separation enforcement)

| Group | Pins | Classification |
|---|---|---|
| Census/slot/label structure | Λ=Fin 168, K=Fin 27, section bases, slot map, cluster shapes (E-chain node structure, GEN chain, D-E boundary idiom) | **Structural constant** — legitimately fixed by the machine; theorem may quantify over them |
| Structural laws (§A table) | W=2T+n+1, B=n−\|x₀\|, fuel=T+1, stride=bin(q+3), CONST∈{PF,PT}, Ctr advance-by-stride | **Structural** as laws; values derived per instance — never hard-coded |
| haltStep values | 679/785/1498 (wp_halt_*), probe-level 705/105/424/52… | **Regression datum** — validates ledger function; never a theorem assumption |
| Stream literals | rlStream* (66), raStreamA2 (209), rbStreamB2 (56), rrPrior/full467, cc{1,2,3} streams | **Regression datum** — anchors for generators (§C.1) |
| Counter chain | bin(18)/bin(48)/bin(60)/bin(78) | **Regression datum** (values); advance law is structural |
| Boundary content pins | wp_peels/conv_exit/repair/dup/l_entry/cluster_exit/seed_exit/cell0_done/l_exit/const_drain/a_exit/rmat_entry/rmat_exit (17 pins) | **Regression datum** — entry-contract templates for claim 2's composition lemma; slot-cleanliness facts (H/SC/LH/RS/SS/LS/RC=[] at boundaries) are structural *discipline*, the literals are instance |
| Oracle anchor | wp5_oracle_false | **Regression datum** — the instance anchor B.3 generalizes; stays as native_decide regression forever |
| Final-state pins | wp5_final_false/true | **Regression datum** (content); frozen-slot intactness + fuel-consumption facts are structural discipline |
| cc*_stream_is_encoder_output | 3 pins | **Regression datum** — the three-way correspondence template for §C |

Rule: a number in a theorem statement must be justified by a §A law or a machine
constant. Everything else is validation. When a general proof needs an instance
fact, that is a signal the validity predicate (U-1) is too weak.

#### F. Dependency map

```
[U-1 validity] ──> cfgWalkPhase ──┬──> Claim 1 termination (independent path:
                                  │        fuel exhaustion + drain discipline)
                                  ├──> §C generators + instance regression pins
                                  │      └──> U-3 mapping confirmation (first task)
                                  │             └──> machine≡stream per region
                                  │                    └──> composition + DRAIN laws
                                  │                           └──> Claim 2 output corr.
                                  └──> [U-2 blank/ledger] ──> ledger function
                                         [U-5 bound vs closed form]
                                            └──> Claim 3 (M4′ needs the BOUND)
Integration surface (§D) ──> finalizes B.3 signature BEFORE proof work starts
```

Critical path: U-3 confirmation → generators → per-region correspondence → Claim 2.
Claim 1 and the ledger bound are parallelizable off the critical path. §D reading is
done (this note); signature finalization gates the first Lean session.

#### G. Unresolved decisions (veto-able)

- **U-1 — validity predicate.** Proposal: minimal set making walk derivations total
  (M.q ≥ 1; x₀.length ≤ n; plus whatever U-3 disambiguation reveals about B's fuel
  source). Encoder side needs nothing (total functions). Veto-able.
- **U-2 — blank handling.** Proposal: general blank parameter with explicit CONST
  materialization (matches upstream §D.2), **per-blank ledger** as safe default;
  width-equality lemma deferred unless M4′ demands it. Rationale: ledger
  blank-invariance is a q=3 instance fact (§B.5). PT pin retained per U-6. Veto-able.
- **U-3 — region↔segment mapping + B-fuel source.** Hypothesis §C.2 with arithmetic
  anchors; confirmation (per-cell widths, head clause at i=0, T-vs-n−|x₀| for B) is
  the first task of the stream-model session, documented as an addendum before any
  general proof. Veto-able in favor of re-deriving from prelude code alone.
- **U-4 — stream-model layer home.** Proposal: separate Lean file (e.g.
  `lean/StreamModel.lean`) with generator defs + instance regression pins, mirroring
  the cellStreamGen precedent; proofs import it. Alternative: inline in the proof
  file. Separate file keeps regression pins runnable independently. Veto-able.
- **U-5 — ledger: bound vs closed form.** Proposal: upper bound first (M4′ consumes
  bounds; Claim 3's exact-equality version is polish). Veto-able.
- **U-6 — PT-instance pin.** SETTLED by user direction: retained as concrete
  regression, structural pins only, no PT encoder oracle in M3′c-1.

#### H. Acceptance criteria — first Lean proof session

- **AC-1**: U-3 mapping confirmed or corrected against tablePositions arithmetic;
  addendum written into §9.36 before any general statement.
- **AC-2**: genL/genA/genB/genR defined (U-4 home) with instance regression pins
  passing native_decide — three-way correspondence per region (machine literal =
  generator output = encoder segment), cellStreamGen precedent.
- **AC-3**: composition law (C.3) stated and pinned at instance level for both
  blanks (false: full467 equality; true: structural, per U-2/U-6).
- **AC-4**: DRAIN reversal law pinned.
- **AC-5**: B.2/B.3/B.4 signatures finalized in this doc after U-1/U-2/U-5 rulings —
  gate: no general Lean theorem statement lands before AC-5.
- **Non-goals (first session)**: no general proofs; no WalkPhaseTM changes; no
  PvsNP/CookLevinBuilder interface changes; no formula changes; no M3′c-2 work.

The objective is the one stated at §9.33.F's "Then": uniform trace lemmas tying
emitted bits to encodeFormula uniformly across instances — with the instance pins
as the regression net that catches any drift between the machine, the streams, and
the encoder, forever.

#### I. Ruling record + U-3 audit closure (2026-12-18)

**Ruling: U-1 through U-6 approved, no vetoes, with the qualifications below.**

| Decision | Ruling | Qualification |
|---|---|---|
| U-1 validity predicate | Approve | Minimal operational preconditions only; don't add properties merely because they make downstream proofs convenient; don't encode conclusions of the theorem into its hypotheses |
| U-2 blank handling | Approve | Per-blank ledger ledger(T,n,w,x₀,blank); prove a bound for each admissible blank; any later blank-invariance result must be independently established — the q=3 coincidence is not a theorem |
| U-3 region mapping | Approve investigation | Confirmation required before generator proofs; do not prematurely convert into a proven fact; B-fuel source disambiguation mandatory (the T=B=2 instance cannot distinguish sources) |
| U-4 StreamModel.lean | Approve | Separate abstraction layer; dependency direction PvsNP encoder → StreamModel → WalkPhase correspondence → M3′c-1 theorem → M3′c-2 assembly; the stream model describes mathematical output, not FinTM2 execution semantics |
| U-5 ledger | Approve | Upper bound first — M4′ consumes bounds, not a beautiful closed form; termination + valid upper bound before optimizing the expression |
| U-6 PT pin | Approve | Retain permanently — it catches the blank-width distinction the original instance concealed |

**Architectural clarification (ruling — amends §9.36.B.3 scope):** WalkPhase has two
independently meaningful deliverables, and the general theorem must establish both
output properties as distinct obligations; neither substitutes for the other:

- **Formula side** — SCRATCH@10 = encodeFormula(gadget_initial_partial M T n x₀):
  the B.3 equality obligation.
- **Tape side** — TAPE@0 residue = preserved emissionCopies remainder below the
  peel point: the B.3′ preservation obligation (new).

Only SCRATCH needs formula equality. M3′c-2's positional lemmas consume the tape
side; the B.3 theorem consumes the formula side.

**B.3′ (new proposed signature — tape residue preservation):**

```lean
theorem walk_tape_residue_preserved (inst : WalkInstanceValid) :
    tapeAtWP (iterateWalk inst (ledger inst)) = emissionCopiesResidue inst := …
-- distinct from B.3; no formula content. The prelude peel consumes exactly
-- qBlock ++ blankBlock; everything below is preserved intact (instance-pinned:
-- wp5_final_false/true). `emissionCopiesResidue` to be defined against
-- CookLevinBuilder's emissionCopiesAux structure at signature finalization.
```

**AC-5 signature finalization (per rulings — gate now satisfied):**

- **Validity predicate (U-1 minimal)**: `n ≥ 2|w|+1` (B = n−|x₀| ≥ 0 — BRUN
  well-formedness) plus whatever is confirmed non-automatic at landing. M.q ≥ 1 is
  likely automatic (SimpleTM's start/accept : Fin q fields make q=0 uninhabited —
  confirm, do not add if so). The |w|=0 edge needs no precondition (D-w0 mode bit
  resolved and exercised, §9.33.F.5 + P3 pins). x₀ = encodeLenPref w is definitional
  in cfgWalkPhase — never a hypothesis.
- **Entry config**: `cfgWalkPhase (M : SimpleTM) (T n : ℕ) (w : List Bool) :
  walkPhaseTM.Cfg` — x₀ := encodeLenPref w; blank := M.blank single-source (tape
  blankBlock and PF/PT CONST selection both derive from it, matching
  gadget_initial_partial's M.blank reads). Fuel provenance per §9.33.A: TMARK = T
  markers, RUNW = |w| false-prefix markers, WREV = reversed w bits (repaired
  in-machine to RFWD), BRUN = B markers, TMARK2 machine-derived (dup + boundary
  marker).
- **Ledger**: `ledger (T n : ℕ) (w : List Bool) (blank : Bool) → ℕ` — per-blank
  (U-2), upper-bound version first (U-5); B = n − (2|w|+1) derived inside.
- **Claims**: four separate theorems, never conflated — termination (B.2), output
  equality (B.3), residue preservation (B.3′), ledger bound (B.4).

**U-3 audit closure (AC-1 satisfied — source + spec reads, 2026-12-18):**

1. **Mapping confirmed — the §9.33.A spec table was already authoritative.**
   L ↔ left pad [−T,−1] (T cells, TMARK fuel); A ↔ symbol prefix decomposed into
   A_special{0} (RUNW entry pop + mode bit), A_f[1,|w|−1] (RUNW remaining),
   A_true{|w|} (machine-constant transition), A_w[|w|+1,2|w|] (RFWD bits); B ↔
   free middle [2|w|+1,n−1] (tt clause, BRUN fuel); R ↔ right pad [n,n+T] (T+1
   cells, TMARK2 + 1 boundary marker). Tag bits verified against encodeFormula
   (PvsNP:4298–4305): var=[f,f,f], not=[f,f,t], and=[f,t,f], tt=[t,f,f]. Total
   T+(2|w|+1)+B+(T+1) = 2T+n+1 = W ✓. The §9.36.C.2 hypothesis was right on L/B/R
   but coarse on A: **genA must mirror the four-sub-region decomposition**, and the
   A counter handoff follows headIdx(k)=(k+1)(q+3) over 2|w|+1 cells (P3 pins:
   bin(48)/bin(36)/bin(24) = headIdx(7)/(5)/(3) at stride q+3=6 for |w|=2/1/0).

2. **B-fuel source resolved: entry-config constant, independent of T.** BRUN@7 is
   never pushed by the machine (verified: zero `push (7 : Fin 27)` arms; only B-zone
   pops + accessor). cfgWP preloads wpM=[f,f] as the instance literal for
   |BRUN| = B = n−|x₀| = n−(2|w|+1) = 2. The T=B=2 coincidence is harmless: TMARK
   (T markers, L fuel) and BRUN (B markers, B fuel) are independent entry parameters
   with distinct derivation rules in cfgWalkPhase. **No latent trap in the machine
   design** — the conflation risk lived in §9.36's coarse hypothesis and the
   instance numerics; both now closed. The general theorem keeps T and B separate
   (the ledger signature already does).

3. **x₀ structure explicit**: x₀ w = replicate |w| false ++ [true] ++ w =
   encodeLenPref w, so |x₀| = 2|w|+1 (§9.33.A instantiation; n = |x₀ w| + B w).
   A-region fuel provenance matches: RUNW@1 = |w| false-prefix markers (cfgWP @1 =
   wpM ✓); WREV@4 = reversed w bits → repair → RFWD@6 forward bits consumed by A_w
   ✓; the [true] delimiter at position |w| is A_true's machine-constant transition
   ✓.

4. **D-w0 resolved AND exercised, not assumed.** §9.33.F.5: the region-A entry pop
   of RUNW returns some → mode bit false (|w|≥1 path, special b = x₀[0] = false);
   none → mode bit true (|w|=0, x₀=[t], special cell emits var(true) with symIdx 23
   vs 22, A_f/A_true degenerate-collide at i=0 → skip to region B). P3 pins the
   edge at all three widths: haltStep |w|=2→424 / |w|=1→261 / |w|=0→107, both symIdx
   branches pinned. WalkPhase's instance pins cover |w|=2 only; generator-level
   regression pins must preserve P3's width coverage (|w|=0/1/2) — the degenerate
   path is covered at region level, and genA inherits it.

5. **Slot-4 multiplexing timeline confirmed** (structural discipline for the
   composition lemma): WREV@4=[f,t] at entry → repair drains to RFWD@6 → [] →
   dupTM's dual-push materializes TMARK2@4 while restoring TMARK@5 (machine lines
   390–391) → B→R boundary pushes true@4 (line 1317, goto R-MAT@132) → R fuel =
   T+1 ✓. The boundary slot-cleanliness pins already enforce this discipline at
   instance level; the composition lemma generalizes them.

**Implementation sequencing (per ruling):**

1. ~~Close U-3: region mapping + B-fuel disambiguation~~ — **DONE by this addendum
   (AC-1 ✓).**
2. Establish StreamModel.lean region generators (U-4 home): genL, genA (four-sub-region
   shape + D-w0 mode-bit path), genB, genR, plus the DRAIN reversal law.
3. Pin each generator against concrete encoder outputs — three-way correspondence
   (machine literal = generator output = encoder segment), cellStreamGen precedent;
   regression only, never assumptions (§C.4/§E).
4. Prove per-region correspondence (machine ≡ stream).
5. Parallelize: termination (B.2) + ledger upper bound (B.4, U-5 bound-first).
6. Assemble the general theorem only after interfaces are stable — AC-5 gate
   satisfied by this record; signatures finalized above.

**Final constraint (ruling, recorded):** do not make the general theorem depend on
the implementation's current proof convenience. Its statement describes the
mathematical contract that M3′c-2 and the B.3 theorem actually consume. The
two-deliverable separation — a formula and a preserved tape residue — stays intact
throughout.

#### J. Implementation status — StreamModel.lean GREEN (2026-12-18)

**Step 2 of the §9.36.I sequence landed**: `lean/StreamModel.lean` (commit `592e8ad`),
scan `lake env lean` exit 0, zero errors/warnings; the #eval visibility line prints
L=66 A=209 B=56 R=133 full=467 — exact match with the probe ledger and with per-cell
hand arithmetic computed before writing (structure law: skeleton tag ++ internal and-tag
++ sym node ++ head encoding per cell; base tt at tail).

**Contents**: walk-layer primitives (smVarN/smNotH/smAndTag/smTTLit) + cell encodings
(smPadCell/smFreeCell/smSpecialCell) + index helpers built on PvsNP's own functions
(smHeadIdx/smSymIdx/smStateIdx via headVar/symVar/stateVar, t=0 row — the model is tied
to the encoder by construction) + region generators smGenL/smGenA/smGenB/smGenR +
composition smFullStream = genL ++ genA ++ genB ++ genR ++ baseTT.

**Design decisions recorded**:
- `smGenA` uses the unified formula (cell j carries sym bit x₀[j]; j=0 gets the extended
  head clause). The D-w0 degenerate case falls out naturally: range(2·0+1) = special cell
  alone with sym = x₀[0] = true. The machine's mode bit is the fuel-side shadow of this
  formula — no separate model branch (U-4: StreamModel describes mathematical output, not
  execution semantics).
- The DRAIN reversal law is deferred to the correspondence layer: it is a statement about
  machine O-stack content vs model stream and needs both sides; it cannot live in the
  pure model file. The correspondence layer will state O@boundary = reverse(prefix) and
  SCRATCH-after-DRAIN = full stream.
- In-file test machine `smTestTM` (q=3, start=2, blank=false; delta/accept inert —
  gadget_initial_partial inspects only q/start/blank): probeTM lives in probe files that
  are not built lake modules, so importing it would violate the U-4 dependency direction.

**Pin inventory (12 native_decide + 1 rfl; regression only per §9.36.C.4/§E)**: anchor
sm_full_instance_encoder (full = encodeFormula(gadget_initial_partial) at the WalkPhase
instance); length regressions ×5 (66/209/56/133/467); composition rfl; edge equalities
sm_full_dw0_encoder (|w|=0, n=3) + sm_full_w1_encoder (|w|=1, n=5); blank=true equality
via structure update (U-2 model-side coverage — catches accidental blank-independence
smuggled into a generator); per-region encoder ties ×4 — sub-foldr over tablePositions
slices encodes to exactly genRegion ++ baseTT (smSliceEnc on smSliceL/A/B/R), tying each
generator to real gadget functions with no hand literals and giving region-localized
failure detection.

**Corrections**:
- **#10 (flattening trap)**: generators first written with `.map` produce `List (List Bool)`
  per cell against declared return type `List Bool`; elaboration backtracked into lambdas
  expected to return Bool (4 type mismatches + downstream sorry contamination of every
  native_decide). Fix: flattening combinator. Lesson: when a generator maps cells to
  sub-streams, the return type demands flattening at the definition site — and the error
  message points at lambda bodies, not the missing flatten.
- **#11 (toolchain idiom)**: `List.bind` does not exist in this core-only toolchain;
  PvsNP's own idiom is `List.flatMap` (PvsNP.lean:1255 uses exactly the
  `(List.range _).flatMap` pattern). Fix: `.bind` → `.flatMap` ×4.

**Sequence status**: step 2 ✓ DONE. Step 3 partially pre-landed — per-region encoder ties
done at model level; the three-way machine tie (machine literal = generator output =
encoder segment) belongs to the correspondence layer. Next: correspondence-layer file
importing StreamModel + probes, stating machine O ≡ reverse(prefix) and per-region
machine≡stream lemmas (step 4), then termination/ledger-bound parallelization (step 5).

#### K. Correspondence layer GREEN — machine ≡ generators at instance level (2026-12-18)

**Step 4 of the §9.36.I sequence DONE**: `probe-walkphase.lean` imports `StreamModel`
(commit `bb5390f`; StreamModel is a built lean_lib in lakefile.toml — U-4's dependency
direction PvsNP → StreamModel → WalkPhase correspondence is now a real import graph, not
just prose). 9 corr pins bring the file to 34 native_decide; scan exit 0, zero
errors/warnings.

**Pin inventory (corr_*)**:
- `corr_x0_tie`: x0Probe ≡ smX0 [t,f] — bridges the harness literal and the model's x₀
  form so cross-file chains terminate.
- `corr_l_exit_o` / `corr_l_exit_o_true` (^[251]): O residue ≡ reverse(smGenL ...) for
  both blanks; the true side uses the `{probeTM with blank := true}` structure-update
  convention (same as StreamModel's sm_full_blank_true_encoder).
- `corr_a_exit_o` (^[679]): O ≡ reverse(genA) ++ reverse(genL) — stack order matches
  wp_a_exit_false's literal shape.
- `corr_rmat_entry_o` (^[784]): O ≡ reverse(genB) ++ reverse(genA) ++ reverse(genL) =
  reverse(genL ++ genA ++ genB) — the full prior-residue stack.
- `corr_prior_decomp`: rlStreamFalse ++ raStreamA2 ++ rbStreamB2 ≡ genL ++ genA ++ genB
  (331 = 66 + 209 + 56). Pure literal↔model tie, no machine run — localizes any mismatch
  to literal-vs-generator arithmetic.
- `corr_full_anchor`: smFullStream probeTM ... = encodeFormula(gadget_initial_partial
  probeTM ... x0Probe) — re-pins StreamModel's anchor (pinned against in-file smTestTM)
  at the real fixture so the probe-side chain terminates at the model layer.
- `corr_drain_false` / `corr_drain_true` (^[1498]): final MF@10 residue (§G item 1:
  GENFUEL@10 is the DRAIN SCRATCH) ≡ smFullStream for both blanks — the DRAIN reversal
  law as a direct machine↔model statement at instance level.

**U-2 finding — PF/PT duality resolved at instance level**: `corr_drain_true` GREEN
closes the gap wp5_final_true's docstring left open ("SCRATCH content differs (PT-based
formula) — unpinned by design, §9.35.L"). The machine's blank=true final residue equals
smFullStream {probeTM with blank := true} 2 7 [t,f] true: CONST materialization (PF for
blank=false, PT for blank=true) agrees with the naive encoder instantiation via structure
update. Consequence: the general theorem may quantify over blank with explicit CONST
materialization; U-2's per-blank ledger obligation remains for the general proof, but the
duality question the ruling ordered investigated ("investigate PF/PT duality before
fixing the quantification") has an affirmative instance-level answer.

**Three-way chain complete**: machine ≡ hand literal (wp_* pins, passes 1–5) ≡ generator
(corr_* pins, this pass) ≡ encoder (sm_* anchor + per-region ties, §9.36.J). No gaps:
every boundary residue carries both a machine-side and a model-side pin meeting at the
same expression.

**Sequence status**: step 4 ✓ DONE. Next is step 5 — parallelize termination and ledger
upper-bound proofs (the first genuinely proof-heavy layer: region induction over
Λ=Fin168, K=Fin27 with §9.33's fuel map, not native_decide pins), then step 6 assembly
once interfaces are stable.

#### L. Step 5 design — termination measure + ledger induction structure (2026-12-18)

**Scope**: Claim 1/B.2 (termination) + Claim 3/B.4 (ledger bound) — the parallelizable
pair of §9.36.F. The AC-5 gate is satisfied (§I signatures fixed: validity
`n ≥ 2|w|+1`, entry `cfgWalkPhase M T n w`, ledger `ledger T n w blank → ℕ` upper-bound
first), so general theorem statements may land. B.3/B.3′ generalization is out of step-5
scope (rides the region-correspondence workstream / step 6 assembly).

**L.1 Prerequisite — machine extraction (U-7, the one decision needing a ruling).**
General theorems quantify over `walkPhaseTM` as a definition, so it must be importable;
today it lives in probe-walkphase.lean (not a built module). Extraction is verified
mechanical: the machine body (lines 112–~1500) contains **zero harness-literal
references** — the only `wp*` mentions in range are docstring prose above `wpStk`.
Plan: new `lean/WalkPhase.lean` lean_lib = walkPhaseTM + Cfg + slot accessors;
`cfgWalkPhase` constructed per §I (x₀ := encodeLenPref w definitional; blank := M.blank
single-source); probe-walkphase.lean imports it and keeps wp* literals, cfgWP, and all
34 pins untouched. Both files re-scan green with byte-identical pin behavior. This is an
additive structural change to a landed artifact — flagged for veto (U-7). Recommendation:
proceed; the alternative (proving inside the probe file) cannot host quantified theorems.

**L.2 Termination measure (B.2).** Two monotone quantities, both instance-parameterized:

1. **Region fuel stacks decrease per cell visit.** TMARK@5 (T markers → L), RUNW@1
   (|w| markers → A_f + entry pop for A_special), RFWD@6 (|w| bits → A_w), BRUN@7
   (B markers → B), TMARK2@4 (T+1 markers incl. the boundary marker → R). Each region's
   driver wrapper pops exactly one fuel marker per cell; exhaustion branches to the next
   region (§9.33.C). Total fuel = W = 2T+n+1 markers, each consumed exactly once.
2. **Ctr advances by exactly stride = q+3 per processed cell** (headIdx law, §I/U-3
   audit: headIdx(k) = (k+1)(q+3)). Instance chain bin(18)→bin(48)→bin(60)→bin(78) at
   boundaries = (cells+1)·6 for cells 2/7/9/12, final W=12 ✓ — the Ctr sequence is a
   step ledger in disguise and doubles as the progress witness.

Measure: lexicographic (region phase index, fuel remaining in current region, cycle-label
descent). Within-cell: the E-chain descends monotonically E1..E10 → next-region driver;
the only loops are FIN carry (bounded by Ctr digit count, O(log q)) and DRAIN (bounded by
|O| ≤ total emitted width — per-cell widths vary with head-digit growth, structural via
headVar arithmetic, no circularity with the ledger). **B.2 statement shape** (final at
landing): `walk_terminates (inst : WalkInstanceValid) : ∃ N ≤ ledger inst, halted
(iterateWalk inst N)` — bounded halt, so B.2 and B.4 share the ledger without conflating
(termination = existence; bound = correctness of the expression).

**L.3 Ledger structure (B.4).** `ledger T n w blank` = sum of per-region bounds + fixed
overhead, coefficients derived during proof (U-5: bound first, closed form is polish):

| Cluster | Instance steps | Cost model (§9.33.B/C) |
|---|---|---|
| prelude | 123 | peel + conversion O(q·log q) + 3 increment/park passes + repair \|w\| + dup (2T+1) + PSV (s+1 increments) |
| L | 128 (+4 transition) | CONST materialization + T × cell cycle + exit transition |
| A | 424 (\|w\|=2) | special extended cluster (SV pass) + (\|w\|−1)·A_f + A_true transition + \|w\|·A_w |
| B | 105 (B=2) | overhead + B × reduced cycle |
| R-MAT | 9 | boundary handoff cluster |
| R+DRAIN | 705 | (T+1) × cell cycle + DRAIN (\|O\| bits ≈ 1 step/bit) |
| **total** | **1498** | both blanks halt at 1498 (scan dump ✓) |

Per-cell emission widths (regression anchors, §E classification): L 33×2; A 51/37/39/41/41;
B 28×2; R 43/45/45; baseTT 3 → 467 total ✓ (StreamModel length pins). Blank-invariance of
the ledger *value* holds at the instance (both blanks 1498) but stays a per-blank signature
per U-2 — invariance would be an independent theorem, and §B.5's "q=3 coincidence is not a
theorem" discipline applies.

**L.4 Induction granularity — region clusters with boundary contracts.** Not per-label
(168 labels is unmanageable); per-cluster: PRELUDE / L / A (four sub-regions) / B / R-MAT /
R+DRAIN. Each cluster lemma: from a generalized entry-contract config, exactly k steps to
the exit contract, k = the region formula. Boundary contracts generalize the probe pins
(^[123] L entry, ^[255] A entry, ^[679] B entry ≡ cfgRB2 shape, ^[784] R-MAT, ^[793] R
entry ≡ cfgRR shape, ^[1498] halt) into config *functions* of (T,n,w,blank). Decision
(low-stakes, made here unless vetoed): explicit contract functions at pin-fixed boundaries;
interior fuel/Ctr laws stated as invariants rather than full configs. Cluster lemmas
compose: termination = chain of six; ledger = sum of k's.

**L.5 Parallelization + file layout.** Shared substrate (cluster framework: entry/exit
contracts, fuel-pop law, Ctr advance law) then two independent theorem sections — B.2 and
B.4 prove in either order or by separate workers off the same substrate (§F: "parallelizable
off the critical path"). Decision (low-stakes, made here unless vetoed): single file
`lean/WalkLedger.lean` importing WalkPhase + StreamModel; split later if it bloats.

**L.6 Instance regression net.** Per-cluster step-count pins (123/128/4/424/105/9/705,
total 1498 — boundary pins already exist; add cluster-internal ones); P3 width coverage
(A-zone haltStep |w|=0/1/2 = 107/261/424) must be reproduced by the general formulas at
region level — regression data, never assumptions (§E discipline).

**L.7 Unresolved decisions.**

- **U-7 — WalkPhase lib extraction (L.1).** Forced-by-quantification but touches a landed
  artifact; additive only (machine definition moves verbatim, probe imports). Recommendation:
  proceed. Veto-able only in favor of "prove inside the probe file", which cannot host
  quantified theorems — i.e., effectively not veto-able without redefining step 5.
- File layout (L.5) and contract level (L.4): decided in-note, veto-able at low stakes.

**L.8 Acceptance criteria — step 5.**

- **AC-5a**: WalkPhase.lean extracted; probe re-scan green, pins byte-identical in behavior.
- **AC-5b**: B.2 stated per §I signatures and proved sorry-free; instance regression ties
  haltStep = 1498 (both blanks).
- **AC-5c**: B.4 stated (`ledger T n w blank`, upper bound) and proved; instance regression:
  ledger(2,7,[t,f],blank) ≥ 1498 with the exact value pinned where the formula is exact.
- **AC-5d**: four-claims separation maintained — B.2/B.4 independent statements, no conflation
  (line 4640 discipline).
- **AC-5e**: no instance numerics in general statements; structural constants vs instance
  parameters vs regression data classified per the ruling's separation requirement.

#### M. U-7 extraction session record — AC-5a GREEN (2026-12-18)

**Ruling executed**: U-7 approved with six qualifications; the guardrail ("don't let the
Ctr ledger arithmetic silently become the termination argument") is recorded below as a
standing constraint on step-5 proof work.

**Extraction (commit `a5d876e`)**: `lean/WalkPhase.lean` = canonical machine lib —
verbatim move of probe lines 86–1583 (CCReg + full-adder helpers faSum/faCarry/faSumO/
faCarryO/allNone, walkPhaseTM : FinTM2 with Λ=Fin168 K=Fin27, wpStk census-slot map,
ascribed *AtWP projections). The probe diff is exactly **+1 import line −1498 block**:
zero semantic change (qualification 3). haltStep/finalWP (`partial def` scan idioms) and
all instance literals + pins stay in the probe. Verification chain: `lake build WalkPhase`
OK → standalone scan exit 0, zero output → probe re-scan exit 0 in 2.7s with every pin
passing against the imported definition and dump output byte-identical (haltStep 1498 both
blanks) → theorem count 33 before = after (qualification 1: pins preserved).

**cfgWalkPhase (commit `e13df8b`)**: generalized entry config per the §I signature, with
one honest deviation — **residue is an explicit parameter**. Its general form is deferred
by §I's own B.3′ note (definition against CookLevinBuilder's emissionCopiesAux at M3′c-2
signature finalization), and it is irrelevant to B.2/B.4: the walk never consumes below
the peel point, and preservation is a step-6 lemma (instance-pinned wp5_final_false/true).

Per-slot grounding status:

| Slot | Rule | Grounding |
|---|---|---|
| tape@0 | encLenUnary M.q ++ [true, M.blank] ++ residue | encLenUnary confirmed = replicate q false ++ [true] (PvsNP:4289); blankBlock per §9.33.B step 2; blank := M.blank single-source (§I) |
| runw@1 | replicate \|w\| false | U-3 audit §I.3 |
| start@2 | replicate M.start.val false | instance value + CP_A/CP_B preserving copy (labels 29–31) + startAtWP=wpM pinned at halt; **consumption audit discharged 2026-12-24** — `wl_cp_window_restores_start` (window restores START exactly under TMP-empty discipline) + `m_touches_2_false` (no arm outside {29,30} touches slot 2): preserved resource, non-consumption |
| accept@3 | [] | mirrors cfgWP; no consumer identified (flagged) |
| wrev@4 | reverse w | U-3 audit §I.5 slot-4 multiplexing timeline |
| tmark@5 | replicate T false | §9.33.A fuel map |
| brun@7 | replicate (n − (2\|w\|+1)) false | U-3 audit §I.2 (entry-config constant, independent of T); truncated subtraction — validity n ≥ 2\|w\|+1 lives in theorem hypotheses |

**Tie pins**: corr_cfg_tie_false/true GREEN as accessor conjunctions (label + the seven
wpStk-set slots; remaining slots [] on both sides by wpStk's else branch). Structural Cfg
equality is not decidable — function slot field (correction #13) — so the house form is
per-accessor ties, matching every existing pin. **Scope honesty**: at this instance
T = B = |w| = s = 2, so slot values alone cannot distinguish the generalization rules;
the pins catch construction drift (wrong slot order, wrong tape blocks, wrong literal),
while rule distinctness rests on the fuel-provenance audit and machine-side consumption.
Probe now at 36 native_decide; both files scan green.

**Corrections**: #12 — Lean 4 file grammar requires imports before the /-! module docstring
(first WalkPhase build failed on placement; one cycle). #13 — FinTM2 Cfg structural
equality is not decidable (function slot field); accessor-conjunction ties are the house
form for config comparisons.

**Standing constraint (U-7 ruling) for step-5 proof work**: the Ctr ledger is evidence of
progress, **not** the termination argument. The lexicographic measure must independently
establish well-founded descent; the stride law and region-fuel consumption are proved as
invariants, never assumed because the regression instance works. 1498 is an anchor, not
the theorem.

**Sequence status**: AC-5a ✓ DONE (extraction clean + cfgWalkPhase landed with tie pins).
Next: `lean/WalkLedger.lean` — B.2 bounded termination + B.4 ledger bound under the
invariant-first discipline above (§9.36.L structure, ruling qualifications 4–6).

#### N. Step-5 progress pointer — WalkLedger substrate landed (2026-12-19)

**Sequence status**: AC-5a ✓ DONE; step 5 IN PROGRESS. `lean/WalkLedger.lean` now exists as a
built lean_lib — 236 declarations, zero sorries, `lake build WalkLedger` green at HEAD
(`68869db`). B.2 increments have run through inc 4p-A: substrate (`wlPhasesRemaining`,
`wlFuelRemaining`, regionOf), conversion-region step facts, cellWork maps + nested-descent lemma,
μ assembly (`wlMeasure`), owner-descent roadmap steps 1–7 step-ties, and the WF assembly
`wl_chain_reaches_driver` — chain configs reach DRIVER(59) via WellFounded.fix. What has NOT
landed: `walk_terminates` itself (the iterateWalk/halted statement shape does not exist yet;
compute-phase nested depletion is sub-inc C) and the B.4 ledger bound. The living status record
is `docs/state/walkledger-b2-measure-design.md` §9; the U-7 standing constraint holds throughout
(Ctr ledger = evidence, not termination argument; 1498 = anchor, not theorem). The 2026-12-18
session handoff that oriented this work is consumed — archived under `docs/state/historical/`.

### 9.37 Union-composition grounding (:805) — obligation spec + blocking semantic question (F4)

Status: **docs-only + one green probe; no PvsNP.lean changes.** Grounding pass over the queued
`:805` sorry (`InNP_union.simulates`, "local TM composition") ahead of any design work, per the
§9.18e item-4 queue. Finding: §9.18a's "self-contained, scoped" label is **falsified** — the goal
sits on an unresolved semantic question (F4) that gates every construction option. RULING
REQUESTED (§9.37.F) before further Lean effort is spent here.

Grounding reads (all verified against source 2026-12-24): `PvsNP.lean:680` (`pairEncode` — `c`
raw, no delimiter/terminator), `:691` (Verifier structure), `:770–786` (`unionVerify` +
`certBoundUnion` + the padding-consistency docstring), `:793–806` (`InNP_union` statement; sorry
at `:805`), `:656` (`validTable`), `:6035`/`:6053` (`validTable_eq_iterate` /
`acceptsInSteps_iff_iterate` — G5Plumbing glue), the `quickAcceptTM` absorbing-accept precedent,
and `:4473–4489` (the SAT_verify collision docstring — the G3 precedent).

#### A. Goal shape (exact)

`∃ M_u : SimpleTM, ∀ w c, unionVerify L M vL vM w c ↔ acceptsInSteps M_u
((vL.verifyTime + vM.verifyTime).eval (w.length + c.length)) (pairEncode w c)`.

Two structural facts frame everything below: (1) `verifyTime` is a **witness choice inside the
proof term** — the completed proof may pick any bound, not just the placeholder sum; (2)
`acceptsInSteps` unfolds to an iterate-form statement (G5Plumbing), so composition reasoning
happens on `(Config.step M_u)^[T] (Config.initial M_u x)` — no table construction needed, but
the run length is **exact** (`T+1` rows, last row accepting).

#### B. F1 — boundary-knowledge wall (tag discovery)

The sub-runs must simulate the selected machine on `pairEncode w rest`, but `M_u`'s tape is
`pairEncode w c = prefix ++ tag :: rest` with the tag at offset `2|w|+1` — unbounded. Locating it
requires traversing the initial false run (length `|w|`) and then skipping `w` (another `|w|`
bits): finite control cannot hold `|w|`, and a single head cannot be in two places. This is the
same wall family as §9.25/§9.28 (no random access, no duplication, unbounded counting), now in
SimpleTM. Options: **R1** marker-shuttle phase-0 — write `|w|` down in unary on fresh cells,
traverse `w` consuming markers, then normalize the tape to `pairEncode w rest` (erase-tag +
shift-left, or copy-to-scratch), then product-simulate with physical head = virtual head; phase-0
cost O(|w|²)-ish, absorbed by a generous witness bound (F2). Destructive normalization is safe:
the original input is never read again. **R2** re-encode — rejected by history (`pairEncode`
frozen per G2/G5; `Verifier` load-bearing post-G1 repair). **R3** defer.

#### C. F2 — witness-bound freedom + padding arithmetic (helper validated)

Sticky-absorb design: `M_u` enters an absorbing state when the sub-state = accept (δ total,
absorb loop — the `quickAcceptTM` pattern); acceptance at exactly `T_u` then holds provided
`s ≤ T_u` for all inputs, where `s` = phase-0 cost + sub-accept time ≤ phase0 + p.eval(|w|+|rest|).
Since `verifyTime` is free, choose `T := phase-cost-poly + vL.verifyTime + vM.verifyTime`; the
domination discharges via monotonicity of eval over Polynomial ℕ plus arithmetic. **Helper gap
closed**: no such monotonicity lemma exists in mathlib at this toolchain; validated in
`lean/probe-evalmono.lean` (green, zero warnings): `eval_mono_nat (p : Polynomial ℕ) {a b} (h :
a ≤ b) : p.eval a ≤ p.eval b`, via `eval_eq_sum_range` (x is EXPLICIT — a bare `rw` revised only
the LHS; instantiate per side) + `Finset.sum_le_sum` (`apply`-from-goal pins the `AddLeftMono`
instance; `refine`-with-lambda leaves metavars and sticks) + `Nat.mul_le_mul_left` /
`Nat.pow_le_pow_left`. The probe's third pin tests the exact tag-slack shape
`p.eval (n-1) ≤ (p+q).eval n`. Degenerate cases (p = q = 0) are handled by the phase-cost term.

#### D. F3 — absorb discipline + reverse direction

Design constraint: absorb fires **only** on sub-accept. Reverse direction: verdict false → the
sub-run is not accepting at its exact bound (hypothesis mpr side) → fidelity lemma (phase-L
encoded config ≡ sub-machine config under post-normalization tape alignment, head = 0 start) +
budget domination (`T_u ≥ phase0 + p.eval`) → `M_u` not accepting at `T_u`; contrapositive gives
(⇐). Forward direction: hypothesis mp side supplies the exact-length accepting run; mirror +
absorb + sticky give acceptance at `T_u`. Both directions hinge on F1's normalization being
correct — which is why F1 gates the construction even if F4 resolves favorably.

#### E. F4 — tape-equivalence collision class (BLOCKING)

`pairEncode` keeps `c` raw (`:680`). Under any blank choice β := M.blank, two certificate strings
whose encodings agree after stripping trailing β's are **tape-indistinguishable**: `Config.step`
preserves tapeAt-equivalence together with state/head (`:4482`), so both runs share one state
sequence — the file's own G3 argument. The G3 precedent (`:4478–4486`): the length-guard version
of SAT_verify was refuted by exactly this collision (`pairEncode w []` vs `pairEncode w [b]`);
resolved by dropping the guard, making `verify` invariant ("semantically free" via `getBitAt`'s
out-of-range default).

`unionVerify` routes on c's head and passes `rest` to **opaque** sub-verifiers. Under β = false
the all-false chain `c_k = [false]^k` is a single tape class (`prefix ++ false^ω`); the required
verdicts along it are `vM.verify w []` (k = 0, 1) and `vM.verify w [false]^{k-1}` (k ≥ 1). Those
values are constrained only by InNP M — and under β_M = true the chain members' tapes are pairwise
distinct, so they can be adversarial. The shared-run constraint forces ONE state sequence to
satisfy `acc(s_{T(|w|+k)}) = verdict_k` for all k, with `T = (p+q).eval` opaque: exact-time
acceptance gives some slack (acceptance steps vary with k), but no fixed δ can track arbitrary
verdict sequences against opaque bound evaluations — recovering k from elapsed steps would require
inverting T. Symmetrically under β = true the class {[], [true], …} forces `vL.verify w []` vs
`vM.verify w []` agreement. The `unionVerify` docstring's padding-consistency claim (`:775–778`)
covers only the boundary pair; full invariance would require sub-verifier padding-invariance that
InNP does not supply.

**Status: provability of `InNP_union` as stated is UNDETERMINED at this depth.** Reading (i): F4
is fatal for adversarial vL/vM → a restatement is needed (padding-invariant sub-verifier
hypotheses, or a self-delimiting certificate encoding — `pairEncode` frozen). Reading (ii): the
exact-time semantics + witness freedom conspire to make it provable via a clever M_u — no
construction found; and F1 must be solved regardless. Either way F4 gates the design pass: do not
spend Lean effort on :805 until this is ruled.

#### F. Correction + ruling request

**Correction (§9.18a, append-only):** the `:805` row's "no — self-contained, scoped, untouched"
is falsified by F4 (+ F1). §9.18a text left as historical record. `:232` (upstream mathlib
`TM2ComputableInPolyTime.comp`) and `:755` (FinTM2→SimpleTM reverse bridge) unchanged this
session — off critical path, still blocked/queued as recorded.

**Ruling requested:**
1. **F4 stance** — is `InNP_union` intended to hold as stated? If yes: which resolution
   (padding-invariant hypotheses / encoding change / other), and what owner-approved restatement
   shape? If the goal is to be retired or restated, record it here before any design pass.
2. **Corridor style note** (`8c2f501`) — the `.corridor` fix body rides the item-7 baseline
   `wl_A_term_*` legs directly instead of `wlATie_corr_*` + orbit glue + IH (ties drop the
   `var.2.1 = none` conjunct; re-threading would duplicate census-guarded baseline). Approve the
   deviation, or order the tie-riding rewrite?
   **UPDATE (same session):** `.cycle` (`4899a14`) followed the same term-leg route — its
   docstring carries the parallel flag (tie-riding would need ~400 lines of O-3 carry
   strengthening across the 15 chain ties + the gen tie, whose `_stk10_reg` bases already prove
   the dropped conjuncts). This ruling now covers both scopes; the WF assembly (`d43a0e2`) is
   insensitive to the choice.
3. ~~**Next increment**~~ — RESOLVED same session: `.cycle` (`4899a14`) + WF assembly (`d43a0e2`)
   landed; item-6 arc complete. Next frontier item: B.4 ledger bound (measure refinement riding
   the assembly's descent-order exposure).

## §9.38 Owner rulings (2027-01-01)

Two pending owner decisions recorded in one session (repair-ledger UPDATE 45
session; clarify form):

1. **F4 ruling (§9.37.F, :805 InNP_union)** — owner picks **RESTATE with
   padding-invariant sub-verifier hypotheses**. Direction aligned with G5a's
   `Verifier.pad_invariant` precedent; the theorem is kept (natural NP-union
   closure). Work gated: off the Cook-Levin critical path, so it queues behind
   leg 4a. Before any Lean effort, a fresh grounding pass must shape the
   restated statement — §9.37's analysis concluded InNP as currently stated does
   not supply full invariance, so the Verifier/InNP spec change itself needs its
   own obligation-shape review (the pad_invariant field postdates parts of the
   F4 analysis; whether it discharges the collision class under β_M = false is
   exactly what the grounding pass must settle). Ruling does NOT authorize a
   design pass on the old statement shape.
2. **§9.17 architecture direction (:5197 SAT_in_NP evaluator)** — owner picks
   **Rust simulator first (bank+harden)**: build the executable reference
   implementation of the evaluator machine as evidence while Lean construction
   continues; goal review (§9.14b wall revisit) follows the simulator. The
   coupling grind stays closed at fragment level per §9.17's verdict — this is
   a work-order decision, not a re-opening of the negative results.

**Session track pick**: leg 4a via CookLevinBuilder M3 emission loops / step-5
tail — the TMARK2 lifecycle arc (spec `walkledger-spec-tmark2.md`) continues at
inc 9: endpoint-gate discharge (slot-7 writer scan along corridor 25–89 + @10
zero-width entry anchor) then the R-phase consumption side. Both rulings above
queue behind it.

**Addendum (same session, post-ruling): inc 9 grounding outcome.** The first probe of the
TMARK2 arc (`lean/probe-stk7-geometry.lean`, commit `d3b431d`) falsified the spec's planned
"endpoint-gate discharge" route: POST_S(89) is visited once per orbit with BOTH inc-8 handoff
gates failing (@10 mode-bit-false, @7 BRUN undrained — BRUN drains only at label 130 in region
B, which follows A). The general seeding fact lives at B DRIVER(130): k+1 visits drain BRUN one
item per B-cycle, visit k+1 seeds @4 := true::t → R-BRANCH(132). Full empirical route +
re-scoped increment list: `walkledger-spec-tmark2.md` inc-9 amendment. Consequence for this
session's track: the M3 emission-loop work at this stage is dominated by cell-cycle closure
infrastructure (B / rMat / rDrain step facts — explicitly unlanded per WalkLedger's gap
inventory), which exceeds the spec's original "medium — 3–5 increments" sizing. Sequencing
checkpoint raised to the owner.

**Addendum 2 (same session, post-checkpoint): checkpoint premise dissolved — record corrected.**
A follow-up survey of WalkLedger's landed inventory falsified the addendum's "dominated by
cell-cycle closure infrastructure" claim:

1. **The gap inventory at WalkLedger :2985 is stale** (predates B.2 incs 8a–8h/9c-2). Landed
   since: BRUN@7 battery ×14 (inc 8a), TMARK2@4 rDrain battery ×19 (inc 8b), orbit lifts + range
   closures for both regions (inc 8c, gate-free slot facts), reg.B preservation battery + gated B
   range closure (inc 8f), generalized visit-consume with @7/reg.B conjuncts for both drivers
   (incs 8e/8g), **B-side fuel iteration + rMat handoff (inc 8g: `wl_B_fuel_iterate_aux` :12926,
   `wl_B_fuel_iterate` :12973, `wl_B_handoff_to_rmat` :12986 — from any DRIVER_B(130) config with
   reg.B = none, some orbit consumes ALL BRUN markers and seeds @4 := true::t → R-BRANCH(132))**,
   config-level dispatch strengthening (inc 9c-2), and `wl_A_terminates_all` (inc 11g-x —
   wlATerminates discharged unconditionally). Build green at correction time.
2. **The TMARK2 spec's inc-9 amendment "9-seed" item was therefore redundant** — it re-described
   inc 8g's landed handoff as new work (survey error: the TMARK2 spec frontier was read without
   cross-checking B.2 incs 8e–8h/9c-2). The spec amendment is corrected in place.
3. **The true remaining WalkLedger piece for cells(R)=T+1** is the route stitch only — per the
   WalkLedger header provenance note (:746) and B.2 Update 2: entry census + DUP-chain loading +
   window invariance + B-driver seed are all proven; what remains is orbit-route composition
   CP_A → B exhaustion, i.e. the region-A dual-fuel segment (POST_S(89) → A-loop iteration → 130),
   "descent territory" (wlFuelSlot .A = none by design). This grounds :5197/final assembly — it is
   NOT on leg 4a's critical path.
4. **Leg 4a (the session track) is independent of the WalkLedger route stitch.** Leg 4a =
   TM2ComputableInPolyTime f via CookLevinBuilder (§9.23 milestone map): M0–M3′c-1 landed, zero
   sorries; §9.22's serialization wall was resolved by the 2026-12-17 fix pass (lenPref dropped
   from and/or children; post-fix sizes linear — "leg 4a now statable as provable"). Remaining:
   M3 gadget emission loops (five families) → M4 assembly (outputsFun) → M5 discharge. The builder
   machine parses M_v's encoding and emits over δ copies — no walkPhaseTM dependency. Open question
   for the M5 stage only: whether the discharge routes through TM2ComputableInPolyTime.comp (:232,
   mathlib proof_wanted, tracked isolated/low-priority in the repair ledger) or constructs a single
   bounded-iteration machine directly.

**Sequencing resolved**: the owner's clarify pick ("grind the re-scoped arc") was predicated on
9-seed being new critical-path work; it landed as inc 8g, so there is nothing to grind. The
standing track pick (leg 4a via M3 emission loops) resumes directly. The region-A route stitch
remains queued as :5197-adjacent work per ruling 2's Rust-simulator-first work order.

**Addendum 3 (same session, post-"go" architecture re-derivation): Addendum 2's leg-4a/WalkLedger
separation claims were WRONG — corrected here.** Root cause: Addendum 2 read the §9.23 milestone
map (which CookLevinBuilder.lean's own header marks SUPERSEDED by §9.27 V-A staging, "retained as
historical plan") as the current program, without checking where the M3′c-1 general-theorem layer
lives. Re-derived against primary sources:

1. **walkPhaseTM is the M3′c-1 machine.** WalkPhase.lean header: "canonical WalkPhase machine
   definition (M3′c-1)"; B.2/B.4 increments carry `feat(M3′c-1)` commit labels (e.g. c6301a8);
   its SCRATCH output ties to `encodeFormula (gadget_initial_partial M T n x₀)` — the initial
   family only (StreamModel pins; UPDATE 41 three-way chain machine ≡ literal ≡ generator ≡
   encoder GREEN at instance level, haltStep 1498 both blanks).
2. **WalkLedger is that machine's general-theorem layer.** §9.36.I sequence: validity +
   cfgWalkPhase ✓ (e13df8b), StreamModel ✓ (592e8ad), termination/B.2 ✓ (wl_walk_full_termination
   capstone, unconditional), **B.4 ledger-bound/TMARK2-lifecycle work IN PROGRESS** (this
   session's workstream; TMARK2 spec owner-picked 2026-12-20 as a live weave), B.3 output
   correspondence pending ("assemble the general theorem only after interfaces are stable").
   UPDATE 41: "Next: step 5 — termination + ledger upper bound (first proof-heavy layer)."
3. **Leg 4a's critical path runs THROUGH WalkLedger.** B.3 correspondence needs per-region cell
   counts; the R region's T+1 right-padding cells ARE the TMARK2 arc's target (§9.36.A structural
   law table: "R fuel = T + 1 … TMARK2 = T copied ++ boundary 1"). Addendum 2's claims that
   "leg 4a is independent of the WalkLedger route stitch" and that the stitch "serves :5197" were
   both wrong. (:5197/G3 evaluator is a separate machine line — G3Evaluator.lean, §9.14b walls;
   ruling 2's Rust-simulator-first work order governs THAT site only.)
4. **UPDATE 45's :6180 item is incomplete, not wrong** on its sorry-site analysis: it described
   CookLevinBuilder's component line (M1′-M3′: encoding round-trips, parseTM, deltaTM, setupTM —
   the V-A closed-schema pieces + emissionCopies tape layout) without the walkPhaseTM/WalkLedger
   general-theorem layer the M3′c-1 program actually builds. Its "single FinTM2 machine, no comp
   lemma" note remains valid for the eventual outputsFun assembly. How the component machines and
   walkPhaseTM compose at M4 is an open interface question — flagged, not resolved here.
5. **Corrected leg 4a path**: finish B.4/TMARK2 (region-A dual-fuel route stitch = the true
   remainder of cells(R)=T+1) → B.3 correspondence theorem → M3′c-2 families (transitions/
   consistency/accept/headUniqueness, riding CookLevinBuilder positional lemmas + emissionCopies;
   §9.36.D.1) → M4 assembly (outputsFun) → M5 discharge :6239.

**Next increment**: region-A dual-fuel route fact — POST_S(89) → A-loop iteration → DRIVER_B(130)
with @4 = t preserved and reg.B = none at arrival; probe-first per house pattern; "descent
territory" (wlFuelSlot .A = none by design). The TMARK2 spec amendment's "queued per ruling 2"
line is corrected in the same pass.

**Addendum 4 (same session, post-inc-12): the route-stitch core landed — MAT_SEL-seeded A-loop
iteration carries TMARK2@4.** Inc 12 spliced 35 declarations into WalkLedger (section after inc
11c; probe provenance `lean/probe-aroute-tmark2.lean`; `lake build WalkLedger` green, 6685 jobs;
import smoke check green). Core theorem **`wl_A_cycle_iteration_tmark2`**: from MAT_SEL(116) with
@10 = fuel, pos-2 = none, TMARK2@4 = tmark2 ⇒ some orbit reaches DRIVER_B(130) with @10 = [],
pos-2 = none, TMARK2@4 = tmark2. The TMARK2 spec's three open sub-obligations from the grounding
session are all discharged: (i) cycle-label δ audit — rode the landed inc 11b/11c stk10_reg
battery; (ii) FUSED-depletion termination — strong-induction mirror with @4 threading through the
continuation helper (`stepAux_stk4_preserved`); (iii) non-writer lift — resolved by per-waypoint
`wl_step_preserves_tmark2_of_ne` + `m_touches_4_false` instead of the proposed interval/omega
lift (mechanical threading of ~15 mirrors: guaranteed green, lower risk than a fresh succ-audit
over 29+ data-dependent branch labels). Axioms [propext, Classical.choice, Quot.sound] on every
declaration. **Next increment (inc 13 — route-fact assembly)**: (a) drain-pipeline @4 twin
(POST_S(89) dual-fuel segment 89 → … → MAT_SEL(116), labels {85–89} off the writer set);
(b) `wl_B_fuel_iterate` @4 seed conjunct (B cell-unit labels {117–129, 131} non-writers);
then compose the full route fact POST_S(89)@4=t ∧ reg.B=none ⇒ DRIVER_B(130) with both preserved
— the input B.3 correspondence needs for cells(R)=T+1 (Addendum 3 item 5, leg 4a critical path).

**Addendum 5 (same session, post-inc-13): inc 13 landed — the route-stitch arc is complete.**
12 declarations spliced into WalkLedger (inc 13 section after inc 12; probe provenance
`lean/probe-aroute-post89.lean`; `lake build WalkLedger` green; axioms [propext, Classical.choice,
Quot.sound] on every declaration). Headline **`wl_A_post_89_route_tmark2`**: POST_S(89) with
reg.B = none ∧ TMARK2@4 = tmark2 ⇒ some orbit reaches DRIVER_B(130) with reg.B = none and @4 =
tmark2 — all three POST_S branches covered ungated (zero-width nil/true exit in one step; dual-fuel
runs the drain pipeline + inc-12 iteration), no @10 conjunct (nothing downstream of DRIVER_B reads
it). Also landed: `wl_B_fuel_iterate_tmark2` — @4 survives B's fuel consumption (cell-path bridge
`wl_b_cellpath_nonwriter4` + visit-consume mirror riding `wl_orbit_tmark2_const_nonwriters`), so
the none-step handoff seeds R with exactly T+1 markers. Correction recorded in the spec: the
inc-13 proposal's "89 → 87×3 → 88×3 → …" segment description was a garbled grounding trace; the
real pipeline is 89 →(1 step)→ 87 →rfwd→ 88 →scr→ 86 →push→ 85 →runw→ 116. **Next increment
(inc 14)**: compose the seeding chain (route fact + B iteration + none-step handoff → R consumption
accounting) and scope the B.3 per-region cell-count correspondence — the last WalkLedger-side input
to leg 4a's M3′c-2 families.

**Addendum 6 (same session, post-inc-14): seeding chain landed; B.3 scoped as Gaps R-1/R-2.**
`wl_A_post_89_seeds_r_tmark2` — POST_S(89) ∧ reg.B=none ∧ @4=t ⇒ R-BRANCH(132) with @4 = true :: t
— spliced into WalkLedger (inc 14; probe `lean/probe-aroute-seedchain.lean`; green, axioms clean).
Scoping discovery: inc 8 (`6289654`) had already landed the handoff lemma + a ZERO-WIDTH corner seed
fact (`wl_post_s_bseed_tmark2`); per the inc-9 grounding the corner fact is non-vacuous only for
B=0 ∧ mode-bit-true, so inc 14's new content is the dual-fuel coverage via route fact → B iteration
@4 twin → inc-8 handoff. Process lesson recorded in the spec: statement-shape greps miss multi-line
declarations — name-based greps are the reliable scoping instrument. **B.3 remainder, named**: Gap
R-1 = orbit route 132 → 155 (R-MAT cluster composition; per-label `wl_rmat_*` battery exists, no
orbit theorem; labels 132–154 off the writer set so @4 rides `wl_orbit_tmark2_const_nonwriters`) —
inc 15; Gap R-2 = cell-count promotion (DERIVED-level per walkledger-cell-count-derivation.md §1),
rides on R-1 + B.2 measure work. With R-1 landed, the seed side of cells(R)=T+1 becomes a single
orbit fact POST_S(89) → R-DRIVER(155) with @4 = true :: tmark2.

**Addendum 7 (same session, post-inc-15): Gap R-1 LANDED — seeding chain end-to-end.**
`wl_rmat_route_tmark2` + `wl_A_post_89_seeds_rdriver_tmark2` spliced into WalkLedger (inc 15; probe
`lean/probe-rmat-route.lean`; green, axioms clean). The planned route was NOT the `wl_orbit_tmark2_
const_nonwriters` lift — the landed umbrella is ∃-form, so the route was re-proved with explicit
orbit equations + @4 conjuncts: four drain legs (133→134→155 PF chain, 135→136→155 PT chain, each a
drain-stack induction with @4 as IH conjunct), the umbrella over wlRMatLabel gated on the sole halt
arm (SEL@26 = [] at 132), and the end-to-end fact POST_S(89) ∧ reg.B=none ∧ @4=t ∧ @26≠[] ⇒ orbit
to R-DRIVER(155) with @4 = true :: t. **The seed side of cells(R)=T+1 is now a single orbit fact**
(gated on @26 ≠ [], which threads by `orbit_26_nonempty`; upstream discharge at POST_S entry remains
entry-anchor territory). Gap R-2 (cell-count promotion) still rides B.2 measure work. Process
lessons recorded in the spec amendment: simp's rfl discharger cannot delta-unfold the K/Γ record
projections (reducible transparency) — dependent/non-dependent stack mixing needs trailing `; rfl`
or the aux-lemma idiom over non-dependent binders; ∃-form leg composition carries labels
propositionally (`hl₁`, never `rfl`).


**Addendum 8 (2027-01-02, post-inc-16): Gap R-3 LANDED — full seeding route from CP_A(29).**
Addendum 7's "single orbit fact" was still gated on reg.B = none ∧ @26 ≠ [] at POST_S(89) entry.
Inc 16 discharges both gates by construction: the reg gap (R-3) resolved via the disjunctive span
closure invariant "c.var.2.1 = none ∨ c.l ∈ [92,100]" — FUSED_SV(99)'s exhaustion step establishes
reg.B = none at the step level (wl_a_fused_sv_both_none's register conclusion), the SE chain [102,115]
preserves it (only pop continuation in range writes c1), and an audit mirror of wl_a_span_succ
carries the disjunct through the closure; at the first reach of 89 it is forced left. Landed:
`wl_A_span_leg_tmark2_reg` (span leg + reg conjunct), `wl_A_corridor_tmark2_reg` (corridor variant,
segment-6 swap), and the headline `wl_A_corridor_seeds_rdriver_tmark2`: CP_A(29) ∧ cons-shaped
BLANK@26 ⇒ orbit to R_DRIVER(155) with @4 = true :: cfg.stk 4. **The seed side of cells(R)=T+1 is
now a single orbit fact from CP_A(29) with no intermediate gates** — the @26 gate is discharged by
the cons-shaped hypothesis (orbit_26_nonempty threads nonemptiness), the reg gate by the closure
invariant. Remaining for cells(R)=T+1: Gap R-2 (cell-count promotion, rides B.2 measure) and the
entry→CP_A(29) prelude composition (entry-anchor territory). Process lesson: programmatic audit
mirroring (generate the 45-arm mirror from the landed audit's exact lines after pre-verifying every
δ fact against lemma conclusions) cut probe iterations to 3→2→0 / 3→0 versus inc 15's hand-rolled
38→14→4→0.

**Addendum 9 (2027-01-02, post-inc-17): entry-anchor lifecycle route — route-stitch arc complete.**
Inc 17 landed the last route-stitch gap: `wl_entry_route_seeds_rdriver` — from any entry config
(label 0, wlRunStk shape), the orbit passes ACC_DRAIN(25) and reaches R_DRIVER(155) with
@4 = true :: c₂₅.stk 5 (TMARK content loaded by the DUP chain at CP_A + B-driver +1 seed). No
intermediate gates from entry. Structure: conv-chain truncation at 25 (prefix of the landed
wl_conv_chain_reaches_32_fuel composition — ∃-form segment compositions truncate at the segment
landing at N) + peel/QLOOP glue + dup_loading + corridor_reg (inc 16a reg endpoint) + seeding
end-to-end (inc 15); @26 threads by orbit_26_nonempty with cons-shape decomposed at c₂₉ for the
corridor gate. **Every lifecycle stage of the TMARK2@4 end-to-end goal now has an orbit-level
machine fact** (entry census → prelude repair drain → mid-walk load → B-driver seed → R consumption
→ exhaustion → halt). Remaining for cells(R)=T+1: Gap R-2 only — cell-count promotion, rides B.2
measure (cycle-return induction over the width-varying cycle); nothing on the WalkLedger route side
blocks it. Probe built green on iteration 2 (one error class: dropped `t` argument in a wlBlankStk
call).

**Addendum 10 (2027-01-02, post-inc-18): slot-5 preservation battery — count-story anchor.**
Inc 18 landed the TMARK@5 writer-set battery (`m_touches_5_false`, decide-exhaustive twin of
`m_touches_4_false`): writer set **{27, 28, 59, 91, 99}** — DUP_A drain / DUP_B restore / L-DRIVER
per-cell fuel pop / CC_B C0KEEP push / FUSED_SV C0KEEP pop. Two findings beyond the battery itself:
(1) the **[0,26] preservation window** is a machine fact — TMARK@5 = entry census survives peel +
conversion/parking + ACC_DRAIN + REPAIR untouched, anchoring inc-17's c₂₅ (c₂₅.stk 5 = entry TMARK);
(2) the scan surfaced **slot 5 as region-L fuel**: L-DRIVER(59) pops one marker per cell visit
(cells(L)=T; exhaustion visit → CONST_DRAIN_A(161)) — @5 is not dead weight after DUP, it's the L
region's consumption stack, then region A reuses it as C0KEEP (CC_B/FUSED_SV balanced), then B/R
leave it alone. Instance pins (probe-walkphase.lean, native_decide, both blanks): @5 = wpM at ^[81]
(first visit to ACC_DRAIN(25); same step as wp_conv_exit_false) and **@4 = [t,f,f] = true :: wpM at
^[793]** (R_DRIVER first-visit seed — §10's R entry-contract step; @5 = []). With inc 17's general
route (@4 = true :: c₂₅.stk 5 at R_DRIVER), the cells(R)=T+1 seed count is connected end-to-end at
instance level: TMARK@5 preserved to 25 → DUP loads @4 := wpM → corridor carries → B-driver seeds +1
→ [t,f,f] at R entry. General promotion |c₂₅.stk 5| = T still needs range closure + entry-census
threading along the truncation orbit (rides B.2 / Gap R-2). Scan-authoritative discipline held:
writer set and both step indices (81, 793) came from #eval scans before pinning; all four pins
verified green on first build.
