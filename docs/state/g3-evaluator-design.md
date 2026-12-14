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