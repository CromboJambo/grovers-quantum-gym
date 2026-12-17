import PvsNP
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.List.FinRange

open Turing StateTransition TM2 Stmt

/-!
# G5b leg 4a — the Cook–Levin formula builder machine (M0 skeleton)

Architecture: `docs/state/g3-evaluator-design.md` §9.23. Proof mechanics and
pitfalls: `lean/probe-tm2-arch.lean` (commit 251bd0b, non-production checkpoint).
Check with `lake env lean CookLevinBuilder.lean` from `lean/` (`import PvsNP`
resolves against the cached olean — verified 2026-12-17).

**M0 status (2026-12-17):** machine skeleton + P0 count phase implemented;
P1–P9 are `halt` stubs. The P0 loop lemma (`count_steps`) consumes the input,
preserves w reversed on stack 3, and leaves |w| false-markers on stack 2.

Milestone map (§9.23): M0 skeleton → M1 counter primitives (unary add, Horner
poly eval) → M2 index emission (encNat binary + lenpref, #eval-pinned) →
M3 gadget emission loops (five families, δ unrolled via σ registers) →
M4 assembly (`outputsFun`) → M5 discharge PvsNP.lean:6239.

Type-level roles (mathlib FinTM2): K = stack index type (here `Fin 4`:
0 = input w, destructively consumed; 1 = output accumulator; 2 = count markers /
work scratch; 3 = preserved w, reversed), Λ = function labels (`BuilderPhase`),
σ = finite registers (here `Option Bool`, the buffered tape bit — extended by
later milestones for carry flags and δ `(q, s)` registers).
-/

/-- Function labels: P0 count |w|; P1 evaluate certBound → B; P2 evaluate
verifyTime → T; P3 build x₀ + n/width setup; P4–P8 emit the five conjunct
subtrees of `cookLevinFormulaPartial` in encodeFormula order; P9 drain to the
output stack and halt. -/
abbrev BuilderPhase := Fin 10

/-- Concrete four-stack configuration: input remaining, output accumulator,
count markers / work scratch, preserved w (reversed). Mirrors the probe's
`stk3` helper. -/
def bStk (inp out cnt pres : List Bool) : Fin 4 → List Bool :=
  fun k => if k = 0 then inp else if k = 1 then out else if k = 2 then cnt else pres

-- M0: parameters unused until the δ-unrolled phases land; names kept for
-- signature stability across milestones.
set_option linter.unusedVariables false in
/-- The builder machine, parameterized by the simulating machine and the two
time-bound polynomials — all concrete in context after `obtain ⟨M_v, h_sim⟩ :=
v.simulates` (design doc §9.23 fact 1). M0: only P0 is implemented; every other
label halts immediately (stub). Later milestones replace stubs phase by phase. -/
def builderTM (M : SimpleTM) (cb vt : Polynomial ℕ) : FinTM2 where
  K := Fin 4
  k₀ := 0
  k₁ := 1
  Γ _ := Bool
  Λ := BuilderPhase
  main := 0
  σ := Option Bool
  initialState := none
  m := fun ph =>
    match ph.val with
    | 0 =>
        -- P0: peek input top; if empty goto P1, else pop, preserve the bit on
        -- stack 3, push a count marker on stack 2, loop. One step per bit
        -- (goto-delimited block).
        peek (0 : Fin 4) (fun _ o => o)
          (branch (fun st => st.isNone)
            (goto (fun _ => (1 : BuilderPhase)))
            (pop (0 : Fin 4) (fun st _ => st)
              (push (3 : Fin 4) (fun st => st.getD false)
                (push (2 : Fin 4) (fun _ => false)
                  (goto (fun _ => (0 : BuilderPhase)))))))
    | _ => halt

/-- Config equality glue (probe pattern: structure eta via field rewrites). -/
theorem bcfg_eq (M : SimpleTM) (cb vt : Polynomial ℕ)
    {l₁ l₂ : Option BuilderPhase} {v₁ v₂ : Option Bool} {S₁ S₂ : Fin 4 → List Bool}
    (hl : l₁ = l₂) (hv : v₁ = v₂) (hs : ∀ k, S₁ k = S₂ k) :
    (⟨l₁, v₁, S₁⟩ : (builderTM M cb vt).Cfg) = ⟨l₂, v₂, S₂⟩ := by
  rw [hl, hv, funext hs]

-- ---- P0 one-step lemmas (flip-bind form so `rw` matches inside iterates) ----

theorem count_step_nonempty (M : SimpleTM) (cb vt : Polynomial ℕ)
    (b : Bool) (rest cnt pres : List Bool) (v : Option Bool) :
    (flip bind (builderTM M cb vt).step)
        (some ⟨some (0 : BuilderPhase), v, bStk (b :: rest) [] cnt pres⟩) =
      some ⟨some (0 : BuilderPhase), some b, bStk rest [] (false :: cnt) (b :: pres)⟩ := by
  show (builderTM M cb vt).step ⟨some (0 : BuilderPhase), v, bStk (b :: rest) [] cnt pres⟩ = _
  simp [builderTM, TM2.step, TM2.stepAux, bStk]
  congr 1
  refine bcfg_eq M cb vt rfl rfl ?_
  intro k
  have hcase : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hcase with rfl | rfl | rfl | rfl <;> simp [Function.update, bStk]

theorem count_step_empty (M : SimpleTM) (cb vt : Polynomial ℕ)
    (cnt pres : List Bool) (v : Option Bool) :
    (flip bind (builderTM M cb vt).step)
        (some ⟨some (0 : BuilderPhase), v, bStk [] [] cnt pres⟩) =
      some ⟨some (1 : BuilderPhase), none, bStk [] [] cnt pres⟩ := by
  show (builderTM M cb vt).step ⟨some (0 : BuilderPhase), v, bStk [] [] cnt pres⟩ = _
  simp [builderTM, TM2.step, TM2.stepAux, bStk]
  rfl

/-- Stub-phase behavior at a concrete label: an unimplemented phase halts
immediately. (Symbolic labels can't reduce the `match` under simp; specialize
per label as milestones land.) -/
theorem stub_halt_step_1 (M : SimpleTM) (cb vt : Polynomial ℕ)
    (v : Option Bool) (S : Fin 4 → List Bool) :
    (flip bind (builderTM M cb vt).step) (some ⟨some (1 : BuilderPhase), v, S⟩) =
      some ⟨none, v, S⟩ := by
  show (builderTM M cb vt).step ⟨some (1 : BuilderPhase), v, S⟩ = _
  simp [builderTM, TM2.step, TM2.stepAux]
  rfl

-- ---- P0 loop lemma ----

/-- Marker-ordering algebra: pushing |w| false-markers (each push prepends)
commutes with a pre-existing marker tail. Used to match the machine's natural
accumulator output against the canonical `replicate` form. -/
theorem rep_false_succ_append (n : ℕ) (cnt : List Bool) :
    List.replicate n false ++ (false :: cnt) = List.replicate (n + 1) false ++ cnt := by
  induction n with
  | zero => simp
  | succ m ih => simp [List.replicate_succ, List.cons_append, ih]

theorem count_steps : ∀ (w : List Bool) (cnt pres : List Bool) (v : Option Bool)
    (M : SimpleTM) (cb vt : Polynomial ℕ),
    (flip bind (builderTM M cb vt).step)^[w.length + 1]
        (some ⟨some (0 : BuilderPhase), v, bStk w [] cnt pres⟩) =
      some ⟨some (1 : BuilderPhase), none,
        bStk [] [] (List.replicate w.length false ++ cnt) (w.reverse ++ pres)⟩ := by
  intro w
  induction w with
  | nil =>
      intros cnt pres v M cb vt
      rw [List.length_nil, Nat.zero_add, Function.iterate_one, count_step_empty]
      simp
  | cons b w ih =>
      intros cnt pres v M cb vt
      have hX : List.replicate w.length false ++ (false :: cnt)
          = List.replicate (b :: w).length false ++ cnt := by
        rw [List.length_cons]
        exact rep_false_succ_append w.length cnt
      have hY : w.reverse ++ (b :: pres) = (b :: w).reverse ++ pres := by
        rw [List.reverse_cons, List.append_assoc]
        rfl
      rw [show (b :: w).length + 1 = w.length + 1 + 1 from by simp,
        Function.iterate_add_apply, Function.iterate_one,
        count_step_nonempty M cb vt b w cnt pres v,
        ih (false :: cnt) (b :: pres) (some b) M cb vt, hX, hY]

/-- Empty-input trace: P0 exits to P1 after one step; the stub halts on the next. -/
example (M : SimpleTM) (cb vt : Polynomial ℕ) :
    (flip bind (builderTM M cb vt).step)^[2]
        (some ⟨some (0 : BuilderPhase), none, bStk [] [] [] []⟩) =
      some ⟨none, none, bStk [] [] [] []⟩ := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_add_apply, Function.iterate_one,
    count_step_empty M cb vt [] [] none]
  exact stub_halt_step_1 M cb vt none (bStk [] [] [] [])
/-!
## M1′ — Verifier description encoding + parser primitives (V-A, §9.27.B)

Owner acceptance criterion (Gate 2 sign-off): "The parser-and-builder machine
must obtain verifier transition data from the encoded input, not from
verifier-specific finite-control construction." Two structural commitments:

1. **Closed builder schema.** The production builder (M2′/M3′) will be a
   parameterless `FinTM2` definition — like `peelTM` in `probe-tape-peel.lean`
   (green, 2026-12-17). There is no verifier argument to hardcode from; every
   verifier datum enters through `initList` and is consumed by tape ops. The
   M0 skeleton above (`builderTM M cb vt`) predates V-A: its P0 input-handling
   mechanics survive (they touch only `w`), but its construction-time
   parameters are replaced by parsing in the production schema.
2. **Tape-peel mechanism.** Opaque-origin unary blocks (`replicate q false ++
   [true]`, q opaque) are consumed one iota layer per step, with the trace
   lemma proved by induction on the generating parameter — validated green in
   `probe-tape-peel.lean`. Opaque parameters enter as induction variables of
   general lemmas (§9.24 uniform-family discipline), never as opaque terms in
   machine construction.

Encoding layout (§9.27.B): unary length prefixes (`false`-run + `true`
terminator — PvsNP's `encLenUnary`, shared with the formula codec), δ graph
enumerated over `List.finRange` (each state exactly once;
`idxOf_finRange : (finRange k).idxOf i = i` pins positions for M2′), direction
as 1 bit (L=false, R=true), coefficients unary. Blocks are written
right-associated so sequential reads match `readLenUnary_encLenUnary_tail`
syntactically.

Staging (owner criteria): this section delivers criterion 1 — encoding +
parser round-trip, entry-level ("reconstructed s b = M.delta s b over the
enumerated domain"). Criterion 2 (machine consumes δ data from tape) is the
M2′ builder trace; block-order composition over `finRange` rides with it.
-/

-- ================= encoding side =================

-- Primitives reused from PvsNP's formula codec (identical layouts):
--   encLenUnary :4289  — n false bits + true terminator
--   encodeLenPref :4293 — LEN-prefixed string (the w region)
--   readLenUnary :4393, readLenPref, and the fundamental peel spec
--   readLenUnary_encLenUnary_tail :4749.

/-- Encode a `Fin q` value as a unary position within `Fin q`. -/
def encFinPos {q : ℕ} (i : Fin q) : BitString := encLenUnary i.val

/-- Direction bit: L = false, R = true (§9.27.B). -/
def dirBit : HeadDir → Bool
  | HeadDir.L => false
  | HeadDir.R => true

/-- One δ entry: next-state position (unary), written symbol (1 bit),
    direction (1 bit). Right-associated so `entry ++ t` reassociates to a
    leftmost unary block for `readLenUnary_enc`. -/
def encDeltaEntry (M : SimpleTM) (s : Fin M.q) (sym : Bool) : BitString :=
  let e := M.delta s sym
  encLenUnary e.1.val ++ [e.2.1, dirBit e.2.2]

/-- δ block: all q×2 entries in `finRange` enumeration order, symbol-false then
    symbol-true per state. Each state appears exactly once
    (`List.count_finRange`, `List.nodup_finRange`). -/
def encDeltaBlock (M : SimpleTM) : BitString :=
  List.flatMap (fun s => encDeltaEntry M s false ++ encDeltaEntry M s true)
    (List.finRange M.q)

/-- TM description block: q, start, accept, blank, δ table (§9.27.B layout).
    Right-associated for sequential reads. -/
def tmEncoding (M : SimpleTM) : BitString :=
  encLenUnary M.q ++
    (encFinPos M.start ++ (encFinPos M.accept ++ ([M.blank] ++ encDeltaBlock M)))

/-- Polynomial coefficient block: natDegree (unary), then `coeff i` (unary)
    for i ≤ natDegree. Unary coefficients per Gate 2 decision 2 — binary only
    if a uniformity claim across verifiers is ever made (§9.27.F). -/
def polyCoeffBlock (p : Polynomial ℕ) : BitString :=
  encLenUnary p.natDegree ++
    List.flatMap (fun i => encLenUnary (p.coeff i.val))
      (List.finRange (p.natDegree + 1))

/-- The w-independent verifier prefix: tm description + both coefficient
    blocks. Its length c_v is constant in `w` — the anchor for M4′'s
    `absorbAffineBound` (§9.27.E, §9.27.B design constraint 1). -/
noncomputable def verifierPrefix {L : DecisionProblem} (v : Verifier L) : BitString :=
  tmEncoding (Classical.choose v.simulates) ++
    (polyCoeffBlock v.certBound ++ polyCoeffBlock v.verifyTime)

/-- Full verifier encoding (§9.27.B): prefix + LEN(w)-prefixed w. Noncomputable:
    extracts the simulating machine via `Classical.choose` from `v.simulates`
    (§9.27.B design constraint 4 — witness consistency: leg 4a's proof must
    `set M_v := Classical.choose v.simulates` so f and the parsed table
    reference the same SimpleTM term). -/
noncomputable def verifierEncoding {L : DecisionProblem} (v : Verifier L) (w : BitString) : BitString :=
  verifierPrefix v ++ encodeLenPref w

theorem verifierEncoding_eq (v : Verifier L) (w : BitString) :
    verifierEncoding v w = verifierPrefix v ++ encodeLenPref w := rfl

-- ================= parser side =================

-- `readLenUnary`/`readLenPref` are PvsNP's (:4393+); this section adds only
-- the bit-level and composite readers.

/-- Read one bit off the tape. -/
def readBit : BitString → Option (Bool × BitString)
  | [] => none
  | b :: t => some (b, t)

/-- Read one full δ entry: next-state position (raw ℕ — Fin reconstruction with
    bound proofs is M2′ machine-side work), written symbol, direction bit,
    remainder. -/
def readDeltaEntry : BitString → Option (ℕ × Bool × Bool × BitString) :=
  fun tape =>
    match readLenUnary tape with
    | none => none
    | some (ns, t1) =>
        match readBit t1 with
        | none => none
        | some (ws, t2) =>
            match readBit t2 with
            | none => none
            | some (db, t3) => some (ns, ws, db, t3)

/-- Read the TM header: q, start position, accept position, blank bit,
    remainder (the δ block). -/
def readTMHeader : BitString → Option (ℕ × ℕ × ℕ × Bool × BitString) :=
  fun tape =>
    match readLenUnary tape with
    | none => none
    | some (q, t1) =>
        match readLenUnary t1 with
        | none => none
        | some (st, t2) =>
            match readLenUnary t2 with
            | none => none
            | some (ac, t3) =>
                match readBit t3 with
                | none => none
                | some (bl, t4) => some (q, st, ac, bl, t4)

-- ================= round-trip (R1, entry level) =================

-- Fundamental peel spec: PvsNP's `readLenUnary_encLenUnary_tail` :4749 —
-- `readLenUnary (encLenUnary n ++ rest) = some (n, rest)`, proved there by
-- induction on n (the iota-exposure mechanism; opaque n enters as an
-- induction variable, §9.24 uniform-family discipline).

/-- **R1 (entry level)** — the owner's "reconstructed s b = M.delta s b over
    the enumerated domain": for EVERY state and symbol, reading the encoded
    entry recovers exactly the components of `M.delta s sym` (next-state
    position, written symbol, direction bit) plus the untouched remainder.
    The encoding faithfully carries delta's graph; the reader inverts it. -/
theorem readDeltaEntry_enc (M : SimpleTM) (s : Fin M.q) (sym : Bool) (t : BitString) :
    readDeltaEntry (encDeltaEntry M s sym ++ t) =
      some ((M.delta s sym).1.val, (M.delta s sym).2.1, dirBit (M.delta s sym).2.2, t) := by
  have h : encDeltaEntry M s sym ++ t
      = encLenUnary (M.delta s sym).1.val
        ++ ([(M.delta s sym).2.1, dirBit (M.delta s sym).2.2] ++ t) := by
    simp [encDeltaEntry, List.append_assoc]
  rw [h]
  simp [readDeltaEntry, readLenUnary_encLenUnary_tail, readBit]

/-- **R1 (header)**: reading `tmEncoding M` recovers q, start/accept positions,
    blank bit, and leaves the δ block as remainder. -/
theorem readTMHeader_enc (M : SimpleTM) :
    readTMHeader (tmEncoding M) =
      some (M.q, M.start.val, M.accept.val, M.blank, encDeltaBlock M) := by
  simp [readTMHeader, tmEncoding, encFinPos, readLenUnary_encLenUnary_tail, readBit]

/-- **R1 (coefficient block head)**: reading `polyCoeffBlock p` recovers
    natDegree and leaves the coefficient runs as remainder. Full sequential
    coefficient consumption is M2′ (machine-side). -/
theorem readPolyCoeffBlock_head (p : Polynomial ℕ) :
    readLenUnary (polyCoeffBlock p) =
      some (p.natDegree,
        List.flatMap (fun i => encLenUnary (p.coeff i.val))
          (List.finRange (p.natDegree + 1))) :=
  readLenUnary_encLenUnary_tail p.natDegree _
