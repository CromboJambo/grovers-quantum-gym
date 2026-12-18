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

**SUPERSEDED by the §9.27 V-A staging** (Gate 1 → Gate 2): the production
builder is a CLOSED schema (no verifier construction parameters — owner
acceptance criterion); δ data enters via tape, not finite control. Current
state: M1′ encoding/parser round-trips + M2′a closed parse machine landed
(repair ledger UPDATEs 13–14). The §9.23 map is retained as historical plan.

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

/-- Polynomial coefficient block — **RETAINED AS DOCUMENTATION** (§9.28.D,
    owner ruling 2026-12-17): removed from `verifierPrefix` under V-A′. Nothing
    evaluates coefficients in-machine any more (in-machine unary multiplication
    of opaque values is impossible — probe-multiplication.lean refutes the
    naive construction; §9.28.B fuel argument covers the rest); the derived
    counters ride the encoding directly as `certBlock`/`timeBlock`. The
    definition and its R1 head lemma below stay green as reversible
    documentation. Unary coefficients per Gate 2 decision 2 — binary only if a
    uniformity claim across verifiers is ever made (§9.27.F). -/
def polyCoeffBlock (p : Polynomial ℕ) : BitString :=
  encLenUnary p.natDegree ++
    List.flatMap (fun i => encLenUnary (p.coeff i.val))
      (List.finRange (p.natDegree + 1))

/-- **V-A′ derived-counter block (§9.28.D)**: `B w = certBound.eval |w|` as a
    unary block. The encoder is a noncomputable term-level mathematical
    function, not an algorithm — classical Cook–Levin computes T w with integer
    arithmetic outside the TM construction; V-A′ places that scalar arithmetic
    in the encoder term because FinTM2 cannot host opaque arithmetic (§9.28.B).
    The machine peels this block with the validated M1′/M2′ peel mechanism. -/
noncomputable def certBlock {L : DecisionProblem} (v : Verifier L) (w : BitString) : BitString :=
  encLenUnary (v.certBound.eval w.length)

/-- **V-A′ derived-counter block**: `T w = verifyTime.eval (|w| + B w)` as a
    unary block — the emission fuel counter of §9.27.D, precomputed by the
    encoder instead of evaluated in-machine (§9.28). -/
noncomputable def timeBlock {L : DecisionProblem} (v : Verifier L) (w : BitString) : BitString :=
  encLenUnary (v.verifyTime.eval (w.length + v.certBound.eval w.length))

/-- The simulating machine extracted from the Verifier witness (§9.27.B constraint 4):
`Classical.choose v.simulates`. `SimpleTM.start : Fin q` inhabits `Fin q`, so
`0 < (simMachine v).q` always holds. Leg 4a's proof must `set M_v := simMachine v` so f and
the parsed table reference the same SimpleTM term. -/
noncomputable def simMachine {L : DecisionProblem} (v : Verifier L) : SimpleTM :=
  Classical.choose v.simulates

/-- **M3′c-1 q block (§9.30.E3, §9.31.F1 ruling R1)**: `encLenUnary q` — the state count as a
unary run, positioned after timeBlock so setupTM's consumption order (LEN-w, w, B, T) leaves it
at the tape head when setup halts. The emission machine peels this into a reserve run of exactly
q markers (exhaustion-terminated); cellSize = q+3 is derived in-machine by increment-loop
conversion (§9.31.D Route R1). No encoder replication of the derived binary form — E3's
"machine derives cellSize" stays strict. -/
noncomputable def qBlock {L : DecisionProblem} (v : Verifier L) : BitString :=
  encLenUnary (simMachine v).q

/-- **M3′c-1 blank-bit block (§9.31.F3)**: delimiter-first `[true] ++ [blank]` — self-delimiting
and unambiguous regardless of the blank value (a bare bit would be confusable with a unary
terminator when `blank = false`). Class 2 under the standing invariant ("representation
assistance must not become computational assistance"): fixed verifier-dependent scalar,
input-independent. The initial family emits `symVar(blank)` at positions i < 0 and i ≥ n;
`M.blank` is consumed with the header, so emission needs it as data. -/
noncomputable def blankBlock {L : DecisionProblem} (v : Verifier L) : BitString :=
  [true] ++ [(simMachine v).blank]

/-- The w-independent verifier prefix (§9.28.D ruling): **tm description only** (header + δ₀).
Coefficient blocks removed — dead weight under V-A′. Its length c_v is still constant in `w`,
the anchor for M4′'s `absorbAffineBound` (§9.27.E, §9.27.B design constraint 1). -/
noncomputable def verifierPrefix {L : DecisionProblem} (v : Verifier L) : BitString :=
  tmEncoding (simMachine v)

/-- Number of transitions cells: T rows × (2T+n+1) positions (§9.29.A; PvsNP.lean:3954 —
`cookLevinFormulaPartial`'s transitions = `range T × tablePositions`, and
`tablePositions` has length 2T+n+1 at :132-133). -/
def transitionCellCount {L : DecisionProblem} (v : Verifier L) (w : BitString) : ℕ :=
  let n := w.length
  let T := v.verifyTime.eval (n + v.certBound.eval n)
  T * (2 * T + n + 1)

/-- Number of unbuffered emission scans: three full δ-table scans per cell — one per clause
family (headLeaves, fromLeft, fromRight; §9.29.A). Owner ruling 2026-12-17: start unbuffered;
buffering is a deferred constant-factor optimization (§9.29.F). -/
def emissionScanCount {L : DecisionProblem} (v : Verifier L) (w : BitString) : ℕ :=
  3 * transitionCellCount v w

/-- k copies of δ concatenated as one bitstring — recursive so the positional drop structure
(`emissionCopies_drop_scan`) unfolds definitionally. -/
noncomputable def emissionCopiesAux (δ : BitString) : ℕ → BitString
  | 0 => []
  | k + 1 => δ ++ emissionCopiesAux δ k

/-- **Emission region (§9.29 ruling A)**: one δ-block copy per scan, consumed sequentially by
the emission machine. Replication supplies data availability — concrete δ values in consumption
order — never precomputed computation: no transition results, clause outputs, traversal, or
machine structure are encoded. Owner ruling: "The encoder supplies enough material to make the
computation possible; it does not perform the computation on the machine's behalf." The honesty
boundary (§9.29.F): if the encoder starts arranging information according to the answers the
machine is supposed to compute, that crosses from data replication into computation outsourcing. -/
noncomputable def emissionCopies {L : DecisionProblem} (v : Verifier L) (w : BitString) : BitString :=
  emissionCopiesAux (encDeltaBlock (simMachine v)) (emissionScanCount v w)

/-- Full verifier encoding (§9.27.B layout + §9.28.D derived counters + §9.29.A emission region
+ §9.31.M3′c-1 scalar blocks): prefix + LEN(w)-prefixed w + B block + T block + q block +
blank-bit block + per-scan δ copies. Noncomputable: extracts the simulating machine via
`simMachine` (= `Classical.choose v.simulates`) from `v.simulates` (§9.27.B design constraint 4
— witness consistency). -/
noncomputable def verifierEncoding {L : DecisionProblem} (v : Verifier L) (w : BitString) : BitString :=
  verifierPrefix v ++ encodeLenPref w ++ certBlock v w ++ timeBlock v w ++
    qBlock v ++ blankBlock v ++ emissionCopies v w

theorem verifierEncoding_eq (v : Verifier L) (w : BitString) :
    verifierEncoding v w =
      verifierPrefix v ++ encodeLenPref w ++ certBlock v w ++ timeBlock v w ++
        qBlock v ++ blankBlock v ++ emissionCopies v w := rfl

-- ================= §9.29 R1 extension: positional consumption of the replicated region =================

/-- **R1 extension (§9.29, extended §9.31.M3′c-1)**: setup/emission split. After the machine
consumes prefix + LEN-w + B + T + q block + blank-bit block, the tape head is exactly the first
scan copy; `emissionCopies_drop_scan` gives the positional invariant for every subsequent scan. -/
theorem verifierEncoding_eq_setup_copies (v : Verifier L) (w : BitString) :
    verifierEncoding v w =
      (verifierPrefix v ++ encodeLenPref w ++ certBlock v w ++ timeBlock v w ++
        qBlock v ++ blankBlock v) ++ emissionCopies v w := rfl

/-- Drop composes over addition of counts — first principles from the `List.drop` equations.
(Note: `Nat.add` recurses on its second argument, so `0 + m` and `n + 1 + m` are stuck for
variable `m`; arithmetic normalization goes through `simp`/`omega`, not `rfl`.) -/
theorem drop_compose : ∀ (n m : ℕ) (l : BitString),
    List.drop (n + m) l = List.drop m (List.drop n l) := by
  intro n
  induction n with
  | zero => intro m l; simp
  | succ n ih =>
    intro m l
    cases l with
    | nil => simp
    | cons x t =>
      have hnorm : n + 1 + m = n + m + 1 := by omega
      rw [hnorm]
      simp only [List.drop_succ_cons]
      exact ih m t

/-- Dropping exactly `a.length` elements from the front of an append consumes the head. -/
theorem drop_append_length (a t : BitString) : (a ++ t).drop a.length = t := by
  induction a generalizing t with
  | nil => rfl
  | cons b a' ih => exact ih t

theorem drop_emissionCopiesAux (δ : BitString) : ∀ (k j : ℕ), j ≤ k →
    (emissionCopiesAux δ k).drop (j * δ.length) = emissionCopiesAux δ (k - j) := by
  intro k j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hjk
    have hjk' : j ≤ k := Nat.le_of_succ_le hjk
    have h1 : (j + 1) * δ.length = j * δ.length + δ.length := by ring
    rw [h1, drop_compose, ih hjk']
    obtain ⟨m, hm⟩ : ∃ m, k - j = m + 1 := ⟨k - j - 1, by omega⟩
    have hsub : k - (j + 1) = m := by omega
    rw [hm, hsub]
    exact drop_append_length δ (emissionCopiesAux δ m)

/-- **R1 positional invariant (§9.29)**: at scan offset `j · |δ|` the tape head is exactly one
full δ block followed by the remaining copies — deltaTM's consumption lemmas apply to each copy
in turn. -/
theorem emissionCopies_drop_scan {L : DecisionProblem} (v : Verifier L) (w : BitString)
    (j : ℕ) (hj : j < emissionScanCount v w) :
    (emissionCopies v w).drop (j * (encDeltaBlock (simMachine v)).length) =
      encDeltaBlock (simMachine v) ++
        emissionCopiesAux (encDeltaBlock (simMachine v)) (emissionScanCount v w - j - 1) := by
  simp only [emissionCopies]
  rw [drop_emissionCopiesAux _ _ _ (Nat.le_of_lt hj)]
  obtain ⟨m, hm⟩ : ∃ m, emissionScanCount v w - j = m + 1 :=
    ⟨emissionScanCount v w - j - 1, by omega⟩
  rw [hm]
  rfl

-- ================= §9.29 encoding size accounting =================

-- (`encLenUnary_length` and `encodeLenPref_length` are PvsNP's, :4896/:4900.)

theorem length_emissionCopiesAux (δ : BitString) : ∀ k,
    (emissionCopiesAux δ k).length = k * δ.length := by
  intro k
  induction k with
  | zero => simp [emissionCopiesAux]
  | succ k ih =>
    show (δ ++ emissionCopiesAux δ k).length = (k + 1) * δ.length
    rw [List.length_append, ih]
    ring

theorem encDeltaEntry_length_bound (M : SimpleTM) (s : Fin M.q) (sym : Bool) :
    (encDeltaEntry M s sym).length ≤ M.q + 2 := by
  have hlt : (M.delta s sym).1.val < M.q := (M.delta s sym).1.isLt
  simp only [encDeltaEntry, List.length_append, encLenUnary_length, List.length_cons,
    List.length_nil]
  omega

theorem length_flatMap_le (f : α → List β) : ∀ (l : List α) (b : ℕ),
    (∀ x ∈ l, (f x).length ≤ b) → (l.flatMap f).length ≤ l.length * b := by
  intro l
  induction l with
  | nil => intro b _; simp
  | cons a t ih =>
    intro b h
    have ha : (f a).length ≤ b := h a (by simp)
    have ht : ∀ x ∈ t, (f x).length ≤ b := fun x hx => h x (List.mem_cons_of_mem a hx)
    have hrec := ih b ht
    show (f a ++ t.flatMap f).length ≤ (t.length + 1) * b
    rw [List.length_append]
    have hr : (t.length + 1) * b = t.length * b + b := by ring
    rw [hr]
    omega

theorem encDeltaBlock_length_bound (M : SimpleTM) :
    (encDeltaBlock M).length ≤ M.q * (2 * M.q + 4) := by
  have hmem : ∀ s ∈ List.finRange M.q,
      (encDeltaEntry M s false ++ encDeltaEntry M s true).length ≤ 2 * M.q + 4 := by
    intro s _
    rw [List.length_append]
    have hf := encDeltaEntry_length_bound M s false
    have ht := encDeltaEntry_length_bound M s true
    omega
  have h := length_flatMap_le (fun s => encDeltaEntry M s false ++ encDeltaEntry M s true)
    (List.finRange M.q) (2 * M.q + 4) hmem
  rw [List.length_finRange] at h
  exact h

/-- **Encoding size accounting (§9.29 ruling condition 2 — explicit separation).**

`q`, `c_v = (tmEncoding (simMachine v)).length`, and the coefficients of `certBound`/`verifyTime`
are constants of the fixed verifier `v`. `n = w.length` is the only input-dependent quantity.
The replication factor `emissionScanCount v w = 3·T·(2T+n+1)` is input-dependent but bounded by
`v`'s polynomials evaluated at `n`; it never collapses into a constant, and `q` never hides
inside the factor: the per-copy bound `q·(2q+4)` (`encDeltaBlock_length_bound`) is stated
separately and multiplied through. The total is polynomial in `n` at v-constants — Condition 1
survives (§9.27.E). -/
theorem verifierEncoding_length_bound {L : DecisionProblem} (v : Verifier L) (w : BitString) :
    (verifierEncoding v w).length ≤
      (tmEncoding (simMachine v)).length
        + (2 * w.length + 1)
        + (v.certBound.eval w.length + 1)
        + (v.verifyTime.eval (w.length + v.certBound.eval w.length) + 1)
        + ((simMachine v).q + 1)
        + 2
        + emissionScanCount v w * (simMachine v).q * (2 * (simMachine v).q + 4) := by
  simp only [verifierEncoding]
  repeat rw [List.length_append]
  have hp : (verifierPrefix v).length = (tmEncoding (simMachine v)).length := rfl
  have hlw : (encodeLenPref w).length = 2 * w.length + 1 := encodeLenPref_length w
  have hcb : (certBlock v w).length = v.certBound.eval w.length + 1 := by
    simp only [certBlock, encLenUnary_length]
  have htb : (timeBlock v w).length =
      v.verifyTime.eval (w.length + v.certBound.eval w.length) + 1 := by
    simp only [timeBlock, encLenUnary_length]
  have hqb : (qBlock v).length = (simMachine v).q + 1 := by
    simp only [qBlock, encLenUnary_length]
  have hbb : (blankBlock v).length = 2 := by
    simp [blankBlock]
  have hec : (emissionCopies v w).length ≤
      emissionScanCount v w * ((simMachine v).q * (2 * (simMachine v).q + 4)) := by
    simp only [emissionCopies]
    rw [length_emissionCopiesAux]
    exact Nat.mul_le_mul_left _ (encDeltaBlock_length_bound (simMachine v))
  rw [hp, hlw, hcb, htb, hqb, hbb]
  have hassoc : emissionScanCount v w * ((simMachine v).q * (2 * (simMachine v).q + 4)) =
      emissionScanCount v w * (simMachine v).q * (2 * (simMachine v).q + 4) := by ring
  rw [hassoc] at hec
  omega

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

/-- **R1 (coefficient block head)** — documentation only under V-A′ (§9.28.D):
    reading `polyCoeffBlock p` recovers natDegree and leaves the coefficient
    runs as remainder. Coefficient blocks no longer ride `verifierPrefix`; the
    lemma stays green as reversible documentation of the layout. -/
theorem readPolyCoeffBlock_head (p : Polynomial ℕ) :
    readLenUnary (polyCoeffBlock p) =
      some (p.natDegree,
        List.flatMap (fun i => encLenUnary (p.coeff i.val))
          (List.finRange (p.natDegree + 1))) :=
  readLenUnary_encLenUnary_tail p.natDegree _

/-- **R1 (V-A′ derived counters, §9.28.D)**: reading the B/T blocks recovers
    the exact term-level values — machine-side peel and encoder-side evaluation
    agree propositionally. This is the round-trip obligation connecting the
    emission machine's fuel counters to `B w` / `T w` as they appear in
    `cookLevinFormulaPartial`'s arguments (leg 4a's output-equality side). -/
theorem readCertBlock_enc {L : DecisionProblem} (v : Verifier L) (w t : BitString) :
    readLenUnary (certBlock v w ++ t) = some (v.certBound.eval w.length, t) :=
  readLenUnary_encLenUnary_tail _ _

theorem readTimeBlock_enc {L : DecisionProblem} (v : Verifier L) (w t : BitString) :
    readLenUnary (timeBlock v w ++ t) =
      some (v.verifyTime.eval (w.length + v.certBound.eval w.length), t) :=
  readLenUnary_encLenUnary_tail _ _

/-!
## M2′a — Closed parse machine: header consumption from tape (criterion 2, stage 1)

Owner criterion 2: "Prove the parser consumes the encoded transition data from
tape." Sequential traversal of `enc(v)` must pass through the header first, so
this stage builds the closed multi-block consumer: `parseTM` — no parameters,
like `peelTM` — consumes the header of `tmEncoding M ++ rest`:

- P0: peel q block → stack 1 (q markers)
- P1: peel start-position block → stack 2 (start.val markers)
- P2: peel accept-position block → stack 3 (accept.val markers)
- P3: consume blank bit → register; halt

The δ block and `rest` remain on stack 0 for the emission phase (M3′). Trace
lemma `parseTM_steps` is ∀ over the opaque SimpleTM — step count
`((1 + (accept+1)) + (start+1)) + (q+1)`, index written right-addend = front
block so each `Function.iterate_add_apply` split isolates one phase's peel loop
as the innermost application (no add_comm shuffles). Each phase loop is an
instance of the validated tape-peel mechanism (`probe-tape-peel.lean`):
induction on the generating parameter, iota exposure supplies constructor
shapes, machine fixed throughout.

δ-block consumption (finRange enumeration + per-entry unary-position peels) is
M2′b — the next increment; it needs finRange equation recon first.
-/

/-- **The parse machine — CLOSED: no parameters.** Header of `tmEncoding M ++
rest` enters through tape only; there is no verifier argument to hardcode from
(acceptance criterion, structurally enforced). Stack roles: 0 = input (δ block
+ rest survive for emission), 1 = q counter, 2 = start-position counter,
3 = accept-position counter. -/
def parseTM : FinTM2 where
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
        -- P0: peel q block → stack 1 markers; terminator → P1
        pop (0 : Fin 4) (fun _ h => h)
          (branch (fun st => match st with | none => true | some b => b)
            (goto (fun _ => (1 : BuilderPhase)))
            (push (1 : Fin 4) (fun _ => false)
              (goto (fun _ => (0 : BuilderPhase)))))
    | 1 =>
        -- P1: peel start-position block → stack 2; terminator → P2
        pop (0 : Fin 4) (fun _ h => h)
          (branch (fun st => match st with | none => true | some b => b)
            (goto (fun _ => (2 : BuilderPhase)))
            (push (2 : Fin 4) (fun _ => false)
              (goto (fun _ => (1 : BuilderPhase)))))
    | 2 =>
        -- P2: peel accept-position block → stack 3; terminator → P3
        pop (0 : Fin 4) (fun _ h => h)
          (branch (fun st => match st with | none => true | some b => b)
            (goto (fun _ => (3 : BuilderPhase)))
            (push (3 : Fin 4) (fun _ => false)
              (goto (fun _ => (2 : BuilderPhase)))))
    | 3 =>
        -- P3: consume blank bit → register; halt (δ block stays on stack 0)
        pop (0 : Fin 4) (fun _ h => h) halt
    | _ => halt

/-- Config equality glue for parseTM. -/
theorem parse_cfg_eq {l₁ l₂ : Option BuilderPhase} {v₁ v₂ : Option Bool}
    {S₁ S₂ : Fin 4 → List Bool}
    (hl : l₁ = l₂) (hv : v₁ = v₂) (hs : ∀ k, S₁ k = S₂ k) :
    (⟨l₁, v₁, S₁⟩ : parseTM.Cfg) = ⟨l₂, v₂, S₂⟩ := by
  rw [hl, hv, funext hs]

-- ---- P0 one-step lemmas ----

theorem parse_p0_marker (t c1 c2 c3 : List Bool) (v : Option Bool) :
    (flip bind parseTM.step)
        (some ⟨some (0 : BuilderPhase), v, bStk (false :: t) c1 c2 c3⟩) =
      some ⟨some (0 : BuilderPhase), some false, bStk t (false :: c1) c2 c3⟩ := by
  show parseTM.step ⟨some (0 : BuilderPhase), v, bStk (false :: t) c1 c2 c3⟩ = _
  simp [parseTM, TM2.step, TM2.stepAux, bStk]
  congr 1
  refine parse_cfg_eq rfl rfl ?_
  intro k
  have hcase : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hcase with rfl | rfl | rfl | rfl <;> simp [Function.update, bStk]

theorem parse_p0_terminator (t c1 c2 c3 : List Bool) (v : Option Bool) :
    (flip bind parseTM.step)
        (some ⟨some (0 : BuilderPhase), v, bStk (true :: t) c1 c2 c3⟩) =
      some ⟨some (1 : BuilderPhase), some true, bStk t c1 c2 c3⟩ := by
  show parseTM.step ⟨some (0 : BuilderPhase), v, bStk (true :: t) c1 c2 c3⟩ = _
  simp [parseTM, TM2.step, TM2.stepAux, bStk]
  congr 1
  refine parse_cfg_eq rfl rfl ?_
  intro k
  have hcase : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hcase with rfl | rfl | rfl | rfl <;> simp [Function.update, bStk]

-- ---- P1 one-step lemmas ----

theorem parse_p1_marker (t c1 c2 c3 : List Bool) (v : Option Bool) :
    (flip bind parseTM.step)
        (some ⟨some (1 : BuilderPhase), v, bStk (false :: t) c1 c2 c3⟩) =
      some ⟨some (1 : BuilderPhase), some false, bStk t c1 (false :: c2) c3⟩ := by
  show parseTM.step ⟨some (1 : BuilderPhase), v, bStk (false :: t) c1 c2 c3⟩ = _
  simp [parseTM, TM2.step, TM2.stepAux, bStk]
  congr 1
  refine parse_cfg_eq rfl rfl ?_
  intro k
  have hcase : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hcase with rfl | rfl | rfl | rfl <;> simp [Function.update, bStk]

theorem parse_p1_terminator (t c1 c2 c3 : List Bool) (v : Option Bool) :
    (flip bind parseTM.step)
        (some ⟨some (1 : BuilderPhase), v, bStk (true :: t) c1 c2 c3⟩) =
      some ⟨some (2 : BuilderPhase), some true, bStk t c1 c2 c3⟩ := by
  show parseTM.step ⟨some (1 : BuilderPhase), v, bStk (true :: t) c1 c2 c3⟩ = _
  simp [parseTM, TM2.step, TM2.stepAux, bStk]
  congr 1
  refine parse_cfg_eq rfl rfl ?_
  intro k
  have hcase : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hcase with rfl | rfl | rfl | rfl <;> simp [Function.update, bStk]

-- ---- P2 one-step lemmas ----

theorem parse_p2_marker (t c1 c2 c3 : List Bool) (v : Option Bool) :
    (flip bind parseTM.step)
        (some ⟨some (2 : BuilderPhase), v, bStk (false :: t) c1 c2 c3⟩) =
      some ⟨some (2 : BuilderPhase), some false, bStk t c1 c2 (false :: c3)⟩ := by
  show parseTM.step ⟨some (2 : BuilderPhase), v, bStk (false :: t) c1 c2 c3⟩ = _
  simp [parseTM, TM2.step, TM2.stepAux, bStk]
  congr 1
  refine parse_cfg_eq rfl rfl ?_
  intro k
  have hcase : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hcase with rfl | rfl | rfl | rfl <;> simp [Function.update, bStk]

theorem parse_p2_terminator (t c1 c2 c3 : List Bool) (v : Option Bool) :
    (flip bind parseTM.step)
        (some ⟨some (2 : BuilderPhase), v, bStk (true :: t) c1 c2 c3⟩) =
      some ⟨some (3 : BuilderPhase), some true, bStk t c1 c2 c3⟩ := by
  show parseTM.step ⟨some (2 : BuilderPhase), v, bStk (true :: t) c1 c2 c3⟩ = _
  simp [parseTM, TM2.step, TM2.stepAux, bStk]
  congr 1
  refine parse_cfg_eq rfl rfl ?_
  intro k
  have hcase : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hcase with rfl | rfl | rfl | rfl <;> simp [Function.update, bStk]

-- ---- P3 one-step lemma ----

theorem parse_p3_blank (b : Bool) (t c1 c2 c3 : List Bool) (v : Option Bool) :
    (flip bind parseTM.step)
        (some ⟨some (3 : BuilderPhase), v, bStk (b :: t) c1 c2 c3⟩) =
      some ⟨none, some b, bStk t c1 c2 c3⟩ := by
  show parseTM.step ⟨some (3 : BuilderPhase), v, bStk (b :: t) c1 c2 c3⟩ = _
  simp [parseTM, TM2.step, TM2.stepAux, bStk]
  congr 1
  refine parse_cfg_eq rfl rfl ?_
  intro k
  have hcase : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hcase with rfl | rfl | rfl | rfl <;> simp [Function.update, bStk]

-- ---- Phase loop lemmas (tape-peel instances, ∀ generating parameter) ----

theorem parse_p0_steps : ∀ (n : ℕ) (X t1 t2 t3 : List Bool) (v : Option Bool),
    (flip bind parseTM.step)^[n + 1]
        (some ⟨some (0 : BuilderPhase), v,
          bStk (List.replicate n false ++ [true] ++ X) t1 t2 t3⟩) =
      some ⟨some (1 : BuilderPhase), some true,
        bStk X (List.replicate n false ++ t1) t2 t3⟩ := by
  intro n
  induction n with
  | zero =>
      intros X t1 t2 t3 v
      have ht : List.replicate 0 false ++ [true] ++ X = true :: X := by simp
      rw [ht, Nat.zero_add, Function.iterate_one, parse_p0_terminator]
      simp
  | succ m ih =>
      intros X t1 t2 t3 v
      have ht : List.replicate (m + 1) false ++ [true] ++ X
          = false :: (List.replicate m false ++ [true] ++ X) := by
        simp [List.replicate_succ, List.cons_append]
      rw [ht, Function.iterate_add_apply, Function.iterate_one,
        parse_p0_marker, ih X (false :: t1) t2 t3 (some false),
        rep_false_succ_append]

theorem parse_p1_steps : ∀ (n : ℕ) (X t1 t2 t3 : List Bool) (v : Option Bool),
    (flip bind parseTM.step)^[n + 1]
        (some ⟨some (1 : BuilderPhase), v,
          bStk (List.replicate n false ++ [true] ++ X) t1 t2 t3⟩) =
      some ⟨some (2 : BuilderPhase), some true,
        bStk X t1 (List.replicate n false ++ t2) t3⟩ := by
  intro n
  induction n with
  | zero =>
      intros X t1 t2 t3 v
      have ht : List.replicate 0 false ++ [true] ++ X = true :: X := by simp
      rw [ht, Nat.zero_add, Function.iterate_one, parse_p1_terminator]
      simp
  | succ m ih =>
      intros X t1 t2 t3 v
      have ht : List.replicate (m + 1) false ++ [true] ++ X
          = false :: (List.replicate m false ++ [true] ++ X) := by
        simp [List.replicate_succ, List.cons_append]
      rw [ht, Function.iterate_add_apply, Function.iterate_one,
        parse_p1_marker, ih X t1 (false :: t2) t3 (some false),
        rep_false_succ_append]

theorem parse_p2_steps : ∀ (n : ℕ) (X t1 t2 t3 : List Bool) (v : Option Bool),
    (flip bind parseTM.step)^[n + 1]
        (some ⟨some (2 : BuilderPhase), v,
          bStk (List.replicate n false ++ [true] ++ X) t1 t2 t3⟩) =
      some ⟨some (3 : BuilderPhase), some true,
        bStk X t1 t2 (List.replicate n false ++ t3)⟩ := by
  intro n
  induction n with
  | zero =>
      intros X t1 t2 t3 v
      have ht : List.replicate 0 false ++ [true] ++ X = true :: X := by simp
      rw [ht, Nat.zero_add, Function.iterate_one, parse_p2_terminator]
      simp
  | succ m ih =>
      intros X t1 t2 t3 v
      have ht : List.replicate (m + 1) false ++ [true] ++ X
          = false :: (List.replicate m false ++ [true] ++ X) := by
        simp [List.replicate_succ, List.cons_append]
      rw [ht, Function.iterate_add_apply, Function.iterate_one,
        parse_p2_marker, ih X t1 t2 (false :: t3) (some false),
        rep_false_succ_append]

/-- **Criterion 2 (stage 1): the closed parse machine consumes the tmEncoding
    header from tape.** For EVERY SimpleTM M — opaque included — and every tail
    `rest`: `((1 + (accept+1)) + (start+1)) + (q+1)` steps take the machine from
    phase P0 with the encoded header on stack 0 to halted, with q / start.val /
    accept.val reconstructed as unary marker counters on stacks 1/2/3, the blank
    bit in the register, and the δ block + rest preserved on stack 0 for the
    emission phase. Index order: right-addend = front block (each
    `iterate_add_apply` split peels one phase's loop innermost). -/
theorem parseTM_steps (M : SimpleTM) (rest : BitString) :
    (flip bind parseTM.step)^[((1 + (M.accept.val + 1)) + (M.start.val + 1)) + (M.q + 1)]
        (some ⟨some (0 : BuilderPhase), none, bStk (tmEncoding M ++ rest) [] [] []⟩) =
      some ⟨none, some M.blank,
        bStk (encDeltaBlock M ++ rest) (List.replicate M.q false)
          (List.replicate M.start.val false) (List.replicate M.accept.val false)⟩ := by
  -- normalize tape association: expose each unary block as leftmost append
  have htape : tmEncoding M ++ rest
      = List.replicate M.q false ++ [true]
        ++ (List.replicate M.start.val false ++ [true]
          ++ (List.replicate M.accept.val false ++ [true]
            ++ ([M.blank] ++ (encDeltaBlock M ++ rest)))) := by
    simp [tmEncoding, encLenUnary, encFinPos, List.append_assoc]
  rw [htape]
  -- P0 block (right-addend = front block convention)
  rw [Function.iterate_add_apply, parse_p0_steps]
  -- P1 block
  rw [Function.iterate_add_apply, parse_p1_steps]
  -- P2 block
  rw [Function.iterate_add_apply, parse_p2_steps]
  -- expose the blank bit as a cons layer, then consume it (P3)
  have hblank : [M.blank] ++ (encDeltaBlock M ++ rest)
      = M.blank :: (encDeltaBlock M ++ rest) := by simp
  rw [Function.iterate_one, hblank, parse_p3_blank]
  -- marker counters: replicate n false ++ [] = replicate n false
  simp [List.append_nil]

/-!
## M2′b — Closed δ-block consumption (criterion 2, stage 2)

`deltaTM` — second closed machine (no parameters), extending the parse
pipeline: after header phases P0–P3 (q → stack 1 markers, start → stack 2,
accept → stack 3, blank consumed + register reset to `some false`), phase D0
pops one marker per state and consumes that state's δ pair — two entries, each
a unary position block (`false`-run + `true` terminator) followed by two data
bits (written symbol, direction):

- P4 (D0):     pop stack 1; empty → halt; marker → P5
- P5 (peel_a): pop stack 0 until `true` (opaque position — one iota layer per
               step, the validated tape-peel mechanism) → P6
- P6 (DA):     pop two data bits — identity-f pops chain in ONE step
               (`stepAux` chains pop/push/load; only branch/goto/halt terminate)
               → P7
- P7 (peel_b): second entry's unary peel → P8
- P8 (DB):     two data bits + `load some false` register reset → P4

Register discipline: peels use head-carrying pop (branch reads σ); DA/DB use
identity-f pops and DB ends with a constant load, so every pair terminates with
register = `some false` uniformly. Theorem B carries that invariant as both
precondition and postcondition; P3 loads the same constant, so the δ phase
always starts in the invariant state.

Step accounting: `deltaSteps` recurses on the enumeration via the cons
decomposition `finRange (k+1) = 0 :: map Fin.succ (finRange k)` (`ofFn_succ` +
`map_ofFn`), head-pair term LAST in the sum so the index splits B + A with the
head pair innermost under `Function.iterate_add_apply` (right-addend = front
block convention from M2′a).

Trace architecture:
- Theorem A (`delta_pair_consume`): ∀ positions/bits — one state-pair in
  `pos1 + pos2 + 5` steps, register reset to `some false`.
- Theorem B (`delta_block_consume`): ∀ n and ∀ position/bit functions — the
  whole `flatMap … (finRange n)` block consumed in `deltaSteps n` steps; the
  induction applies the IH to composed functions `∘ Fin.succ`.
- Connection: `encDeltaBlock M = flatMap (deltaPairEnc of M.delta projections)
  (finRange q)` — ties the machine trace to M's ACTUAL δ data.
- `deltaTM_steps`: full pipeline ∀ opaque SimpleTM — header + entire δ block +
  halting detection, ending with stack 0 = rest and position counters intact.
-/

/-- One state's δ pair encoder: entry(sym=false) then entry(sym=true), each a
unary position block + two data bits (written symbol, direction). Generalizes
`encDeltaEntry` pairs to arbitrary position/bit functions so the consumption
trace can induct over the enumeration with composed functions. -/
def deltaPairEnc {n : ℕ} (pf pt : Fin n → ℕ) (f1 f2 f3 f4 : Fin n → Bool)
    (s : Fin n) : BitString :=
  encLenUnary (pf s) ++ [f1 s, f2 s] ++ (encLenUnary (pt s) ++ [f3 s, f4 s])

/-- Total δ-consumption steps for n state-pairs. Cons decomposition: the head
state's pair costs `pf 0 + pt 0 + 5`; tail recurses on `∘ Fin.succ`. Head term
placed LAST so the index splits as B + A with the head pair innermost (front
block) under `Function.iterate_add_apply`. -/
def deltaSteps : ∀ (n : ℕ), (Fin n → ℕ) → (Fin n → ℕ) → ℕ
  | 0, _, _ => 0
  | k + 1, pf, pt =>
      deltaSteps k (pf ∘ Fin.succ) (pt ∘ Fin.succ)
        + (pf (0 : Fin (k + 1)) + pt (0 : Fin (k + 1)) + 5)

/-- **The δ-consuming machine — CLOSED: no parameters.** Extends the parse
pipeline with per-state δ-pair consumption guided by stack 1's q markers.
Labels: 0–2 header peels, 3 blank + register reset, 4 D0 marker check,
5 peel_a, 6 DA bits, 7 peel_b, 8 DB bits + reset. -/
def deltaTM : FinTM2 where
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
        -- P0: peel q block → stack 1 markers; terminator → P1
        pop (0 : Fin 4) (fun _ h => h)
          (branch (fun st => match st with | none => true | some b => b)
            (goto (fun _ => (1 : BuilderPhase)))
            (push (1 : Fin 4) (fun _ => false)
              (goto (fun _ => (0 : BuilderPhase)))))
    | 1 =>
        -- P1: peel start-position block → stack 2; terminator → P2
        pop (0 : Fin 4) (fun _ h => h)
          (branch (fun st => match st with | none => true | some b => b)
            (goto (fun _ => (2 : BuilderPhase)))
            (push (2 : Fin 4) (fun _ => false)
              (goto (fun _ => (1 : BuilderPhase)))))
    | 2 =>
        -- P2: peel accept-position block → stack 3; terminator → P3
        pop (0 : Fin 4) (fun _ h => h)
          (branch (fun st => match st with | none => true | some b => b)
            (goto (fun _ => (3 : BuilderPhase)))
            (push (3 : Fin 4) (fun _ => false)
              (goto (fun _ => (2 : BuilderPhase)))))
    | 3 =>
        -- P3: consume blank bit; reset register; → D0
        pop (0 : Fin 4) (fun s _ => s)
          (load (fun _ => some false) (goto (fun _ => (4 : BuilderPhase))))
    | 4 =>
        -- D0: pop marker from stack 1; empty → halt; marker → peel_a
        pop (1 : Fin 4) (fun _ h => h)
          (branch (fun st => match st with | none => true | some _ => false)
            halt
            (goto (fun _ => (5 : BuilderPhase))))
    | 5 =>
        -- peel_a: unary position block of entry sym=false → DA
        pop (0 : Fin 4) (fun _ h => h)
          (branch (fun st => match st with | some b => b | none => false)
            (goto (fun _ => (6 : BuilderPhase)))
            (goto (fun _ => (5 : BuilderPhase))))
    | 6 =>
        -- DA: two data bits of entry sym=false (identity pops, one step) → peel_b
        pop (0 : Fin 4) (fun s _ => s)
          (pop (0 : Fin 4) (fun s _ => s)
            (goto (fun _ => (7 : BuilderPhase))))
    | 7 =>
        -- peel_b: unary position block of entry sym=true → DB
        pop (0 : Fin 4) (fun _ h => h)
          (branch (fun st => match st with | some b => b | none => false)
            (goto (fun _ => (8 : BuilderPhase)))
            (goto (fun _ => (7 : BuilderPhase))))
    | 8 =>
        -- DB: two data bits of entry sym=true + register reset → D0
        pop (0 : Fin 4) (fun s _ => s)
          (pop (0 : Fin 4) (fun s _ => s)
            (load (fun _ => some false) (goto (fun _ => (4 : BuilderPhase)))))
    | _ => halt

/-- Config equality glue for deltaTM. -/
theorem delta_cfg_eq {l₁ l₂ : Option BuilderPhase} {v₁ v₂ : Option Bool}
    {S₁ S₂ : Fin 4 → List Bool}
    (hl : l₁ = l₂) (hv : v₁ = v₂) (hs : ∀ k, S₁ k = S₂ k) :
    (⟨l₁, v₁, S₁⟩ : deltaTM.Cfg) = ⟨l₂, v₂, S₂⟩ := by
  rw [hl, hv, funext hs]

-- ---- Header step lemmas (P0–P2 identical programs to parseTM) ----

theorem delta_p0_marker (t c1 c2 c3 : List Bool) (v : Option Bool) :
    (flip bind deltaTM.step)
        (some ⟨some (0 : BuilderPhase), v, bStk (false :: t) c1 c2 c3⟩) =
      some ⟨some (0 : BuilderPhase), some false, bStk t (false :: c1) c2 c3⟩ := by
  show deltaTM.step ⟨some (0 : BuilderPhase), v, bStk (false :: t) c1 c2 c3⟩ = _
  simp [deltaTM, TM2.step, TM2.stepAux, bStk]
  congr 1
  refine delta_cfg_eq rfl rfl ?_
  intro k
  have hcase : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hcase with rfl | rfl | rfl | rfl <;> simp [Function.update, bStk]

theorem delta_p0_terminator (t c1 c2 c3 : List Bool) (v : Option Bool) :
    (flip bind deltaTM.step)
        (some ⟨some (0 : BuilderPhase), v, bStk (true :: t) c1 c2 c3⟩) =
      some ⟨some (1 : BuilderPhase), some true, bStk t c1 c2 c3⟩ := by
  show deltaTM.step ⟨some (0 : BuilderPhase), v, bStk (true :: t) c1 c2 c3⟩ = _
  simp [deltaTM, TM2.step, TM2.stepAux, bStk]
  congr 1
  refine delta_cfg_eq rfl rfl ?_
  intro k
  have hcase : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hcase with rfl | rfl | rfl | rfl <;> simp [Function.update, bStk]

theorem delta_p1_marker (t c1 c2 c3 : List Bool) (v : Option Bool) :
    (flip bind deltaTM.step)
        (some ⟨some (1 : BuilderPhase), v, bStk (false :: t) c1 c2 c3⟩) =
      some ⟨some (1 : BuilderPhase), some false, bStk t c1 (false :: c2) c3⟩ := by
  show deltaTM.step ⟨some (1 : BuilderPhase), v, bStk (false :: t) c1 c2 c3⟩ = _
  simp [deltaTM, TM2.step, TM2.stepAux, bStk]
  congr 1
  refine delta_cfg_eq rfl rfl ?_
  intro k
  have hcase : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hcase with rfl | rfl | rfl | rfl <;> simp [Function.update, bStk]

theorem delta_p1_terminator (t c1 c2 c3 : List Bool) (v : Option Bool) :
    (flip bind deltaTM.step)
        (some ⟨some (1 : BuilderPhase), v, bStk (true :: t) c1 c2 c3⟩) =
      some ⟨some (2 : BuilderPhase), some true, bStk t c1 c2 c3⟩ := by
  show deltaTM.step ⟨some (1 : BuilderPhase), v, bStk (true :: t) c1 c2 c3⟩ = _
  simp [deltaTM, TM2.step, TM2.stepAux, bStk]
  congr 1
  refine delta_cfg_eq rfl rfl ?_
  intro k
  have hcase : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hcase with rfl | rfl | rfl | rfl <;> simp [Function.update, bStk]

theorem delta_p2_marker (t c1 c2 c3 : List Bool) (v : Option Bool) :
    (flip bind deltaTM.step)
        (some ⟨some (2 : BuilderPhase), v, bStk (false :: t) c1 c2 c3⟩) =
      some ⟨some (2 : BuilderPhase), some false, bStk t c1 c2 (false :: c3)⟩ := by
  show deltaTM.step ⟨some (2 : BuilderPhase), v, bStk (false :: t) c1 c2 c3⟩ = _
  simp [deltaTM, TM2.step, TM2.stepAux, bStk]
  congr 1
  refine delta_cfg_eq rfl rfl ?_
  intro k
  have hcase : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hcase with rfl | rfl | rfl | rfl <;> simp [Function.update, bStk]

theorem delta_p2_terminator (t c1 c2 c3 : List Bool) (v : Option Bool) :
    (flip bind deltaTM.step)
        (some ⟨some (2 : BuilderPhase), v, bStk (true :: t) c1 c2 c3⟩) =
      some ⟨some (3 : BuilderPhase), some true, bStk t c1 c2 c3⟩ := by
  show deltaTM.step ⟨some (2 : BuilderPhase), v, bStk (true :: t) c1 c2 c3⟩ = _
  simp [deltaTM, TM2.step, TM2.stepAux, bStk]
  congr 1
  refine delta_cfg_eq rfl rfl ?_
  intro k
  have hcase : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hcase with rfl | rfl | rfl | rfl <;> simp [Function.update, bStk]

theorem delta_p3_goto (b : Bool) (t c1 c2 c3 : List Bool) (v : Option Bool) :
    (flip bind deltaTM.step)
        (some ⟨some (3 : BuilderPhase), v, bStk (b :: t) c1 c2 c3⟩) =
      some ⟨some (4 : BuilderPhase), some false, bStk t c1 c2 c3⟩ := by
  show deltaTM.step ⟨some (3 : BuilderPhase), v, bStk (b :: t) c1 c2 c3⟩ = _
  simp [deltaTM, TM2.step, TM2.stepAux, bStk]
  congr 1
  refine delta_cfg_eq rfl rfl ?_
  intro k
  have hcase : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hcase with rfl | rfl | rfl | rfl <;> simp [Function.update, bStk]

-- ---- Header loop lemmas (copies of parse_p*_steps for deltaTM) ----

theorem delta_hp0_steps : ∀ (n : ℕ) (X t1 t2 t3 : List Bool) (v : Option Bool),
    (flip bind deltaTM.step)^[n + 1]
        (some ⟨some (0 : BuilderPhase), v,
          bStk (List.replicate n false ++ [true] ++ X) t1 t2 t3⟩) =
      some ⟨some (1 : BuilderPhase), some true,
        bStk X (List.replicate n false ++ t1) t2 t3⟩ := by
  intro n
  induction n with
  | zero =>
      intros X t1 t2 t3 v
      have ht : List.replicate 0 false ++ [true] ++ X = true :: X := by simp
      rw [ht, Nat.zero_add, Function.iterate_one, delta_p0_terminator]
      simp
  | succ m ih =>
      intros X t1 t2 t3 v
      have ht : List.replicate (m + 1) false ++ [true] ++ X
          = false :: (List.replicate m false ++ [true] ++ X) := by
        simp [List.replicate_succ, List.cons_append]
      rw [ht, Function.iterate_add_apply, Function.iterate_one,
        delta_p0_marker, ih X (false :: t1) t2 t3 (some false),
        rep_false_succ_append]

theorem delta_hp1_steps : ∀ (n : ℕ) (X t1 t2 t3 : List Bool) (v : Option Bool),
    (flip bind deltaTM.step)^[n + 1]
        (some ⟨some (1 : BuilderPhase), v,
          bStk (List.replicate n false ++ [true] ++ X) t1 t2 t3⟩) =
      some ⟨some (2 : BuilderPhase), some true,
        bStk X t1 (List.replicate n false ++ t2) t3⟩ := by
  intro n
  induction n with
  | zero =>
      intros X t1 t2 t3 v
      have ht : List.replicate 0 false ++ [true] ++ X = true :: X := by simp
      rw [ht, Nat.zero_add, Function.iterate_one, delta_p1_terminator]
      simp
  | succ m ih =>
      intros X t1 t2 t3 v
      have ht : List.replicate (m + 1) false ++ [true] ++ X
          = false :: (List.replicate m false ++ [true] ++ X) := by
        simp [List.replicate_succ, List.cons_append]
      rw [ht, Function.iterate_add_apply, Function.iterate_one,
        delta_p1_marker, ih X t1 (false :: t2) t3 (some false),
        rep_false_succ_append]

theorem delta_hp2_steps : ∀ (n : ℕ) (X t1 t2 t3 : List Bool) (v : Option Bool),
    (flip bind deltaTM.step)^[n + 1]
        (some ⟨some (2 : BuilderPhase), v,
          bStk (List.replicate n false ++ [true] ++ X) t1 t2 t3⟩) =
      some ⟨some (3 : BuilderPhase), some true,
        bStk X t1 t2 (List.replicate n false ++ t3)⟩ := by
  intro n
  induction n with
  | zero =>
      intros X t1 t2 t3 v
      have ht : List.replicate 0 false ++ [true] ++ X = true :: X := by simp
      rw [ht, Nat.zero_add, Function.iterate_one, delta_p2_terminator]
      simp
  | succ m ih =>
      intros X t1 t2 t3 v
      have ht : List.replicate (m + 1) false ++ [true] ++ X
          = false :: (List.replicate m false ++ [true] ++ X) := by
        simp [List.replicate_succ, List.cons_append]
      rw [ht, Function.iterate_add_apply, Function.iterate_one,
        delta_p2_marker, ih X t1 t2 (false :: t3) (some false),
        rep_false_succ_append]

-- ---- δ-phase step lemmas ----

theorem delta_d0_marker (t m t2 t3 : List Bool) (v : Option Bool) :
    (flip bind deltaTM.step)
        (some ⟨some (4 : BuilderPhase), v, bStk t (false :: m) t2 t3⟩) =
      some ⟨some (5 : BuilderPhase), some false, bStk t m t2 t3⟩ := by
  show deltaTM.step ⟨some (4 : BuilderPhase), v, bStk t (false :: m) t2 t3⟩ = _
  simp [deltaTM, TM2.step, TM2.stepAux, bStk]
  congr 1
  refine delta_cfg_eq rfl rfl ?_
  intro k
  have hcase : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hcase with rfl | rfl | rfl | rfl <;> simp [Function.update, bStk]

theorem delta_d0_halt (t t2 t3 : List Bool) (v : Option Bool) :
    (flip bind deltaTM.step)
        (some ⟨some (4 : BuilderPhase), v, bStk t [] t2 t3⟩) =
      some ⟨none, none, bStk t [] t2 t3⟩ := by
  show deltaTM.step ⟨some (4 : BuilderPhase), v, bStk t [] t2 t3⟩ = _
  simp [deltaTM, TM2.step, TM2.stepAux, bStk]
  congr 1
  refine delta_cfg_eq rfl rfl ?_
  intro k
  have hcase : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hcase with rfl | rfl | rfl | rfl <;> simp [Function.update, bStk]

theorem delta_pa_false (t t1 t2 t3 : List Bool) (v : Option Bool) :
    (flip bind deltaTM.step)
        (some ⟨some (5 : BuilderPhase), v, bStk (false :: t) t1 t2 t3⟩) =
      some ⟨some (5 : BuilderPhase), some false, bStk t t1 t2 t3⟩ := by
  show deltaTM.step ⟨some (5 : BuilderPhase), v, bStk (false :: t) t1 t2 t3⟩ = _
  simp [deltaTM, TM2.step, TM2.stepAux, bStk]
  congr 1
  refine delta_cfg_eq rfl rfl ?_
  intro k
  have hcase : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hcase with rfl | rfl | rfl | rfl <;> simp [Function.update, bStk]

theorem delta_pa_true (t t1 t2 t3 : List Bool) (v : Option Bool) :
    (flip bind deltaTM.step)
        (some ⟨some (5 : BuilderPhase), v, bStk (true :: t) t1 t2 t3⟩) =
      some ⟨some (6 : BuilderPhase), some true, bStk t t1 t2 t3⟩ := by
  show deltaTM.step ⟨some (5 : BuilderPhase), v, bStk (true :: t) t1 t2 t3⟩ = _
  simp [deltaTM, TM2.step, TM2.stepAux, bStk]
  congr 1
  refine delta_cfg_eq rfl rfl ?_
  intro k
  have hcase : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hcase with rfl | rfl | rfl | rfl <;> simp [Function.update, bStk]

theorem delta_da_step (b1 b2 : Bool) (t t1 t2 t3 : List Bool) (v : Option Bool) :
    (flip bind deltaTM.step)
        (some ⟨some (6 : BuilderPhase), v, bStk (b1 :: b2 :: t) t1 t2 t3⟩) =
      some ⟨some (7 : BuilderPhase), v, bStk t t1 t2 t3⟩ := by
  show deltaTM.step ⟨some (6 : BuilderPhase), v, bStk (b1 :: b2 :: t) t1 t2 t3⟩ = _
  simp [deltaTM, TM2.step, TM2.stepAux, bStk]
  congr 1
  refine delta_cfg_eq rfl rfl ?_
  intro k
  have hcase : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hcase with rfl | rfl | rfl | rfl <;> simp [Function.update, bStk]

theorem delta_pb_false (t t1 t2 t3 : List Bool) (v : Option Bool) :
    (flip bind deltaTM.step)
        (some ⟨some (7 : BuilderPhase), v, bStk (false :: t) t1 t2 t3⟩) =
      some ⟨some (7 : BuilderPhase), some false, bStk t t1 t2 t3⟩ := by
  show deltaTM.step ⟨some (7 : BuilderPhase), v, bStk (false :: t) t1 t2 t3⟩ = _
  simp [deltaTM, TM2.step, TM2.stepAux, bStk]
  congr 1
  refine delta_cfg_eq rfl rfl ?_
  intro k
  have hcase : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hcase with rfl | rfl | rfl | rfl <;> simp [Function.update, bStk]

theorem delta_pb_true (t t1 t2 t3 : List Bool) (v : Option Bool) :
    (flip bind deltaTM.step)
        (some ⟨some (7 : BuilderPhase), v, bStk (true :: t) t1 t2 t3⟩) =
      some ⟨some (8 : BuilderPhase), some true, bStk t t1 t2 t3⟩ := by
  show deltaTM.step ⟨some (7 : BuilderPhase), v, bStk (true :: t) t1 t2 t3⟩ = _
  simp [deltaTM, TM2.step, TM2.stepAux, bStk]
  congr 1
  refine delta_cfg_eq rfl rfl ?_
  intro k
  have hcase : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hcase with rfl | rfl | rfl | rfl <;> simp [Function.update, bStk]

theorem delta_db_step (b1 b2 : Bool) (t t1 t2 t3 : List Bool) (v : Option Bool) :
    (flip bind deltaTM.step)
        (some ⟨some (8 : BuilderPhase), v, bStk (b1 :: b2 :: t) t1 t2 t3⟩) =
      some ⟨some (4 : BuilderPhase), some false, bStk t t1 t2 t3⟩ := by
  show deltaTM.step ⟨some (8 : BuilderPhase), v, bStk (b1 :: b2 :: t) t1 t2 t3⟩ = _
  simp [deltaTM, TM2.step, TM2.stepAux, bStk]
  congr 1
  refine delta_cfg_eq rfl rfl ?_
  intro k
  have hcase : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hcase with rfl | rfl | rfl | rfl <;> simp [Function.update, bStk]

-- ---- δ peel loop lemmas (tape-peel instances, ∀ generating parameter) ----

theorem delta_pa_steps : ∀ (n : ℕ) (X t1 t2 t3 : List Bool) (v : Option Bool),
    (flip bind deltaTM.step)^[n + 1]
        (some ⟨some (5 : BuilderPhase), v,
          bStk (List.replicate n false ++ [true] ++ X) t1 t2 t3⟩) =
      some ⟨some (6 : BuilderPhase), some true, bStk X t1 t2 t3⟩ := by
  intro n
  induction n with
  | zero =>
      intros X t1 t2 t3 v
      have ht : List.replicate 0 false ++ [true] ++ X = true :: X := by simp
      rw [ht, Nat.zero_add, Function.iterate_one, delta_pa_true]
  | succ m ih =>
      intros X t1 t2 t3 v
      have ht : List.replicate (m + 1) false ++ [true] ++ X
          = false :: (List.replicate m false ++ [true] ++ X) := by
        simp [List.replicate_succ, List.cons_append]
      rw [ht, Function.iterate_add_apply, Function.iterate_one,
        delta_pa_false, ih X t1 t2 t3 (some false)]

theorem delta_pb_steps : ∀ (n : ℕ) (X t1 t2 t3 : List Bool) (v : Option Bool),
    (flip bind deltaTM.step)^[n + 1]
        (some ⟨some (7 : BuilderPhase), v,
          bStk (List.replicate n false ++ [true] ++ X) t1 t2 t3⟩) =
      some ⟨some (8 : BuilderPhase), some true, bStk X t1 t2 t3⟩ := by
  intro n
  induction n with
  | zero =>
      intros X t1 t2 t3 v
      have ht : List.replicate 0 false ++ [true] ++ X = true :: X := by simp
      rw [ht, Nat.zero_add, Function.iterate_one, delta_pb_true]
  | succ m ih =>
      intros X t1 t2 t3 v
      have ht : List.replicate (m + 1) false ++ [true] ++ X
          = false :: (List.replicate m false ++ [true] ++ X) := by
        simp [List.replicate_succ, List.cons_append]
      rw [ht, Function.iterate_add_apply, Function.iterate_one,
        delta_pb_false, ih X t1 t2 t3 (some false)]

-- ---- Theorem A: one state-pair ----

/-- **Theorem A (per-pair consumption).** For EVERY pair of opaque positions
and data bits: from D0 with the encoded pair on stack 0 and one marker on
stack 1, `pos1 + pos2 + 5` steps consume the pair entirely — both unary
position blocks peeled one iota layer per step, all four data bits popped —
returning to D0 with the marker consumed and register reset to `some false`. -/
theorem delta_pair_consume : ∀ (pos1 pos2 : ℕ) (b1 b2 b3 b4 : Bool)
    (m rest t2 t3 : List Bool) (v : Option Bool),
    (flip bind deltaTM.step)^[pos1 + pos2 + 5]
        (some ⟨some (4 : BuilderPhase), v,
          bStk (encLenUnary pos1 ++ [b1, b2] ++ (encLenUnary pos2 ++ [b3, b4]) ++ rest)
            (false :: m) t2 t3⟩) =
      some ⟨some (4 : BuilderPhase), some false, bStk rest m t2 t3⟩ := by
  intro pos1 pos2 b1 b2 b3 b4 m rest t2 t3 v
  -- index in right-addend = front block form: D0(1) + peel_a(pos1+1) + DA(1)
  -- + peel_b(pos2+1) + DB(1), nested from the outside in
  rw [show pos1 + pos2 + 5 = (((1 + (pos2 + 1)) + 1) + (pos1 + 1)) + 1 by omega]
  have htape : encLenUnary pos1 ++ [b1, b2] ++ (encLenUnary pos2 ++ [b3, b4]) ++ rest
      = (List.replicate pos1 false ++ [true])
        ++ ([b1, b2] ++ ((List.replicate pos2 false ++ [true]) ++ ([b3, b4] ++ rest))) := by
    simp [encLenUnary, List.append_assoc]
  rw [htape]
  -- D0: pop marker → peel_a
  rw [Function.iterate_add_apply, Function.iterate_one, delta_d0_marker]
  -- peel_a: pos1 + 1 steps
  rw [Function.iterate_add_apply, delta_pa_steps]
  -- DA: two data bits (cons-shape bridge)
  have hcons : [b1, b2] ++ ((List.replicate pos2 false ++ [true]) ++ ([b3, b4] ++ rest))
      = b1 :: b2 :: ((List.replicate pos2 false ++ [true]) ++ ([b3, b4] ++ rest)) := by simp
  rw [Function.iterate_add_apply, Function.iterate_one, hcons, delta_da_step]
  -- peel_b: pos2 + 1 steps
  rw [Function.iterate_add_apply, delta_pb_steps]
  -- DB: two data bits + register reset → D0
  have hcons2 : [b3, b4] ++ rest = b3 :: b4 :: rest := by simp
  rw [Function.iterate_one, hcons2, delta_db_step]

-- ---- Theorem B: whole δ block by enumeration induction ----

/-- **Theorem B (block consumption).** For EVERY n and EVERY position/bit
functions: from D0 with the encoded block `flatMap (deltaPairEnc …) (finRange n)`
on stack 0 and n markers on stack 1, `deltaSteps n` steps consume the entire
block, leaving the tail `rest`, the marker tail `m`, and register `some false`.
Induction via the cons decomposition `finRange (k+1) = 0 :: map Fin.succ
(finRange k)`: head pair by Theorem A, tail by IH at composed functions. -/
theorem delta_block_consume : ∀ (n : ℕ)
    (pf pt : Fin n → ℕ) (f1 f2 f3 f4 : Fin n → Bool)
    (rest m t2 t3 : List Bool),
    (flip bind deltaTM.step)^[deltaSteps n pf pt]
        (some ⟨some (4 : BuilderPhase), some false,
          bStk (List.flatMap (deltaPairEnc pf pt f1 f2 f3 f4) (List.finRange n) ++ rest)
            (List.replicate n false ++ m) t2 t3⟩) =
      some ⟨some (4 : BuilderPhase), some false, bStk rest m t2 t3⟩ := by
  intro n
  induction n with
  | zero =>
      intros pf pt f1 f2 f3 f4 rest m t2 t3
      simp [deltaSteps]
  | succ k ih =>
      intros pf pt f1 f2 f3 f4 rest m t2 t3
      -- enumeration split: finRange (k+1) = 0 :: map Fin.succ (finRange k)
      have hfr : List.finRange (k + 1)
          = (0 : Fin (k + 1)) :: List.map Fin.succ (List.finRange k) := by
        simp [List.finRange, List.ofFn_succ, List.map_ofFn]
        congr 1
      -- tape split: head pair ++ (tail block ++ rest)
      have hcomp : (fun a => deltaPairEnc pf pt f1 f2 f3 f4 (Fin.succ a))
          = deltaPairEnc (pf ∘ Fin.succ) (pt ∘ Fin.succ)
              (f1 ∘ Fin.succ) (f2 ∘ Fin.succ) (f3 ∘ Fin.succ) (f4 ∘ Fin.succ) := by
        funext a
        rfl
      have htape : List.flatMap (deltaPairEnc pf pt f1 f2 f3 f4) (List.finRange (k + 1)) ++ rest
          = deltaPairEnc pf pt f1 f2 f3 f4 (0 : Fin (k + 1))
            ++ (List.flatMap (deltaPairEnc (pf ∘ Fin.succ) (pt ∘ Fin.succ)
                (f1 ∘ Fin.succ) (f2 ∘ Fin.succ) (f3 ∘ Fin.succ) (f4 ∘ Fin.succ))
              (List.finRange k) ++ rest) := by
        rw [hfr, List.flatMap_cons, List.flatMap_map, hcomp, List.append_assoc]
      -- marker split: one marker for the head pair, rest for the IH
      have hmark : List.replicate (k + 1) false ++ m
          = false :: (List.replicate k false ++ m) := by
        simp [List.replicate_succ, List.cons_append]
      rw [htape, hmark]
      -- index: deltaSteps (k+1) = tail block + head pair (right-addend = front)
      have hidx : deltaSteps (k + 1) pf pt
          = deltaSteps k (pf ∘ Fin.succ) (pt ∘ Fin.succ)
            + (pf (0 : Fin (k + 1)) + pt (0 : Fin (k + 1)) + 5) := by
        simp [deltaSteps]
      rw [hidx, Function.iterate_add_apply]
      -- head pair via Theorem A (bridge deltaPairEnc → entry shape)
      rw [show deltaPairEnc pf pt f1 f2 f3 f4 (0 : Fin (k + 1))
          = encLenUnary (pf (0 : Fin (k + 1))) ++ [f1 (0 : Fin (k + 1)), f2 (0 : Fin (k + 1))]
            ++ (encLenUnary (pt (0 : Fin (k + 1))) ++ [f3 (0 : Fin (k + 1)), f4 (0 : Fin (k + 1))])
        from rfl]
      rw [delta_pair_consume]
      -- tail via IH at composed functions
      rw [ih (pf ∘ Fin.succ) (pt ∘ Fin.succ) (f1 ∘ Fin.succ) (f2 ∘ Fin.succ)
        (f3 ∘ Fin.succ) (f4 ∘ Fin.succ) rest m t2 t3]

-- ---- Connection: encDeltaBlock is a deltaPairEnc flatMap ----

/-- **Connection lemma**: M's δ block IS the generalized pair encoding at M's
actual delta projections — this ties the machine traces to real verifier data. -/
theorem encDeltaBlock_eq_flatMap_deltaPairEnc (M : SimpleTM) :
    encDeltaBlock M = List.flatMap
      (deltaPairEnc (fun s => (M.delta s false).1.val)
        (fun s => (M.delta s true).1.val)
        (fun s => (M.delta s false).2.1)
        (fun s => dirBit (M.delta s false).2.2)
        (fun s => (M.delta s true).2.1)
        (fun s => dirBit (M.delta s true).2.2))
      (List.finRange M.q) := by
  have h : ∀ s : Fin M.q,
      encDeltaEntry M s false ++ encDeltaEntry M s true
        = deltaPairEnc (fun s => (M.delta s false).1.val)
            (fun s => (M.delta s true).1.val)
            (fun s => (M.delta s false).2.1)
            (fun s => dirBit (M.delta s false).2.2)
            (fun s => (M.delta s true).2.1)
            (fun s => dirBit (M.delta s true).2.2) s := by
    intro s
    simp [encDeltaEntry, deltaPairEnc, List.append_assoc]
  rw [encDeltaBlock]
  rw [show (fun s => encDeltaEntry M s false ++ encDeltaEntry M s true)
      = (fun s => deltaPairEnc (fun s => (M.delta s false).1.val)
          (fun s => (M.delta s true).1.val)
          (fun s => (M.delta s false).2.1)
          (fun s => dirBit (M.delta s false).2.2)
          (fun s => (M.delta s true).2.1)
          (fun s => dirBit (M.delta s true).2.2) s) from funext h]

-- ---- Full pipeline trace ----

/-- **Criterion 2 (stage 2): the closed δ-machine consumes M's ACTUAL
transition data from tape.** For EVERY SimpleTM M — opaque included — and every
tail `rest`: header + entire δ block + halting detection in
`(1 + deltaSteps q) + header` steps, ending halted with stack 0 = rest, marker
stack drained, position counters intact. The δ data the machine consumed is
exactly `M.delta`, via the connection lemma. -/
theorem deltaTM_steps (M : SimpleTM) (rest : BitString) :
    (flip bind deltaTM.step)^[(1 + deltaSteps M.q
        (fun s => (M.delta s false).1.val) (fun s => (M.delta s true).1.val))
      + (((1 + (M.accept.val + 1)) + (M.start.val + 1)) + (M.q + 1))]
        (some ⟨some (0 : BuilderPhase), none, bStk (tmEncoding M ++ rest) [] [] []⟩) =
      some ⟨none, none,
        bStk rest [] (List.replicate M.start.val false) (List.replicate M.accept.val false)⟩ := by
  -- header consumption as a standalone trace (parseTM pattern, P3 → D0)
  have hHeader : (flip bind deltaTM.step)^[((1 + (M.accept.val + 1)) + (M.start.val + 1)) + (M.q + 1)]
      (some ⟨some (0 : BuilderPhase), none, bStk (tmEncoding M ++ rest) [] [] []⟩) =
      some ⟨some (4 : BuilderPhase), some false,
        bStk (encDeltaBlock M ++ rest) (List.replicate M.q false)
          (List.replicate M.start.val false) (List.replicate M.accept.val false)⟩ := by
    have htape : tmEncoding M ++ rest
        = List.replicate M.q false ++ [true]
          ++ (List.replicate M.start.val false ++ [true]
            ++ (List.replicate M.accept.val false ++ [true]
              ++ ([M.blank] ++ (encDeltaBlock M ++ rest)))) := by
      simp [tmEncoding, encLenUnary, encFinPos, List.append_assoc]
    rw [htape]
    rw [Function.iterate_add_apply, delta_hp0_steps]
    rw [Function.iterate_add_apply, delta_hp1_steps]
    rw [Function.iterate_add_apply, delta_hp2_steps]
    have hblank : [M.blank] ++ (encDeltaBlock M ++ rest)
        = M.blank :: (encDeltaBlock M ++ rest) := by simp
    rw [Function.iterate_one, hblank, delta_p3_goto]
    simp [List.append_nil]
  -- δ consumption + halting detection
  have hDelta : (flip bind deltaTM.step)^[1 + deltaSteps M.q
        (fun s => (M.delta s false).1.val) (fun s => (M.delta s true).1.val)]
      (some ⟨some (4 : BuilderPhase), some false,
        bStk (encDeltaBlock M ++ rest) (List.replicate M.q false)
          (List.replicate M.start.val false) (List.replicate M.accept.val false)⟩) =
      some ⟨none, none,
        bStk rest [] (List.replicate M.start.val false) (List.replicate M.accept.val false)⟩ := by
    rw [show encDeltaBlock M ++ rest
        = List.flatMap (deltaPairEnc (fun s => (M.delta s false).1.val)
            (fun s => (M.delta s true).1.val)
            (fun s => (M.delta s false).2.1)
            (fun s => dirBit (M.delta s false).2.2)
            (fun s => (M.delta s true).2.1)
            (fun s => dirBit (M.delta s true).2.2))
          (List.finRange M.q) ++ rest by
      rw [encDeltaBlock_eq_flatMap_deltaPairEnc]]
    rw [show List.replicate M.q false = List.replicate M.q false ++ [] by simp]
    rw [Function.iterate_add_apply, delta_block_consume]
    rw [Function.iterate_one, delta_d0_halt]
  -- compose: header block innermost (right-addend = front)
  rw [Function.iterate_add_apply, hHeader, hDelta]

-- ================= M3′b: setup-region consumption (§9.29.F) =================

/-- **M3′b — the setup machine (closed, parameterless).** Consumes the setup
region that follows deltaTM's halt state (§9.31.F2-(i) Fin 7 layout):

    encodeLenPref w ++ encLenUnary B ++ encLenUnary T ++ qBlock ++ blankBlock ++ emissionCopies

Phases (BuilderPhase labels 0–3):

- S0 (label 0): peel LEN-w unary run → n false markers on stack 6 (ctrl);
  terminator → S1.
- S1′ (label 1): marker-driven w retention with push-back — pop one ctrl
  marker per step, retain the tape bit reversed on stack 4, and push a fresh
  marker onto stack 1 (the |w|-run preservation home, F2-(i)); ctrl exhaustion
  → S2. The pop/pop/push/push/goto chain stays ONE step per bit (transparent
  chaining), so the step count is unchanged.
- S2 (label 2): B-block retention peel — pop one cert bit per step, push a
  false marker onto stack 6 (free again: S1′ drained it); terminator → S3.
- S3 (label 3): peel T block → T false markers on stack 5; terminator → halt.

Stack roles (K := Fin 7): 0 = tape, 1 = |w|-run (retained — region-A fuel for
the x₀ source, F2-(i)), 2/3 = inherited start/accept markers from deltaTM's
header phase — untouched (M4′ composition handoff), 4 = preserved w (reversed),
5 = T markers, 6 = ctrl (LEN-w markers during S0/S1′, then the B-run at halt —
region-D fuel for the initial family, §9.31.A).

Step counts: S0 = n+1, S1′ = n+1, S2 = B+1, S3 = T+1 with n = |w| — unchanged
by the retention revisions (push-back/push-marker chains stay 1 step/bit).

Honesty (§9.29.F invariant 1): every consumed datum is encoder-provided; the
machine only peels, pushes, and branches on concrete bits — no computation is
outsourced. The q/blank blocks and the δ emission copies remain untouched on
stack 0 for M3′c-1. -/
def setupTM : FinTM2 where
  K := Fin 7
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
        -- S0: peel LEN-w unary run → stack 6 (ctrl) markers; terminator → S1
        pop (0 : Fin 7) (fun _ h => h)
          (branch (fun st => match st with | none => true | some b => b)
            (goto (fun _ => (1 : BuilderPhase)))
            (push (6 : Fin 7) (fun _ => false)
              (goto (fun _ => (0 : BuilderPhase)))))
    | 1 =>
        -- S1′: marker-driven w retention → stack 4 (reversed), with push-back
        -- preservation of the |w|-run on stack 1 (F2-(i)); ctrl exhaustion → S2
        pop (6 : Fin 7) (fun _ h => h)
          (branch (fun st => match st with | none => true | some b => b)
            (goto (fun _ => (2 : BuilderPhase)))
            (pop (0 : Fin 7) (fun _ h => h)
              (push (4 : Fin 7) (fun st => match st with | some b => b | none => false)
                (push (1 : Fin 7) (fun _ => false)
                  (goto (fun _ => (1 : BuilderPhase)))))))
    | 2 =>
        -- S2: B-block retention peel → stack 6 markers (§9.31.A, F2-(i)); terminator → S3
        pop (0 : Fin 7) (fun _ h => h)
          (branch (fun st => match st with | none => true | some b => b)
            (goto (fun _ => (3 : BuilderPhase)))
            (push (6 : Fin 7) (fun _ => false)
              (goto (fun _ => (2 : BuilderPhase)))))
    | 3 =>
        -- S3: peel T block → stack 5 markers; terminator → halt
        pop (0 : Fin 7) (fun _ h => h)
          (branch (fun st => match st with | none => true | some b => b)
            halt
            (push (5 : Fin 7) (fun _ => false)
              (goto (fun _ => (3 : BuilderPhase)))))
    | _ => halt

/-- Concrete seven-stack configuration helper for setupTM. Positions follow
stack indices: tape(0), wmark(1), startM(2), acceptM(3), presW(4), Tmark(5),
ctrl(6). -/
def sStk (tape wmark startM acceptM presW Tmark ctrl : List Bool) : Fin 7 → List Bool :=
  fun k => if k = 0 then tape else if k = 1 then wmark else if k = 2 then startM
    else if k = 3 then acceptM else if k = 4 then presW else if k = 5 then Tmark
    else ctrl

/-- Config equality glue for setupTM. -/
theorem setup_cfg_eq {l₁ l₂ : Option BuilderPhase} {v₁ v₂ : Option Bool}
    {S₁ S₂ : Fin 7 → List Bool}
    (hl : l₁ = l₂) (hv : v₁ = v₂) (hs : ∀ k, S₁ k = S₂ k) :
    (⟨l₁, v₁, S₁⟩ : setupTM.Cfg) = ⟨l₂, v₂, S₂⟩ := by
  rw [hl, hv, funext hs]

-- ---- one-step lemmas ----

theorem setup_s0_marker (t c1 c2 c3 c4 c5 c6 : List Bool) (v : Option Bool) :
    (flip bind setupTM.step)
        (some ⟨some (0 : BuilderPhase), v, sStk (false :: t) c1 c2 c3 c4 c5 c6⟩) =
      some ⟨some (0 : BuilderPhase), some false, sStk t c1 c2 c3 c4 c5 (false :: c6)⟩ := by
  show setupTM.step ⟨some (0 : BuilderPhase), v, sStk (false :: t) c1 c2 c3 c4 c5 c6⟩ = _
  simp [setupTM, TM2.step, TM2.stepAux, sStk]
  congr 1
  refine setup_cfg_eq rfl rfl ?_
  intro k
  have hcase : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Function.update, sStk]

theorem setup_s0_term (t c1 c2 c3 c4 c5 c6 : List Bool) (v : Option Bool) :
    (flip bind setupTM.step)
        (some ⟨some (0 : BuilderPhase), v, sStk (true :: t) c1 c2 c3 c4 c5 c6⟩) =
      some ⟨some (1 : BuilderPhase), some true, sStk t c1 c2 c3 c4 c5 c6⟩ := by
  show setupTM.step ⟨some (0 : BuilderPhase), v, sStk (true :: t) c1 c2 c3 c4 c5 c6⟩ = _
  simp [setupTM, TM2.step, TM2.stepAux, sStk]
  congr 1
  refine setup_cfg_eq rfl rfl ?_
  intro k
  have hcase : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Function.update, sStk]

theorem setup_s1_bit (b : Bool) (rest wm c2 c3 c4 c5 m : List Bool) (v : Option Bool) :
    (flip bind setupTM.step)
        (some ⟨some (1 : BuilderPhase), v,
          sStk (b :: rest) wm c2 c3 c4 c5 (false :: m)⟩) =
      some ⟨some (1 : BuilderPhase), some b,
        sStk rest (false :: wm) c2 c3 (b :: c4) c5 m⟩ := by
  show setupTM.step ⟨some (1 : BuilderPhase), v, sStk (b :: rest) wm c2 c3 c4 c5 (false :: m)⟩ = _
  simp [setupTM, TM2.step, TM2.stepAux, sStk]
  congr 1
  refine setup_cfg_eq rfl rfl ?_
  intro k
  have hcase : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Function.update, sStk]

theorem setup_s1_exhaust (rest wm c2 c3 c4 c5 : List Bool) (v : Option Bool) :
    (flip bind setupTM.step)
        (some ⟨some (1 : BuilderPhase), v, sStk rest wm c2 c3 c4 c5 []⟩) =
      some ⟨some (2 : BuilderPhase), none, sStk rest wm c2 c3 c4 c5 []⟩ := by
  show setupTM.step ⟨some (1 : BuilderPhase), v, sStk rest wm c2 c3 c4 c5 []⟩ = _
  simp [setupTM, TM2.step, TM2.stepAux, sStk]
  congr 1
  refine setup_cfg_eq rfl rfl ?_
  intro k
  have hcase : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Function.update, sStk]

theorem setup_s2_marker (t c1 c2 c3 c4 c5 c6 : List Bool) (v : Option Bool) :
    (flip bind setupTM.step)
        (some ⟨some (2 : BuilderPhase), v, sStk (false :: t) c1 c2 c3 c4 c5 c6⟩) =
      some ⟨some (2 : BuilderPhase), some false, sStk t c1 c2 c3 c4 c5 (false :: c6)⟩ := by
  show setupTM.step ⟨some (2 : BuilderPhase), v, sStk (false :: t) c1 c2 c3 c4 c5 c6⟩ = _
  simp [setupTM, TM2.step, TM2.stepAux, sStk]
  congr 1
  refine setup_cfg_eq rfl rfl ?_
  intro k
  have hcase : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Function.update, sStk]

theorem setup_s2_term (t c1 c2 c3 c4 c5 c6 : List Bool) (v : Option Bool) :
    (flip bind setupTM.step)
        (some ⟨some (2 : BuilderPhase), v, sStk (true :: t) c1 c2 c3 c4 c5 c6⟩) =
      some ⟨some (3 : BuilderPhase), some true, sStk t c1 c2 c3 c4 c5 c6⟩ := by
  show setupTM.step ⟨some (2 : BuilderPhase), v, sStk (true :: t) c1 c2 c3 c4 c5 c6⟩ = _
  simp [setupTM, TM2.step, TM2.stepAux, sStk]
  congr 1
  refine setup_cfg_eq rfl rfl ?_
  intro k
  have hcase : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Function.update, sStk]

theorem setup_s3_marker (t c1 c2 c3 c4 c5 c6 : List Bool) (v : Option Bool) :
    (flip bind setupTM.step)
        (some ⟨some (3 : BuilderPhase), v, sStk (false :: t) c1 c2 c3 c4 c5 c6⟩) =
      some ⟨some (3 : BuilderPhase), some false, sStk t c1 c2 c3 c4 (false :: c5) c6⟩ := by
  show setupTM.step ⟨some (3 : BuilderPhase), v, sStk (false :: t) c1 c2 c3 c4 c5 c6⟩ = _
  simp [setupTM, TM2.step, TM2.stepAux, sStk]
  congr 1
  refine setup_cfg_eq rfl rfl ?_
  intro k
  have hcase : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Function.update, sStk]

theorem setup_s3_term (t c1 c2 c3 c4 c5 c6 : List Bool) (v : Option Bool) :
    (flip bind setupTM.step)
        (some ⟨some (3 : BuilderPhase), v, sStk (true :: t) c1 c2 c3 c4 c5 c6⟩) =
      some ⟨none, some true, sStk t c1 c2 c3 c4 c5 c6⟩ := by
  show setupTM.step ⟨some (3 : BuilderPhase), v, sStk (true :: t) c1 c2 c3 c4 c5 c6⟩ = _
  simp [setupTM, TM2.step, TM2.stepAux, sStk]
  congr 1
  refine setup_cfg_eq rfl rfl ?_
  intro k
  have hcase : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Function.update, sStk]

-- ---- phase loop lemmas (tape-peel instances, ∀ generating parameter) ----

theorem setup_s0_steps : ∀ (n : ℕ) (X c1 c2 c3 c4 c5 c6 : List Bool) (v : Option Bool),
    (flip bind setupTM.step)^[n + 1]
        (some ⟨some (0 : BuilderPhase), v,
          sStk (List.replicate n false ++ [true] ++ X) c1 c2 c3 c4 c5 c6⟩) =
      some ⟨some (1 : BuilderPhase), some true,
        sStk X c1 c2 c3 c4 c5 (List.replicate n false ++ c6)⟩ := by
  intro n
  induction n with
  | zero =>
      intros X c1 c2 c3 c4 c5 c6 v
      have ht : List.replicate 0 false ++ [true] ++ X = true :: X := by simp
      rw [ht, Nat.zero_add, Function.iterate_one, setup_s0_term]
      simp
  | succ m ih =>
      intros X c1 c2 c3 c4 c5 c6 v
      have ht : List.replicate (m + 1) false ++ [true] ++ X
          = false :: (List.replicate m false ++ [true] ++ X) := by
        simp [List.replicate_succ, List.cons_append]
      rw [ht, Function.iterate_add_apply, Function.iterate_one,
        setup_s0_marker, ih X c1 c2 c3 c4 c5 (false :: c6) (some false),
        rep_false_succ_append]

/-- **S1′: marker-driven w retention with push-back (F2-(i)).** With exactly `|w|`
ctrl markers on stack 6, `|w| + 1` steps consume the w region from tape, preserve
it reversed on stack 4, and retain a fresh |w|-run on stack 1; ctrl exhaustion
exits to S2 with register `none` and stack 6 empty. Induction on w itself (the
marker run mirrors the bit list). -/
theorem setup_s1_steps : ∀ (w : BitString) (rest wm c2 c3 c4 c5 : List Bool) (v : Option Bool),
    (flip bind setupTM.step)^[w.length + 1]
        (some ⟨some (1 : BuilderPhase), v,
          sStk (w ++ rest) wm c2 c3 c4 c5 (List.replicate w.length false)⟩) =
      some ⟨some (2 : BuilderPhase), none,
        sStk rest (List.replicate w.length false ++ wm) c2 c3
          (List.reverse w ++ c4) c5 []⟩ := by
  intro w
  induction w with
  | nil =>
      intros rest wm c2 c3 c4 c5 v
      have hidx : ([] : BitString).length + 1 = 1 := by simp
      have ht : ([] : BitString) ++ rest = rest := by simp
      have hm : List.replicate ([] : BitString).length false = ([] : List Bool) := by simp
      rw [hidx, Function.iterate_one, ht, hm, setup_s1_exhaust]
      simp
  | cons b w' ih =>
      intros rest wm c2 c3 c4 c5 v
      have htape : (b :: w') ++ rest = b :: (w' ++ rest) := by simp
      have hmark : List.replicate (b :: w').length false
          = false :: List.replicate w'.length false := by
        simp [List.replicate_succ]
      rw [htape, hmark]
      -- index: bit step first (innermost right-addend), then IH steps
      rw [show (b :: w').length + 1 = (w'.length + 1) + 1 by simp]
      rw [Function.iterate_add_apply, Function.iterate_one, setup_s1_bit]
      rw [ih rest (false :: wm) c2 c3 (b :: c4) c5 (some b)]
      -- ledgers: ctrl run re-mirrors into stack 1; reverse w' ++ (b :: c4)
      -- = (b :: w').reverse ++ c4. replicate_succ/cons_append are explicit:
      -- this mathlib's default simp set does not normalize replicate (n+1).
      rw [rep_false_succ_append]
      simp [List.reverse_cons, List.append_assoc, List.replicate_succ, List.cons_append]

theorem setup_s2_steps : ∀ (n : ℕ) (X c1 c2 c3 c4 c5 c6 : List Bool) (v : Option Bool),
    (flip bind setupTM.step)^[n + 1]
        (some ⟨some (2 : BuilderPhase), v,
          sStk (List.replicate n false ++ [true] ++ X) c1 c2 c3 c4 c5 c6⟩) =
      some ⟨some (3 : BuilderPhase), some true,
        sStk X c1 c2 c3 c4 c5 (List.replicate n false ++ c6)⟩ := by
  intro n
  induction n with
  | zero =>
      intros X c1 c2 c3 c4 c5 c6 v
      have ht : List.replicate 0 false ++ [true] ++ X = true :: X := by simp
      rw [ht, Nat.zero_add, Function.iterate_one, setup_s2_term]
      simp
  | succ m ih =>
      intros X c1 c2 c3 c4 c5 c6 v
      have ht : List.replicate (m + 1) false ++ [true] ++ X
          = false :: (List.replicate m false ++ [true] ++ X) := by
        simp [List.replicate_succ, List.cons_append]
      rw [ht, Function.iterate_add_apply, Function.iterate_one,
        setup_s2_marker, ih X c1 c2 c3 c4 c5 (false :: c6) (some false),
        rep_false_succ_append]

theorem setup_s3_steps : ∀ (n : ℕ) (X c1 c2 c3 c4 c5 c6 : List Bool) (v : Option Bool),
    (flip bind setupTM.step)^[n + 1]
        (some ⟨some (3 : BuilderPhase), v,
          sStk (List.replicate n false ++ [true] ++ X) c1 c2 c3 c4 c5 c6⟩) =
      some ⟨none, some true,
        sStk X c1 c2 c3 c4 (List.replicate n false ++ c5) c6⟩ := by
  intro n
  induction n with
  | zero =>
      intros X c1 c2 c3 c4 c5 c6 v
      have ht : List.replicate 0 false ++ [true] ++ X = true :: X := by simp
      rw [ht, Nat.zero_add, Function.iterate_one, setup_s3_term]
      simp
  | succ m ih =>
      intros X c1 c2 c3 c4 c5 c6 v
      have ht : List.replicate (m + 1) false ++ [true] ++ X
          = false :: (List.replicate m false ++ [true] ++ X) := by
        simp [List.replicate_succ, List.cons_append]
      rw [ht, Function.iterate_add_apply, Function.iterate_one,
        setup_s3_marker, ih X c1 c2 c3 c4 (false :: c5) c6 (some false),
        rep_false_succ_append]

-- ---- full pipeline trace ----

/-- **M3′b pipeline theorem** (§9.31.F2-(i) Fin 7 layout). For every w, opaque bound values
B/T, inherited start/accept marker stacks, and opaque tail `rest` (= `qBlock v ++ blankBlock v
++ emissionCopies v w` at the encoding level — setupTM does not touch it): the setup region is
consumed in `(((T+1) + (B+1)) + (n+1)) + (n+1)` steps (n = |w|), halting with tape = rest,
**|w|-run on stack 1** (region-A fuel for the x₀ source), **B-run on stack 6** (§9.31.A:
region-D fuel for the initial family), w preserved reversed on stack 4, T markers on stack 5,
and the inherited stacks untouched. Index written right-addend = front block so each
`Function.iterate_add_apply` split isolates one phase as the innermost application. -/
theorem setupTM_steps (w : BitString) (B T : ℕ)
    (startM acceptM rest : List Bool) (v : Option Bool) :
    (flip bind setupTM.step)^[(((T + 1) + (B + 1)) + (w.length + 1)) + (w.length + 1)]
        (some ⟨some (0 : BuilderPhase), v,
          sStk (encodeLenPref w ++ encLenUnary B ++ encLenUnary T ++ rest)
            [] startM acceptM [] [] []⟩) =
      some ⟨none, some true,
        sStk rest (List.replicate w.length false) startM acceptM (List.reverse w)
          (List.replicate T false) (List.replicate B false)⟩ := by
  have htape : encodeLenPref w ++ encLenUnary B ++ encLenUnary T ++ rest
      = List.replicate w.length false ++ [true]
        ++ (w ++ (List.replicate B false ++ [true]
          ++ (List.replicate T false ++ [true] ++ rest))) := by
    simp [encodeLenPref, encLenUnary, List.append_assoc]
  rw [htape]
  -- S0: w.length + 1 steps → label 1, n ctrl markers on stack 6
  rw [Function.iterate_add_apply, setup_s0_steps]
  rw [show List.replicate w.length false ++ [] = List.replicate w.length false by simp]
  -- S1′: w.length + 1 steps → label 2; w preserved reversed on stack 4, |w|-run
  -- retained on stack 1, ctrl drained (§9.31.F2-(i))
  rw [Function.iterate_add_apply, setup_s1_steps]
  -- S2: B + 1 steps → label 3 (B block retained as markers on stack 6 — §9.31.A)
  rw [Function.iterate_add_apply, setup_s2_steps]
  -- S3: T + 1 steps → halt, T markers on stack 5
  rw [setup_s3_steps]
  simp