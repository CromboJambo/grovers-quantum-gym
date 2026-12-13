import PvsNP

/-!
# Cook–Levin gadget controls

Empirical validation layer for the Cook–Levin encoding in `PvsNP.lean`,
following the epistemology of the Schanuel station (`src/schanuel.rs`):
brute-force checks can *suggest* correctness, never prove it — but running
the encoding against known-answer instances before trusting formal induction
catches broken gadgets early.

Every control is a closed computation on tiny instances (T = 2, |w| = 1),
checked with `native_decide` (compiled evaluation, no kernel trust gap for
these sizes beyond the compiler itself).

- **Positive controls**: the genuine computation table induces an assignment
  that satisfies φ(M, T, w).
- **Negative controls**: a single-cell corruption (state / head / symbol)
  must break satisfaction. If a corrupted table still satisfies φ, the
  encoding has a gap — exactly the question the formal induction would
  otherwise waste effort on.

What these controls do NOT cover: soundness/completeness of the reduction
(the ∀-directions). Those remain formal work (`cookLevinCorrect` et al.).
-/

/-! ## Test machines -/

/-- Two states: state 0 writes back the symbol it reads, moves R, enters accept state 1. -/
def tinyTM : SimpleTM := {
  q := 2,
  start := ⟨0, by decide⟩,
  accept := ⟨1, by decide⟩,
  blank := false,
  delta := fun q s =>
    match q.val, s with
    | 0, _ => (⟨1, by decide⟩, s, HeadDir.R)
    | _, _ => (⟨1, by decide⟩, false, HeadDir.L)
}

/-- Two states: state 0 flips the symbol it reads, moves R, enters accept state 1. -/
def flipTM : SimpleTM := {
  q := 2,
  start := ⟨0, by decide⟩,
  accept := ⟨1, by decide⟩,
  blank := false,
  delta := fun q s =>
    match q.val with
    | 0 => (⟨1, by decide⟩, if s then false else true, HeadDir.R)
    | _ => (⟨1, by decide⟩, false, HeadDir.L)
}

/-! ## Computable assignment from a computation table -/

/-- All (t, i) cell positions the formula quantifies over: t ∈ [0,T], i ∈ [-T, n+T].
    Built from range/map/div/mod only (no `List.bind` — absent in this toolchain). -/
def controlPositions (T n : ℕ) : List (ℕ × Int) :=
  let w := n + 2 * T + 1
  (List.range ((T + 1) * w)).map fun idx =>
    (idx / w, ((idx % w : ℕ) : Int) - (T : Int))

/-- Faithful computable mirror of the noncomputable `tableAssignment`:
    a variable is true iff it names the head / state / symbol cell the table
    actually has. State variables are set only at the head cell (matching
    `tableAssignment`'s `table[t]!.head = i` condition). -/
def assignFromTable (M : SimpleTM) (T n : ℕ) (table : List (Config M)) : Assignment :=
  fun v =>
    controlPositions T n |>.any fun (t, i) =>
      (v == headVar M T n t i && table[t]!.head == i)
      || (List.finRange M.q |>.any fun s =>
            v == stateVar M T n t i s && table[t]!.head == i && table[t]!.state == s)
      || ([true, false] |>.any fun b =>
            v == symVar M T n t i b && Config.tapeAt M table[t]! i == b)

/-! ## Genuine computation tables (T = 2, input [true]) -/

def tinyTable : List (Config tinyTM) :=
  let c0 := Config.initial tinyTM [true]
  let c1 := Config.step tinyTM c0
  [c0, c1, Config.step tinyTM c1]

def flipTable : List (Config flipTM) :=
  let c0 := Config.initial flipTM [true]
  let c1 := Config.step flipTM c0
  [c0, c1, Config.step flipTM c1]

/-! ## Positive controls: valid tables satisfy φ -/

theorem pos_tiny : evalFormula (cookLevinFormula tinyTM 2 [true])
    (assignFromTable tinyTM 2 1 tinyTable) = true := by native_decide

theorem pos_flip : evalFormula (cookLevinFormula flipTM 2 [true])
    (assignFromTable flipTM 2 1 flipTable) = true := by native_decide

/-! ## Negative controls: one-cell corruption must break satisfaction -/

/-- Corrupt row 1's state (0 instead of the δ-mandated accept state 1). -/
def corruptState : List (Config tinyTM) :=
  [tinyTable[0]!, { tinyTable[1]! with state := ⟨0, by decide⟩ }, tinyTable[2]!]

theorem neg_state : evalFormula (cookLevinFormula tinyTM 2 [true])
    (assignFromTable tinyTM 2 1 corruptState) = false := by native_decide

/-- Corrupt row 1's head position (δ sends it to 1; plant it at 2). -/
def corruptHead : List (Config tinyTM) :=
  [tinyTable[0]!, { tinyTable[1]! with head := 2 }, tinyTable[2]!]

theorem neg_head : evalFormula (cookLevinFormula tinyTM 2 [true])
    (assignFromTable tinyTM 2 1 corruptHead) = false := by native_decide

/-- Corrupt row 1's written symbol on flipTM (δ writes ¬true = false; plant true). -/
def corruptSym : List (Config flipTM) :=
  [flipTable[0]!, { flipTable[1]! with tapeWindow := [true] }, flipTable[2]!]

theorem neg_sym : evalFormula (cookLevinFormula flipTM 2 [true])
    (assignFromTable flipTM 2 1 corruptSym) = false := by native_decide

/-! ## Phantom-head controls (validate the head-uniqueness strengthening) -/

/-- Assignment with TWO true head variables in row 1 (positions 1 and 2, both in
    range), every other variable false. Pre-strengthening, orphan heads were
    plantable: two-head rows satisfied every other gadget family (the empirical
    counterexample that motivated `gadget_headUniqueness`). The uniqueness
    conjunct must reject this assignment. -/
def phantomAssign : Assignment := fun v =>
  v == headVar tinyTM 2 1 1 1 || v == headVar tinyTM 2 1 1 2

/-- The two-head assignment breaks the uniqueness gadget itself (row 1's pairwise
    exclusion is violated). -/
theorem neg_phantom_uniqueness :
    evalFormula (gadget_headUniqueness tinyTM 2 1) phantomAssign = false := by native_decide

/-- …and therefore breaks the full formula end-to-end. -/
theorem neg_phantom_formula :
    evalFormula (cookLevinFormula tinyTM 2 [true]) phantomAssign = false := by native_decide