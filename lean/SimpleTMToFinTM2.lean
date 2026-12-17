import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# SimpleTM to FinTM2 Bridge

This file defines a candidate two-stack encoding of the self-contained `SimpleTM`
model (also defined in `PvsNP.lean`) into mathlib's `FinTM2` framework.

## Strategy: Two-Stack Simulation

A one-tape Turing machine is simulated by a two-stack machine:
- **Stack 0 (right)**: tape cells at and to the right of the head; top = cell under head
- **Stack 2 (left)**: tape cells to the left of the head; top = cell just left of head
- **Stack 1 (output)**: receives a single `true` when the TM accepts

Each SimpleTM step is simulated by one big-step evaluation of the program statement.

## Encoding

- `K = Fin 3`: three stacks (right tape, output, left tape)
- `Γ _ = Bool`: all stacks hold tape symbols
- `σ = SimState M = Fin M.q × Bool × HeadDir × Option Bool`:
  - current TM state
  - symbol to write
  - direction of next move
  - carried value during head movement

## Window Semantics

The SimpleTM configuration stores a finite `tapeWindow`. Positions outside the
window resolve to blank via `tapeAt`. To maintain correctness under the stack
simulation (which retains written values indefinitely), `Config.step` expands
the window whenever a write occurs outside the current range.

## Status

The FinTM2 construction, configuration encoding, and right-stack lookup invariant
compile. All three spec-target theorems (`simOneStep`, `simAccepts`,
`simSoundness`) are proved — see `docs/lean/simpletm-to-fintm2-discharge-2026-12-17.md`.

G4 wiring (2026-12-17): the definitions below are namespaced `BridgeTM`.
PvsNP.lean carries its own copy with EAGER window semantics; this file's
`Config.step` is LAZY (no post-move expansion). The two are observationally
equivalent — transport lemmas live in the `BridgeInterop` section of
PvsNP.lean — but cannot be merged without re-proving one side, so they
coexist under distinct names.
-/

open Computability Turing List Polynomial Nat
open TM2 Stmt

namespace BridgeTM

abbrev BitString := List Bool

/-! ## SimpleTM (minimal copy from PvsNP.lean) -/

inductive HeadDir | L | R
deriving DecidableEq, Fintype

structure SimpleTM where
  q : ℕ
  start : Fin q
  accept : Fin q
  blank : Bool
  delta : Fin q → Bool → (Fin q × Bool × HeadDir)

structure Config (M : SimpleTM) where
  state      : Fin M.q
  head       : Int
  tapeWindow : List Bool
  windowStart: Int

def Config.tapeAt (M : SimpleTM) (c : Config M) (pos : Int) : Bool :=
  let rel := pos - c.windowStart
  if 0 ≤ rel ∧ rel < c.tapeWindow.length then c.tapeWindow[rel.toNat]! else M.blank

def Config.initial (M : SimpleTM) (w : BitString) : Config M :=
  { state := M.start, head := 0, tapeWindow := w, windowStart := 0 }

def Config.isAccepting (M : SimpleTM) (c : Config M) : Bool :=
  c.state = M.accept

/-! ### Window Expansion and Step Function -/

/-- Replace the nth element of a list (0-indexed), leaving the list unchanged if n is out of range. -/
def List.setELEM [DecidableEq α] (l : List α) (n : ℕ) (a : α) : List α :=
  match l with
  | [] => []
  | x :: xs => if n = 0 then a :: xs else x :: List.setELEM xs (n - 1) a

/-- Expand the window to include position `pos`, filling gaps with blanks. -/
def Config.expandToInclude (M : SimpleTM) (c : Config M) (pos : Int) : Config M :=
  let rel := pos - c.windowStart
  if h_in : 0 ≤ rel ∧ rel < ↑c.tapeWindow.length then
    c
  else if h_left : rel < 0 then
    -- Position is before window start: extend left
    let gap := (-rel).toNat
    { tapeWindow := List.replicate gap M.blank ++ c.tapeWindow,
      windowStart := c.windowStart + rel,
      state := c.state,
      head := c.head }
  else
    -- Position is after window end: extend right
    let gap := (rel - ↑c.tapeWindow.length + 1).toNat
    { tapeWindow := c.tapeWindow ++ List.replicate gap M.blank,
      windowStart := c.windowStart,
      state := c.state,
      head := c.head }

/-- Write symbol `sym` at position `pos`, expanding the window if necessary. -/
def Config.writeAt (M : SimpleTM) (c : Config M) (pos : Int) (sym : Bool) : Config M :=
  let c' := c.expandToInclude M pos
  let rel := (pos - c'.windowStart).toNat
  { c' with tapeWindow := List.setELEM c'.tapeWindow rel sym }

/-- One step of the SimpleTM: read, compute transition, write, move head. -/
def Config.step (M : SimpleTM) (c : Config M) : Config M :=
  let sym := c.tapeAt M c.head
  let (q', writeSym, dir) := M.delta c.state sym
  let c' := c.writeAt M c.head writeSym
  { c' with state := q', head := match dir with | .R => c.head + 1 | .L => c.head - 1 }

/-- One step given the transition triple explicitly — definitionally `Config.step`,
but with the direction exposed so proofs can case on it without fighting simp's
projection normalization of the destructuring let. -/
def Config.stepWith (M : SimpleTM) (c : Config M) (q' : Fin M.q) (x : Bool) (d : HeadDir) : Config M :=
  let c' := c.writeAt M c.head x
  { c' with state := q', head := match d with | .R => c.head + 1 | .L => c.head - 1 }

theorem Config.step_eq_stepWith {M : SimpleTM} {c : Config M} :
    Config.step M c =
      Config.stepWith M c (M.delta c.state (Config.tapeAt M c c.head)).1
        (M.delta c.state (Config.tapeAt M c c.head)).2.1
        (M.delta c.state (Config.tapeAt M c c.head)).2.2 := by
  simp only [Config.step, Config.stepWith]

end BridgeTM

-- Short names for the rest of the file; importers see only `BridgeTM.*`.
open BridgeTM

/-! ## The FinTM2 Bridge -/

namespace SimpleTMSim

/-- Stack indices: 0 = right tape/input, 1 = output, 2 = left tape. -/
abbrev K := Fin 3

/-- Stack alphabet: all stacks hold Bool. -/
abbrev Γ (_k : K) := Bool

/-- Single label for the simulation loop. -/
abbrev Λ := PUnit

/-- The main (and only) program label. -/
def mainLabel : Λ := ()

/-! ### Simulation State and Handlers -/

/-- Internal state: (tmState, writeSym, dir, carried). -/
abbrev SimState (M : SimpleTM) := Fin M.q × Bool × HeadDir × Option Bool

def simInitialState (M : SimpleTM) : SimState M := (M.start, M.blank, .R, none)

def readAndCompute (M : SimpleTM) : SimState M → Option Bool → SimState M
  | (q, _, _, _), optSym =>
    let sym := optSym.getD M.blank
    let (q', ws, d) := M.delta q sym
    (q', ws, d, none)

def isAccepting (M : SimpleTM) : SimState M → Bool
  | (q, _, _, _) => decide (q = M.accept)

def getWriteSym (M : SimpleTM) : SimState M → Bool
  | (_, ws, _, _) => ws

def movingRight (M : SimpleTM) : SimState M → Bool
  | (_, _, d, _) => decide (d = HeadDir.R)

def storeCarried (M : SimpleTM) : SimState M → Option Bool → SimState M
  | (q, ws, d, _), opt => (q, ws, d, opt)

def getCarriedOrBlank (M : SimpleTM) : SimState M → Bool
  | (_, _, _, opt) => opt.getD M.blank

/-! ### The Simulation Program -/

/-- Move right: pop current cell from stack 0, push onto stack 2. -/
def moveRightStep (M : SimpleTM) : Stmt Γ Λ (SimState M) :=
  pop 0 (storeCarried M) (push 2 (getCarriedOrBlank M) (goto (fun _ => mainLabel)))

/-- Move left: pop from stack 2, push onto stack 0 (blank if empty). -/
def moveLeftStep (M : SimpleTM) : Stmt Γ Λ (SimState M) :=
  pop 2 (storeCarried M) (push 0 (getCarriedOrBlank M) (goto (fun _ => mainLabel)))

/-- The simulation loop as a TM2 statement tree. -/
def program (M : SimpleTM) : Stmt Γ Λ (SimState M) :=
  branch (isAccepting M)
    (push 1 (fun _ => true) halt)
    (peek 0 (readAndCompute M)
      (pop 0 (fun s _ => s)
        (push 0 (getWriteSym M)
          (branch (movingRight M)
            (moveRightStep M)
            (moveLeftStep M)))))

/-! ## FinTM2 Instance -/

/-- Construct a FinTM2 that simulates the given SimpleTM. -/
def toFinTM2 (M : SimpleTM) : FinTM2 where
  K := K
  k₀ := 0
  k₁ := 1
  Γ := Γ
  Λ := Λ
  main := mainLabel
  σ := SimState M
  initialState := simInitialState M
  m _ := program M

/-! ### Configuration Encoding -/

/-- Right tape stack: cells from head position rightward (top = cell under head).
    Handles the case where head is before the window start by prepending blanks. -/
def rightTapeStack (M : SimpleTM) (c : Config M) : List Bool :=
  if c.head < c.windowStart then
    -- Head before window: blanks from head to windowStart-1, then window contents
    List.replicate ((c.windowStart - c.head).toNat) M.blank ++ c.tapeWindow
  else
    let idx := (c.head - c.windowStart).toNat
    if idx < c.tapeWindow.length then
      List.drop idx c.tapeWindow
    else
      []

/-- Left tape stack: cells left of head, top = cell just left of head. -/
def leftTapeStack (M : SimpleTM) (c : Config M) : List Bool :=
  if c.head ≤ c.windowStart then
    []
  else
    let idx := min (c.head - c.windowStart).toNat c.tapeWindow.length
    List.take idx c.tapeWindow |>.reverse

/-- Encode a SimpleTM configuration into the FinTM2 stack representation. -/
def encodeConfig (M : SimpleTM) (c : Config M) : Cfg Γ Λ (SimState M) :=
  { l := some mainLabel
    var := (c.state, M.blank, .R, none)
    stk := fun k => if k = 0 then rightTapeStack M c else if k = 1 then [] else leftTapeStack M c }

/-! ### Tape View: Semantic Reference for Stack Representations -/

/-- The tape content at absolute position `pos`, derived from the window.
    Positions within `[windowStart, windowStart + length)` read from `tapeWindow`;
    all others resolve to the blank symbol. -/
def tapeView (M : SimpleTM) (c : Config M) (pos : Int) : Bool :=
  let rel := pos - c.windowStart
  if 0 ≤ rel ∧ rel < ↑c.tapeWindow.length then c.tapeWindow[rel.toNat]! else M.blank

/-- `tapeView` agrees with `Config.tapeAt` by construction. -/
theorem tapeView_eq_tapeAt {M : SimpleTM} {c : Config M} (pos : Int) :
    tapeView M c pos = Config.tapeAt M c pos := by
  dsimp [tapeView, Config.tapeAt]

/-! ### Representation Invariants -/

/-- **Right stack invariant**: For configs with head at or after window start,
    the i-th element of the right tape stack (with blank default) equals
    the tape symbol at position `head + i`. -/
theorem rightStack_invariant {M : SimpleTM} {c : Config M}
    (h_head_ge_ws : c.head ≥ c.windowStart) (i : ℕ) :
    (rightTapeStack M c).getD i M.blank = Config.tapeAt M c (c.head + i) := by
  set idx := (c.head - c.windowStart).toNat with h_idx_def
  have h_nonneg : 0 ≤ c.head - c.windowStart := by omega
  have h_idx_eq : (↑idx : ℤ) = c.head - c.windowStart := by
    simp [h_idx_def, Int.toNat_of_nonneg h_nonneg]
  set rel := (c.head + ↑i) - c.windowStart with h_rel_def
  have h_rel_eq : rel = (↑idx : ℤ) + ↑i := by linarith [h_idx_eq]
  unfold rightTapeStack Config.tapeAt at *  -- wait, can't unfold in goal like this
  -- Use dsimp to expand definitions in the goal
  dsimp only [rightTapeStack, Config.tapeAt] at *
  -- Rewrite (c.head - c.windowStart).toNat as idx in the goal
  rw [← h_idx_def] at *
  -- Now eliminate the outer if using h_head_ge_ws
  have h_outer_false : ¬(c.head < c.windowStart) := by omega
  simp only [ite_eq_right h_outer_false] at *
  -- Rewrite (c.head + ↑i - c.windowStart) as rel in the goal
  rw [← h_rel_def] at *
  -- Goal now: (if idx < length then drop idx ws else []).getD i blank = tapeAt
  by_cases h_stack_ne : idx < c.tapeWindow.length
  · -- Stack non-empty
    simp only [ite_eq_left h_stack_ne] at *  -- left side becomes (drop idx ws).getD i blank
    by_cases h_pos_in_window : 0 ≤ rel ∧ rel < ↑c.tapeWindow.length
    · -- Position in window:
      have h_nonneg_rel : 0 ≤ rel := by omega
      simp only [ite_eq_left h_pos_in_window] at *  -- right side becomes c.tapeWindow[rel.toNat]!
      rw [h_rel_eq] at *
      norm_cast at *
      -- Simplify (↑(idx+i)).toNat to idx+i since it's non-negative
      have h_toNat : ((↑(idx + i) : ℤ)).toNat = idx + i := by
        exact Int.toNat_natCast _
      rw [h_toNat] at *
      have h_i_lt : i < (List.drop idx c.tapeWindow).length := by
        simp [List.length_drop]; omega
      rw [List.getD_eq_getElem (l := List.drop idx c.tapeWindow) (n := i) (d := M.blank) h_i_lt]
      have h_idx_i_lt : idx + i < c.tapeWindow.length := by omega
      -- Prove (drop idx ws)[i] = ws[idx+i]! using getElem_drop simp lemma
      simp [getElem_drop, h_idx_i_lt]
    · -- Position outside window:
      have h_i_ge : i ≥ (List.drop idx c.tapeWindow).length := by
        simp [List.length_drop]; omega
      rw [List.getD_eq_default (l := List.drop idx c.tapeWindow) (n := i) (d := M.blank) h_i_ge]
      simp only [ite_eq_right h_pos_in_window]
  · -- Stack empty
    simp only [ite_eq_right h_stack_ne] at *  -- left side becomes [].getD i blank
    by_cases h_pos_in_window : 0 ≤ rel ∧ rel < ↑c.tapeWindow.length
    · -- Position in window but stack empty: impossible
      exfalso
      rw [h_rel_eq] at h_pos_in_window
      norm_cast at h_pos_in_window
      omega
    · -- Position outside window and stack empty:
      simp only [List.getD_nil, ite_eq_right h_pos_in_window]

/-- **Left stack invariant**: When the head lies within the represented window,
    the i-th element of the left tape stack (with blank default) equals the tape
    symbol at position `head - 1 - i`. The upper bound is essential: a head
    arbitrarily far beyond the window would leave unwritten blank cells between
    the stored tape and the head, which `leftTapeStack` does not currently encode. -/
theorem leftStack_invariant {M : SimpleTM} {c : Config M}
    (h_head_ge_ws : c.head ≥ c.windowStart)
    (h_head_le_end : c.head ≤ c.windowStart + c.tapeWindow.length) (i : ℕ) :
    (leftTapeStack M c).getD i M.blank = Config.tapeAt M c (c.head - 1 - i) := by
  set idx := (c.head - c.windowStart).toNat with h_idx_def
  have h_nonneg : 0 ≤ c.head - c.windowStart := by omega
  have h_idx_eq_int : (↑idx : ℤ) = c.head - c.windowStart := by
    simp [h_idx_def, Int.toNat_of_nonneg h_nonneg]
  -- Prove the bound before consuming h_idx_def
  have h_idx_le_len : idx ≤ c.tapeWindow.length := by
    rw [h_idx_def]
    have h_le' : (c.head - c.windowStart) ≤ ↑c.tapeWindow.length := by linarith [h_head_le_end]
    norm_cast at *
    omega
  dsimp only [leftTapeStack, Config.tapeAt] at *
  rw [← h_idx_def] at *
  simp only [min_eq_left h_idx_le_len] at *
  by_cases h_head_eq_ws : c.head = c.windowStart
  · -- Case 1: head = windowStart → left stack is empty
    have h_le : c.head ≤ c.windowStart := by omega
    simp only [ite_eq_left h_le, List.getD_nil]
    -- RHS position (head-1-i) is before windowStart when head = windowStart
    have h_rhs_neg : ¬(0 ≤ (c.head - 1 - ↑i) - c.windowStart ∧
        ((c.head - 1 - ↑i) - c.windowStart) < ↑c.tapeWindow.length) := by
      rw [h_head_eq_ws]
      push Not; omega
    simp only [ite_eq_right h_rhs_neg]
  · -- Case 2: head > windowStart
    have h_gt : c.head > c.windowStart := by contrapose! h_head_eq_ws; omega
    have h_outer_false : ¬(c.head ≤ c.windowStart) := by omega
    simp only [ite_eq_right h_outer_false]
    -- Now LHS is ((take idx ws).reverse).getD i blank
    by_cases h_i_lt_idx : i < idx
    · -- Subcase 2a: i < idx → position within left stack range
      have h_rel_eq : (c.head - 1 - ↑i) - c.windowStart = (↑idx : ℤ) - 1 - ↑i := by linarith [h_idx_eq_int]
      have h_i_lt_len : i < (List.take idx c.tapeWindow).reverse.length := by
        simp [List.length_reverse, List.length_take, h_idx_le_len]
        exact h_i_lt_idx
      -- Prove idx - 1 - i is a valid index in take idx ws
      have h_idx_sub_valid : idx - 1 - i < (List.take idx c.tapeWindow).length := by
        simp [List.length_take, h_idx_le_len]
        omega
      rw [List.getD_eq_getElem (l := (List.take idx c.tapeWindow).reverse) (n := i) (d := M.blank) h_i_lt_len]
      -- getElem_reverse: l.reverse[n] = l[l.length - 1 - n]
      have h_rev_elem : ((List.take idx c.tapeWindow).reverse)[i]'h_i_lt_len =
          (List.take idx c.tapeWindow)[idx - 1 - i]'h_idx_sub_valid := by
        rw [List.getElem_reverse h_i_lt_len]
        simp [List.length_reverse, List.length_take, h_idx_le_len]
      rw [h_rev_elem]
      -- getElem_take: (take n l)[k] = l[k] when k < n ∧ n ≤ l.length
      have h_take_valid : idx - 1 - i < c.tapeWindow.length := by omega
      have h_take_elem : (List.take idx c.tapeWindow)[idx - 1 - i]'h_idx_sub_valid =
          c.tapeWindow[idx - 1 - i]'h_take_valid := by
        rw [List.getElem_take]
        <;> omega
      rw [h_take_elem]
      -- RHS: rel = idx - 1 - i, which is in range [0, length)
      have h_rel_nonneg : 0 ≤ (c.head - 1 - ↑i) - c.windowStart := by
        rw [h_rel_eq]
        norm_cast at *
        omega
      have h_rel_lt_len : (c.head - 1 - ↑i) - c.windowStart < ↑c.tapeWindow.length := by
        rw [h_rel_eq]
        norm_cast at *
        omega
      rw [ite_eq_left ⟨h_rel_nonneg, h_rel_lt_len⟩]
      -- RHS is now c.tapeWindow[rel.toNat]!; show rel.toNat = idx - 1 - i
      have h_rel_toNat : ((c.head - 1 - ↑i) - c.windowStart).toNat = idx - 1 - i := by
        rw [h_rel_eq]
        -- Show that ↑idx - 1 - ↑i ≥ 0 so toNat is the identity
        have h_nonneg : 0 ≤ (↑idx : ℤ) - 1 - ↑i := by
          norm_cast at *
          omega
        simp [Int.toNat_of_nonneg h_nonneg]
      -- Use h_rel_toNat to rewrite RHS index
      simp only [h_rel_toNat]
      -- For valid indices, getElem' and getElem! are equal
      simp [List.getElem?_eq_none_iff, h_take_valid]







    · -- Subcase 2b: i ≥ idx → position before window
      have h_i_ge : i ≥ idx := by omega
      rw [List.getD_eq_default (l := (List.take idx c.tapeWindow).reverse) (n := i) (d := M.blank)]
      · -- Show RHS if-condition is false: rel = idx - 1 - i < 0
        have h_rel_eq : (c.head - 1 - ↑i) - c.windowStart = (↑idx : ℤ) - 1 - ↑i := by linarith [h_idx_eq_int]
        have h_neg : ¬(0 ≤ (c.head - 1 - ↑i) - c.windowStart ∧
            ((c.head - 1 - ↑i) - c.windowStart) < ↑c.tapeWindow.length) := by
          rw [h_rel_eq]
          intro h
          have h_i_ge_int : (↑i : ℤ) ≥ (↑idx : ℤ) := by exact_mod_cast h_i_ge
          linarith [h.1]
        simp only [ite_eq_right h_neg]
      · simp [List.length_reverse, List.length_take, h_idx_le_len] at *
        omega

/-! ### Behavioral Equivalence -/

/-- setELEM preserves list length. -/
theorem setELEM_preserves_length {α} [DecidableEq α] (l : List α) (n : ℕ) (x : α) :
    (List.setELEM l n x).length = l.length := by
  induction' l with a as ih generalizing n
  · simp [List.setELEM]
  · cases n with
    | zero => simp [List.setELEM]
    | succ m =>
      dsimp [List.setELEM]
      simp [List.length_cons, ih]

/-- drop (n+1) after setELEM at position n equals drop (n+1) of original. -/
theorem drop_after_setElem {α} [DecidableEq α] (l : List α) (n : ℕ) (x : α) :
    List.drop (n + 1) (List.setELEM l n x) = List.drop (n + 1) l := by
  induction' l with a as ih generalizing n
  · simp [List.setELEM, List.drop]
  · cases n with
    | zero => simp [List.setELEM, List.drop]
    | succ m =>
      simp [List.setELEM, List.drop, Nat.succ_eq_add_one]
      exact ih m

/-- When writing at a position within the current window [windowStart, windowStart+len),
    writeAt preserves windowStart and head. -/
theorem writeAt_within_bounds {M : SimpleTM} {c : Config M} (pos : Int) (sym : Bool)
    (h_lo : 0 ≤ pos - c.windowStart) (h_hi : pos - c.windowStart < ↑c.tapeWindow.length) :
    (c.writeAt M pos sym).windowStart = c.windowStart ∧
    (c.writeAt M pos sym).head = c.head := by
  dsimp [Config.writeAt, Config.expandToInclude]
  rw [ite_eq_left ⟨h_lo, h_hi⟩]
  simp

/-- When the head is within window bounds and the TM moves right, the right tape
    stack of the stepped configuration equals the tail of the current right tape stack. -/
theorem rightStack_after_step_right {M : SimpleTM} {c : Config M}
    (h_in_bounds : c.head ≥ c.windowStart ∧ c.head ≤ c.windowStart + ↑c.tapeWindow.length)
    (h_dir_R : (M.delta c.state (Config.tapeAt M c c.head)).2.2 = HeadDir.R) :
    (rightTapeStack M c).tail = rightTapeStack M (Config.step M c) := by
  have h_head_ge_ws : c.head ≥ c.windowStart := h_in_bounds.1
  set idx := (c.head - c.windowStart).toNat with h_idx_def
  set deltaRes := M.delta c.state (Config.tapeAt M c c.head) with h_delta_def
  have h_dir_is_R : deltaRes.2.2 = HeadDir.R := by simp [h_delta_def]; exact h_dir_R
  -- After a right move, new head = old head + 1
  have h_new_head : (Config.step M c).head = c.head + 1 := by
    dsimp [Config.step]
    aesop (add simp [h_dir_is_R])
  -- windowStart is preserved (both within-bounds and extend-right cases preserve it)
  have h_ws_pres : (Config.step M c).windowStart = c.windowStart := by
    dsimp [Config.step, Config.writeAt, Config.expandToInclude]
    split_ifs <;> try { exfalso; omega }
    · rfl
    · rfl
  by_cases h_at_end : c.head = c.windowStart + ↑c.tapeWindow.length
  · -- Case 1: head at end of window → both sides are []
    have h_idx_eq_len : idx = c.tapeWindow.length := by
      rw [h_idx_def]; norm_cast; omega
    have h_lhs_nil : (rightTapeStack M c).tail = [] := by
      dsimp [rightTapeStack]
      split_ifs <;> try { exfalso; omega }
      · rfl
    -- New config: head = c.head+1, windowStart same → new rel = length+1
    have h_new_rel : (Config.step M c).head - (Config.step M c).windowStart = ↑c.tapeWindow.length + 1 := by
      rw [h_new_head, h_ws_pres]; omega
    -- Window extended by 1 to the right
    have h_new_len : (Config.step M c).tapeWindow.length = c.tapeWindow.length + 1 := by
      dsimp [Config.step, Config.writeAt, Config.expandToInclude]
      split_ifs with h_in h_left
      · exfalso; omega
      · exfalso; omega
      · have h_rel : c.head - c.windowStart = ↑c.tapeWindow.length := by omega
        rw [h_rel]
        simp [List.length_append, List.length_replicate, setELEM_preserves_length]
    -- new rel = new len → rightTapeStack = []
    have h_rhs_nil : rightTapeStack M (Config.step M c) = [] := by
      dsimp [rightTapeStack]
      rw [ite_eq_right (by rw [h_ws_pres]; omega)]
      simp [h_new_rel, h_new_len]
    rw [h_lhs_nil, h_rhs_nil]
  · -- Case 2: head within window (not at end)
    have h_within : c.head < c.windowStart + ↑c.tapeWindow.length := by omega
    have h_idx_lt_len : idx < c.tapeWindow.length := by
      rw [h_idx_def]; norm_cast; omega
    -- LHS: (drop idx ws).tail = drop (idx+1) ws
    have h_lhs : (rightTapeStack M c).tail = List.drop (idx + 1) c.tapeWindow := by
      dsimp [rightTapeStack]
      rw [ite_eq_right (by omega : ¬ c.head < c.windowStart)]
      rw [ite_eq_left h_idx_lt_len]
      have h_drop_tail : ∀ (n : ℕ) (l : List Bool),
          (List.drop n l).tail = List.drop (n + 1) l := by
        intro n
        induction n with
        | zero => intro l; cases l <;> simp [List.drop]
        | succ n ih =>
          intro l
          cases l with
          | nil => simp [List.drop]
          | cons a as => simpa [List.drop] using ih as
      exact h_drop_tail idx c.tapeWindow
    -- New config: head+1, windowStart same → new rel = idx+1
    have h_new_rel : (Config.step M c).head - (Config.step M c).windowStart = (↑idx : ℤ) + 1 := by
      rw [h_new_head, h_ws_pres]; norm_cast; omega
    -- Window unchanged in length (write within bounds)
    have h_new_len : (Config.step M c).tapeWindow.length = c.tapeWindow.length := by
      have h_ws_le : c.windowStart ≤ c.head := by omega
      have h_in : 0 ≤ c.head - c.windowStart ∧ c.head - c.windowStart < ↑c.tapeWindow.length := by
        constructor <;> omega
      simp [Config.step, Config.writeAt, Config.expandToInclude, h_ws_le, h_in, setELEM_preserves_length]
    -- New window is setELEM of old at idx
    have h_new_window : (Config.step M c).tapeWindow = List.setELEM c.tapeWindow idx deltaRes.2.1 := by
      have h_ws_le : c.windowStart ≤ c.head := by omega
      have h_in : 0 ≤ c.head - c.windowStart ∧ c.head - c.windowStart < ↑c.tapeWindow.length := by
        constructor <;> omega
      simp [Config.step, Config.writeAt, Config.expandToInclude, h_ws_le, h_in, h_idx_def, h_delta_def]
    -- RHS: drop (idx+1) (setELEM ws idx x) = drop (idx+1) ws
    have h_rhs : rightTapeStack M (Config.step M c) = List.drop (idx + 1) c.tapeWindow := by
      dsimp [rightTapeStack]
      rw [ite_eq_right (by rw [h_ws_pres]; omega : ¬ (Config.step M c).head < (Config.step M c).windowStart)]
      have h_idx_new : ((Config.step M c).head - (Config.step M c).windowStart).toNat = idx + 1 := by
        rw [h_new_rel]
        simp [Int.toNat_natCast]
      rw [h_idx_new, h_new_len]
      split_ifs with h_lt
      · rw [h_new_window, drop_after_setElem]
      · have h_drop_nil : List.drop (idx + 1) c.tapeWindow = [] := by
          apply List.drop_eq_nil_iff.mpr
          omega
        exact h_drop_nil.symm
    rw [h_lhs, h_rhs]







/-! ### Helper lemmas for simOneStep completion (left-stack / left-move arithmetic) -/

/-- Taking fewer elements than a setELEM position is unaffected by the write. -/
theorem take_setELEM_of_le {α} [DecidableEq α] (l : List α) (n idx : ℕ) (x : α)
    (h : n ≤ idx) :
    List.take n (List.setELEM l idx x) = List.take n l := by
  revert h
  induction' n with k ih generalizing l idx
  · intro _; simp [List.take]
  · intro h
    cases l with
    | nil => simp [List.setELEM, List.take]
    | cons a as =>
      cases idx with
      | zero => exfalso; omega
      | succ m =>
        have hse : List.setELEM (a :: as) (m + 1) x = a :: List.setELEM as m x := by
          simp [List.setELEM]
        rw [hse]
        have ht1 : List.take (k + 1) (a :: List.setELEM as m x) =
            a :: List.take k (List.setELEM as m x) := by simp [List.take]
        have ht2 : List.take (k + 1) (a :: as) = a :: List.take k as := by simp [List.take]
        rw [ht1, ht2]
        rw [ih as m (by omega)]

/-- Taking one past an in-range setELEM position splits off the written symbol. -/
theorem take_succ_setELEM {α} [DecidableEq α] (l : List α) (n : ℕ) (x : α)
    (h : n < l.length) :
    List.take (n + 1) (List.setELEM l n x) = List.take n l ++ [x] := by
  induction' l with a as ih generalizing n
  · exfalso; simp at h
  · cases n with
    | zero => simp [List.setELEM, List.take]
    | succ m =>
      have hm : m < as.length := by simpa using h
      have hse : List.setELEM (a :: as) (m + 1) x = a :: List.setELEM as m x := by
        simp [List.setELEM]
      rw [hse]
      have ht1 : List.take (m + 1 + 1) (a :: List.setELEM as m x) =
          a :: List.take (m + 1) (List.setELEM as m x) := by simp [List.take]
      have ht2 : List.take (m + 1) (a :: as) = a :: List.take m as := by simp [List.take]
      rw [ht1, ht2, ih m hm]
      simp [List.cons_append]

/-- A setELEM at an in-range position decomposes into take / written cell / drop. -/
theorem setELEM_eq_take_drop {α} [DecidableEq α] (l : List α) (idx : ℕ) (x : α)
    (h : idx < l.length) :
    List.setELEM l idx x = l.take idx ++ [x] ++ l.drop (idx + 1) := by
  induction' l with a as ih generalizing idx
  · exfalso; simp at h
  · cases idx with
    | zero => simp [List.setELEM, List.take, List.drop]
    | succ m =>
      have hm : m < as.length := by simpa using h
      have hse : List.setELEM (a :: as) (m + 1) x = a :: List.setELEM as m x := by
        simp [List.setELEM]
      rw [hse, ih m hm]
      simp [List.take, List.drop, List.cons_append, List.append_assoc]

/-- The top of the left tape stack (blank when empty) is the tape symbol just
    left of the head — for heads within the represented window. -/
theorem leftStack_headD_eq_tapeAt {M : SimpleTM} {c : Config M}
    (h_in_bounds : c.head ≥ c.windowStart ∧ c.head ≤ c.windowStart + ↑c.tapeWindow.length) :
    (leftTapeStack M c).headD M.blank = Config.tapeAt M c (c.head - 1) := by
  have h := leftStack_invariant h_in_bounds.1 h_in_bounds.2 0
  have hg : (leftTapeStack M c).getD 0 M.blank = (leftTapeStack M c).headD M.blank := by
    cases leftTapeStack M c <;> simp [List.headD, List.getD]
  rw [← hg, h]
  congr 1
  omega

/-- Writing at the position just past a list's end (after a one-blank right
    extension) replaces that blank. -/
theorem setELEM_append_singleton {α} [DecidableEq α] (l : List α) (b x : α) :
    List.setELEM (l ++ [b]) l.length x = l ++ [x] := by
  induction' l with a as ih
  · simp [List.setELEM]
  · simp [List.setELEM, ih]

/-- **Left-stack update under a right move**: after stepping right from a head
    within the represented window, the new left tape stack is the written symbol
    consed onto the old one (the written cell falls behind the head). -/
theorem leftStack_after_step_right {M : SimpleTM} {c : Config M}
    (h_in_bounds : c.head ≥ c.windowStart ∧ c.head ≤ c.windowStart + ↑c.tapeWindow.length)
    (h_dir_R : (M.delta c.state (Config.tapeAt M c c.head)).2.2 = HeadDir.R) :
    leftTapeStack M (Config.step M c) =
      (M.delta c.state (Config.tapeAt M c c.head)).2.1 :: leftTapeStack M c := by
  set x := (M.delta c.state (Config.tapeAt M c c.head)).2.1 with h_x_def
  set idx := (c.head - c.windowStart).toNat with h_idx_def
  have h_nonneg : 0 ≤ c.head - c.windowStart := by omega
  have h_idx_eq_int : (↑idx : ℤ) = c.head - c.windowStart := by
    simp [h_idx_def, Int.toNat_of_nonneg h_nonneg]
  have h_idx_le_len : idx ≤ c.tapeWindow.length := by
    rw [h_idx_def]; norm_cast; linarith [h_in_bounds.2]
  -- Step geometry: head advances by one, windowStart is preserved
  have h_new_head : (Config.step M c).head = c.head + 1 := by
    dsimp [Config.step]
    aesop (add simp [h_dir_R])
  have h_ws_pres : (Config.step M c).windowStart = c.windowStart := by
    dsimp [Config.step, Config.writeAt, Config.expandToInclude]
    split_ifs <;> try { exfalso; omega }
    · rfl
    · rfl
  have h_new_rel : ((Config.step M c).head - (Config.step M c).windowStart).toNat = idx + 1 := by
    have h1 : (c.head + 1) - c.windowStart = (↑(idx + 1) : ℤ) := by
      rw [h_idx_def]; norm_cast; omega
    rw [h_new_head, h_ws_pres, h1, Int.toNat_natCast]
  have h_new_gt_ws : ¬((Config.step M c).head ≤ (Config.step M c).windowStart) := by
    rw [h_new_head, h_ws_pres]; omega
  -- LHS shape: leftTapeStack of the stepped config
  have h_lhs : leftTapeStack M (Config.step M c) =
      (List.take (min (idx + 1) (Config.step M c).tapeWindow.length)
        (Config.step M c).tapeWindow).reverse := by
    dsimp only [leftTapeStack]
    rw [ite_eq_right h_new_gt_ws, h_new_rel]
  by_cases h_at_end : c.head = c.windowStart + ↑c.tapeWindow.length
  · -- At-end case: the write extends the window by one blank, then lands there
    have h_new_window : (Config.step M c).tapeWindow = c.tapeWindow ++ [x] := by
      dsimp [Config.step, Config.writeAt, Config.expandToInclude]
      split_ifs with h_in h_left
      · exfalso; omega
      · exfalso; omega
      · have h_rel : c.head - c.windowStart = ↑c.tapeWindow.length := by omega
        simp [h_rel, setELEM_append_singleton]
        rfl
    have h_idx_eq_len : idx = c.tapeWindow.length := by
      rw [h_idx_def]; norm_cast; omega
    have h_lhs_end : leftTapeStack M (Config.step M c) =
        (c.tapeWindow ++ [x]).reverse := by
      rw [h_lhs, h_new_window]
      -- Goal: (take (min (idx+1) (ws ++ [x]).length) (ws ++ [x])).reverse = (ws ++ [x]).reverse
      have h_len : (c.tapeWindow ++ [x]).length = c.tapeWindow.length + 1 := by simp
      rw [h_idx_eq_len, h_len, min_self]
      exact congrArg List.reverse
        (List.take_of_length_le (by simp : (c.tapeWindow ++ [x]).length ≤ c.tapeWindow.length + 1))
    -- RHS: case on whether the old head was at windowStart
    have h_rhs_end : x :: leftTapeStack M c = (c.tapeWindow ++ [x]).reverse := by
      dsimp only [leftTapeStack]
      by_cases h_len_zero : c.tapeWindow.length = 0
      · -- len = 0 → head = windowStart → old left stack empty; window is []
        have h_head_ws : c.head = c.windowStart := by
          rw [h_at_end]; simp [h_len_zero]
        have h_ws_nil : c.tapeWindow = [] := List.length_eq_zero_iff.mp h_len_zero
        simp [h_head_ws, h_ws_nil]
      · -- len ≥ 1 → head > windowStart; old left stack = ws.reverse
        have h_rel : c.head - c.windowStart = ↑c.tapeWindow.length := by omega
        have h_min : min (c.head - c.windowStart).toNat c.tapeWindow.length = c.tapeWindow.length := by
          rw [h_rel]; simp
        simp only [ite_eq_right (by omega : ¬(c.head ≤ c.windowStart)), h_min]
        -- Goal: x :: (take len ws).reverse = (ws ++ [x]).reverse
        have h_take_full : List.take c.tapeWindow.length c.tapeWindow = c.tapeWindow :=
          List.take_of_length_le (by simp)
        rw [h_take_full, List.reverse_append]
        simp
    rw [h_lhs_end, h_rhs_end]
  · -- In-window case: idx < len; window unchanged except the written cell
    have h_idx_lt_len : idx < c.tapeWindow.length := by omega
    have h_new_window : (Config.step M c).tapeWindow =
        List.setELEM c.tapeWindow idx x := by
      have h_ws_le : c.windowStart ≤ c.head := by omega
      have h_in : 0 ≤ c.head - c.windowStart ∧ c.head - c.windowStart < ↑c.tapeWindow.length := by
        constructor <;> omega
      simp [Config.step, Config.writeAt, Config.expandToInclude, h_ws_le, h_in, h_idx_def, h_x_def]
    have h_new_len : (Config.step M c).tapeWindow.length = c.tapeWindow.length := by
      rw [h_new_window]; exact setELEM_preserves_length _ _ _
    have h_min : min (idx + 1) (Config.step M c).tapeWindow.length = idx + 1 := by
      rw [h_new_len]; omega
    have h_lhs_in : leftTapeStack M (Config.step M c) =
        (List.take (idx + 1) (List.setELEM c.tapeWindow idx x)).reverse := by
      rw [h_lhs, h_min, h_new_window]
    have h_take_split : List.take (idx + 1) (List.setELEM c.tapeWindow idx x) =
        List.take idx c.tapeWindow ++ [x] :=
      take_succ_setELEM c.tapeWindow idx x h_idx_lt_len
    have h_lhs_final : leftTapeStack M (Config.step M c) =
        x :: (List.take idx c.tapeWindow).reverse := by
      rw [h_lhs_in, h_take_split, List.reverse_append]
      simp
    have h_rhs_in : x :: leftTapeStack M c = x :: (List.take idx c.tapeWindow).reverse := by
      dsimp only [leftTapeStack]
      by_cases h_head_ws : c.head = c.windowStart
      · -- idx = 0; take 0 = []; both sides x :: []
        have h_idx_zero : idx = 0 := by rw [h_idx_def]; norm_cast; omega
        simp [ite_eq_left (by omega : c.head ≤ c.windowStart), h_idx_zero]
      · have h_min' : min (c.head - c.windowStart).toNat c.tapeWindow.length = idx := by
          rw [← h_idx_def]; norm_cast; omega
        simp only [ite_eq_right (by contrapose! h_head_ws; omega : ¬(c.head ≤ c.windowStart)), h_min']
    rw [h_lhs_final, h_rhs_in]

/-- Tail of a drop: `(drop n l).tail = drop (n+1) l`. -/
theorem drop_tail_eq (n : ℕ) (l : List Bool) :
    (List.drop n l).tail = List.drop (n + 1) l := by
  induction n with
  | zero => cases l <;> simp [List.drop]
  | succ n ih =>
    cases l with
    | nil => simp [List.drop]
    | cons a as => simpa [List.drop] using ih as

/-- Reversing and taking the tail drops the last element: for `1 ≤ k ≤ l.length`,
    `((l.take k).reverse).tail = (l.take (k-1)).reverse`. -/
theorem take_reverse_tail {α} (l : List α) (k : ℕ)
    (h1 : 1 ≤ k) (h2 : k ≤ l.length) :
    ((l.take k).reverse).tail = (l.take (k - 1)).reverse := by
  revert h1 h2
  induction' l with a as ih generalizing k
  · intro h1 h2; have := h2; simp at this; omega
  · intro h1 h2
    simp at h2
    cases k with
    | zero => omega
    | succ m =>
      have htake : List.take (m + 1) (a :: as) = a :: List.take m as := by simp [List.take]
      rw [htake, List.reverse_cons]
      cases m with
      | zero => simp
      | succ m' =>
        have hnorm : m' + 1 + 1 - 1 = m' + 1 := by omega
        rw [hnorm]
        have htake2 : List.take (m' + 1) (a :: as) = a :: List.take m' as := by simp [List.take]
        rw [htake2, List.reverse_cons]
        -- Goal: ((as.take (m'+1)).reverse ++ [a]).tail = (as.take m').reverse ++ [a]
        have h_tail_append : ∀ (w : List α), w ≠ [] → (w ++ [a]).tail = w.tail ++ [a] := by
          intro w hw
          rcases w with _ | ⟨b, bs⟩
          · exfalso; exact hw rfl
          · rfl
        have h_ne : (List.take (m' + 1) as).reverse ≠ [] := by
          intro hcontra
          have hlen : (List.take (m' + 1) as).reverse.length = 0 := by rw [hcontra]; rfl
          simp [List.length_reverse, List.length_take] at hlen
          -- simp collapses the length equation to `as = []`, contradicting h2
          rw [hlen] at h2
          simp at h2
        rw [h_tail_append _ h_ne, ih (m' + 1) (by omega) (by omega)]
        simp

/-- Dropping from just before a setELEM position exposes the overwritten cell,
    the written symbol, and the tail beyond. -/
theorem drop_setELEM_pred {α} [DecidableEq α] (l : List α) (p : ℕ) (x : α)
    (h1 : 1 ≤ p) (h2 : p < l.length) :
    List.drop (p - 1) (List.setELEM l p x) =
      [l[p - 1]'(by omega)] ++ [x] ++ List.drop (p + 1) l := by
  revert h1 h2
  induction' l with a as ih generalizing p
  · intro h1 h2; exfalso; simpa using h2
  · intro h1 h2
    cases p with
    | zero => omega
    | succ m =>
      have hse : List.setELEM (a :: as) (m + 1) x = a :: List.setELEM as m x := by
        simp [List.setELEM]
      rw [hse]
      cases m with
      | zero =>
        -- p = 1: as is nonempty since 1 < (a :: as).length
        have h_as : as ≠ [] := by intro h; subst h; simp at h2
        rcases as with _ | ⟨b, bs⟩
        · exfalso; exact h_as rfl
        · simp [List.setELEM]
      | succ m' =>
        -- p = m'+2; from h2 : m'+1 < as.length. Bridge the dependent indices by
        -- simp-normalizing both the ih instance and the goal.
        have hm : m' + 1 < as.length := by simpa using h2
        have H := ih (m' + 1) (by omega) hm
        simp [List.drop] at H ⊢
        exact H

/-- Dropping from just before the end of `l ++ [x]` exposes the last cell of `l`
    and the appended symbol. -/
theorem drop_pred_append_singleton {α} (l : List α) (x : α) (n : ℕ)
    (h_len : l.length = n) (h1 : 1 ≤ n) :
    List.drop (n - 1) (l ++ [x]) = [l[n - 1]'(by omega)] ++ [x] := by
  revert h_len
  induction' l with a as ih generalizing n
  · intro h; exfalso; simp at h; omega
  · intro h
    cases n with
    | zero => omega
    | succ m =>
      have hm : as.length = m := by simpa using h
      cases m with
      | zero =>
        have h_as_nil : as = [] := List.length_eq_zero_iff.mp hm
        subst h_as_nil
        simp
      | succ m' =>
        -- n = m'+2; as.length = m'+1. Bridge the dependent indices by
        -- simp-normalizing both the ih instance and the goal.
        have H := ih (m' + 1) (by omega) hm
        simp [List.drop] at H ⊢
        exact H

/-- **Right-stack update under a left move**: after stepping left from a head at
    or after window start, the new right tape stack is the carried symbol (top of
    the left stack, blank if empty), then the written symbol, then the old right
    stack's tail. -/
theorem rightStack_after_step_left {M : SimpleTM} {c : Config M}
    (h_in_bounds : c.head ≥ c.windowStart ∧ c.head ≤ c.windowStart + ↑c.tapeWindow.length)
    (h_dir_L : (M.delta c.state (Config.tapeAt M c c.head)).2.2 = HeadDir.L) :
    rightTapeStack M (Config.step M c) =
      (leftTapeStack M c).head?.getD M.blank ::
      (M.delta c.state (Config.tapeAt M c c.head)).2.1 ::
      (rightTapeStack M c).tail := by
  set x := (M.delta c.state (Config.tapeAt M c c.head)).2.1 with h_x_def
  set idx := (c.head - c.windowStart).toNat with h_idx_def
  have h_nonneg : 0 ≤ c.head - c.windowStart := by omega
  have h_idx_eq_int : (↑idx : ℤ) = c.head - c.windowStart := by
    simp [h_idx_def, Int.toNat_of_nonneg h_nonneg]
  have h_idx_le_len : idx ≤ c.tapeWindow.length := by
    rw [h_idx_def]; norm_cast; linarith [h_in_bounds.2]
  -- Step geometry: head retreats by one, windowStart is preserved
  have h_new_head : (Config.step M c).head = c.head - 1 := by
    dsimp [Config.step]
    aesop (add simp [h_dir_L])
  have h_ws_pres : (Config.step M c).windowStart = c.windowStart := by
    dsimp [Config.step, Config.writeAt, Config.expandToInclude]
    split_ifs <;> try { exfalso; omega }
    · rfl
    · rfl
  -- Head bridge and new-relative-position facts live in the idx ≥ 1 branch below,
  -- where their nonnegativity side conditions hold.
  by_cases h_idx_zero : idx = 0
  · -- head = windowStart: new head is before the window → blanks prepended
    have h_head_ws : c.head = c.windowStart := by
      have h_toNat_zero : (c.head - c.windowStart).toNat = 0 := by
        rw [← h_idx_def]; exact h_idx_zero
      omega
    have h_new_lt_ws : (Config.step M c).head < (Config.step M c).windowStart := by
      rw [h_new_head, h_ws_pres]; omega
    by_cases h_len_zero : c.tapeWindow.length = 0
    · -- Empty window: right extension by one blank, then the write lands there
      have h_ws_nil : c.tapeWindow = [] := List.length_eq_zero_iff.mp h_len_zero
      have h_new_window : (Config.step M c).tapeWindow = [x] := by
        dsimp [Config.step, Config.writeAt, Config.expandToInclude]
        split_ifs with h_in h_left
        · exfalso; simp [h_ws_nil] at h_in; omega
        · exfalso; omega
        · have h_rel : c.head - c.windowStart = 0 := by omega
          simp [h_rel, h_ws_nil, h_x_def]
          rfl
      have h_lhs : rightTapeStack M (Config.step M c) = [M.blank, x] := by
        dsimp only [rightTapeStack]
        rw [ite_eq_left h_new_lt_ws]
        have h_rep : ((Config.step M c).windowStart - (Config.step M c).head).toNat = 1 := by
          rw [h_new_head, h_ws_pres]; omega
        rw [h_rep, h_new_window]
        simp [List.replicate_one]
      have h_rhs : (leftTapeStack M c).head?.getD M.blank :: x :: (rightTapeStack M c).tail =
          [M.blank, x] := by
        have h_lts_nil : leftTapeStack M c = [] := by
          dsimp only [leftTapeStack]
          rw [ite_eq_left (by omega : c.head ≤ c.windowStart)]
        have h_rts_nil : rightTapeStack M c = [] := by
          dsimp only [rightTapeStack]
          rw [ite_eq_right (by omega : ¬(c.head < c.windowStart))]
          have h_not_lt : ¬(idx < c.tapeWindow.length) := by omega
          rw [ite_eq_right h_not_lt]
        simp [h_lts_nil, h_rts_nil]
      exact h_lhs.trans h_rhs.symm
    · -- Nonempty window: in-window write at position 0
      have h_in : 0 ≤ c.head - c.windowStart ∧ c.head - c.windowStart < ↑c.tapeWindow.length := by
        constructor <;> omega
      have h_new_window : (Config.step M c).tapeWindow = List.setELEM c.tapeWindow 0 x := by
        -- head = windowStart and len ≥ 1: the write is in-window at relative 0
        have h_exp : Config.expandToInclude M c c.head = c := by
          dsimp [Config.expandToInclude]
          exact ite_eq_left ⟨by omega, by omega⟩
        have h_step_tape : (Config.step M c).tapeWindow =
            List.setELEM (Config.expandToInclude M c c.head).tapeWindow
              ((c.head - (Config.expandToInclude M c c.head).windowStart).toNat) x := rfl
        rw [h_step_tape, h_exp]
        have h_idx0 : (c.head - c.windowStart).toNat = 0 := by omega
        rw [h_idx0]
      have h_se0 : List.setELEM c.tapeWindow 0 x = x :: c.tapeWindow.tail := by
        set w := c.tapeWindow with hw
        rcases w with _ | ⟨b, bs⟩
        · exfalso; have := h_len_zero; simp at this
        · simp [List.setELEM]
      have h_lhs : rightTapeStack M (Config.step M c) = [M.blank] ++ (x :: c.tapeWindow.tail) := by
        dsimp only [rightTapeStack]
        rw [ite_eq_left h_new_lt_ws]
        have h_rep : ((Config.step M c).windowStart - (Config.step M c).head).toNat = 1 := by
          rw [h_new_head, h_ws_pres]; omega
        rw [h_rep, h_new_window, h_se0]
        simp [List.replicate_one]
      have h_rts : rightTapeStack M c = c.tapeWindow := by
        dsimp only [rightTapeStack]
        rw [ite_eq_right (by omega : ¬(c.head < c.windowStart)), ← h_idx_def]
        have h_idx_lt : idx < c.tapeWindow.length := by omega
        rw [ite_eq_left h_idx_lt]
        simp [h_idx_zero]
      have h_lts_head : (leftTapeStack M c).head?.getD M.blank = M.blank := by
        have h_lts_nil : leftTapeStack M c = [] := by
          dsimp only [leftTapeStack]
          rw [ite_eq_left (by omega : c.head ≤ c.windowStart)]
        simp [h_lts_nil]
      have h_rhs : (leftTapeStack M c).head?.getD M.blank :: x :: (rightTapeStack M c).tail =
          [M.blank] ++ (x :: c.tapeWindow.tail) := by
        rw [h_rts, h_lts_head]
        simp
      exact h_lhs.trans h_rhs.symm
  · -- idx ≥ 1: head > windowStart; new head still at or after window start
    have h_idx_ge : 1 ≤ idx := by omega
    -- Head bridge: the left stack's top is window[idx-1]
    have h_head_bridge' : (leftTapeStack M c).head?.getD M.blank =
        c.tapeWindow[idx - 1]'(by omega) := by
      have h1 : (leftTapeStack M c).head?.getD M.blank = (leftTapeStack M c).getD 0 M.blank := by
        cases leftTapeStack M c <;> simp [List.head?, Option.getD, List.getD]
      rw [h1]
      have h2 : (leftTapeStack M c).getD 0 M.blank = Config.tapeAt M c (c.head - 1) := by
        simpa using leftStack_invariant h_in_bounds.1 h_in_bounds.2 0
      rw [h2]
      dsimp only [Config.tapeAt]
      have h_rel_nonneg : 0 ≤ (c.head - 1) - c.windowStart := by omega
      have h_rel_lt_len : (c.head - 1) - c.windowStart < ↑c.tapeWindow.length := by omega
      rw [ite_eq_left ⟨h_rel_nonneg, h_rel_lt_len⟩]
      have h_rel_toNat : ((c.head - 1) - c.windowStart).toNat = idx - 1 := by
        have h_rel_int : (c.head - 1) - c.windowStart = (↑idx : ℤ) - 1 := by linarith [h_idx_eq_int]
        rw [h_rel_int]
        have h_nonneg' : 0 ≤ (↑idx : ℤ) - 1 := by
          have : (1 : ℤ) ≤ ↑idx := by exact_mod_cast h_idx_ge
          omega
        simp [Int.toNat_of_nonneg h_nonneg']
      rw [h_rel_toNat]
      simp [List.getElem?_eq_none_iff, (by omega : idx - 1 < c.tapeWindow.length)]
    -- New relative position after the left move
    have h_new_rel : ((Config.step M c).head - (Config.step M c).windowStart).toNat = idx - 1 := by
      rw [h_new_head, h_ws_pres]
      have h_rel_int : (c.head - 1) - c.windowStart = (↑idx : ℤ) - 1 := by linarith [h_idx_eq_int]
      rw [h_rel_int]
      have h_nonneg' : 0 ≤ (↑idx : ℤ) - 1 := by
        have : (1 : ℤ) ≤ ↑idx := by exact_mod_cast h_idx_ge
        omega
      simp [Int.toNat_of_nonneg h_nonneg']
    by_cases h_at_end : c.head = c.windowStart + ↑c.tapeWindow.length
    · -- At-end: window extended right, write lands on the new last cell
      have h_new_window : (Config.step M c).tapeWindow = c.tapeWindow ++ [x] := by
        dsimp [Config.step, Config.writeAt, Config.expandToInclude]
        split_ifs with h_in h_left
        · exfalso; omega
        · exfalso; omega
        · have h_rel : c.head - c.windowStart = ↑c.tapeWindow.length := by omega
          simp [h_rel, setELEM_append_singleton]
          rfl
      have h_min_lt : idx - 1 < (Config.step M c).tapeWindow.length := by
        rw [h_new_window]; simp; omega
      have h_len_eq : c.tapeWindow.length = idx := by
        have h1 : (c.head - c.windowStart) = ↑c.tapeWindow.length := by omega
        rw [h_idx_def, h1]
        simp
      have h_drop : List.drop (idx - 1) (c.tapeWindow ++ [x]) =
          [c.tapeWindow[idx - 1]'(by omega)] ++ [x] :=
        drop_pred_append_singleton c.tapeWindow x idx h_len_eq (by omega)
      have h_lhs : rightTapeStack M (Config.step M c) =
          [c.tapeWindow[idx - 1]'(by omega)] ++ [x] := by
        dsimp only [rightTapeStack]
        rw [ite_eq_right (by rw [h_ws_pres]; omega :
            ¬((Config.step M c).head < (Config.step M c).windowStart))]
        rw [h_new_rel, ite_eq_left h_min_lt, h_new_window, h_drop]
      have h_rts_nil : rightTapeStack M c = [] := by
        dsimp only [rightTapeStack]
        rw [ite_eq_right (by omega : ¬(c.head < c.windowStart)), ← h_idx_def]
        have h_not_lt : ¬(idx < c.tapeWindow.length) := by omega
        rw [ite_eq_right h_not_lt]
      have h_rhs : (leftTapeStack M c).head?.getD M.blank :: x :: (rightTapeStack M c).tail =
          [c.tapeWindow[idx - 1]'(by omega)] ++ [x] := by
        rw [h_head_bridge', h_rts_nil]
        simp
      exact h_lhs.trans h_rhs.symm
    · -- In-window: window unchanged except the written cell
      have h_idx_lt_len : idx < c.tapeWindow.length := by omega
      have h_new_window : (Config.step M c).tapeWindow = List.setELEM c.tapeWindow idx x := by
        -- in-window write at relative position idx
        have h_exp : Config.expandToInclude M c c.head = c := by
          dsimp [Config.expandToInclude]
          exact ite_eq_left ⟨by omega, by omega⟩
        have h_step_tape : (Config.step M c).tapeWindow =
            List.setELEM (Config.expandToInclude M c c.head).tapeWindow
              ((c.head - (Config.expandToInclude M c c.head).windowStart).toNat) x := rfl
        rw [h_step_tape, h_exp]
      have h_min_lt : idx - 1 < (Config.step M c).tapeWindow.length := by
        rw [h_new_window, setELEM_preserves_length]; omega
      have h_drop : List.drop (idx - 1) (List.setELEM c.tapeWindow idx x) =
          [c.tapeWindow[idx - 1]'(by omega)] ++ [x] ++ List.drop (idx + 1) c.tapeWindow :=
        drop_setELEM_pred c.tapeWindow idx x (by omega) h_idx_lt_len
      have h_lhs : rightTapeStack M (Config.step M c) =
          [c.tapeWindow[idx - 1]'(by omega)] ++ [x] ++ List.drop (idx + 1) c.tapeWindow := by
        dsimp only [rightTapeStack]
        rw [ite_eq_right (by rw [h_ws_pres]; omega :
            ¬((Config.step M c).head < (Config.step M c).windowStart))]
        rw [h_new_rel, ite_eq_left h_min_lt, h_new_window, h_drop]
      have h_tail : (rightTapeStack M c).tail = List.drop (idx + 1) c.tapeWindow := by
        dsimp only [rightTapeStack]
        rw [ite_eq_right (by omega : ¬(c.head < c.windowStart)), ← h_idx_def,
          ite_eq_left h_idx_lt_len]
        exact drop_tail_eq idx c.tapeWindow
      have h_rhs : (leftTapeStack M c).head?.getD M.blank :: x :: (rightTapeStack M c).tail =
          [c.tapeWindow[idx - 1]'(by omega)] ++ [x] ++ List.drop (idx + 1) c.tapeWindow := by
        rw [h_head_bridge', h_tail]
        simp
      exact h_lhs.trans h_rhs.symm

/-- **Left-stack update under a left move**: the left tape stack simply loses its
    top element when the head retreats (the written cell falls behind the head). -/
theorem leftStack_after_step_left {M : SimpleTM} {c : Config M}
    (h_in_bounds : c.head ≥ c.windowStart ∧ c.head ≤ c.windowStart + ↑c.tapeWindow.length)
    (h_dir_L : (M.delta c.state (Config.tapeAt M c c.head)).2.2 = HeadDir.L) :
    (leftTapeStack M c).tail = leftTapeStack M (Config.step M c) := by
  set x := (M.delta c.state (Config.tapeAt M c c.head)).2.1 with h_x_def
  set idx := (c.head - c.windowStart).toNat with h_idx_def
  have h_nonneg : 0 ≤ c.head - c.windowStart := by omega
  have h_idx_eq_int : (↑idx : ℤ) = c.head - c.windowStart := by
    simp [h_idx_def, Int.toNat_of_nonneg h_nonneg]
  have h_idx_le_len : idx ≤ c.tapeWindow.length := by
    rw [h_idx_def]; norm_cast; linarith [h_in_bounds.2]
  have h_new_head : (Config.step M c).head = c.head - 1 := by
    dsimp [Config.step]
    aesop (add simp [h_dir_L])
  have h_ws_pres : (Config.step M c).windowStart = c.windowStart := by
    dsimp [Config.step, Config.writeAt, Config.expandToInclude]
    split_ifs <;> try { exfalso; omega }
    · rfl
    · rfl
  by_cases h_head_le_ws : c.head ≤ c.windowStart
  · -- head = windowStart: after the left move the head is ws - 1 ≤ ws, so both
    -- left stacks take the empty branch
    have h_le_step : (Config.step M c).head ≤ (Config.step M c).windowStart := by
      rw [h_new_head, h_ws_pres]
      omega
    have h_lts_nil : leftTapeStack M c = [] := by
      dsimp only [leftTapeStack]
      rw [ite_eq_left h_head_le_ws]
    have h_lts_step_nil : leftTapeStack M (Config.step M c) = [] := by
      dsimp only [leftTapeStack]
      rw [ite_eq_left h_le_step]
    rw [h_lts_nil, h_lts_step_nil]
    rfl
  · -- head > windowStart: idx ≥ 1; LHS loses its top via take_reverse_tail
    have h_idx_ge : 1 ≤ idx := by
      have h_gt : c.head - c.windowStart ≥ 1 := by omega
      omega
    -- New relative position after the left move
    have h_new_rel : ((Config.step M c).head - (Config.step M c).windowStart).toNat = idx - 1 := by
      rw [h_new_head, h_ws_pres]
      have h_rel_int : (c.head - 1) - c.windowStart = (↑idx : ℤ) - 1 := by linarith [h_idx_eq_int]
      rw [h_rel_int]
      have h_nonneg' : 0 ≤ (↑idx : ℤ) - 1 := by
        have : (1 : ℤ) ≤ ↑idx := by exact_mod_cast h_idx_ge
        omega
      simp [Int.toNat_of_nonneg h_nonneg']
    have h_lhs : (leftTapeStack M c).tail = (List.take (idx - 1) c.tapeWindow).reverse := by
      dsimp only [leftTapeStack]
      rw [ite_eq_right (by omega : ¬(c.head ≤ c.windowStart))]
      have h_min : min (c.head - c.windowStart).toNat c.tapeWindow.length = idx := by
        rw [← h_idx_def]; norm_cast; omega
      rw [h_min]
      exact take_reverse_tail c.tapeWindow idx (by omega) h_idx_le_len
    have h_rhs : leftTapeStack M (Config.step M c) = (List.take (idx - 1) c.tapeWindow).reverse := by
      dsimp only [leftTapeStack]
      by_cases h_new_le : (Config.step M c).head ≤ (Config.step M c).windowStart
      · -- head' ≤ ws' forces idx = 1; take 0 = []
        have h_idx_eq_one : idx = 1 := by
          rw [h_new_head, h_ws_pres] at h_new_le
          omega
        rw [ite_eq_left h_new_le]
        simp [h_idx_eq_one]
      · -- head' > ws': window is setELEM (in-window) or extended (at-end)
        have h_win_end : c.head = c.windowStart + ↑c.tapeWindow.length →
            (Config.step M c).tapeWindow = c.tapeWindow ++ [x] := by
          intro h_at_end
          dsimp [Config.step, Config.writeAt, Config.expandToInclude]
          split_ifs with h_in h_left
          · exfalso; omega
          · exfalso; omega
          · have h_rel : c.head - c.windowStart = ↑c.tapeWindow.length := by omega
            simp [h_rel, setELEM_append_singleton]
            rfl
        have h_win_in : c.head ≠ c.windowStart + ↑c.tapeWindow.length →
            (Config.step M c).tapeWindow = List.setELEM c.tapeWindow idx x := by
          intro h_at_end
          -- in-window write at relative position idx
          have h_exp : Config.expandToInclude M c c.head = c := by
            dsimp [Config.expandToInclude]
            exact ite_eq_left ⟨by omega, by omega⟩
          have h_step_tape : (Config.step M c).tapeWindow =
              List.setELEM (Config.expandToInclude M c c.head).tapeWindow
                ((c.head - (Config.expandToInclude M c c.head).windowStart).toNat) x := rfl
          rw [h_step_tape, h_exp]
        have h_min : min ((Config.step M c).head - (Config.step M c).windowStart).toNat
            (Config.step M c).tapeWindow.length = idx - 1 := by
          rw [h_new_rel]
          by_cases h_at_end : c.head = c.windowStart + ↑c.tapeWindow.length
          · have := h_win_end h_at_end
            rw [this]; simp; omega
          · have := h_win_in h_at_end
            rw [this, setELEM_preserves_length]; omega
        rw [ite_eq_right h_new_le, h_min]
        by_cases h_at_end : c.head = c.windowStart + ↑c.tapeWindow.length
        · rw [h_win_end h_at_end]
          exact congrArg List.reverse (List.take_eq_left_iff.mpr
            (Or.inr (by omega : idx - 1 ≤ c.tapeWindow.length)))
        · rw [h_win_in h_at_end]
          exact congrArg List.reverse (take_setELEM_of_le c.tapeWindow (idx - 1) idx x (by omega))
    exact h_lhs.trans h_rhs.symm

/-! ### Disjunctive Head Invariant -/

/-- Head invariant for the simulation induction. A config satisfies `HeadInv` if either
- the head lies within the represented window (one past the right edge allowed), or
- the head sits exactly one cell before the window start — the only broken shape
  reachable under `Config.step`, produced by a left move from `head = windowStart`.

`HeadInv_step` shows the disjunction is preserved by every step, which is what
makes the `simAccepts` induction go through. -/
def HeadInv {M : SimpleTM} (c : Config M) : Prop :=
  (c.windowStart ≤ c.head ∧ c.head ≤ c.windowStart + ↑c.tapeWindow.length) ∨
  c.head = c.windowStart - 1

theorem initial_headInv (M : SimpleTM) (w : BitString) :
    HeadInv (Config.initial M w) := by
  dsimp [HeadInv, Config.initial]
  exact Or.inl ⟨by omega, by omega⟩

/-- **Expansion contract**: `expandToInclude` always places `pos` inside the new window. -/
theorem expandToInclude_includes {M : SimpleTM} {c : Config M} (pos : Int) :
    (c.expandToInclude M pos).windowStart ≤ pos ∧
    pos < (c.expandToInclude M pos).windowStart + ↑(c.expandToInclude M pos).tapeWindow.length := by
  dsimp only [Config.expandToInclude]
  split_ifs with h_in h_left
  · -- in-window: the config is unchanged
    exact ⟨by omega, by omega⟩
  · -- left extension: windowStart' = ws + rel = pos; at least one blank prepended
    dsimp only
    simp only [List.length_append, List.length_replicate]
    omega
  · -- right extension: gap = rel - len + 1 ≥ 1 blanks appended
    dsimp only
    simp only [List.length_append, List.length_replicate]
    omega

/-- **Invariant preservation**: `Config.step` maps configs satisfying `HeadInv` to configs
satisfying `HeadInv`. Right moves keep the head strictly inside; left moves either stay
inside or land exactly one cell before the (possibly extended) window start. -/
theorem HeadInv_step {M : SimpleTM} {c : Config M} (_h : HeadInv c) :
    HeadInv (Config.step M c) := by
  dsimp only [HeadInv] at *
  obtain ⟨h_lo, h_hi⟩ := expandToInclude_includes (M := M) (c := c) (pos := c.head)
  -- Route through `stepWith` so the transition triple is exposed in source syntax.
  rw [Config.step_eq_stepWith]
  generalize hm : M.delta c.state (Config.tapeAt M c c.head) = t
  rcases t with ⟨q', x, d⟩
  simp only [Config.stepWith, Config.writeAt, setELEM_preserves_length]
  cases d with
  | R =>
    dsimp only
    exact Or.inl ⟨by omega, by omega⟩
  | L =>
    dsimp only
    by_cases h_eq : c.head = (Config.expandToInclude M c c.head).windowStart
    · exact Or.inr (by omega)
    · exact Or.inl ⟨by omega, by omega⟩

/-! ### Broken-Config Geometry: head = windowStart - 1 -/

/-- **Geometry of a right step from a broken config**: the write at `head` expands the
window left by exactly one blank (so `windowStart' = head` and the written symbol lands
at index 0), and the head moves one cell right. -/
theorem step_geometry_broken_R {M : SimpleTM} {c : Config M}
    (h_broken : c.head = c.windowStart - 1)
    (h_dir_R : (M.delta c.state (Config.tapeAt M c c.head)).2.2 = HeadDir.R) :
    Config.step M c =
      { state := (M.delta c.state (Config.tapeAt M c c.head)).1
        head := c.head + 1
        tapeWindow := (M.delta c.state (Config.tapeAt M c c.head)).2.1 :: c.tapeWindow
        windowStart := c.head } := by
  rw [Config.step_eq_stepWith, h_dir_R]
  -- Expose writeAt/expandToInclude without simplifying their conditions yet.
  simp only [Config.stepWith, Config.writeAt, Config.expandToInclude]
  have h_not_in : ¬(0 ≤ c.head - c.windowStart ∧ c.head - c.windowStart < ↑c.tapeWindow.length) := by omega
  have h_left : c.head - c.windowStart < 0 := by omega
  have h_gap : (-(c.head - c.windowStart)).toNat = 1 := by omega
  have h_wsa : c.windowStart + (c.head - c.windowStart) = c.head := by omega
  -- Reduce the nested dites of expandToInclude: not in window, but left of it.
  rw [dif_neg h_not_in, dif_pos h_left]
  rw [h_gap, h_wsa]
  -- The written symbol lands at index 0 of `blank :: tw`.
  have h_rel : (c.head - c.head).toNat = 0 := by omega
  simp [List.setELEM, h_rel]

/-- **Geometry of a left step from a broken config**: same one-blank left expansion;
the head moves one cell left (landing exactly one before the new window start). -/
theorem step_geometry_broken_L {M : SimpleTM} {c : Config M}
    (h_broken : c.head = c.windowStart - 1)
    (h_dir_L : (M.delta c.state (Config.tapeAt M c c.head)).2.2 = HeadDir.L) :
    Config.step M c =
      { state := (M.delta c.state (Config.tapeAt M c c.head)).1
        head := c.head - 1
        tapeWindow := (M.delta c.state (Config.tapeAt M c c.head)).2.1 :: c.tapeWindow
        windowStart := c.head } := by
  rw [Config.step_eq_stepWith, h_dir_L]
  simp only [Config.stepWith, Config.writeAt, Config.expandToInclude]
  have h_not_in : ¬(0 ≤ c.head - c.windowStart ∧ c.head - c.windowStart < ↑c.tapeWindow.length) := by omega
  have h_left : c.head - c.windowStart < 0 := by omega
  have h_gap : (-(c.head - c.windowStart)).toNat = 1 := by omega
  have h_wsa : c.windowStart + (c.head - c.windowStart) = c.head := by omega
  rw [dif_neg h_not_in, dif_pos h_left]
  rw [h_gap, h_wsa]
  have h_rel : (c.head - c.head).toNat = 0 := by omega
  simp [List.setELEM, h_rel]

/-- Stack facts for a broken config (`head = windowStart - 1`), mirroring the
inv-full lemmas above: the right stack is `[blank] ++ window`, the left stack is empty,
and the four update equations hold with identical statements. -/
theorem rightStack_broken {M : SimpleTM} {c : Config M} (h_broken : c.head = c.windowStart - 1) :
    rightTapeStack M c = [M.blank] ++ c.tapeWindow := by
  have h1 : c.head < c.windowStart := by omega
  have h2 : (c.windowStart - c.head).toNat = 1 := by omega
  simp [rightTapeStack, h1, h2]

theorem leftStack_broken {M : SimpleTM} {c : Config M} (h_broken : c.head = c.windowStart - 1) :
    leftTapeStack M c = [] := by
  dsimp [leftTapeStack]
  simp [show c.head ≤ c.windowStart by omega]

theorem bridge_broken {M : SimpleTM} {c : Config M} (h_broken : c.head = c.windowStart - 1) :
    (rightTapeStack M c).head?.getD M.blank = Config.tapeAt M c c.head := by
  have h_sym : Config.tapeAt M c c.head = M.blank := by
    dsimp [Config.tapeAt]
    have hneg : ¬(0 ≤ c.head - c.windowStart ∧ c.head - c.windowStart < ↑c.tapeWindow.length) := by omega
    rw [if_neg hneg]
  rw [rightStack_broken h_broken, h_sym]
  simp

theorem rightStack_after_step_right_broken {M : SimpleTM} {c : Config M}
    (h_broken : c.head = c.windowStart - 1)
    (h_dir_R : (M.delta c.state (Config.tapeAt M c c.head)).2.2 = HeadDir.R) :
    (rightTapeStack M c).tail = rightTapeStack M (Config.step M c) := by
  rw [step_geometry_broken_R h_broken h_dir_R, rightStack_broken h_broken]
  have h_not_lt : ¬(c.head + 1 < c.head) := by omega
  cases c.tapeWindow with
  | nil => simp [rightTapeStack, h_not_lt]
  | cons a as => simp [rightTapeStack, h_not_lt]

theorem leftStack_after_step_right_broken {M : SimpleTM} {c : Config M}
    (h_broken : c.head = c.windowStart - 1)
    (h_dir_R : (M.delta c.state (Config.tapeAt M c c.head)).2.2 = HeadDir.R) :
    leftTapeStack M (Config.step M c) =
      (M.delta c.state (Config.tapeAt M c c.head)).2.1 :: leftTapeStack M c := by
  -- LHS: the stepped config has head+1 > windowStart = head, so the else branch
  -- applies with idx = min 1 (length) = 1; take 1 of a cons is a singleton.
  have h_lhs : leftTapeStack M (Config.step M c) =
      [(M.delta c.state (Config.tapeAt M c c.head)).2.1] := by
    rw [step_geometry_broken_R h_broken h_dir_R]
    dsimp only [leftTapeStack]
    have h_not_le : ¬(c.head + 1 ≤ c.head) := by omega
    have h_toNat : (c.head + 1 - c.head).toNat = 1 := by omega
    have h_min : min 1 ((M.delta c.state (Config.tapeAt M c c.head)).2.1 :: c.tapeWindow).length = 1 := by
      simp only [List.length_cons]
      omega
    rw [if_neg h_not_le, h_toNat, h_min]
    simp
  rw [h_lhs, leftStack_broken h_broken]

theorem rightStack_after_step_left_broken {M : SimpleTM} {c : Config M}
    (h_broken : c.head = c.windowStart - 1)
    (h_dir_L : (M.delta c.state (Config.tapeAt M c c.head)).2.2 = HeadDir.L) :
    rightTapeStack M (Config.step M c) =
      (leftTapeStack M c).head?.getD M.blank ::
      (M.delta c.state (Config.tapeAt M c c.head)).2.1 ::
      (rightTapeStack M c).tail := by
  rw [step_geometry_broken_L h_broken h_dir_L, rightStack_broken h_broken,
      leftStack_broken h_broken]
  have h_lt : c.head - 1 < c.head := by omega
  have h_toNat : (c.head - (c.head - 1)).toNat = 1 := by omega
  simp [rightTapeStack, h_lt, h_toNat]

theorem leftStack_after_step_left_broken {M : SimpleTM} {c : Config M}
    (h_broken : c.head = c.windowStart - 1)
    (h_dir_L : (M.delta c.state (Config.tapeAt M c c.head)).2.2 = HeadDir.L) :
    (leftTapeStack M c).tail = leftTapeStack M (Config.step M c) := by
  rw [step_geometry_broken_L h_broken h_dir_L, leftStack_broken h_broken]
  have h_le : c.head - 1 ≤ c.head := by omega
  simp [leftTapeStack, h_le]

/-- Helper: `decide (d = HeadDir.R) = false` forces `d = HeadDir.L`. Stated for an
    abstract `d` so unification is insensitive to whether simp normalized the
    head-position projection to `M.delta` or left it as `M.5`. -/
lemma headDir_L_of_decide_false {d : HeadDir} (h : decide (d = HeadDir.R) = false) : d = HeadDir.L := by
  cases d with
  | L => rfl
  | R =>
    have hc : decide (HeadDir.R = HeadDir.R) = true := by decide
    rw [hc] at h
    exact Bool.noConfusion h

theorem simOneStep {M : SimpleTM} {c : Config M}
    (h_not_accept : ¬ c.isAccepting M)
    (h_head_in_window : c.head ≥ c.windowStart ∧ c.head ≤ c.windowStart + ↑c.tapeWindow.length) :
    let cfg := encodeConfig M c
    let cfg' := stepAux (program M) cfg.var cfg.stk
    cfg'.l = some mainLabel ∧
    cfg'.var.1 = (Config.step M c).state ∧
    cfg'.stk 0 = rightTapeStack M (Config.step M c) ∧
    cfg'.stk 2 = leftTapeStack M (Config.step M c) := by
  -- Proof strategy: trace through the TM2 statement tree execution.
  -- 1. branch isAccepting → not accepting, so take the right branch
  -- 2. peek 0 (readAndCompute) → read top of stack 0, compute transition
  -- 3. pop 0 → remove old cell
  -- 4. push 0 (getWriteSym) → write new cell
  -- 5. branch movingRight → moveRightStep or moveLeftStep
  -- 6. Each move step ends with goto mainLabel
  -- Extract the lower bound from the invariant
  have h_head_ge_ws : c.head ≥ c.windowStart := h_head_in_window.1
  -- Unfold the let bindings in the goal
  dsimp only [encodeConfig, program, moveRightStep, moveLeftStep] at * 
  -- The state after peek is computed by readAndCompute
  have h_not_acc : ¬ decide (c.state = M.accept) := by
    dsimp [Config.isAccepting] at h_not_accept
    simp only [decide_eq_true_iff, Fin.ext_iff] at h_not_accept ⊢
    exact h_not_accept
  -- Simplify the branch on isAccepting
  simp only [stepAux.eq_1, stepAux.eq_2, stepAux.eq_3, stepAux.eq_4,
             stepAux.eq_5, stepAux.eq_6, stepAux.eq_7] at * 
  -- Unfold isAccepting in the goal and eliminate the accepting branch.
  -- h_not_acc proves ¬ decide (c.state = M.accept), so the isAccepting
  -- conditional reduces to its false branch.
  -- Unfold definitions in the goal to expose raw conditionals.
  simp [isAccepting, movingRight, getWriteSym, storeCarried, getCarriedOrBlank,
        readAndCompute] at *
  simp only [decide_eq_true_iff, Fin.ext_iff] at h_not_acc ⊢
  -- Normalize: reduce numeric comparisons in stack function conditionals
  -- and collapse ites.
  simp [Nat.zero_eq, Nat.succ_ne_zero, ite_true, ite_false,
        Bool.and_true, Bool.or_false] at *
  -- Eliminate the accepting branch using h_not_acc. After this step,
  -- the goal no longer contains `if ↑c.state = ↑M.accept then ...`,
  -- so cfg'.l is directly some mainLabel in both direction cases.
  simp [h_not_acc] at *
  -- Split on the transition direction (normalized form matches goal)
  by_cases h_dir : movingRight M (readAndCompute M (c.state, M.blank, .R, none) (rightTapeStack M c).head?) = true
  · -- movingRight = true: dir = .R
    have h_dir_R : (M.5 c.state ((rightTapeStack M c).head?.getD M.blank)).2.2 = HeadDir.R := by
      simp [movingRight, readAndCompute] at h_dir
      exact (decide_eq_true_iff).1 h_dir
    have h_dir_step :
        (M.delta c.state (Config.tapeAt M c c.head)).2.2 = HeadDir.R := by
      have h_head_sym : (rightTapeStack M c).head?.getD M.blank =
          Config.tapeAt M c c.head := by
        have h1 : (rightTapeStack M c).head?.getD M.blank =
            (rightTapeStack M c).getD 0 M.blank := by
          cases rightTapeStack M c <;> simp [List.head?, Option.getD, List.getD]
        have h2 : (rightTapeStack M c).getD 0 M.blank =
            Config.tapeAt M c c.head := by
          simpa using (rightStack_invariant h_head_ge_ws 0)
        exact h1.trans h2
      rw [← h_head_sym]
      exact h_dir_R
    simp only [h_dir_R] at *
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- l = some mainLabel (both direction branches have this label)
      split_ifs <;> rfl
    · -- var.1 = (Config.step M c).state
      dsimp [Config.step]
      have h_sym_eq : (rightTapeStack M c).head?.getD M.blank = Config.tapeAt M c c.head := by
        have h1 : (rightTapeStack M c).head?.getD M.blank = (rightTapeStack M c).getD 0 M.blank := by
          cases rightTapeStack M c with
          | nil => simp [List.head?, Option.getD, List.getD]
          | cons x xs => simp [List.head?, Option.getD, List.getD]
        have h2 : (rightTapeStack M c).getD 0 M.blank = Config.tapeAt M c c.head := by
          rw [rightStack_invariant h_head_ge_ws 0]
          simp
        rw [h1, h2]
      aesop
    · -- stk 0 = rightTapeStack M (step M c)
      simp [Function.update] at *
      exact rightStack_after_step_right h_head_in_window h_dir_step
    · -- stk 2 = leftTapeStack M (step M c)
      simp [leftTapeStack]
      have h_head_sym : (rightTapeStack M c).head?.getD M.blank = Config.tapeAt M c c.head := by
        have h1 : (rightTapeStack M c).head?.getD M.blank = (rightTapeStack M c).getD 0 M.blank := by
          cases rightTapeStack M c <;> simp [List.head?, Option.getD, List.getD]
        have h2 : (rightTapeStack M c).getD 0 M.blank = Config.tapeAt M c c.head := by
          simpa using (rightStack_invariant h_head_ge_ws 0)
        exact h1.trans h2
      have hL := leftStack_after_step_right h_head_in_window h_dir_step
      dsimp only [leftTapeStack] at hL
      rw [h_head_sym]
      exact hL.symm
  · -- movingRight = false: dir = .L
    have h_dir_false : movingRight M (readAndCompute M (c.state, M.blank, .R, none) (rightTapeStack M c).head?) = false := by
      cases hm : movingRight M (readAndCompute M (c.state, M.blank, .R, none) (rightTapeStack M c).head?) with
      | false => rfl
      | true => exact False.elim (h_dir hm)
    -- Derive the direction in UNFOLDED form so it rewrites the goal's raw `if`
    -- condition (mirrors branch 1's h_dir_R). The helper lemma keeps this proof
    -- insensitive to `M.5` vs `M.delta` normalization inside simp. Copy first:
    -- don't mutate h_dir_false, later bullets still use it.
    have h_dir_L : (M.5 c.state ((rightTapeStack M c).head?.getD M.blank)).2.2 = HeadDir.L := by
      have hf := h_dir_false
      simp [movingRight, readAndCompute] at hf
      exact headDir_L_of_decide_false hf
    -- TapeAt-form direction + head bridge, derived before `simp [h_dir_L] at *`
    -- consumes h_dir_L. Used by the stk-0 and stk-2 bullets below.
    have h_head_sym : (rightTapeStack M c).head?.getD M.blank = Config.tapeAt M c c.head := by
      have h1 : (rightTapeStack M c).head?.getD M.blank = (rightTapeStack M c).getD 0 M.blank := by
        cases rightTapeStack M c <;> simp [List.head?, Option.getD, List.getD]
      have h2 : (rightTapeStack M c).getD 0 M.blank = Config.tapeAt M c c.head := by
        simpa using (rightStack_invariant h_head_ge_ws 0)
      exact h1.trans h2
    have h_dir_L_tape : (M.delta c.state (Config.tapeAt M c c.head)).2.2 = HeadDir.L := by
      rw [← h_head_sym]
      exact h_dir_L
    -- Resolve the direction `if` in all remaining goals; this also closes the
    -- `l = some mainLabel` conjunct outright, so only three goals remain.
    simp [h_dir_L] at *
    refine ⟨?_, ?_, ?_⟩
    · -- var.1 = (Config.step M c).state  (direction-independent)
      dsimp [Config.step]
      have h_sym_eq : (rightTapeStack M c).head?.getD M.blank = Config.tapeAt M c c.head := by
        have h1 : (rightTapeStack M c).head?.getD M.blank = (rightTapeStack M c).getD 0 M.blank := by
          cases rightTapeStack M c with
          | nil => simp [List.head?, Option.getD, List.getD]
          | cons x xs => simp [List.head?, Option.getD, List.getD]
        have h2 : (rightTapeStack M c).getD 0 M.blank = Config.tapeAt M c c.head := by
          rw [rightStack_invariant h_head_ge_ws 0]
          simp
        rw [h1, h2]
      aesop
    · -- stk 0 = rightTapeStack M (step M c): carried symbol, then written symbol,
      -- then the old right-stack tail (rightStack_after_step_left).
      have hR := rightStack_after_step_left h_head_in_window h_dir_L_tape
      rw [h_head_sym]
      exact hR.symm
    · -- stk 2 = leftTapeStack M (step M c): pop-2 leaves lts.tail, which is
      -- exactly the new left stack after a left move (leftStack_after_step_left).
      simp [leftTapeStack, Function.update]
      exact leftStack_after_step_left h_head_in_window h_dir_L_tape

theorem simOneStep_broken {M : SimpleTM} {c : Config M}
    (h_not_accept : ¬ c.isAccepting M)
    (h_broken : c.head = c.windowStart - 1) :
    let cfg := encodeConfig M c
    let cfg' := stepAux (program M) cfg.var cfg.stk
    cfg'.l = some mainLabel ∧
    cfg'.var.1 = (Config.step M c).state ∧
    cfg'.stk 0 = rightTapeStack M (Config.step M c) ∧
    cfg'.stk 2 = leftTapeStack M (Config.step M c) := by
  -- Same trace as simOneStep; the head sits one cell before the window, so the
  -- stack bridge and the four update equations come from the broken variants.
  dsimp only [encodeConfig, program, moveRightStep, moveLeftStep] at *
  have h_not_acc : ¬ decide (c.state = M.accept) := by
    dsimp [Config.isAccepting] at h_not_accept
    simp only [decide_eq_true_iff, Fin.ext_iff] at h_not_accept ⊢
    exact h_not_accept
  simp only [stepAux.eq_1, stepAux.eq_2, stepAux.eq_3, stepAux.eq_4,
             stepAux.eq_5, stepAux.eq_6, stepAux.eq_7] at *
  simp [isAccepting, movingRight, getWriteSym, storeCarried, getCarriedOrBlank,
        readAndCompute] at *
  simp only [decide_eq_true_iff, Fin.ext_iff] at h_not_acc ⊢
  simp [Nat.zero_eq, Nat.succ_ne_zero, ite_true, ite_false,
        Bool.and_true, Bool.or_false] at *
  simp [h_not_acc] at *
  by_cases h_dir : movingRight M (readAndCompute M (c.state, M.blank, .R, none) (rightTapeStack M c).head?) = true
  · -- movingRight = true: dir = .R
    have h_dir_R : (M.5 c.state ((rightTapeStack M c).head?.getD M.blank)).2.2 = HeadDir.R := by
      simp [movingRight, readAndCompute] at h_dir
      exact (decide_eq_true_iff).1 h_dir
    have h_dir_step :
        (M.delta c.state (Config.tapeAt M c c.head)).2.2 = HeadDir.R := by
      rw [← bridge_broken h_broken]
      exact h_dir_R
    simp only [h_dir_R] at *
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- l = some mainLabel (both direction branches have this label)
      split_ifs <;> rfl
    · -- var.1 = (Config.step M c).state
      dsimp [Config.step]
      have h_sym_eq := bridge_broken h_broken
      aesop
    · -- stk 0 = rightTapeStack M (step M c)
      simp [Function.update] at *
      exact rightStack_after_step_right_broken h_broken h_dir_step
    · -- stk 2 = leftTapeStack M (step M c)
      simp [leftTapeStack]
      have h_head_sym := bridge_broken h_broken
      have hL := leftStack_after_step_right_broken h_broken h_dir_step
      dsimp only [leftTapeStack] at hL
      rw [h_head_sym]
      exact hL.symm
  · -- movingRight = false: dir = .L
    have h_dir_false : movingRight M (readAndCompute M (c.state, M.blank, .R, none) (rightTapeStack M c).head?) = false := by
      cases hm : movingRight M (readAndCompute M (c.state, M.blank, .R, none) (rightTapeStack M c).head?) with
      | false => rfl
      | true => exact False.elim (h_dir hm)
    have h_dir_L : (M.5 c.state ((rightTapeStack M c).head?.getD M.blank)).2.2 = HeadDir.L := by
      have hf := h_dir_false
      simp [movingRight, readAndCompute] at hf
      exact headDir_L_of_decide_false hf
    have h_head_sym := bridge_broken h_broken
    have h_dir_L_tape : (M.delta c.state (Config.tapeAt M c c.head)).2.2 = HeadDir.L := by
      rw [← h_head_sym]
      exact h_dir_L
    simp [h_dir_L] at *
    refine ⟨?_, ?_, ?_⟩
    · -- var.1 = (Config.step M c).state  (direction-independent)
      dsimp [Config.step]
      have h_sym_eq := bridge_broken h_broken
      aesop
    · -- stk 0 = rightTapeStack M (step M c): carried symbol, then written symbol,
      -- then the old right-stack tail.
      have hR := rightStack_after_step_left_broken h_broken h_dir_L_tape
      rw [h_head_sym]
      exact hR.symm
    · -- stk 2 = leftTapeStack M (step M c): pop-2 leaves lts.tail, which is
      -- exactly the new left stack after a left move.
      simp [leftTapeStack, Function.update]
      exact leftStack_after_step_left_broken h_broken h_dir_L_tape

/-- **One-step simulation, disjunctive form**: whichever disjunct of `HeadInv`
holds, the TM2 program tracks one SimpleTM step. -/
theorem simOneStep_or {M : SimpleTM} {c : Config M}
    (h_not_accept : ¬ c.isAccepting M)
    (h_inv : HeadInv c) :
    let cfg := encodeConfig M c
    let cfg' := stepAux (program M) cfg.var cfg.stk
    cfg'.l = some mainLabel ∧
    cfg'.var.1 = (Config.step M c).state ∧
    cfg'.stk 0 = rightTapeStack M (Config.step M c) ∧
    cfg'.stk 2 = leftTapeStack M (Config.step M c) := by
  rcases h_inv with h_full | h_broken
  · exact simOneStep h_not_accept ⟨h_full.1, h_full.2⟩
  · exact simOneStep_broken h_not_accept h_broken

/-! ### Run-Level Simulation -/

/-- The foldr formulation of the n-step run equals function iteration. -/
theorem foldr_step_replicate {M : SimpleTM} (c₀ : Config M) (n : ℕ) :
    List.foldr (fun _ c => Config.step M c) c₀ (List.replicate n ()) =
      (Config.step M)^[n] c₀ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, List.foldr_cons, ih, Function.iterate_succ_apply']

/-- `HeadInv` is preserved by iteration of `Config.step`. -/
theorem HeadInv_iterate {M : SimpleTM} {c : Config M} (h : HeadInv c) : ∀ n : ℕ,
    HeadInv ((Config.step M)^[n] c) := by
  intro n
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact HeadInv_step ih

/-- Disjunctive form of the stack-top bridge. -/
theorem bridge_or {M : SimpleTM} {c : Config M} (h_inv : HeadInv c) :
    (rightTapeStack M c).head?.getD M.blank = Config.tapeAt M c c.head := by
  rcases h_inv with h_full | h_broken
  · have h_head_ge_ws : c.head ≥ c.windowStart := h_full.1
    have h1 : (rightTapeStack M c).head?.getD M.blank =
        (rightTapeStack M c).getD 0 M.blank := by
      cases rightTapeStack M c <;> simp [List.head?, Option.getD, List.getD]
    have h2 : (rightTapeStack M c).getD 0 M.blank =
        Config.tapeAt M c c.head := by
      simpa using (rightStack_invariant h_head_ge_ws 0)
    exact h1.trans h2
  · exact bridge_broken h_broken

theorem rightStack_after_step_right_or {M : SimpleTM} {c : Config M} (h_inv : HeadInv c)
    (h_dir_R : (M.delta c.state (Config.tapeAt M c c.head)).2.2 = HeadDir.R) :
    (rightTapeStack M c).tail = rightTapeStack M (Config.step M c) := by
  rcases h_inv with h_full | h_broken
  · exact rightStack_after_step_right ⟨h_full.1, h_full.2⟩ h_dir_R
  · exact rightStack_after_step_right_broken h_broken h_dir_R

theorem leftStack_after_step_right_or {M : SimpleTM} {c : Config M} (h_inv : HeadInv c)
    (h_dir_R : (M.delta c.state (Config.tapeAt M c c.head)).2.2 = HeadDir.R) :
    leftTapeStack M (Config.step M c) =
      (M.delta c.state (Config.tapeAt M c c.head)).2.1 :: leftTapeStack M c := by
  rcases h_inv with h_full | h_broken
  · exact leftStack_after_step_right ⟨h_full.1, h_full.2⟩ h_dir_R
  · exact leftStack_after_step_right_broken h_broken h_dir_R

theorem rightStack_after_step_left_or {M : SimpleTM} {c : Config M} (h_inv : HeadInv c)
    (h_dir_L : (M.delta c.state (Config.tapeAt M c c.head)).2.2 = HeadDir.L) :
    rightTapeStack M (Config.step M c) =
      (leftTapeStack M c).head?.getD M.blank ::
      (M.delta c.state (Config.tapeAt M c c.head)).2.1 ::
      (rightTapeStack M c).tail := by
  rcases h_inv with h_full | h_broken
  · exact rightStack_after_step_left ⟨h_full.1, h_full.2⟩ h_dir_L
  · exact rightStack_after_step_left_broken h_broken h_dir_L

theorem leftStack_after_step_left_or {M : SimpleTM} {c : Config M} (h_inv : HeadInv c)
    (h_dir_L : (M.delta c.state (Config.tapeAt M c c.head)).2.2 = HeadDir.L) :
    (leftTapeStack M c).tail = leftTapeStack M (Config.step M c) := by
  rcases h_inv with h_full | h_broken
  · exact leftStack_after_step_left ⟨h_full.1, h_full.2⟩ h_dir_L
  · exact leftStack_after_step_left_broken h_broken h_dir_L

/-- One TM2 step from a config whose label is `mainLabel`. -/
theorem stepAux_mem {M : SimpleTM} {cfg' : Cfg Γ Λ (SimState M)}
    (hl : cfg'.l = some mainLabel) :
    stepAux (program M) cfg'.var cfg'.stk ∈ TM2.step (toFinTM2 M).m cfg' := by
  have hstep : TM2.step (toFinTM2 M).m cfg' = some (stepAux (program M) cfg'.var cfg'.stk) := by
    cases cfg' with
    | mk l' v' S' =>
      have hl' : l' = some mainLabel := by simpa using hl
      subst hl'
      rfl
  rw [hstep]
  exact Option.mem_some_self _

/-- **Acceptance step**: from a config labelled `mainLabel` whose state component
matches an accepting SimpleTM state and whose output stack is empty, one TM2 step
pushes `true` onto the output stack and halts. -/
theorem acceptStep {M : SimpleTM} {c : Config M} {cfg' : Cfg Γ Λ (SimState M)}
    (h_acc : c.isAccepting M)
    (hl : cfg'.l = some mainLabel)
    (hv1 : cfg'.var.1 = c.state)
    (hS1 : cfg'.stk 1 = []) :
    ∃ (cfg'' : Cfg Γ Λ (SimState M)),
      cfg'' ∈ TM2.step (toFinTM2 M).m cfg' ∧ cfg''.l = none ∧ cfg''.stk 1 = [true] := by
  rcases cfg' with ⟨l', v', S'⟩
  subst hl
  have hv1' : v'.1 = c.state := by simpa using hv1
  have hS1' : S' 1 = [] := by simpa using hS1
  have h_acc_prop : c.state = M.accept := by
    dsimp [Config.isAccepting] at h_acc
    simp only [decide_eq_true_iff, Fin.ext_iff] at h_acc ⊢
    exact h_acc
  have hbranch : isAccepting M v' = true := by
    simp [isAccepting, decide_eq_true_iff, hv1', h_acc_prop]
  have hcomp : stepAux (program M) v' S' =
      ⟨none, v', Function.update S' 1 (true :: S' 1)⟩ := by
    simp only [program, stepAux.eq_5]
    rw [hbranch]
    show stepAux (push 1 (fun _ => true) halt) v' S' =
        ⟨none, v', Function.update S' 1 (true :: S' 1)⟩
    rw [stepAux.eq_1, stepAux.eq_7]
  refine ⟨stepAux (program M) v' S', ?_, ?_, ?_⟩
  · show stepAux (program M) v' S' ∈ some (stepAux (program M) v' S')
    exact Option.mem_some_self _
  · rw [hcomp]
  · rw [hcomp]
    simp [Function.update, hS1']

/-! ### Step Congruence and Tracking -/

/-- In the non-accepting branch, `program`'s step depends on the internal state
only through its first component: `readAndCompute` overwrites the remaining
components before any of them is read. -/
theorem stepAux_var_indep {M : SimpleTM} (v v' : SimState M) (S : ∀ k : K, List (Γ k))
    (h : v.1 = v'.1) (h_not_acc : ¬ decide (v.1 = M.accept)) :
    stepAux (program M) v S = stepAux (program M) v' S := by
  rcases v with ⟨q, a, b, d⟩
  rcases v' with ⟨q', a', b', d'⟩
  simp at h
  subst h
  have hdec : decide (q = M.accept) = false := Bool.of_not_eq_true h_not_acc
  simp only [program, isAccepting, stepAux.eq_1, stepAux.eq_2, stepAux.eq_3,
    stepAux.eq_4, stepAux.eq_5, stepAux.eq_6, stepAux.eq_7, hdec,
    readAndCompute, getWriteSym, storeCarried, getCarriedOrBlank, movingRight,
    moveRightStep, moveLeftStep]
  -- `simp` leaves `cond false …` unreduced (cond is `implicit_reducible`);
  -- definitional equality collapses it and the erased components match.
  rfl

/-- In the non-accepting branch, `program`'s step never touches stack 1. -/
theorem stepAux_stk1_eq {M : SimpleTM} {v : SimState M} {S : ∀ k : K, List (Γ k)}
    (h_not_acc : ¬ decide (v.1 = M.accept)) :
    (stepAux (program M) v S).stk 1 = S 1 := by
  rcases v with ⟨q, a, b, d⟩
  have hdec : decide (q = M.accept) = false := Bool.of_not_eq_true h_not_acc
  -- Expose the outer branch as an explicit `cond` (definitional unfolding).
  have hL : stepAux (program M) (q, a, b, d) S =
      cond (decide (q = M.accept))
        (stepAux (push 1 (fun _ => true) halt) (q, a, b, d) S)
        (stepAux (peek 0 (readAndCompute M)
          (pop 0 (fun s _ => s)
            (push 0 (getWriteSym M)
              (branch (movingRight M) (moveRightStep M) (moveLeftStep M)))))
          (q, a, b, d) S) := rfl
  rw [hL, hdec]
  -- Collapse `cond false` definitionally.
  show (stepAux (peek 0 (readAndCompute M)
          (pop 0 (fun s _ => s)
            (push 0 (getWriteSym M)
              (branch (movingRight M) (moveRightStep M) (moveLeftStep M)))))
          (q, a, b, d) S).stk 1 = S 1
  -- Reduce peek/pop/push and expose the inner direction branch.
  simp only [stepAux.eq_1, stepAux.eq_2, stepAux.eq_3, stepAux.eq_5,
    readAndCompute, getWriteSym, movingRight]
  -- `split` doesn't recognize `bif`; convert to `ite` first.
  rw [Bool.cond_eq_ite]
  split <;> simp [moveRightStep, moveLeftStep, storeCarried, getCarriedOrBlank,
    Function.update]

/-- Full congruence: `program`'s non-accepting step respects agreement of the
internal state's first component and of all three stacks. -/
theorem stepAux_congr {M : SimpleTM} {v v' : SimState M} {S S' : ∀ k : K, List (Γ k)}
    (hv : v.1 = v'.1)
    (hS0 : S 0 = S' 0) (hS1 : S 1 = S' 1) (hS2 : S 2 = S' 2)
    (h_not_acc : ¬ decide (v.1 = M.accept)) :
    stepAux (program M) v S = stepAux (program M) v' S' := by
  have hSS : S = S' := by
    funext k
    fin_cases k <;> assumption
  subst hSS
  exact stepAux_var_indep v v' S hv h_not_acc

/-- Tracking form of `simOneStep_or`: the four-conjunct conclusion holds for any
TM2 configuration whose state component and tape stacks match the encoding of a
non-accepting SimpleTM configuration satisfying `HeadInv`. -/
theorem simOneStep_track {M : SimpleTM} (c : Config M)
    (h_not_accept : ¬ c.isAccepting M)
    (h_inv : HeadInv c)
    (cfg' : Cfg Γ Λ (SimState M))
    (hv1 : cfg'.var.1 = c.state)
    (hS0 : cfg'.stk 0 = rightTapeStack M c)
    (hS1 : cfg'.stk 1 = [])
    (hS2 : cfg'.stk 2 = leftTapeStack M c) :
    let cfg'' := stepAux (program M) cfg'.var cfg'.stk
    cfg''.l = some mainLabel ∧
    cfg''.var.1 = (Config.step M c).state ∧
    cfg''.stk 0 = rightTapeStack M (Config.step M c) ∧
    cfg''.stk 2 = leftTapeStack M (Config.step M c) := by
  dsimp only
  have h_not_acc : ¬ decide (c.state = M.accept) := by
    dsimp [Config.isAccepting] at h_not_accept
    simp only [decide_eq_true_iff, Fin.ext_iff] at h_not_accept ⊢
    exact h_not_accept
  have h_not_acc' : ¬ decide (cfg'.var.1 = M.accept) := by
    rw [hv1]
    exact h_not_acc
  have hcanon : stepAux (program M) cfg'.var cfg'.stk =
      stepAux (program M) (encodeConfig M c).var (encodeConfig M c).stk :=
    stepAux_congr hv1 hS0 hS1 hS2 h_not_acc'
  have hor := simOneStep_or h_not_accept h_inv
  dsimp only at hor
  rw [hcanon]
  exact hor


/-! ### Run-Level Simulation -/

/-- **Run-level simulation**: after `n` steps from `encodeConfig M c₀`, the TM2
simulation reaches a configuration that either has halted with `true` on the
output stack, or tracks the SimpleTM run at step `n`. -/
theorem simRun_or {M : SimpleTM} (c₀ : Config M) (h_inv0 : HeadInv c₀) : ∀ n : ℕ,
    ∃ (cfg : Cfg Γ Λ (SimState M)),
      Relation.ReflTransGen (fun a b ↦ b ∈ TM2.step (toFinTM2 M).m a)
        (encodeConfig M c₀) cfg ∧
      ((cfg.l = none ∧ cfg.stk 1 = [true]) ∨
       (cfg.l = some mainLabel ∧
        cfg.var.1 = ((Config.step M)^[n] c₀).state ∧
        cfg.stk 0 = rightTapeStack M ((Config.step M)^[n] c₀) ∧
        cfg.stk 1 = [] ∧
        cfg.stk 2 = leftTapeStack M ((Config.step M)^[n] c₀))) := by
  intro n
  induction n with
  | zero =>
    refine ⟨encodeConfig M c₀, Relation.ReflTransGen.refl, Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  | succ n ih =>
    obtain ⟨cfg_n, hchain, hdisj⟩ := ih
    rcases hdisj with hhalt | htrack
    · exact ⟨cfg_n, hchain, Or.inl hhalt⟩
    · obtain ⟨hl, hv1, hS0, hS1, hS2⟩ := htrack
      by_cases h_acc : ((Config.step M)^[n] c₀).isAccepting M
      · -- Accepting: one more TM2 step pushes `true` and halts.
        obtain ⟨cfg_h, hmem, hnone, htrue⟩ := acceptStep h_acc hl hv1 hS1
        exact ⟨cfg_h, Relation.ReflTransGen.tail hchain hmem, Or.inl ⟨hnone, htrue⟩⟩
      · -- Non-accepting: track one more step.
        have h_not_acc_dec : ¬ decide (((Config.step M)^[n] c₀).state = M.accept) := by
          have := h_acc
          dsimp [Config.isAccepting] at this
          simp only [decide_eq_true_iff, Fin.ext_iff] at this ⊢
          exact this
        have h_not_acc' : ¬ decide (cfg_n.var.1 = M.accept) := by
          rw [hv1]
          exact h_not_acc_dec
        have h_inv_n : HeadInv ((Config.step M)^[n] c₀) := HeadInv_iterate h_inv0 n
        obtain ⟨hL, hV, hS0', hS2'⟩ :=
          simOneStep_track ((Config.step M)^[n] c₀) h_acc h_inv_n cfg_n hv1 hS0 hS1 hS2
        have hS1' : (stepAux (program M) cfg_n.var cfg_n.stk).stk 1 = [] := by
          rw [stepAux_stk1_eq h_not_acc', hS1]
        refine ⟨stepAux (program M) cfg_n.var cfg_n.stk,
          Relation.ReflTransGen.tail hchain (stepAux_mem hl), Or.inr ?_⟩
        rw [Function.iterate_succ_apply']
        exact ⟨hL, hV, hS0', hS1', hS2'⟩

/-- **Acceptance preservation**: If SimpleTM M accepts input w in n steps,
    then the FinTM2 simulation halts with `true` on the output stack. -/
theorem simAccepts {M : SimpleTM} {w : BitString} {n : ℕ}
    (h_accepts : let c₀ := Config.initial M w
                 let cₙ := List.foldr (fun _ c => Config.step M c) c₀ (List.replicate n ())
                 cₙ.isAccepting M)
    : let cfg₀ := encodeConfig M (Config.initial M w)
      ∃ (cfg' : Cfg Γ Λ (SimState M)),
        Relation.ReflTransGen (fun a b ↦ b ∈ TM2.step (toFinTM2 M).m a) cfg₀ cfg' ∧
        cfg'.l = none ∧
        cfg'.stk 1 = [true] := by
  dsimp only at h_accepts ⊢
  obtain ⟨cfg, hchain, hdisj⟩ := simRun_or (Config.initial M w) (initial_headInv M w) n
  rcases hdisj with hhalt | ⟨hl, hv1, hS0, hS1, hS2⟩
  · exact ⟨cfg, hchain, hhalt.1, hhalt.2⟩
  · -- Tracking configuration at step n; the SimpleTM run is accepting there.
    have h_acc : ((Config.step M)^[n] (Config.initial M w)).isAccepting M := by
      rw [← foldr_step_replicate (Config.initial M w) n]
      exact h_accepts
    obtain ⟨cfg', hmem, hnone, htrue⟩ := acceptStep h_acc hl hv1 hS1
    exact ⟨cfg', Relation.ReflTransGen.tail hchain hmem, hnone, htrue⟩

/-- **Backward direction (run-level)**: every configuration reachable from
`encodeConfig M c₀` either halts with `true` on the output stack and the
SimpleTM run accepts at some step, or tracks the SimpleTM run at some step. -/
theorem simRun_converse {M : SimpleTM} (c₀ : Config M) (h_inv0 : HeadInv c₀) :
    ∀ {cfg : Cfg Γ Λ (SimState M)},
      Relation.ReflTransGen (fun a b ↦ b ∈ TM2.step (toFinTM2 M).m a) (encodeConfig M c₀) cfg →
      ((cfg.l = none ∧ cfg.stk 1 = [true] ∧ ∃ n, ((Config.step M)^[n] c₀).isAccepting M) ∨
       (∃ k : ℕ, cfg.l = some mainLabel ∧
         cfg.var.1 = ((Config.step M)^[k] c₀).state ∧
         cfg.stk 0 = rightTapeStack M ((Config.step M)^[k] c₀) ∧
         cfg.stk 1 = [] ∧
         cfg.stk 2 = leftTapeStack M ((Config.step M)^[k] c₀))) := by
  intro cfg hchain
  induction hchain with
  | refl => exact Or.inr ⟨0, rfl, rfl, rfl, rfl, rfl⟩
  | @tail b c hrest hstep ih =>
    rcases ih with hhalt | htrack
    · -- The predecessor configuration has already halted: no step exists from it.
      exfalso
      have hstepnone : TM2.step (toFinTM2 M).m b = none := by
        cases b with
        | mk l' v' S' =>
          have hl' : l' = none := by simpa using hhalt.1
          subst hl'
          rfl
      -- Membership in an option is definitionally equality with `some`.
      have hcontra : TM2.step (toFinTM2 M).m b = some c := hstep
      rw [hstepnone] at hcontra
      cases hcontra
    · obtain ⟨k, hl, hv1, hS0, hS1, hS2⟩ := htrack
      -- The step from `b` is the unique `stepAux` result.
      have hstep_eq : TM2.step (toFinTM2 M).m b = some (stepAux (program M) b.var b.stk) := by
        cases b with
        | mk l' v' S' =>
          have hl' : l' = some mainLabel := by simpa using hl
          subst hl'
          rfl
      rw [hstep_eq] at hstep
      have heq : stepAux (program M) b.var b.stk = c := Option.mem_some.mp hstep
      by_cases h_acc : ((Config.step M)^[k] c₀).isAccepting M
      · -- Accepting: the step pushes `true` onto the output stack and halts.
        have hbranch : isAccepting M b.var = true := by
          have hstate : ((Config.step M)^[k] c₀).state = M.accept := by
            have := h_acc
            dsimp [Config.isAccepting] at this
            simp only [decide_eq_true_iff, Fin.ext_iff] at this ⊢
            exact this
          simp [isAccepting, decide_eq_true_iff, hv1, hstate]
        have hcomp : stepAux (program M) b.var b.stk =
            ⟨none, b.var, Function.update b.stk 1 (true :: b.stk 1)⟩ := by
          simp only [program, stepAux.eq_5]
          rw [hbranch]
          show stepAux (push 1 (fun _ => true) halt) b.var b.stk =
              ⟨none, b.var, Function.update b.stk 1 (true :: b.stk 1)⟩
          rw [stepAux.eq_1, stepAux.eq_7]
        refine Or.inl ⟨?_, ?_, k, h_acc⟩
        · rw [← heq, hcomp]
        · rw [← heq, hcomp]
          simp [Function.update, hS1]
      · -- Non-accepting: track one more step.
        have h_not_acc_dec : ¬ decide (((Config.step M)^[k] c₀).state = M.accept) := by
          have := h_acc
          dsimp [Config.isAccepting] at this
          simp only [decide_eq_true_iff, Fin.ext_iff] at this ⊢
          exact this
        have h_not_acc' : ¬ decide (b.var.1 = M.accept) := by
          rw [hv1]
          exact h_not_acc_dec
        have h_inv_k : HeadInv ((Config.step M)^[k] c₀) := HeadInv_iterate h_inv0 k
        obtain ⟨hL, hV, hS0', hS2'⟩ :=
          simOneStep_track ((Config.step M)^[k] c₀) h_acc h_inv_k b hv1 hS0 hS1 hS2
        have heq' : (stepAux (program M) b.var b.stk).stk 1 = [] := by
          rw [stepAux_stk1_eq h_not_acc', hS1]
        refine Or.inr ⟨k + 1, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [← heq]
        · exact hL
        · rw [Function.iterate_succ_apply']; exact hV
        · rw [Function.iterate_succ_apply']; exact hS0'
        · exact heq'
        · rw [Function.iterate_succ_apply']; exact hS2'

/-- **Main theorem (soundness)**: The language recognized by SimpleTM M equals
    the language accepted by its FinTM2 simulation. -/
theorem simSoundness {M : SimpleTM} {w : BitString} :
    (∃ n, (List.foldr (fun _ c => Config.step M c) (Config.initial M w) (List.replicate n ())).isAccepting M)
    ↔
    ∃ (cfg' : Cfg Γ Λ (SimState M)),
      Relation.ReflTransGen (fun a b ↦ b ∈ TM2.step (toFinTM2 M).m a) (encodeConfig M (Config.initial M w)) cfg' ∧
      cfg'.l = none ∧
      cfg'.stk 1 = [true] := by
  constructor
  · -- Forward direction: lift acceptance through the run-level simulation.
    intro h
    obtain ⟨n, hn⟩ := h
    exact simAccepts hn
  · -- Backward direction: no spurious halting — chain induction.
    intro h
    obtain ⟨cfg', hchain, hnone, htrue⟩ := h
    have hdisj := simRun_converse (Config.initial M w) (initial_headInv M w) hchain
    rcases hdisj with hhalt | htrack
    · obtain ⟨n, hn⟩ := hhalt.2.2
      exact ⟨n, by rw [foldr_step_replicate]; exact hn⟩
    · obtain ⟨k, hl, -, -, -, -⟩ := htrack
      rw [hnone] at hl
      cases hl

end SimpleTMSim