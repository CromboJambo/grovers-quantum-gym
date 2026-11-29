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
compile. `simOneStep` is stated with a real proposition but not yet proved.
`simAccepts` and `simSoundness` depend on it.
-/

open Computability Turing List Polynomial Nat
open TM2 Stmt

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
    simp only [if_pos h_stack_ne] at *  -- left side becomes (drop idx ws).getD i blank
    by_cases h_pos_in_window : 0 ≤ rel ∧ rel < ↑c.tapeWindow.length
    · -- Position in window:
      have h_nonneg_rel : 0 ≤ rel := by omega
      simp only [if_pos h_pos_in_window] at *  -- right side becomes c.tapeWindow[rel.toNat]!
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
      simp only [if_neg h_pos_in_window]
  · -- Stack empty
    simp only [ite_eq_right h_stack_ne] at *  -- left side becomes [].getD i blank
    by_cases h_pos_in_window : 0 ≤ rel ∧ rel < ↑c.tapeWindow.length
    · -- Position in window but stack empty: impossible
      exfalso
      rw [h_rel_eq] at h_pos_in_window
      norm_cast at h_pos_in_window
      omega
    · -- Position outside window and stack empty:
      simp only [List.getD_nil, if_neg h_pos_in_window]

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
      push_neg; omega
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

/-- When the head is within window bounds and the TM moves right, the right tape
    stack of the stepped configuration equals the tail of the current right tape stack. -/
theorem rightStack_after_step_right {M : SimpleTM} {c : Config M}
    (h_in_bounds : c.head ≥ c.windowStart ∧ c.head ≤ c.windowStart + ↑c.tapeWindow.length)
    (h_dir_R : (M.delta c.state (Config.tapeAt M c c.head)).2.2 = HeadDir.R) :
    (rightTapeStack M c).tail = rightTapeStack M (Config.step M c) := by
  sorry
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
      sorry 
    · -- stk 2 = leftTapeStack M (step M c)
      simp [leftTapeStack]
      sorry 
  · -- movingRight = false: dir = .L
    have h_dir_false : movingRight M (readAndCompute M (c.state, M.blank, .R, none) (rightTapeStack M c).head?) = false := by
      cases hm : movingRight M (readAndCompute M (c.state, M.blank, .R, none) (rightTapeStack M c).head?) with
      | false => rfl
      | true => exact False.elim (h_dir hm)
    simp only [h_dir_false] at *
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
      simp [h_dir_false, Function.update, rightTapeStack]
      sorry
    · -- stk 2 = leftTapeStack M (step M c)
      simp [leftTapeStack]
      sorry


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
  -- Proof by induction on n using simOneStep as the induction step.
  sorry

/-- **Main theorem (soundness)**: The language recognized by SimpleTM M equals
    the language accepted by its FinTM2 simulation. -/
theorem simSoundness {M : SimpleTM} {w : BitString} :
    (∃ n, (List.foldr (fun _ c => Config.step M c) (Config.initial M w) (List.replicate n ())).isAccepting M)
    ↔
    ∃ (cfg' : Cfg Γ Λ (SimState M)),
      Relation.ReflTransGen (fun a b ↦ b ∈ TM2.step (toFinTM2 M).m a) (encodeConfig M (Config.initial M w)) cfg' ∧
      cfg'.l = none ∧
      cfg'.stk 1 = [true] := by
  -- Forward direction: simAccepts
  -- Backward direction: requires proving the simulation doesn't accept spuriously
  sorry

end SimpleTMSim