import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open AddChar

-- Test 1: Can we show x = (x.val : ℤ) in ZMod n?
example {n : ℕ} [NeZero n] (x : ZMod n) : x = (x.val : ℤ) := by
  simp

-- Test 2: Does ZMod.val_sub exist and what does it say?
example {n : ℕ} [NeZero n] {a b : ZMod n} (h : b.val ≤ a.val) :
    (a - b).val = a.val - b.val := by
  apply ZMod.val_sub
  exact h

-- Test 3: What about val of integer coercion?
example {n : ℕ} [NeZero n] (k : ℤ) : ((k : ZMod n)).val = (k % n).toNat := by
  simp

-- Test 4: Can we show x - y = ((x.val : ℤ) - (y.val : ℤ)) in ZMod n?
example {n : ℕ} [NeZero n] (x y : ZMod n) :
    x - y = ((x.val : ℤ) - (y.val : ℤ) : ZMod n) := by
  simp
