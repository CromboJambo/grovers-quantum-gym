module
public import Aeneas
public import PositionalCore

open Aeneas Aeneas.Std Result ControlFlow WP positional_core

namespace HcastProbe

-- Attempt 1: rw bridge then exact
example (values : Slice Std.Usize) (x1 start : Std.Usize)
    (hbound : ∀ j < values.length, values.val[j]!.val < 2^62)
    (hx1 : x1 = (↑values)[↑start]) (hlen : ↑start < values.length) :
    (↑x1 : Nat) < 2^62 := by
  have h := hbound ↑start hlen
  rw [hx1]
  rw [List.Inhabited_getElem_eq_getElem!]
  exact h

-- Attempt 2: simpa with bridge in the simp set
example (values : Slice Std.Usize) (x1 start : Std.Usize)
    (hbound : ∀ j < values.length, values.val[j]!.val < 2^62)
    (hx1 : x1 = (↑values)[↑start]) (hlen : ↑start < values.length) :
    (↑x1 : Nat) < 2^62 := by
  simpa [hx1, List.Inhabited_getElem_eq_getElem!] using hbound ↑start hlen

-- Attempt 3: grind
example (values : Slice Std.Usize) (x1 start : Std.Usize)
    (hbound : ∀ j < values.length, values.val[j]!.val < 2^62)
    (hx1 : x1 = (↑values)[↑start]) (hlen : ↑start < values.length) :
    (↑x1 : Nat) < 2^62 := by
  grind [hbound ↑start hlen, hx1]

-- Attempt 4: normalize hx1 first, then close
example (values : Slice Std.Usize) (x1 start : Std.Usize)
    (hbound : ∀ j < values.length, values.val[j]!.val < 2^62)
    (hx1 : x1 = (↑values)[↑start]) (hlen : ↑start < values.length) :
    (↑x1 : Nat) < 2^62 := by
  have hx1' : x1 = values.val[start.val]! := by
    rw [hx1, List.Inhabited_getElem_eq_getElem!]
    simp
  rw [hx1']
  exact hbound ↑start hlen

end HcastProbe