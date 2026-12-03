import Mathlib.Tactic

theorem test_calc_simple (a b c : ℕ) (h1 : a = b) (h2 : b = c) : a = c := by
  exact calc
    a = b := by rw [h1]
    _ = c := by rw [h2]
