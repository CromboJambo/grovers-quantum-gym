module
public import Aeneas
public import PositionalCore

open Aeneas Aeneas.Std Result ControlFlow WP positional_core

namespace DeltaProbe

/-! Probe file: validating the proof toolchain end-to-end on extracted
`positional-core` code before investing in loop-invariant machinery.
Each theorem escalates: empty branch → loop spec → full roundtrip. -/

-- Probe 1: empty input takes the `is_empty` branch, returns an empty Vec.
theorem delta_encode_empty_spec :
    delta_encode (Slice.from ([] : List Std.Usize) (Nat.zero_le _)) ⦃ e => e.val = [] ⦄ := by
  unfold delta_encode
  step with core.slice.Slice.is_empty_spec
  have hb : b = true := by simp_all
  simp only [hb, ↓reduceIte]
  simp [spec_ok]

end DeltaProbe