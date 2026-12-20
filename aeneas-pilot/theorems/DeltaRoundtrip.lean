
import Aeneas
import PositionalCore
import DeltaEncodeSpec
import DeltaDecodeSpec

open Aeneas Aeneas.Std Result ControlFlow WP positional_core

namespace DeltaRoundtrip

/-! # Roundtrip theorems for extracted `positional-core` primitives

## Status (2026-12-20): PROVED — zero sorries, axiom-clean

The roundtrip is now a two-spec composition:

1. **Encode side** — `DeltaEncodeSpec.delta_encode_spec`: prefix binds
   (`is_empty`, index 0, lift-cast, push) assembled around
   `delta_encode_loop_spec` (itself proved via `loop.spec_decr_nat`).
   Conclusion is the structural characterization of the encoded vec:
   length preserved, head = `hcast .I64 v₀`, tail = `deltaEntry`.
2. **Decode side** — `DeltaDecodeSpec.delta_decode_spec`: slice-iterator
   loop with running-sum invariant `DecInv`; consumes exactly the
   structural characterization above and concludes `r.val = values.val`.
3. **Bridge** — `e.slice.val ≡ e.val` definitionally (`Vec.val v :=
   Slice.val v.slice`), so the encode post feeds the decode precondition
   without rewriting.

## Key semantic finding

Charon extracts MIR from a **dev (debug) build**, so the extracted code has
DEBUG semantics: scalar arithmetic is overflow-CHECKED (`HSub`/`HAdd` on
IScalar return `Result`; `IScalar.sub = tryMk` bounds check). The roundtrip
is therefore conditional — the precondition below (`values < 2^62`) makes
every intermediate difference and running sum fit in i64, so no check can
fire. This is faithful Rust-debug behavior, not a translation artifact:
the same inputs would panic under `cargo test`. The 2^62 bound is also
load-bearing inside both loop proofs (`Int.bmod` is balanced modulo:
recovering `bmod x 2^64 = x` needs `x < (2^64+1)/2`). -/

/-- First roundtrip theorem: for non-empty input whose values all fit below
2^62, decoding the delta encoding recovers the original list exactly.
(Values < 2^62 ⇒ every consecutive i64 difference and every running sum in
decode stays within i64 range ⇒ no checked-arithmetic failure.) -/
theorem delta_roundtrip (values : Slice Std.Usize)
    (hne : 0 < values.length)
    (hbound : ∀ j < values.length, values.val[j]!.val < 2^62) :
    ∀ e r, delta_encode values = ok e → delta_decode e.slice = ok r →
      r.val = values.val := by
  intro e r hE hD
  -- Encode spec characterizes the produced vec `e` structurally.
  have hpost := DeltaEncodeSpec.delta_encode_spec values hne hbound
  rw [hE, WP.spec_ok] at hpost
  obtain ⟨hlen_e, h0_e, htail_e⟩ := hpost
  -- Decode spec consumes exactly that structure (e.slice.val ≡ e.val by def).
  have hspecD := DeltaDecodeSpec.delta_decode_spec e.slice values
    ⟨hlen_e, hne, h0_e, htail_e⟩ hbound
  rw [hD, WP.spec_ok] at hspecD
  exact hspecD

end DeltaRoundtrip