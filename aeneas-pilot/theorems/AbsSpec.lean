import Aeneas
import PositionalCore

open Aeneas Aeneas.Std Result ControlFlow WP positional_core

/-!
# AbsSpec — spec lemmas for the I64.abs intrinsic-contract replacement

`core.num.I64.abs` is an axiom in raw Aeneas extraction: rustc's integer abs is
an intrinsic (the LLBC carries only a reference, no MIR body). The pilot patch
(`~/tools/aeneas-pilot/patch_abs.py`) replaces it with a definition carrying
Rust-documented debug semantics. This file pins that behavior:

- `abs_fail_spec`: at i64::MIN, abs fails with `Error.integerOverflow`
  (debug builds panic — |i64::MIN| = 2^63 does not fit in i64).
- `abs_spec`: otherwise abs succeeds with |x|, in WP form for `spec_bind`
  consumption by the anchor_trace / anchor_reconstruct proofs.

Status: PROVED, zero sorries. These are the only specs the anchor family needs
beyond the delta chain; the hard-error nanoda policy previously rejected the
uninterpreted extraction axiom and now accepts this definition.
-/

namespace AbsSpec

/-- Failure characterization: at i64::MIN, abs fails with integerOverflow
(rustc debug semantics: panic on overflow — |i64::MIN| = 2^63 does not fit). -/
theorem abs_fail_spec {x : Std.I64} (h : x.val = -(2:ℤ)^63) :
    core.num.I64.abs x = Result.fail Error.integerOverflow := by
  unfold core.num.I64.abs
  exact dite_eq_left h

/-- Success characterization (WP form): for x ≠ i64::MIN, abs succeeds with |x|.
Stated for `spec_bind` consumption — the post gives the result's `.val` directly. -/
theorem abs_spec {x : Std.I64} (hne : x.val ≠ -(2:ℤ)^63) :
    core.num.I64.abs x ⦃ y => y.val = if x.val < 0 then -x.val else x.val ⦄ := by
  unfold core.num.I64.abs
  rw [dite_eq_right hne]
  refine (WP.spec_ok _).mpr ?_
  rw [IScalar.ofInt_val_eq]

end AbsSpec