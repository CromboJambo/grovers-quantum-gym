#!/usr/bin/env python3
"""patch_abs.py — intrinsic-contract replacement for core.num.I64.abs.

rustc's integer abs is an intrinsic: Charon's LLBC carries only a reference
(no MIR body), so Aeneas emits `axiom core.num.I64.abs : Std.I64 → Result Std.I64`.
This script replaces that axiom with a definition carrying Rust-documented debug
semantics:

    x ≠ i64::MIN  →  ok |x|          (magnitude fits i64)
    x =  i64::MIN →  fail integerOverflow  (debug builds panic: |·| overflows)

Idempotent: skips if the PILOT PATCH marker is present. Backs up the original
to PositionalCore.lean.orig on first patch. Re-extraction drops the patch —
re-run this script after every `aeneas -backend lean` regeneration.

Spec lemmas pinning the behavior: theorems/AbsSpec.lean.
"""
import shutil
import sys
from pathlib import Path

TARGET = Path.home() / "tools/aeneas-pilot/output/PositionalCore.lean"

AXIOM_BLOCK = """/-- [core::num::{i64}::abs]:
    Source: '/rustc/library/core/src/num/int_macros.rs', lines 3744:8-3744:38; this code is generated from a macro invocation at: '/rustc/library/core/src/num/mod.rs', lines 462:4-481:5
    Name pattern: [core::num::{i64}::abs]
    Visibility: public -/
@[rust_fun "core::num::{i64}::abs"]
axiom core.num.I64.abs : Std.I64 → Result Std.I64"""

REPLACEMENT = r'''/-- [core::num::{i64}::abs] — PILOT PATCH (2026-12-20): INTRINSIC CONTRACT
    REPLACEMENT. Not generated code: rustc's integer abs is an intrinsic (the
    LLBC carries only a reference, no MIR body), so Aeneas emitted
    `axiom core.num.I64.abs`. This replaces it with Rust-documented debug
    semantics: `ok |x|` for x ≠ i64::MIN; at i64::MIN the magnitude overflows
    and debug builds panic — modeled as `Result.fail Error.integerOverflow`.
    Spec lemmas: theorems/AbsSpec.lean. Re-extraction drops this patch;
    re-apply via ~/tools/aeneas-pilot/patch_abs.py. -/
@[rust_fun "core::num::{i64}::abs"]
def core.num.I64.abs (x : Std.I64) : Result Std.I64 :=
  if h : x.val = -(2:ℤ)^63 then
    Result.fail Error.integerOverflow
  else
    Result.ok
      (IScalar.ofIntCore (ty := IScalarTy.I64)
        (if x.val < 0 then -x.val else x.val)
        ⟨by
          obtain ⟨hlo, hhi⟩ := IScalar.hBounds (ty := IScalarTy.I64) x
          rw [show IScalarTy.I64.numBits = 64 from rfl] at hlo hhi ⊢
          norm_num at hlo hhi ⊢
          split <;> omega
        , by
          obtain ⟨hlo, hhi⟩ := IScalar.hBounds (ty := IScalarTy.I64) x
          rw [show IScalarTy.I64.numBits = 64 from rfl] at hlo hhi ⊢
          norm_num at hlo hhi ⊢
          split
          · omega  -- x.val < 0: -x.val < 2^63 from h (x.val ≠ -2^63) + hlo
          · omega  -- x.val ≥ 0: x.val < 2^63 = hhi
        ⟩)'''


def main():
    text = TARGET.read_text()
    if "PILOT PATCH" in text:
        print("already patched — nothing to do")
        return 0
    if AXIOM_BLOCK not in text:
        sys.exit(f"axiom block not found in {TARGET} — generated file changed? "
                 "inspect and update patch_abs.py")
    backup = TARGET.with_suffix(".lean.orig")
    if not backup.exists():
        shutil.copy2(TARGET, backup)
        print(f"backup: {backup}")
    TARGET.write_text(text.replace(AXIOM_BLOCK, REPLACEMENT))
    print(f"patched {TARGET}: axiom → definition (intrinsic contract)")
    return 0


if __name__ == "__main__":
    sys.exit(main())