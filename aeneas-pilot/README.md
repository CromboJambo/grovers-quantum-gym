# aeneas-pilot (vendored source)

Verification pilot for the `positional-core` extraction: Rust → Charon → LLBC →
Aeneas Lean backend, with hand-written WP specs proving the anchor/delta families
round-trip. The working tree lives at `~/tools/aeneas-pilot`; this directory
vendors the durable source. The heavy framework checkouts and build products are
not tracked here.

## Layout

| Path | What |
|---|---|
| `llbc/` | Charon 0.1.343 output for positional-core (JSON) — pipeline input to the Aeneas backend |
| `output-testunits/PositionalCore.lean` | generated Lean core (test-unit variant) |
| `output-lakefile/PositionalCoreClean.lean` | cleaned generated core used by the spec build |
| `theorems/` | hand-written specs: AbsSpec (I64.abs intrinsic contract), DeltaEncodeSpec / DeltaDecodeSpec / DeltaRoundtrip, AnchorSpec (anchor_trace / anchor_reconstruct + roundtrip) |
| `patch_abs.py` | replaces the extraction's uninterpreted `core.num.I64.abs` axiom with a definition carrying Rust debug semantics (`x ≠ MIN → ok \|x\|`, `x = MIN → fail integerOverflow`); idempotent, re-run after every re-extraction |

Not vendored: `aeneas/` (8.6G framework checkout), `charon/` (2.7G extractor),
`output/` (olean build products — regenerate below).

## Rebuild

Toolchain pinned v4.36.0 (elan; the same toolchain nanoda-check.py resolves).
From the Aeneas backend dir with the pilot oleans on LEAN_PATH:

    lake env bash -c 'LEAN_PATH="$HOME/tools/aeneas-pilot/output:$LEAN_PATH" \
      lean -o "$HOME/tools/aeneas-pilot/output/AnchorSpec.olean" \
      "$HOME/tools/aeneas-pilot/theorems/AnchorSpec.lean"'

## Audit integration

`scripts/lean-audit/nanoda-check.py` re-checks theorem closures with an
independent Rust kernel (nanoda_bin) under a hard-error axiom policy
(propext / Classical.choice / Quot.sound only). It consumes the local working
tree at `~/tools/aeneas-pilot`, not this copy. Current targets — all PASS:
delta_roundtrip (6,572 decls), abs_spec (3,388), abs_fail_spec (2,764),
anchor_roundtrip (6,631). Signature targets remain deferred.