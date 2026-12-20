# Spec — Aeneas incremental extraction cache (hash-skip)

**Status:** draft — low-risk addition to the established aeneas route. Grounded against repo
state (`aeneas-pilot/` vendored at repo root, `scripts/lean-audit/nanoda-check.py`,
`crates/positional-core`). Orthogonal to the active WalkLedger B.2 work (`lean/WalkLedger.lean`,
`lean/walkledger-6h-probe.lean`) — do not touch those files.

Skill reference: `references/mir-lean-extraction.md` (load before touching extracted-code
theorems or versioning policy around extraction).

## Goal

Add incremental hash-skip to the Rust→Lean extraction pipeline so rebuilds skip unchanged
functions. The pipeline currently re-extracts every primitive each run; a per-function hash
cache keyed on the extracted Lean body would make rebuilds fast. This matches Claude's step 3
and `lean-leanfran`'s token-hash lockfile pattern (verified: `leanfran.lock` records each
obligation's tokens + proof state; `LEANFRAN_REQUIRE=proved` gates the build).

The cache is an **increment**, not a route change: the established route
(Charon → Aeneas → hand-written WP specs → nanoda independent re-check → 0.2.0 tier) stays
the backbone.

## Current state (pipeline as-built)

Commands (from `aeneas-pilot/README.md` + skill reference):

1. `cd crates/positional-core && RUSTUP_TOOLCHAIN=nightly-2026-11-25 charon cargo --preset=aeneas`
   → `positional_core.llbc` (JSON). The `--preset=aeneas` flag is **REQUIRED** — Aeneas
   rejects LLBC without it.
2. `aeneas/src/_build/default/main.exe <llbc> -backend lean -dest <dir>` → generated Lean.
3. `patch_abs.py` (idempotent, backs up to `.lean.orig`) replaces the uninterpreted
   `core.num.I64.abs` axiom with a definition carrying Rust debug semantics. **Must be
   re-run after every re-extraction** — the cache must not silently skip a function whose
   abs-contract changed.
4. `lake env lean output/PositionalCore.lean` → olean; `nanoda-check.py` re-checks theorem
   closures under hard-error axiom policy (`propext/Classical.choice/Quot.sound` only).

Each run re-extracts all six primitives (delta_encode/decode, anchor_trace/reconstruct,
relational_signature/signature_is_reconstructible). No incremental skip exists today.

`nanoda-check.py` consumes the working tree at `~/tools/aeneas-pilot`, **not** the
repo-root `aeneas-pilot/` vendored copy. The cache must write into
`~/tools/aeneas-pilot/output`, not the vendored directory.

## Work items → increments

| # | Increment | Depends on | Size |
|---|-----------|------------|------|
| 1 | Per-function hash cache keyed on extracted Lean body (function name → hash of generated source) | pipeline commands | 1 inc |
| 2 | Skip-unchanged logic: compare current hash against cached value; re-extract only functions whose hash changed | item 1 | 1 inc |
| 3 | `patch_abs.py` re-apply hook wired into the skip path (already idempotent; ensure the cache keys on the **post-patch** definition form, not the raw extraction) | item 2 | small |
| 4 | `nanoda-check.py` TARGETS alignment — confirm the cache doesn't disturb the axiom-clean gate; re-run `nanoda-check.py --selftest` after any patch | items 1–3 | verify |

## Risks / known traps

- **`patch_abs.py` invalidates the nanoda verdict.** Patching `PositionalCore.lean` changes
  the axiom form; the README mandates re-running `nanoda-check.py --selftest` after. The hash
  cache must key on the **definition** form (post-`patch_abs.py`), not the raw extraction, or
  it would record the axiom form and skip a function whose contract changed.
- **LLBC has no abs body.** The intrinsic-gap diagnosis (LLBC contains only abs REFERENCES,
  no body — rustc's integer abs is an intrinsic with no extractable MIR) means abs is an
  axiom, not a definition. The cache must account for this: a function whose abs-call
  changed still needs the post-patch definition, not the raw axiom.
- **Charon preset flag.** `--preset=aeneas` is required; Aeneas rejects LLBC without it.
  The cache must preserve this flag across every re-extraction.
- **Toolchain drift.** Charon is pinned to `nightly-2026-11-25` (rustc-dev/llvm-tools/rust-src).
  `rustc_private` drifts, so a hash cache keyed on rustc output must pin the toolchain or
  hashes shift across nightly bumps. Pin the toolchain in the cache's key derivation.
- **`nanoda` consumes the working tree, not the vendored copy.** The cache writes into
  `~/tools/aeneas-pilot/output`; the repo-root `aeneas-pilot/` is a vendored durable source
  copy. Don't let the cache target the vendored directory.
- **Aeneas Lean backend pins `lean4:v4.36.0`** (elan per-directory), never conflicts with the
  gym's `v4.37.0-rc2`. The cache must not assume the gym toolchain for olean builds.

## Standing constraints

- **Versioning policy alignment** (commit `09ea49a`): the `0.2.0` tier is additive over
  `0.1.0`; existing stations grandfathered unchanged. The cache must not change what a
  station's claim means — it's a rebuild-cost reduction, not a formalization-claim change.
- **nanoda hard-error axiom policy** stays as the gate: `unpermitted_axiom_hard_error: true`,
  `permitted_axioms: [propext, Classical.choice, Quot.sound]`. The cache adds
  obligation-level granularity (à la `leanfran.lock`), it does **not** replace the gate.
  `LEANFRAN_REQUIRE=proved`-style profile gating (dev warns, CI/release requires proved) is
  a future addition, not part of this increment.
- **The repo's established route stays.** Charon → Aeneas → hand-written WP specs →
  nanoda re-check. This spec is an increment to rebuild cost, not a proof-infrastructure
  or contracts-location shift.
- **Zero-sorry policy** for extracted-code theorems: the cache must not introduce a
  sorry-bearing obligation that the gate would miss.

## Handoff note

This spec is orthogonal to the active WalkLedger B.2 increments (`lean/WalkLedger.lean`
modified, `lean/walkledger-6h-probe.lean` untracked). Do not touch those files. The aeneas
pipeline lives at `~/tools/aeneas-pilot` (working tree) and is vendored at repo root
`aeneas-pilot/`. Load `references/mir-lean-extraction.md` before any extracted-code work.