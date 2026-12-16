# PositionalCompress Discharge Audit — 2026-12-16

Protocol: `docs/lean/audit-2026-12-15.md` (refined versioning policy — station
`0.1.0` requires explicit target build, `#print axioms` closure with no
`sorryAx`, and a statement-fidelity note). Station: `positional_tracing`
(`src/positional_tracing.rs`). Lean artifact:
`lean/PositionalCompress/PositionalCompress.lean` (classic-import library).

## 1. Build results

- `lake build PositionalCompress`: **clean, exit 0** ("Build completed
  successfully"). Remaining diagnostics are cosmetic only (unused simp-arg
  warnings; Mathlib module-system import suggestions).
- The aux lemma that blocked the station at audit time
  (`compress_reconstruct_aux_lossless`, one admitted inductive case) is
  **discharged**; the main theorem `positional_compress_lossless` is a
  corollary of it at the initial state (`prev = none`).

## 2. Axiom closure sweep

- Tool: `scripts/lean-audit/axiom-sweep.py` (import method — classic import
  sees every declaration in this library; no concat method needed).
- Result: **41/41 public declarations extracted and resolved; rc=0; 0 unknown
  identifiers; 0 flagged axioms.** Every dependency lies within
  `[propext, Classical.choice, Quot.sound]`. **Zero `sorryAx`, zero
  `native_decide`.**
- Verbatim log: `~/.hermes/cache/scratch/gym-audit/axioms-PositionalCompress.log`
  (41 axiom lines; scratch is not committed — regenerate with the sweep tool).

## 3. Statement fidelity — what changed vs. the audited version

The audit (2026-12-15) recorded "PositionalCompress main theorem admits via
aux lemma" and the station's claim as *"for any sorted sequence S and any k,
`reconstruct (compress S k) = S`"*. The discharged statement differs in three
ways — all deliberate, all mirroring the Rust implementation:

1. **Sortedness dropped.** The audited version required sorted input; the
   refactor shows all three representation types (raw / delta / anchor) decode
   unconditionally inside the domain, so losslessness holds for *any* sequence.
   Sortedness is what makes delta encoding *pay off*, not what makes it correct.

2. **Explicit bounded-width domain hypotheses added.** The statement is now
   conditional where it was previously unconditional-but-admitted:
   - `h_width : ∀ s ∈ S, s < 2^63` — every value fits signed 64-bit range,
     keeping the two's-complement anchor packing `(idx << 32) | offset`
     (Rust: `EncodedElement.payload: i128`, `src/positional_tracing.rs`) in
     range;
   - `h_cost : ∀ s ∈ S, raw_cost s < COST_INF` — rules out the two pathologies
     where delta/anchor encoding is chosen but cannot be decoded when no
     nearest anchor exists (`choose_repr_ne_delta_of_none`,
     `choose_repr_ne_anchor_of_none`; sentinel `COST_INF = 2^64`).

   The domain mirrors the Rust implementation's bounded integer arithmetic:
   outside it the station's own i64/i128 casts would overflow, so the
   conditional theorem is exactly what the code guarantees — no more, no less.

3. **Conclusion is Option-wrapped**: `reconstruct (compress S k) = some S`,
   matching the implementation's total-function style (`reconstruct` returns
   `Option`; `none` signals out-of-domain input).

Net effect: generality up (no sortedness), scope honestly bounded (domain
hypotheses explicit in the statement instead of hidden behind an admit).

## 4. Elaboration hazards found and fixed (for future Lean work in this repo)

- **Combined `rfl`/`simp` on composed `Option.map` + `getD` expressions
  explodes.** A single-step reduction of `((none : Option α).map f).getD
  COST_INF` sends the elaborator into unification blowup (100% CPU, RSS
  climbing past 8 GB; manifests as "(kernel) deterministic timeout" in full
  builds). Each layer reduces fine alone. Fix: two-step helper
  `option_map_none_getD` — prove `Option.map f none = none` by `rfl`, rewrite,
  then `rfl`.
- **`injection` does not recurse into nested-pair equalities under coercion.**
  `injection hst with hd hi2 ho2` on `some ((d, i'), o) = some (((v-a).natAbs,
  i2), v-a)` binds only the first name ("too many identifiers" otherwise).
  Fix: explicit `Option.some.inj` + `congrArg Prod.fst/Prod.snd`, with `simpa`
  to reduce stuck projections.
- **Mathlib simp growth can close goals that older versions left open.** Two
  `simp at h; cases h` blocks became "No goals" errors when the simp lemma set
  grew enough to discharge the impossible hypothesis itself; the trailing
  `cases h` is now redundant and was removed.

## Evidence

- Sweep: `scripts/lean-audit/axiom-sweep.py`, targeted run on PositionalCompress
  (41 decls extracted, rc=0, resolved 41/41, flagged 0).
- Build: `lake build PositionalCompress` from `lean/`, exit 0.
- Station metadata bumped in lockstep: `src/positional_tracing.rs` →
  version `0.1.0`, `formalized: true` (per the audit's discharge clause,
  owner-approved policy).