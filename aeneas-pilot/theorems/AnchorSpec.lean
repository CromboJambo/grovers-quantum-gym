import Aeneas
import PositionalCore
import AbsSpec
import DeltaDecodeSpec

open Aeneas Aeneas.Std Result ControlFlow WP positional_core

namespace AnchorSpec

/-! # Anchor-family specs for extracted `positional-core` primitives

## Status (2026-12-20): PROVED — `anchor_roundtrip` complete, no sorries
(axioms: propext, Classical.choice, Quot.sound only)

Architecture mirrors the delta chain (DeltaEncodeSpec / DeltaDecodeSpec):
elementwise loop invariants + `loop.spec_decr_nat`, bottom-up:

1. **search** (`anchor_trace_loop1_loop0_spec`) — inner nearest-anchor scan.
   KEY SIMPLIFICATION: the roundtrip does NOT need argmin characterization.
   `offsets[j]` is pushed as a UNIT `(best, hcast v - hcast anchors[best])`,
   so reconstruct correctness is independent of WHICH anchor the scan picks.
   The spec's only post is in-range: `best.val < iter.end.val`. The dist value
   never reaches `offsets`; bounds hypotheses exist solely to make the checked
   sub and the abs intrinsic-contract SUCCEED (no failure path).
2. **loop1** (`anchor_trace_loop1_spec`) — per-value offsets loop. Invariant:
   length tracks range start + every entry is `(b, bv-diff)` with `b < len`.
3. **loop0** (`anchor_trace_loop0_spec`) — anchor selection. Elementwise post
   (NOT just length): loop1's checked-subtraction success needs anchor VALUE
   bounds, and those come only from loop0's output elements = values[idx].
4. **reconstruct** (`anchor_reconstruct_loop_spec`) — slice-iterator loop spec
   mirroring `delta_decode_loop_spec`: triple-state invariant (iter, result,
   current i64) + `loop.spec_decr_nat` with measure `offsets.length - i`.
   Entry characterization via `anchorEntry_snd_val` (inline-form deltaEntry_val)
   and `anchor_add_bounds` (the telescoping identity a + (v - a) = v inside
   I64 range, from the 2^63 value bound).
5. **`anchor_roundtrip`** — implication form mirroring `delta_roundtrip`:
   trace success + reconstruct success ⇒ elementwise recovery.

## Domain hypotheses (debug semantics, cf. DeltaRoundtrip header)

Charon extracts MIR from a dev build: scalar arithmetic is overflow-CHECKED.
- `hbound : values < 2^63` — hcast .I64 lands positive, consecutive differences
  fit i64 (strictly: v - a ∈ (-2^63, 2^63) so the abs contract never sees MIN),
  and reconstruct's checked add + Usize hcast-back are exact.
- `hmul : values.length < 2^32` — the anchor-index product `i * n` (i <
  actual_anchors ≤ n) must fit 64 bits for the checked usize mul to succeed;
  Rust debug would panic on the same overflow. Sufficient: n² < 2^64.
- `hk : 0 < num_anchors` — actual_anchors = min(k, n) ≥ 1 ⇒ anchors nonempty
  ⇒ every scan result is in range (the zero-anchor panic edge case is excluded;
  crate docs preserve it as intentional behavior).
-/

/-- The offset entry `anchor_trace_loop1.body` pushes for value j with chosen
anchor index b — bv-level, mirroring `DeltaEncodeSpec.deltaEntry`. -/
def anchorOffsetEntry (values : Slice Std.Usize)
    (anchors : alloc.vec.Vec Std.Usize) (j : Nat) (b : Std.Usize) :
    Std.Usize × Std.I64 :=
  (b, ⟨(UScalar.hcast .I64 values.val[j]!).bv - (UScalar.hcast .I64 anchors.val[b.val]!).bv⟩)

-- ============================================================================
-- Layer 1: inner nearest-anchor search
-- ============================================================================

/-- Search-loop invariant: range well-formed + END PINNED to the initial value
(hBody quantifies over all inv-satisfying states; the done-case post mentions
the outer iter's end, so only a pinned invariant discharges it — cf.
DeltaEncodeSpec.EncInv) + current best in range. The dist component is
unconstrained — it never reaches the output. -/
def SearchInv (end0 : Nat)
    (st : core.ops.range.Range Std.Usize × Std.Usize × Std.I64) : Prop :=
  st.1.start.val ≤ st.1.end.val ∧
  st.1.end.val = end0 ∧
  st.2.1.val < st.1.end.val

/-- Bounded-difference side conditions for checked I64 subtraction of two
hcast'd usize values below 2^63 (2^63 version of DeltaEncodeSpec's, whose
2^62 bound served difference-of-values; here operands are value+anchor and
the strict range v - a ∈ (-2^63, 2^63) also feeds the abs ≠ MIN side). -/
lemma hcast_i64_sub_bounds_63 (x1 x4 : Std.Usize)
    (hb1 : (↑x1 : Nat) < 2^63) (hb4 : (↑x4 : Nat) < 2^63) :
    IScalar.min IScalarTy.I64 ≤ ↑(UScalar.hcast IScalarTy.I64 x1) - ↑(UScalar.hcast IScalarTy.I64 x4) ∧
    ↑(UScalar.hcast IScalarTy.I64 x1) - ↑(UScalar.hcast IScalarTy.I64 x4) ≤ IScalar.max IScalarTy.I64 := by
  constructor
  · simp only [IScalar.min, UScalar.hcast_val_eq,
      show IScalarTy.I64.numBits = 64 from rfl, Int.bmod]
    omega
  · simp only [IScalar.max, UScalar.hcast_val_eq,
      show IScalarTy.I64.numBits = 64 from rfl, Int.bmod]
    omega

/-- bmod-recovery for hcast'd usize operands below 2^63: the cast lands
positive and exact. Stated TOP-LEVEL on purpose — omega inside the heavy
loop proof context (big Post-spec hypotheses) hits kernel deep recursion;
a clean context compiles it fine (cf. DeltaEncodeSpec's sub-bounds lemma). -/
lemma hcast_i64_val_recover (x : Std.Usize) (hx : (↑x : Nat) < 2^63) :
    (↑(UScalar.hcast IScalarTy.I64 x) : Int) = ↑x := by
  rw [UScalar.hcast_val_eq, show IScalarTy.I64.numBits = 64 from rfl]
  simp only [Int.bmod]
  omega

set_option maxRecDepth 20000 in
theorem anchor_trace_loop1_loop0_spec
    (anchors : alloc.vec.Vec Std.Usize)
    (v : Std.Usize) (hv : v.val < 2^63)
    (hba : ∀ j < anchors.val.length, anchors.val[j]!.val < 2^63)
    (iter : core.ops.range.Range Std.Usize)
    (hse : iter.start.val ≤ iter.end.val)
    (hend : iter.end.val = anchors.val.length)
    (best0 : Std.Usize) (dist0 : Std.I64)
    (hbest0 : best0.val < iter.end.val) :
    anchor_trace_loop1_loop0 iter anchors v best0 dist0
    ⦃ best => best.val < iter.end.val ⦄ := by
  unfold anchor_trace_loop1_loop0
  apply loop.spec_decr_nat
    (fun st => st.1.end.val - st.1.start.val)
    (SearchInv iter.end.val)
    _ _ _ ?hBody ?hInv
  case hBody =>
    rintro ⟨it, bestc, distc⟩ hinV
    obtain ⟨hse_i, hend_i, hbest_i⟩ := hinV
    have hend_outer : it.end.val = iter.end.val := hend_i
    unfold anchor_trace_loop1_loop0.body
    by_cases hlt : it.start.val < it.end.val
    · -- some case: yields i = it.start, advances start by 1
      apply WP.spec_bind
        (core.iter.range.IteratorRange.next_UScalar_some_spec
          (by intro x; rfl) (by intros; rfl) it hlt)
      rintro ⟨o, it1⟩ ⟨ho, hnext, hend'⟩
      subst ho
      -- peel the pure lift binds (both hcasts go at once)
      simp only [lift, bind_ok]
      -- Vec.index via instance: bridge to index_usize in a clean side-goal
      -- (rw can't see through the surrounding let-match; spec_bind's
      -- unification iota-reduces it — cf. DeltaEncodeSpec)
      have hidx : it.start.val < anchors.val.length := by
        rw [← hend, ← hend_outer]; exact hlt
      have hidx2 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          anchors it.start ⦃ x => x = anchors.val[it.start.val] ⦄ := by
        rw [alloc.vec.Vec.index_slice_index]
        exact alloc.vec.Vec.index_usize_spec anchors it.start hidx
      apply WP.spec_bind hidx2
      rintro i2 hi2
      -- checked I64 subtraction: both operands < 2^63
      have hb4 : (↑i2 : Nat) < 2^63 := by
        rw [hi2, List.Inhabited_getElem_eq_getElem! _ _ hidx]
        exact hba ↑it.start hidx
      obtain ⟨hmin, hmax⟩ := hcast_i64_sub_bounds_63 v i2 hv hb4
      apply WP.spec_bind (IScalar.sub_bv_spec hmin hmax)
      rintro i4 ⟨hi4val, -⟩
      -- the abs intrinsic-contract succeeds: difference is strictly > -2^63.
      -- Val-recovery via top-level lemmas (clean context — see lemma note);
      -- heavy hypotheses cleared before the final omega.
      have e1 := hcast_i64_val_recover v hv
      have e2 := hcast_i64_val_recover i2 hb4
      have hne : i4.val ≠ -(2:ℤ)^63 := by
        rw [hi4val, e1, e2]
        clear hidx2 hmin hmax hi2
        omega
      apply WP.spec_bind (AbsSpec.abs_spec hne)
      rintro dist hdist
      -- the `if dist < best_dist` update: either branch keeps best in range
      by_cases hcond : dist < distc
      · simp [hcond]
        have he : it1.end.val = it.end.val := by rw [hend']
        refine ⟨?_, ?_⟩
        · dsimp [SearchInv]
          refine ⟨?_, ?_, ?_⟩
          · calc it1.start.val = it.start.val + 1 := by exact_mod_cast hnext
              _ ≤ it.end.val := Nat.succ_le_of_lt hlt
              _ = it1.end.val := by rw [hend']
          · calc it1.end.val = it.end.val := by rw [hend']
              _ = iter.end.val := hend_outer
          · -- best' = yielded it.start < end'
            have hb : it.start.val < it1.end.val := by rw [hend']; exact hlt
            exact hb
        · -- measure: end - start' = end - (start+1) < end - start
          have hn : it1.start.val = it.start.val + 1 := by exact_mod_cast hnext
          omega
      · simp [hcond]
        have he : it1.end.val = it.end.val := by rw [hend']
        refine ⟨?_, ?_⟩
        · dsimp [SearchInv]
          refine ⟨?_, ?_, ?_⟩
          · calc it1.start.val = it.start.val + 1 := by exact_mod_cast hnext
              _ ≤ it.end.val := Nat.succ_le_of_lt hlt
              _ = it1.end.val := by rw [hend']
          · calc it1.end.val = it.end.val := by rw [hend']
              _ = iter.end.val := hend_outer
          · -- best' = bestc < end' (invariant + end chain)
            have hb : bestc.val < it.end.val := hbest_i
            calc bestc.val < it.end.val := hb
              _ = it1.end.val := by rw [hend']
        · have hn : it1.start.val = it.start.val + 1 := by exact_mod_cast hnext
          omega
    · -- none case: start ≥ end; `done bestc` satisfies the post
      apply WP.spec_bind
        (core.iter.range.IteratorRange.next_UScalar_none_spec
          (by intros; rfl) it (by omega))
      rintro ⟨o, it1⟩ ⟨ho, hrange'⟩
      subst ho
      simp
      have hb : bestc.val < it.end.val := hbest_i
      rw [hend_outer] at hb
      exact hb
  case hInv =>
    dsimp [SearchInv]
    exact ⟨hse, rfl, hbest0⟩

-- ============================================================================
-- Layer 2: per-value offsets loop
-- ============================================================================

/-- Offsets-loop invariant: length tracks range start; every accumulated entry
is a unit `(b, bv-diff)` with b in anchor range. The witness b is existentially
quantified — the scan's choice is irrelevant downstream. -/
def OffsetsInv (values : Slice Std.Usize) (anchors : alloc.vec.Vec Std.Usize)
    (st : core.ops.range.Range Std.Usize ×
      alloc.vec.Vec (Std.Usize × Std.I64)) : Prop :=
  st.1.start.val ≤ st.1.end.val ∧
  st.1.end.val = values.length ∧
  st.2.val.length = st.1.start.val ∧
  ∀ j, j < st.1.start.val →
    ∃ b : Std.Usize, b.val < anchors.val.length ∧
      st.2.val[j]! = anchorOffsetEntry values anchors j b

theorem anchor_trace_loop1_spec
    (values : Slice Std.Usize)
    (anchors : alloc.vec.Vec Std.Usize)
    (hlen_a : 0 < anchors.val.length)
    (hbound : ∀ j < values.length, values.val[j]!.val < 2^63)
    (hba : ∀ j < anchors.val.length, anchors.val[j]!.val < 2^63)
    (offsets₀ : alloc.vec.Vec (Std.Usize × Std.I64))
    (hempty₀ : offsets₀.val = []) :
    anchor_trace_loop1 { start := 0#usize, «end» := Slice.len values }
      values anchors offsets₀
    ⦃ offsets =>
      offsets.val.length = values.length ∧
      ∀ j < values.length, ∃ b : Std.Usize,
        b.val < anchors.val.length ∧
        offsets.val[j]! = anchorOffsetEntry values anchors j b ⦄ := by
  unfold anchor_trace_loop1
  apply loop.spec_decr_nat
    (fun st => st.1.end.val - st.1.start.val)
    (OffsetsInv values anchors)
    _ _ _ ?hBody ?hInv
  case hBody =>
    rintro ⟨it, offs⟩ hinV
    obtain ⟨hse_i, hend_i, hlen_i, helem_i⟩ := hinV
    have hend_i' : it.end.val = values.length := hend_i
    have hlen_i' : offs.val.length = it.start.val := hlen_i
    have hse_i' : it.start.val ≤ it.end.val := hse_i
    unfold anchor_trace_loop1.body
    by_cases hlt : it.start.val < it.end.val
    · -- some case: yields idx = it.start, advances start by 1
      apply WP.spec_bind
        (core.iter.range.IteratorRange.next_UScalar_some_spec
          (by intro x; rfl) (by intros; rfl) it hlt)
      rintro ⟨o, it1⟩ ⟨ho, hnext, hend'⟩
      subst ho
      -- v = values[it.start] (checked getElem form; bridge below)
      have hpos : it.start.val < values.length := by omega
      apply WP.spec_bind (Slice.index_usize_spec values it.start hpos)
      rintro v hv
      -- inner search over {0 .. Vec.len anchors} (pure let is zeta-transparent)
      have hlen_bridge : (alloc.vec.Vec.len anchors).val = anchors.val.length :=
        alloc.vec.Vec.len_val anchors
      have hvb : v.val < 2^63 := by
        rw [hv, List.Inhabited_getElem_eq_getElem! _ _ hpos]
        exact hbound ↑it.start hpos
      apply WP.spec_bind
        (anchor_trace_loop1_loop0_spec anchors v hvb hba
          { start := 0#usize, «end» := alloc.vec.Vec.len anchors }
          (Nat.zero_le _) hlen_bridge
          (0#usize) core.num.I64.MAX
          (by rw [hlen_bridge]; exact hlen_a))
      rintro best hbest
      have hbestlen : best.val < anchors.val.length := by
        rw [← hlen_bridge]
        exact hbest
      -- peel the pure lift binds (both hcasts go at once)
      simp only [lift, bind_ok]
      -- Vec.index via instance: bridge in a clean side-goal (Layer 1 pattern)
      have hi2spec : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          anchors best ⦃ x => x = anchors.val[best.val] ⦄ := by
        rw [alloc.vec.Vec.index_slice_index]
        exact alloc.vec.Vec.index_usize_spec anchors best hbestlen
      apply WP.spec_bind hi2spec
      rintro i2 hi2
      -- checked I64 subtraction: both operands < 2^63
      have hb4 : (↑i2 : Nat) < 2^63 := by
        rw [hi2, List.Inhabited_getElem_eq_getElem! _ _ hbestlen]
        exact hba ↑best hbestlen
      obtain ⟨hmin, hmax⟩ := hcast_i64_sub_bounds_63 v i2 hvb hb4
      apply WP.spec_bind (IScalar.sub_bv_spec hmin hmax)
      rintro i4 ⟨hi4val, hi4bv⟩
      -- push the unit entry onto the accumulator
      have hpush : offs.val.length < Usize.max := by
        calc offs.val.length = it.start.val := hlen_i'
          _ < values.length := by omega
          _ ≤ Usize.max := Slice.length_ineq values
      apply WP.spec_bind (alloc.vec.Vec.push_spec offs (best, i4) hpush)
      rintro offsets1 hoffs1
      have he : it1.end.val = it.end.val := by rw [hend']
      have hn : it1.start.val = it.start.val + 1 := by exact_mod_cast hnext
      simp only [WP.spec_ok]
      refine ⟨?_, by omega⟩
      dsimp [OffsetsInv]
      refine ⟨?_, ?_, ?_, ?_⟩
      · -- start' ≤ end'
        calc it1.start.val = it.start.val + 1 := by exact_mod_cast hnext
          _ ≤ it.end.val := Nat.succ_le_of_lt hlt
          _ = it1.end.val := by rw [hend']
      · -- end' pinned to values.length
        calc it1.end.val = it.end.val := by rw [hend']
          _ = values.length := hend_i'
      · -- length' = start': the push appended exactly one entry
        calc offsets1.val.length = offs.val.length + 1 := by rw [hoffs1]; simp
          _ = it.start.val + 1 := by rw [hlen_i']
          _ = it1.start.val := by omega
      · -- elementwise: new entry at j = start, invariant below
        intro j hj1
        by_cases hjs : j = it.start.val
        · subst hjs
          refine ⟨best, hbestlen, ?_⟩
          have hlen' : offs.val.length = it.start.val := hlen_i'
          simp_all [anchorOffsetEntry]
          -- residual closes via i4's bv equation (simp_all already bridged
          -- the checked-getElem forms of hv/hi2)
          rw [show i4 = ⟨i4.bv⟩ from rfl]
          simp only [hi4bv]
        · -- j < start: unchanged from the invariant
          have hjl : j < it.start.val := by omega
          obtain ⟨b, hb, hb_eq⟩ := helem_i j hjl
          refine ⟨b, hb, ?_⟩
          simp_all
    · -- none case: start ≥ end; pinned end forces start = values.length
      apply WP.spec_bind
        (core.iter.range.IteratorRange.next_UScalar_none_spec
          (by intros; rfl) it (by omega))
      rintro ⟨o, it1⟩ ⟨ho, hrange'⟩
      subst ho
      simp
      have hseq : it.start.val = values.length := by omega
      refine ⟨?_, ?_⟩
      · calc offs.val.length = it.start.val := hlen_i'
          _ = values.length := hseq
      · intro j hjn
        have hjl : j < it.start.val := by rw [hseq]; exact hjn
        obtain ⟨b, hb, hb_eq⟩ := helem_i j hjl
        refine ⟨b, hb, ?_⟩
        -- goal is in getD form (simp unfolded getElem!); normalize hb_eq to match
        simpa using hb_eq
  case hInv =>
    dsimp [OffsetsInv]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact Nat.zero_le _
    · exact Slice.len_val values
    · simp [hempty₀]
    · intro j hj
      -- simp reduces `j < (0#usize).val` to False and closes the goal
      simp at hj

-- ============================================================================
-- Layer 0: anchor selection
-- ============================================================================

/-- Anchor-selection invariant: length tracks range start; every selected
anchor is `values[(j * n) / actual_anchors]`. -/
def AnchorSelInv (values : Slice Std.Usize) (n : Nat) (actual_anchors : Nat)
    (st : core.ops.range.Range Std.Usize × alloc.vec.Vec Std.Usize) : Prop :=
  st.1.start.val ≤ st.1.end.val ∧
  st.1.end.val = actual_anchors ∧
  st.2.val.length = st.1.start.val ∧
  ∀ j, j < st.1.start.val →
    st.2.val[j]! = values.val[(j * n) / actual_anchors]!

/-- Form bridge: checked getElem equals the Option.getD normal form for
in-range indices (simp leaves this residual when it normalizes one side of
an equation but not the other). -/
theorem list_getElem_eq_getD {α : Type} [Inhabited α] (l : List α) (i : Nat)
    (h : i < l.length) : l[i] = l[i]?.getD default := by
  rw [List.Inhabited_getElem_eq_getElem! _ _ h, List.getElem!_eq_getElem?_getD]

/-- Anchor selection: with at least one requested anchor not exceeding the
value count (`hka`, true at the call site where actual_anchors = min k len)
and length below 2^16 (platform-agnostic checked-mul headroom: i·len < 2^32
fits both the 32- and 64-bit usize models, since System.Platform.numBits ∈
{32, 64}), selecting k' anchors at indices (j·len)/k' is total and matches
the spec. No bound on value contents is needed: selection only moves usizes. -/
theorem anchor_trace_loop0_spec
    (values : Slice Std.Usize)
    (actual_anchors : Std.Usize) (hpos : 0 < actual_anchors.val)
    (hka : actual_anchors.val ≤ values.length)
    (hmul : values.length < 2^16)
    (anchors₀ : alloc.vec.Vec Std.Usize) (hempty₀ : anchors₀.val = []) :
    anchor_trace_loop0 { start := 0#usize, «end» := actual_anchors }
      values (Slice.len values) actual_anchors anchors₀
    ⦃ anchors =>
      anchors.val.length = actual_anchors.val ∧
      ∀ j < actual_anchors.val,
        anchors.val[j]! = values.val[(j * values.length) / actual_anchors.val]! ⦄ := by
  unfold anchor_trace_loop0
  apply loop.spec_decr_nat
    (fun st => st.1.end.val - st.1.start.val)
    (AnchorSelInv values values.length actual_anchors.val)
    _ _ _ ?hBody ?hInv
  case hBody =>
    rintro ⟨it, anchors⟩ hinV
    obtain ⟨hse_i, hend_i, hlen_i, helem_i⟩ := hinV
    have hend_i' : it.end.val = actual_anchors.val := hend_i
    have hlen_i' : anchors.val.length = it.start.val := hlen_i
    have hse_i' : it.start.val ≤ it.end.val := hse_i
    have hn_val : (Slice.len values).val = values.length := Slice.len_val values
    unfold anchor_trace_loop0.body
    by_cases hlt : it.start.val < it.end.val
    · -- some case: i = it.start, advances start by 1
      apply WP.spec_bind
        (core.iter.range.IteratorRange.next_UScalar_some_spec
          (by intro x; rfl) (by intros; rfl) it hlt)
      rintro ⟨o, it1⟩ ⟨ho, hnext, hend'⟩
      subst ho
      -- checked mul headroom: ↑i * ↑n < 2^32 ≤ max+1 in BOTH numBits branches
      have hi_lt : (↑it.start : Nat) < actual_anchors.val := by omega
      have hst16 : (↑it.start : Nat) < 2^16 := by omega
      have hn16 : (Slice.len values).val < 2^16 := by rw [hn_val]; exact hmul
      have hprod : (↑it.start : Nat) * (Slice.len values).val < 2^32 := by
        calc (↑it.start : Nat) * (Slice.len values).val
            < 2^16 * 2^16 := by gcongr
          _ = 2^32 := by norm_num
      have hle_max :
          (↑it.start : Nat) * (Slice.len values).val ≤ UScalar.max UScalarTy.Usize := by
        cases System.Platform.numBits_eq with
        | inl h32 =>
          -- rewrite only the max term; keep the product atom intact for omega
          have hm : UScalar.max UScalarTy.Usize = 2^32 - 1 := by
            simp [UScalar.max, UScalarTy.numBits, h32]
          rw [hm]
          omega
        | inr h64 =>
          have hm : UScalar.max UScalarTy.Usize = 2^64 - 1 := by
            simp [UScalar.max, UScalarTy.numBits, h64]
          rw [hm]
          omega
      apply WP.spec_bind (UScalar.mul_spec hle_max)
      rintro i1 hi1val
      -- checked div: WP form built from the existential bv-spec
      have hnz : (↑actual_anchors : Nat) ≠ 0 := by omega
      have hdivwp : i1 / actual_anchors ⦃ w => (↑w : Nat) = ↑i1 / ↑actual_anchors⦄ := by
        obtain ⟨z, hz, hzv, -⟩ := UScalar.div_bv_spec i1 hnz
        simpa only [hz, spec_ok] using hzv
      apply WP.spec_bind hdivwp
      rintro idx hidxval
      -- index bound: idx = (i·len)/k' < len since i < k'
      have hidx_lt : idx.val < values.length := by
        have h1 : (↑idx : Nat) * (↑actual_anchors : Nat) ≤ (↑i1 : Nat) := by
          rw [hidxval]
          exact Nat.div_mul_le_self _ _
        have h2 : (↑i1 : Nat) < (↑actual_anchors : Nat) * values.length := by
          rw [hi1val, hn_val]
          exact Nat.mul_lt_mul_of_pos_right hi_lt (by omega)
        have h3 : (↑idx : Nat) * (↑actual_anchors : Nat) <
            values.length * (↑actual_anchors : Nat) := by
          calc (↑idx : Nat) * (↑actual_anchors : Nat) ≤ (↑i1 : Nat) := h1
            _ < (↑actual_anchors : Nat) * values.length := h2
            _ = values.length * (↑actual_anchors : Nat) := Nat.mul_comm _ _
        exact Nat.lt_of_mul_lt_mul_right h3
      apply WP.spec_bind (Slice.index_usize_spec values idx hidx_lt)
      rintro i2 hi2
      -- push the selected anchor
      have hpush : anchors.val.length < Usize.max := by
        calc anchors.val.length = it.start.val := hlen_i'
          _ < it.end.val := hlt
          _ = actual_anchors.val := hend_i'
          _ ≤ values.length := hka
          _ ≤ Usize.max := Slice.length_ineq values
      apply WP.spec_bind (alloc.vec.Vec.push_spec anchors i2 hpush)
      rintro anchors1 hanchors1
      have he : it1.end.val = it.end.val := by rw [hend']
      have hn : it1.start.val = it.start.val + 1 := by exact_mod_cast hnext
      simp only [WP.spec_ok]
      refine ⟨?_, by omega⟩
      dsimp [AnchorSelInv]
      refine ⟨?_, ?_, ?_, ?_⟩
      · -- start' ≤ end'
        calc it1.start.val = it.start.val + 1 := by exact_mod_cast hnext
          _ ≤ it.end.val := Nat.succ_le_of_lt hlt
          _ = it1.end.val := by rw [hend']
      · -- end' pinned to actual_anchors.val
        calc it1.end.val = it.end.val := by rw [hend']
          _ = actual_anchors.val := hend_i'
      · -- length' = start': the push appended exactly one anchor
        calc anchors1.val.length = anchors.val.length + 1 := by rw [hanchors1]; simp
          _ = it.start.val + 1 := by rw [hlen_i']
          _ = it1.start.val := by omega
      · -- elementwise: new entry at j = start rides the index equations;
        -- below-start entries ride the invariant
        intro j hj1
        by_cases hjs : j = it.start.val
        · subst hjs
          have hlen' : anchors.val.length = it.start.val := hlen_i'
          -- append boundary + index equations + getElem bridges all live in
          -- the context; Layer 2 precedent says simp_all closes this shape
          simp_all
          -- residual form drift: checked getElem vs Option.getD at the same
          -- index; apply's bound subgoal is discharged from the normalized
          -- context (hidx_lt rides hidxval)
          apply list_getElem_eq_getD
        · have hjl : j < it.start.val := by omega
          have hb_eq := helem_i j hjl
          simp_all
    · -- none case: start ≥ end; pinned end forces start = actual_anchors.val
      apply WP.spec_bind
        (core.iter.range.IteratorRange.next_UScalar_none_spec
          (by intros; rfl) it (by omega))
      rintro ⟨o, it1⟩ ⟨ho, hrange'⟩
      subst ho
      simp
      have hseq : it.start.val = actual_anchors.val := by omega
      refine ⟨?_, ?_⟩
      · calc anchors.val.length = it.start.val := hlen_i'
          _ = actual_anchors.val := hseq
      · intro j hjn
        have hjl : j < it.start.val := by rw [hseq]; exact hjn
        have hb_eq := helem_i j hjl
        -- goal may be in getD form (simp unfolded getElem!); normalize both sides
        simpa using hb_eq
  case hInv =>
    dsimp [AnchorSelInv]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact Nat.zero_le _
    · rfl
    · simp [hempty₀]
    · intro j hj
      -- simp reduces `j < (0#usize).val` to False and closes the goal
      simp at hj

-- ============================================================================
-- Reconstruct side: anchor_reconstruct consumes the (anchor_idx, offset)
-- pairs produced by anchor_trace and recovers values exactly — the
-- telescoping identity a + (v - a) = v inside I64 range. Mirrors
-- DeltaDecodeSpec's decode loop; reuses its iterator/vec helpers.
-- ============================================================================

set_option maxRecDepth 20000 in
/-- The I64 component of an inline anchor-offset entry (over slices) is the
integer difference between the value and its anchor — deltaEntry_val's
argument for the delta family, with BitVec.toInt_sub + hcast_val_eq +
balanced modulo. Stated at the inline pair form so the reconstruct spec can
use it without a Vec source. -/
lemma anchorEntry_snd_val (values : Slice Std.Usize)
    (anchors : Slice Std.Usize) (j : Nat) (b : Std.Usize)
    (hbound : ∀ i < values.length, values.val[i]!.val < 2^63)
    (hba : ∀ i < anchors.val.length, anchors.val[i]!.val < 2^63)
    (hb : b.val < anchors.val.length) (hj : j < values.length) :
    ((b, ⟨(UScalar.hcast IScalarTy.I64 values.val[j]!).bv -
        (UScalar.hcast IScalarTy.I64 anchors.val[b.val]!).bv⟩) :
      Std.Usize × Std.I64).2.val =
        ↑(values.val[j]!.val) - ↑(anchors.val[b.val]!.val) := by
  simp only [IScalar.val]
  rw [BitVec.toInt_sub]
  have hbv1 : (UScalar.hcast IScalarTy.I64 values.val[j]!).bv.toInt =
      Int.bmod ↑(values.val[j]!.val) (2^64) := by
    rw [show (UScalar.hcast IScalarTy.I64 values.val[j]!).bv.toInt =
        (UScalar.hcast IScalarTy.I64 values.val[j]!).val from rfl,
      UScalar.hcast_val_eq, show IScalarTy.I64.numBits = 64 from rfl]
  have hbv2 : (UScalar.hcast IScalarTy.I64 anchors.val[b.val]!).bv.toInt =
      Int.bmod ↑(anchors.val[b.val]!.val) (2^64) := by
    rw [show (UScalar.hcast IScalarTy.I64 anchors.val[b.val]!).bv.toInt =
        (UScalar.hcast IScalarTy.I64 anchors.val[b.val]!).val from rfl,
      UScalar.hcast_val_eq, show IScalarTy.I64.numBits = 64 from rfl]
  rw [hbv1, hbv2]
  have h1 : (↑(values.val[j]!.val) : Int) < 2^63 := by exact_mod_cast hbound j hj
  have h2 : (↑(anchors.val[b.val]!.val) : Int) < 2^63 := by exact_mod_cast hba b.val hb
  -- balanced-modulo route with small omega certificates (the direct
  -- `simp only [Int.bmod]; omega` certificate recurses too deep at the 2^63
  -- bound — delta's bmod_eq_emod_of_lt route keeps each step small)
  have hhalf : ((2^64 : Nat) : Int) = 18446744073709551616 := by norm_num
  have hbm1 : Int.bmod ↑(values.val[j]!.val) (2^64) = ↑(values.val[j]!.val) := by
    rw [Int.bmod_eq_emod_of_lt]
    · rw [hhalf, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)]
    · rw [hhalf, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)]
      omega
  have hbm2 : Int.bmod ↑(anchors.val[b.val]!.val) (2^64) = ↑(anchors.val[b.val]!.val) := by
    rw [Int.bmod_eq_emod_of_lt]
    · rw [hhalf, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)]
    · rw [hhalf, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)]
      omega
  rw [hbm1, hbm2]
  rw [show IScalarTy.I64.numBits = 64 from rfl]
  simp only [Int.bmod]; omega

/-- Checked-addition side condition for reconstruct: anchor + offset recovers
the value exactly (telescoping identity a + (v - a) = v inside I64 range). -/
lemma anchor_add_bounds (va vv : Nat) (_ha : va < 2^63) (hv : vv < 2^63) :
    IScalar.min IScalarTy.I64 ≤ (↑va : Int) + (↑vv - ↑va) ∧
    (↑va : Int) + (↑vv - ↑va) ≤ IScalar.max IScalarTy.I64 := by
  constructor
  · simp only [IScalar.min, show IScalarTy.I64.numBits = 64 from rfl]; omega
  · simp only [IScalar.max, show IScalarTy.I64.numBits = 64 from rfl]; omega

/-- Index bound for the anchor selection: j < aa ≤ len implies (j * len) / aa < len. -/
lemma sel_index_lt (j aa len : Nat) (hpos : 0 < aa) (hle : aa ≤ len) (hj : j < aa) :
    (j * len) / aa < len := by
  have hlen_pos : 0 < len := Nat.lt_of_lt_of_le hpos hle
  have h1 : (j * len) / aa * aa ≤ j * len := Nat.div_mul_le_self _ _
  have h2 : j * len < aa * len := Nat.mul_lt_mul_of_pos_right hj hlen_pos
  have h3 : (j * len) / aa * aa < len * aa := by
    calc (j * len) / aa * aa ≤ j * len := h1
      _ < aa * len := h2
      _ = len * aa := Nat.mul_comm _ _
  exact Nat.lt_of_mul_lt_mul_right h3

/-- min facts for the anchor count: OrdUsize.min is a pure if on vals. -/
lemma ordUsize_min_pos (k len : Std.Usize) (hk : 0 < k.val) (hlen : 0 < len.val) :
    0 < (core.cmp.impls.OrdUsize.min k len).val := by
  have hkey : core.cmp.impls.OrdUsize.min k len =
      if len.val < k.val then len else k := rfl
  rw [hkey]
  split <;> omega

lemma ordUsize_min_le_right (k len : Std.Usize) :
    (core.cmp.impls.OrdUsize.min k len).val ≤ len.val := by
  have hkey : core.cmp.impls.OrdUsize.min k len =
      if len.val < k.val then len else k := rfl
  rw [hkey]
  split <;> omega

/-- Reconstruct invariant: the iterator walks `offsets`, the result vector's
length tracks the position, and the produced prefix equals the values prefix. -/
def RecInv (values : Slice Std.Usize) (offsets : Slice (Std.Usize × Std.I64))
    (st : core.slice.iter.Iter (Std.Usize × Std.I64) × alloc.vec.Vec Std.Usize) : Prop :=
  st.1.slice = offsets ∧
  st.2.val.length = st.1.i ∧
  st.1.i ≤ offsets.length ∧
  ∀ j < st.1.i, st.2.val[j]! = values.val[j]!

theorem anchor_reconstruct_loop_spec
    (values : Slice Std.Usize) (anchors : Slice Std.Usize)
    (offsets : Slice (Std.Usize × Std.I64))
    (hlen_o : offsets.val.length = values.length)
    (hbound : ∀ j < values.length, values.val[j]!.val < 2^63)
    (hentry : ∀ j < offsets.length, ∃ b : Std.Usize,
      b.val < anchors.val.length ∧
      offsets.val[j]! = (b, ⟨(UScalar.hcast IScalarTy.I64 values.val[j]!).bv -
        (UScalar.hcast IScalarTy.I64 anchors.val[b.val]!).bv⟩))
    (hba : ∀ j < anchors.val.length, anchors.val[j]!.val < 2^63)
    (st : core.slice.iter.Iter (Std.Usize × Std.I64) × alloc.vec.Vec Std.Usize)
    (hInv : RecInv values offsets st) :
    anchor_reconstruct_loop st.1 anchors st.2 ⦃ r => r.val = values.val⦄ := by
  obtain ⟨iter, result⟩ := st
  unfold anchor_reconstruct_loop
  apply loop.spec_decr_nat
    (fun st => offsets.length - st.1.i)
    (RecInv values offsets)
    _ _ _ ?hBody ?hInv
  case hBody =>
    rintro ⟨iter, result⟩ hinV
    obtain ⟨hslice0, hlen_rec, hi_le, helem⟩ := hinV
    -- reduce stuck pair projections so omega sees iter.i (not (iter, result).1.i)
    dsimp only at hslice0 hlen_rec hi_le helem
    unfold anchor_reconstruct_loop.body
    apply WP.spec_bind (DeltaDecodeSpec.next_slice_iter_spec iter)
    rintro ⟨o, iter1⟩ ⟨hslice1, ho⟩
    cases o with
    | some p =>
      obtain ⟨hlt0, hp_eq, hiter1i⟩ := ho
      have hlt : iter.i < offsets.length := by rw [← hslice0]; exact hlt0
      obtain ⟨b, hb, hentry_i⟩ := hentry iter.i hlt
      cases p with
      | mk anchor_idx offset =>
        rw [hslice0, hentry_i] at hp_eq
        -- component equations with guaranteed orientation (injection's
        -- direction is not; subst then eliminated the wrong variable)
        have h_a : anchor_idx = b := congrArg Prod.fst hp_eq
        have h_o : offset = ⟨(UScalar.hcast IScalarTy.I64 values.val[iter.i]!).bv -
            (UScalar.hcast IScalarTy.I64 anchors.val[b.val]!).bv⟩ :=
          congrArg Prod.snd hp_eq
        rw [h_a]
        -- index into anchors: i_a = anchors[b], bounded by hba
        apply WP.spec_bind (Slice.index_usize_spec anchors b hb)
        rintro i_a hi_a
        have hi_a' : i_a = anchors.val[b.val]! :=
          hi_a.trans (List.Inhabited_getElem_eq_getElem! _ _ hb)
        -- lift (UScalar.hcast .I64 i_a): in-bounds cast consumes the lift bind
        have hbnd1 : (↑(i_a.val) : Int) ≤ IScalar.max IScalarTy.I64 := by
          rw [hi_a']
          have hb' := hba b.val hb
          simp only [IScalar.max, show IScalarTy.I64.numBits = 64 from rfl]
          omega
        apply WP.spec_bind (UScalar.hcast_inBounds_spec IScalarTy.I64 i_a hbnd1)
        rintro i1 hi1
        have hi1_eq : i1.val = ↑(anchors.val[b.val]!.val) := by
          have h : i1.val = (↑(i_a.val) : Int) := hi1
          rw [h, hi_a']
        -- offset value: e.val = v - a
        have hjv : iter.i < values.length := by rw [← hlen_o]; exact hlt
        have he_val : offset.val = ↑(values.val[iter.i]!.val) - ↑(anchors.val[b.val]!.val) := by
          rw [h_o]
          exact anchorEntry_snd_val values anchors iter.i b hbound hba hb hjv
        -- add bounds: i1 + offset = a + (v - a) = v ∈ I64 range
        obtain ⟨hmin, hmax⟩ :=
          anchor_add_bounds (anchors.val[b.val]!.val) (values.val[iter.i]!.val)
            (hba b.val hb) (hbound iter.i hjv)
        have hmin' : IScalar.min IScalarTy.I64 ≤ ↑i1 + ↑offset := by
          show IScalar.min IScalarTy.I64 ≤ i1.val + offset.val
          rw [hi1_eq, he_val]; exact hmin
        have hmax' : ↑i1 + ↑offset ≤ IScalar.max IScalarTy.I64 := by
          show (↑i1 + ↑offset : Int) ≤ IScalar.max IScalarTy.I64
          rw [hi1_eq, he_val]; exact hmax
        apply WP.spec_bind (IScalar.add_bv_spec hmin' hmax')
        rintro i2 ⟨hi2int, -⟩
        have hi2val : i2.val = ↑(values.val[iter.i]!.val) := by
          have h := hi2int
          change i2.val = i1.val + offset.val at h
          rw [hi1_eq, he_val] at h
          omega
        -- cast back to usize: value-preserving under bounds
        have hbnd2 : 0 ≤ i2.val ∧ i2.val ≤ UScalar.max UScalarTy.Usize := by
          constructor
          · rw [hi2val]; exact Int.natCast_nonneg _
          · rw [hi2val]
            have hb' := (values.val[iter.i]!).hBounds
            simp only [UScalar.max]
            omega
        apply WP.spec_bind (IScalar.hcast_inBounds_spec UScalarTy.Usize i2 hbnd2)
        rintro i3 hi3
        -- the pushed element equals the original value
        have hseq : i3 = values.val[iter.i]! := by
          apply DeltaDecodeSpec.uscalar_val_inj
          have hi' : (↑(i3.val) : Int) = i2.val := hi3
          rw [hi2val] at hi'
          exact_mod_cast hi'
        -- push onto the accumulator: result.len = iter.i < offsets.length ≤ Usize.max
        have hpush : result.val.length < Usize.max := by
          calc result.val.length = iter.i := hlen_rec
            _ < offsets.length := hlt
            _ = values.length := hlen_o
            _ ≤ Usize.max := Slice.length_ineq values
        apply WP.spec_bind (alloc.vec.Vec.push_spec result i3 hpush)
        rintro result1 hres1
        simp only [WP.spec_ok]
        refine ⟨?_, by rw [hiter1i]; omega⟩
        dsimp [RecInv]
        refine ⟨?_, ?_, ?_, ?_⟩
        · -- iter1.slice = offsets
          rw [hslice1, hslice0]
        · -- result1.val.length = iter1.i
          rw [hres1, List.length_append]
          simp [hlen_rec, hiter1i]
        · -- iter1.i ≤ offsets.length
          rw [hiter1i]
          exact Nat.succ_le_of_lt hlt
        · -- elementwise: result1 holds the first iter1.i+... values prefix
          intro j hj
          rw [hres1]
          by_cases hjs : j = iter.i
          · subst hjs
            have hlen' : result.val.length ≤ iter.i := by omega
            rw [List.getElem!_append_right result.val [i3] iter.i hlen']
            -- simp normalizes both the index arithmetic (via hlen_rec) and
            -- the getElem! forms in goal and hseq alike (delta's `at *` pattern)
            simp [hlen_rec] at *
            exact hseq
          · have hjl : j < iter.i := by omega
            have hsj : j < result.val.length := by omega
            rw [List.getElem!_append_left result.val [i3] j hsj]
            exact helem j hjl
    | none =>
      obtain ⟨hge0, -⟩ := ho
      -- unification sees through the let-wrapped match (whnf zeta+iota) to
      -- `spec (ok (done result))`; spec_ok.mpr exposes the post directly
      refine (WP.spec_ok (done result)).mpr ?_
      have hge : offsets.length ≤ iter.i := by rw [← hslice0]; exact hge0
      refine DeltaDecodeSpec.List.eq_of_getElem!_eq ?hlen ?heq
      · calc result.val.length = iter.i := hlen_rec
          _ = offsets.length := by omega
          _ = values.length := hlen_o
      · intro j hjl
        exact helem j (by omega)

  case hInv =>
    exact hInv

/-- Top-level reconstruct spec: from the iterator over `offsets`, the loop
recovers `values` exactly. -/
theorem anchor_reconstruct_spec
    (values : Slice Std.Usize) (anchors : Slice Std.Usize)
    (offsets : Slice (Std.Usize × Std.I64))
    (hlen_o : offsets.val.length = values.length)
    (hbound : ∀ j < values.length, values.val[j]!.val < 2^63)
    (hentry : ∀ j < offsets.length, ∃ b : Std.Usize,
      b.val < anchors.val.length ∧
      offsets.val[j]! = (b, ⟨(UScalar.hcast IScalarTy.I64 values.val[j]!).bv -
        (UScalar.hcast IScalarTy.I64 anchors.val[b.val]!).bv⟩))
    (hba : ∀ j < anchors.val.length, anchors.val[j]!.val < 2^63) :
    anchor_reconstruct anchors offsets ⦃ r => r.val = values.val⦄ := by
  unfold anchor_reconstruct
  -- pure lets (i := Slice.len offsets; result := Vec.with_capacity _ i) are
  -- zeta-transparent to unification; spec_bind applies through them directly
  apply WP.spec_bind (core.slice.SharedSlice.into_iter.spec offsets)
  rintro iter ⟨hislice, hii⟩
  have hInv : RecInv values offsets
      (iter, alloc.vec.Vec.with_capacity Std.Usize (Slice.len offsets)) := by
    dsimp [RecInv]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact hislice
    · -- result side length 0 = iter.i = 0
      simp [hii, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, alloc.vec.Vec.from_val]
    · rw [hii]; simp
    · intro j hj
      rw [hii] at hj
      simp at hj
  exact anchor_reconstruct_loop_spec values anchors offsets hlen_o hbound hentry hba
    (iter, alloc.vec.Vec.with_capacity Std.Usize (Slice.len offsets)) hInv

-- ============================================================================
-- Top-level anchor-trace spec: composition of the two loop specs through
-- the pure lift/let scaffolding of anchor_trace.
-- ============================================================================

theorem anchor_trace_spec
    (values : Slice Std.Usize) (k : Std.Usize)
    (hne : 0 < values.length)
    (hk : 0 < k.val)
    (hbound : ∀ j < values.length, values.val[j]!.val < 2^63)
    (hmul : values.length < 2^16) :
    anchor_trace values k ⦃ p =>
      p.1.val.length = (core.cmp.impls.OrdUsize.min k (Slice.len values)).val ∧
      (∀ j < (core.cmp.impls.OrdUsize.min k (Slice.len values)).val,
        p.1.val[j]! = values.val[(j * values.length) /
          (core.cmp.impls.OrdUsize.min k (Slice.len values)).val]!) ∧
      p.2.val.length = values.length ∧
      (∀ j < values.length, ∃ b : Std.Usize,
        b.val < p.1.val.length ∧
        p.2.val[j]! = anchorOffsetEntry values p.1 j b)⦄ := by
  unfold anchor_trace
  apply WP.spec_bind (core.slice.Slice.is_empty_spec values)
  rintro b hb
  have hbfalse : b = false := by
    cases b with
    | false => rfl
    | true =>
      exfalso
      -- hb : (true = true) ↔ (values.length = 0); its mp sends rfl to the length equation
      have hlen0 : values.length = 0 := hb.mp rfl
      omega
  simp only [hbfalse]
  -- peel the pure lift around OrdUsize.min (no cast spec to protect here)
  simp only [lift, bind_ok]
  -- loop0 at actual_anchors := min k (Slice.len values)
  have hlen_pos : 0 < (Slice.len values).val := by rw [Slice.len_val]; exact hne
  have hpos_min : 0 < (core.cmp.impls.OrdUsize.min k (Slice.len values)).val :=
    ordUsize_min_pos k (Slice.len values) hk hlen_pos
  have hka_min : (core.cmp.impls.OrdUsize.min k (Slice.len values)).val ≤ values.length := by
    have h := ordUsize_min_le_right k (Slice.len values)
    rwa [Slice.len_val] at h
  apply WP.spec_bind
    (anchor_trace_loop0_spec values (core.cmp.impls.OrdUsize.min k (Slice.len values))
      hpos_min hka_min hmul
      (alloc.vec.Vec.with_capacity Std.Usize
        (core.cmp.impls.OrdUsize.min k (Slice.len values)))
      (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, alloc.vec.Vec.from_val]))
  rintro anchors1 hanchors1
  obtain ⟨hlen_a, helem_a⟩ := hanchors1
  -- anchors are selected values: bounded by hbound
  have hba_anchors : ∀ j < anchors1.val.length, anchors1.val[j]!.val < 2^63 := by
    intro j hj
    have hj' : j < (core.cmp.impls.OrdUsize.min k (Slice.len values)).val := by
      rw [← hlen_a]; exact hj
    rw [helem_a j hj']
    exact hbound _ (sel_index_lt j _ _ hpos_min hka_min hj')
  -- loop1 over all values
  apply WP.spec_bind
    (anchor_trace_loop1_spec values anchors1
      (by rw [hlen_a]; exact hpos_min)
      hbound hba_anchors
      (alloc.vec.Vec.with_capacity (Std.Usize × Std.I64) (Slice.len values))
      (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, alloc.vec.Vec.from_val]))
  rintro offsets1 hoff1
  obtain ⟨hlen_o, hentry_o⟩ := hoff1
  refine (WP.spec_ok (anchors1, offsets1)).mpr ?_
  exact ⟨hlen_a, helem_a, hlen_o, hentry_o⟩

-- ============================================================================
-- Top level: the roundtrip theorem
-- ============================================================================

/-- First anchor roundtrip: for non-empty input with at least one requested
anchor, all values below 2^63, and length below 2^16 (platform-agnostic
checked-mul headroom — see anchor_trace_loop0_spec), reconstructing the
anchor trace recovers the original list exactly. -/
theorem anchor_roundtrip (values : Slice Std.Usize) (k : Std.Usize)
    (hne : 0 < values.length)
    (hk : 0 < k.val)
    (hbound : ∀ j < values.length, values.val[j]!.val < 2^63)
    (hmul : values.length < 2^16) :
    ∀ anchors offsets res,
      anchor_trace values k = ok (anchors, offsets) →
      anchor_reconstruct anchors.slice offsets.slice = ok res →
      res.val = values.val := by
  intro anchors offsets res hT hR
  -- invert the trace hypothesis through the composed spec
  have hpost := anchor_trace_spec values k hne hk hbound hmul
  rw [hT, WP.spec_ok] at hpost
  obtain ⟨hlen_a, helem_a, hlen_o, hentry_o⟩ := hpost
  -- min facts (re-derived for the reconstruct-side bound argument)
  have hlen_pos : 0 < (Slice.len values).val := by rw [Slice.len_val]; exact hne
  have hpos_min : 0 < (core.cmp.impls.OrdUsize.min k (Slice.len values)).val :=
    ordUsize_min_pos k (Slice.len values) hk hlen_pos
  have hka_min : (core.cmp.impls.OrdUsize.min k (Slice.len values)).val ≤ values.length := by
    have h := ordUsize_min_le_right k (Slice.len values)
    rwa [Slice.len_val] at h
  -- anchors are selected values: bounded (bridge the stuck pair projections
  -- in hpost's components through defeq before rewriting)
  have hba : ∀ j < anchors.val.length, anchors.val[j]!.val < 2^63 := by
    intro j hj
    have hj' : j < (core.cmp.impls.OrdUsize.min k (Slice.len values)).val := by
      rw [← hlen_a]; exact hj
    have hsel := helem_a j hj'
    have hsel' : anchors.val[j]! = values.val[(j * values.length) /
        (core.cmp.impls.OrdUsize.min k (Slice.len values)).val]! := hsel
    rw [hsel']
    exact hbound _ (sel_index_lt j _ _ hpos_min hka_min hj')
  -- invert the reconstruct hypothesis through its spec; the entry hypothesis
  -- needs its bound transported along hlen_o (values.length vs offsets.slice
  -- .length are propositionally, not definitionally, equal); the bodies match
  -- by defeq (.slice.val ≡ .val, anchorOffsetEntry unfolds to the inline pair)
  have hspecR := anchor_reconstruct_spec values anchors.slice offsets.slice
    hlen_o hbound
    (by
      intro j hj
      obtain ⟨b, hb, hbe⟩ := hentry_o j (by rw [← hlen_o]; exact hj)
      exact ⟨b, hb, hbe⟩)
    hba
  rw [hR, WP.spec_ok] at hspecR
  exact hspecR

end AnchorSpec