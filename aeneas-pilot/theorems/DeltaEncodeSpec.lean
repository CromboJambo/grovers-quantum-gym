
import Aeneas
import PositionalCore

open Aeneas Aeneas.Std Result ControlFlow WP positional_core

namespace DeltaEncodeSpec

/-! # Encode-side spec for `delta_encode_loop`

Loop invariant is ELEMENTWISE (no List.range' machinery): at range start `k`,
the accumulated vec holds `[hcast v₀] ++ [d₁ … d_{k-1}]` where
`dⱼ = deltaEntry values j`. The termination post (`k = n`) is exactly the
characterization the decode spec consumes. -/

/-- The j-th delta entry (used at j ≥ 1), at the BitVec level: what checked
subtraction produces on success (`IScalar.sub_bv_spec`). -/
def deltaEntry (values : Slice Std.Usize) (j : Nat) : Std.I64 :=
  ⟨(UScalar.hcast .I64 values.val[j]!).bv - (UScalar.hcast .I64 values.val[j-1]!).bv⟩

/-- Invariant for the delta-encoding loop. State: `(range, accumulated vec)`;
the range walks `[1, n)` and the vec accumulates the delta list. -/
def EncInv (values : Slice Std.Usize) (n : Nat)
    (st : core.ops.range.Range Std.Usize × alloc.vec.Vec Std.I64) : Prop :=
  st.1.start.val ≤ n ∧
  1 ≤ st.1.start.val ∧
  st.1.end.val = n ∧
  st.2.val.length = st.1.start.val ∧
  st.2.val[0]! = UScalar.hcast .I64 values.val[0]! ∧
  ∀ j, 1 ≤ j → j < st.1.start.val → st.2.val[j]! = deltaEntry values j

/-- Bounded-difference side conditions for checked I64 subtraction of two hcast'd
usize values. Standalone so the omega certificates stay small (kernel recursion). -/
lemma hcast_i64_sub_bounds (x1 x4 : Std.Usize)
    (hb1 : (↑x1 : Nat) < 2^62) (hb4 : (↑x4 : Nat) < 2^62) :
    IScalar.min IScalarTy.I64 ≤ ↑(UScalar.hcast IScalarTy.I64 x1) - ↑(UScalar.hcast IScalarTy.I64 x4) ∧
    ↑(UScalar.hcast IScalarTy.I64 x1) - ↑(UScalar.hcast IScalarTy.I64 x4) ≤ IScalar.max IScalarTy.I64 := by
  constructor
  · simp only [IScalar.min, UScalar.hcast_val_eq,
      show IScalarTy.I64.numBits = 64 from rfl, Int.bmod]
    omega
  · simp only [IScalar.max, UScalar.hcast_val_eq,
      show IScalarTy.I64.numBits = 64 from rfl, Int.bmod]
    omega

theorem delta_encode_loop_spec
    (values : Slice Std.Usize)
    (hne : 0 < values.length)
    (hbound : ∀ j < values.length, values.val[j]!.val < 2^62)
    (enc₀ : alloc.vec.Vec Std.I64)
    (henc₀ : enc₀.val = [UScalar.hcast .I64 values.val[0]!]) :
    delta_encode_loop { start := 1#usize, «end» := Slice.len values } values enc₀
    ⦃ res =>
      res.val.length = values.length ∧
      res.val[0]! = UScalar.hcast .I64 values.val[0]! ∧
      ∀ j, 1 ≤ j → j < values.length → res.val[j]! = deltaEntry values j ⦄ := by
  unfold delta_encode_loop
  apply loop.spec_decr_nat
    (fun st => values.length - st.1.start.val)
    (EncInv values values.length)
    _ _ _ ?hBody ?hInv
  case hBody =>
    rintro ⟨iter, enc⟩ hinV
    obtain ⟨hstart_le, hstart_ge, hend, hlen, h0, hj⟩ := hinV
    dsimp only at hstart_le hstart_ge hend hlen h0 hj
    unfold delta_encode_loop.body
    by_cases hlt : iter.start.val < iter.end.val
    · -- some case: yields i = iter.start, advances start by 1
      apply WP.spec_bind
        (core.iter.range.IteratorRange.next_UScalar_some_spec
          (by intro x; rfl) (by intros; rfl) iter hlt)
      rintro ⟨o, iter1⟩ ⟨ho, hnext, hend'⟩
      subst ho
      apply WP.spec_bind (Slice.index_usize_spec values iter.start (by omega))
      rintro x1 hx1
      -- peel the pure `lift (hcast x1)` bind
      simp only [lift, bind_ok]
      -- checked usize subtraction: i3 = start - 1 (no underflow: start ≥ 1)
      have hsub : (1#usize).val ≤ iter.start.val := by simpa using hstart_ge
      apply WP.spec_bind (UScalar.sub_bv_spec (x := iter.start) (y := 1#usize) hsub)
      rintro i3 ⟨hi3val, -, hi3bv⟩
      -- index at i3 = start - 1
      have hbound3 : i3.val < values.length := by
        have := hi3val; omega
      apply WP.spec_bind (Slice.index_usize_spec values i3 hbound3)
      rintro x4 hx4
      -- (the second `lift` was already peeled by the simp above)
      -- checked I64 subtraction: bounded by hbound (values < 2^62);
      -- instantiate hbound at the two indices; bridge checked-getElem (from
      -- index_usize_spec's post) to getElem! via List.Inhabited_getElem_eq_getElem!
      have hlen_start : ↑iter.start < values.length := by omega
      have hb1 : (↑x1 : Nat) < 2^62 := by
        rw [hx1, List.Inhabited_getElem_eq_getElem! _ _ hlen_start]
        exact hbound ↑iter.start hlen_start
      have hb4 : (↑x4 : Nat) < 2^62 := by
        rw [hx4, List.Inhabited_getElem_eq_getElem! _ _ hbound3]
        exact hbound ↑i3 hbound3
      obtain ⟨hmin, hmax⟩ := hcast_i64_sub_bounds x1 x4 hb1 hb4
      apply WP.spec_bind (IScalar.sub_bv_spec hmin hmax)
      rintro i6 ⟨hi6int, hi6bv⟩
      -- push the delta onto the accumulator: enc.len = start < end = n ≤ Usize.max
      have hpush : enc.val.length < Usize.max := by
        have hsn : iter.start.val < values.length := by rw [← hend]; exact hlt
        calc enc.val.length = iter.start.val := by exact_mod_cast hlen
          _ < values.length := hsn
          _ ≤ Usize.max := Slice.length_ineq values
      apply WP.spec_bind (alloc.vec.Vec.push_spec enc i6 hpush)
      rintro encoded1 henc1
      simp only [WP.spec_ok]
      refine ⟨?_, by omega⟩
      dsimp [EncInv]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- start' ≤ n: start' = start + 1 ≤ end = n
        calc iter1.start.val = iter.start.val + 1 := by exact_mod_cast hnext
          _ ≤ iter.end.val := Nat.succ_le_of_lt hlt
          _ = values.length := hend
      · -- 1 ≤ start'
        rw [show iter1.start.val = iter.start.val + 1 from by exact_mod_cast hnext]
        omega
      · -- end' = n
        rw [hend'] at *; exact hend
      · -- length' = start'
        simp_all
      · -- [0]' unchanged: (enc ++ [i6])[0]! = enc[0]! since 0 < enc.len
        have hlenpos : 0 < enc.val.length := by
          rw [show enc.val.length = iter.start.val from by exact_mod_cast hlen]
          omega
        simp_all
      · -- elementwise deltas, including the new entry at j = start
        intro j hj1 hjk
        by_cases hjs : j = iter.start.val
        · subst hjs
          -- (enc ++ [i6])[start]! = i6 = deltaEntry values start
          have hlen' : enc.val.length = iter.start.val := by simpa using hlen
          simp_all [deltaEntry]
          -- eta-expand i6; rewrite with hi6bv via unification-matching simp;
          -- normalize the residual getElem-form difference on both sides
          rw [show i6 = ⟨i6.bv⟩ from rfl]
          simp only [hi6bv]
          -- bridge the second operand's getElem form; congr exposes the raw equality
          congr
          rw [List.Inhabited_getElem_eq_getElem!]
          · rw [List.getElem!_eq_getElem?_getD]
          · omega
        · -- j < start: unchanged from the invariant
          have hjl : j < iter.start.val := by omega
          simp_all

    · -- none case: start ≥ end, hence start = n; `done enc` satisfies the post
      apply WP.spec_bind
        (core.iter.range.IteratorRange.next_UScalar_none_spec
          (by intros; rfl) iter (by omega))
      rintro ⟨o, iter1⟩ ⟨ho, hrange'⟩
      subst ho
      simp
      have hseq : iter.start.val = values.length := by omega
      refine ⟨?_, ?_, ?_⟩
      · -- length: (↑enc).length = values.length
        rw [hlen]
        exact_mod_cast hseq
      · -- [0]! component: matches h0 up to getElem! unfolding
        simpa using h0
      · intro j hj1 hjn
        have hjs : j < ↑iter.start := by
          rw [hseq]
          exact_mod_cast hjn
        simpa using hj j hj1 hjs

  case hInv =>
    dsimp [EncInv]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact_mod_cast Nat.succ_le_of_lt hne
    · simp +arith
    · rw [Slice.len_val]
    · simp +arith [henc₀]
    · simp +arith [henc₀]
    · intro j hj1 hjl
      simp +arith at hjl
      omega

/-- An `IScalar` is determined by its `.val` (mirror of DeltaDecodeSpec's
`uscalar_val_inj`; local copy because the decode file imports this one). -/
lemma iscalar_val_inj {x y : Std.I64} (h : x.val = y.val) : x = y := by
  have hbv : x.bv = y.bv := BitVec.eq_of_toInt_eq (by show x.bv.toInt = y.bv.toInt; exact h)
  rw [show x = ⟨x.bv⟩ from rfl, show y = ⟨y.bv⟩ from rfl, hbv]

/-- Top-level encode spec: assembles the prefix binds (`is_empty`, index 0,
the lift-cast, push) around `delta_encode_loop_spec`. The generated code's
`let i3 := Slice.len values` is zeta-transparent, so the loop handoff
unifies with `{end := Slice.len values}` directly.

NOTE: the `lift (UScalar.hcast .I64 i1)` bind is consumed by
`UScalar.hcast_inBounds_spec` whose LHS carries the `lift` — do NOT
`simp [lift, bind_ok]` first; that substitutes the cast result into the
continuation and breaks spec_bind unification (lesson from DeltaDecodeSpec). -/
theorem delta_encode_spec
    (values : Slice Std.Usize)
    (hne : 0 < values.length)
    (hbound : ∀ j < values.length, values.val[j]!.val < 2^62) :
    delta_encode values ⦃ e =>
      e.val.length = values.length ∧
      e.val[0]! = UScalar.hcast .I64 values.val[0]! ∧
      ∀ j, 1 ≤ j → j < values.length → e.val[j]! = deltaEntry values j ⦄ := by
  unfold delta_encode
  apply WP.spec_bind (core.slice.Slice.is_empty_spec values)
  rintro b hb
  have hlenpos : 0 < values.val.length := hne
  have hbfalse : b = false := by
    cases b with
    | false => rfl
    | true =>
      exfalso
      -- hb : (b = true) = (values.length = 0); mp sends rfl to the length equation
      have hlen0 : values.val.length = 0 := hb.mp rfl
      omega
  simp only [hbfalse]
  -- pure lets (i, encoded) are zeta-transparent to unification
  -- index at 0: i1 = values[0]!
  have hpos : (0#usize).val < values.val.length := by simpa using hlenpos
  apply WP.spec_bind (Slice.index_usize_spec values 0#usize hpos)
  rintro i1 hi1
  -- bridge checked getElem to getElem!
  have hi1' : i1 = values.val[0]! := by
    rw [hi1, List.Inhabited_getElem_eq_getElem!]
    · rfl
    · omega
  -- in-bounds cast: i1.val < 2^62 ≤ IScalar.max .I64 = 2^63 - 1
  have hbnd : i1.val ≤ IScalar.max .I64 := by
    have hb : i1.val < 2^62 := by rw [hi1']; exact hbound 0 hne
    have hmax : IScalar.max IScalarTy.I64 = 9223372036854775807 := by
      rw [IScalar.max_def, show IScalarTy.I64.numBits = 64 from rfl]
      norm_num
    have hblit : i1.val < 4611686018427387904 := by
      have hb' := hb
      norm_num at hb'
      exact hb'
    omega
  apply WP.spec_bind (UScalar.hcast_inBounds_spec .I64 i1 hbnd)
  rintro i2 hi2
  -- push: encoded1.val = [] ++ [i2] = [i2]
  have hpush : (alloc.vec.Vec.with_capacity Std.I64 (Slice.len values)).val.length < Usize.max := by
    have hpos' : 0 < Usize.max := by
      rw [Usize.max_def, Usize.numBits_def, UScalarTy.Usize_numBits_eq]
      have h2 : 2 ≤ 2^System.Platform.numBits := by
        calc 2 = 2^1 := by norm_num
          _ ≤ 2^System.Platform.numBits :=
            Nat.pow_le_pow_of_le (by decide) (Nat.succ_le_of_lt System.Platform.numBits_pos)
      omega
    simp only [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, alloc.vec.Vec.from_val]
    exact hpos'
  apply WP.spec_bind (alloc.vec.Vec.push_spec _ i2 hpush)
  rintro encoded1 henc1
  -- the loop spec wants enc₀.val = [hcast .I64 v₀]; show i2 = hcast .I64 v₀
  have hi2eq : i2 = UScalar.hcast .I64 values.val[0]! := by
    apply iscalar_val_inj
    -- goal: i2.val = (UScalar.hcast .I64 values.val[0]!).val
    have hb62 : (values.val[0]!).val < 2^62 := hbound 0 hne
    have hlt62 : (↑(values.val[0]!.val) : Int) < 4611686018427387904 := by
      exact_mod_cast hb62
    have hhalf : ((2^64 : Nat) : Int) = 18446744073709551616 := by norm_num
    have hmain : Int.bmod ↑(values.val[0]!.val) (2^64) = ↑(values.val[0]!.val) := by
      rw [Int.bmod_eq_emod_of_lt]
      · rw [hhalf, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)]
      · rw [hhalf, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)]
        omega
    simp only [UScalar.hcast_val_eq, show IScalarTy.I64.numBits = 64 from rfl]
    rw [hmain]
    -- goal: i2.val = ↑(values.val[0]!.val); bridge through hi2 + hi1'
    have hi2' : i2.val = ↑(i1.val) := by exact_mod_cast hi2
    rw [hi1'] at hi2'
    exact_mod_cast hi2'
  have henc0 : encoded1.val = [UScalar.hcast .I64 values.val[0]!] := by
    rw [henc1]
    simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, alloc.vec.Vec.from_val, hi2eq]
  exact delta_encode_loop_spec values hne hbound encoded1 henc0

end DeltaEncodeSpec