
import Aeneas
import PositionalCore
import DeltaEncodeSpec

open Aeneas Aeneas.Std Result ControlFlow WP positional_core

namespace DeltaDecodeSpec

/-! # Decode-side specs for `delta_decode_loop` and `delta_decode`

Companion to `DeltaEncodeSpec`. Under the same bounded-value hypothesis
(`values.val[j]!.val < 2^62`), decoding the delta encoding reconstructs the
original list. Proof architecture:

* `iter.IteratorSliceIter.next.spec` — iterator step spec (mirrors the
  `iter.IteratorIterMut.next.spec` precedent in SliceIter.lean).
* `deltaEntry_val` — the `.val` of a delta entry is the integer difference
  (`BitVec.toInt_sub` + `UScalar.hcast_val_eq` + balanced-mod reasoning).
* `DecInv` — loop invariant: at iterator index `k`, `decoded.val` holds the
  first `k+1` values and `current.val = v_k` (the running sum telescopes).
* `delta_decode_loop_spec` — via `loop.spec_decr_nat`, measure `s.length - i`.
* `delta_decode_spec` — top-level spec stepping through the setup.

The cast-back step (`IScalar.hcast .Usize`) is value-preserving under the
bounds hypothesis (`IScalar.hcast_inBounds_spec`), and the checked addition
cannot overflow because every running sum equals some `v_k < 2^62`. -/

-- ============================================================
-- Iterator step spec
-- ============================================================

theorem next_slice_iter_spec {T : Type _} [Inhabited T]
    (it : core.slice.iter.Iter T) :
    core.slice.iter.IteratorSliceIter.next it ⦃ o it' =>
      it'.slice = it.slice ∧
      match o with
      | some x => it.i < it.slice.length ∧ x = it.slice.val[it.i]! ∧ it'.i = it.i + 1
      | none => it.slice.length ≤ it.i ∧ it'.i = it.i ⦄ := by
  unfold core.slice.iter.IteratorSliceIter.next
  split
  · rename_i h
    have hi : it.i < it.slice.val.length := by simpa using h
    simp [hi, getElem!_pos]
    rfl
  · simp_all

-- ============================================================
-- deltaEntry .val bridge
-- ============================================================

lemma deltaEntry_val (values : Slice Std.Usize) (j : Nat)
    (hbound : ∀ i < values.length, values.val[i]!.val < 2^62)
    (hj1 : 1 ≤ j) (hjn : j < values.length) :
    (DeltaEncodeSpec.deltaEntry values j).val =
        ↑(values.val[j]!.val) - ↑(values.val[j-1]!.val) := by
  have hjb : j - 1 < values.length := by omega
  simp only [DeltaEncodeSpec.deltaEntry, IScalar.val]
  rw [BitVec.toInt_sub]
  have hbv1 : (UScalar.hcast IScalarTy.I64 values.val[j]!).bv.toInt =
      Int.bmod ↑(values.val[j]!.val) (2^64) := by
    rw [show (UScalar.hcast IScalarTy.I64 values.val[j]!).bv.toInt =
        (UScalar.hcast IScalarTy.I64 values.val[j]!).val from rfl,
      UScalar.hcast_val_eq, show IScalarTy.I64.numBits = 64 from rfl]
  have hbv2 : (UScalar.hcast IScalarTy.I64 values.val[j-1]!).bv.toInt =
      Int.bmod ↑(values.val[j-1]!.val) (2^64) := by
    rw [show (UScalar.hcast IScalarTy.I64 values.val[j-1]!).bv.toInt =
        (UScalar.hcast IScalarTy.I64 values.val[j-1]!).val from rfl,
      UScalar.hcast_val_eq, show IScalarTy.I64.numBits = 64 from rfl]
  rw [hbv1, hbv2]
  have h1 : (↑(values.val[j]!.val) : Int) < 2^62 := by exact_mod_cast hbound j hjn
  have h2 : (↑(values.val[j-1]!.val) : Int) < 2^62 := by exact_mod_cast hbound (j-1) hjb
  have hbm1 : Int.bmod ↑(values.val[j]!.val) (2^64) = ↑(values.val[j]!.val) := by
    simp only [Int.bmod]; omega
  have hbm2 : Int.bmod ↑(values.val[j-1]!.val) (2^64) = ↑(values.val[j-1]!.val) := by
    simp only [Int.bmod]; omega
  rw [hbm1, hbm2]
  rw [show IScalarTy.I64.numBits = 64 from rfl]
  simp only [Int.bmod]; omega

-- ============================================================
-- Checked-addition side conditions (decode telescoping)
-- ============================================================

/-- Side conditions for the checked I64 addition in the decode loop: at index
`k`, `current.val = v_k` and `delta.val = v_{k+1} - v_k`, so the sum is
`v_{k+1} < 2^62` — well inside i64 range. Standalone so omega certificates
stay small (kernel recursion). -/
lemma decode_add_bounds (vk vk1 : Nat) (_hk : vk < 2^62) (_hk1 : vk1 < 2^62) :
    IScalar.min IScalarTy.I64 ≤ (↑vk : Int) + (↑vk1 - ↑vk) ∧
    (↑vk : Int) + (↑vk1 - ↑vk) ≤ IScalar.max IScalarTy.I64 := by
  constructor
  · simp only [IScalar.min, show IScalarTy.I64.numBits = 64 from rfl]; omega
  · simp only [IScalar.max, show IScalarTy.I64.numBits = 64 from rfl]; omega

-- ============================================================
-- Scalar / list equality helpers
-- ============================================================

/-- A `UScalar` is determined by its `.val`. -/
lemma uscalar_val_inj {x y : Std.Usize} (h : x.val = y.val) : x = y := by
  have hbv : x.bv = y.bv := BitVec.eq_of_toNat_eq (by show x.bv.toNat = y.bv.toNat; exact h)
  rw [show x = ⟨x.bv⟩ from rfl, show y = ⟨y.bv⟩ from rfl, hbv]

/-- List equality from equal lengths and elementwise `getElem!` agreement. -/
lemma List.eq_of_getElem!_eq {α : Type _} [Inhabited α] {l₁ l₂ : List α}
    (hlen : l₁.length = l₂.length) (h : ∀ j < l₁.length, l₁[j]! = l₂[j]!) : l₁ = l₂ := by
  apply List.ext_getElem hlen
  intro i hi1 hi2
  rw [List.Inhabited_getElem_eq_getElem! _ _ hi1, List.Inhabited_getElem_eq_getElem! _ _ hi2]
  exact h i hi1

-- ============================================================
-- Loop invariant + spec
-- ============================================================

/-- Invariant for the delta-decoding loop. State: `(iter, decoded, current)`;
the iterator walks `encoded[1..]` and `decoded` accumulates the reconstructed
values. At index `k`: `decoded.val` holds `[v₀ … v_k]` and `current = v_k`. -/
def DecInv (values : Slice Std.Usize) (s : Slice Std.I64)
    (st : core.slice.iter.Iter Std.I64 × alloc.vec.Vec Std.Usize × Std.I64) : Prop :=
  st.1.slice = s ∧
  st.2.1.val.length = st.1.i + 1 ∧
  st.1.i ≤ s.length ∧
  (∀ j < st.1.i + 1, st.2.1.val[j]! = values.val[j]!) ∧
  st.2.2.val = ↑(values.val[st.1.i]!.val)

theorem delta_decode_loop_spec
    (values : Slice Std.Usize) (encoded : Slice Std.I64) (s : Slice Std.I64)
    (hne : 0 < values.length)
    (hlen_enc : encoded.val.length = values.length)
    (hs : s.val = encoded.val.drop 1)
    (htail : ∀ k < s.length, s.val[k]! = DeltaEncodeSpec.deltaEntry values (k+1))
    (hbound : ∀ j < values.length, values.val[j]!.val < 2^62)
    (st : core.slice.iter.Iter Std.I64 × alloc.vec.Vec Std.Usize × Std.I64)
    (hInv : DecInv values s st) :
    delta_decode_loop st.1 st.2.1 st.2.2 ⦃ r => r.val = values.val ⦄ := by
  obtain ⟨iter, decoded, current⟩ := st
  unfold delta_decode_loop
  apply loop.spec_decr_nat
    (fun st => s.length - st.1.i)
    (DecInv values s)
    _ _ _ ?hBody ?hInv
  case hBody =>
    rintro ⟨iter, decoded, current⟩ hinV
    obtain ⟨hslice0, hlen_dec, hi_le, helem, hcur⟩ := hinV
    dsimp only at hslice0 hlen_dec hi_le helem hcur
    -- s.length = values.length - 1 (from s.val = encoded.val.drop 1)
    have hslen : s.length = values.length - 1 := by
      show s.val.length = values.length - 1
      rw [hs, List.length_drop, hlen_enc]
    unfold delta_decode_loop.body
    apply WP.spec_bind (next_slice_iter_spec iter)
    rintro ⟨o, iter1⟩ ⟨hslice1, ho⟩
    cases o with
    | some delta =>
      obtain ⟨hlt0, hdelta_eq, hiter1i⟩ := ho
      have hlt : iter.i < s.length := by rw [← hslice0]; exact hlt0
      have hdelta : delta = s.val[iter.i]! := by rw [hdelta_eq, hslice0]
      have hjn : iter.i + 1 < values.length := by omega
      have hdelta_entry : delta = DeltaEncodeSpec.deltaEntry values (iter.i + 1) := by
        rw [hdelta, htail iter.i hlt]
      have hdelta_val : delta.val = ↑(values.val[iter.i+1]!.val) - ↑(values.val[iter.i]!.val) := by
        rw [hdelta_entry]
        have := deltaEntry_val values (iter.i+1) hbound (by omega) hjn
        simpa using this
      -- checked addition side conditions
      obtain ⟨hmin, hmax⟩ :=
        decode_add_bounds (values.val[iter.i]!.val) (values.val[iter.i+1]!.val)
          (hbound _ (by omega)) (hbound _ hjn)
      have hmin' : IScalar.min IScalarTy.I64 ≤ ↑current + ↑delta := by
        show IScalar.min IScalarTy.I64 ≤ current.val + delta.val
        rw [hcur, hdelta_val]; exact hmin
      have hmax' : ↑current + ↑delta ≤ IScalar.max IScalarTy.I64 := by
        show (↑current + ↑delta : Int) ≤ IScalar.max IScalarTy.I64
        rw [hcur, hdelta_val]; exact hmax
      apply WP.spec_bind (IScalar.add_bv_spec hmin' hmax')
      rintro current1 ⟨hcur1int, -⟩
      have hcur1 : current1.val = ↑(values.val[iter.i+1]!.val) := by
        have h := hcur1int
        change current1.val = current.val + delta.val at h
        rw [hcur, hdelta_val] at h
        omega
      -- cast back to usize: value-preserving under bounds
      have hbnd : 0 ≤ current1.val ∧ current1.val ≤ UScalar.max .Usize := by
        constructor
        · rw [hcur1]; exact Int.natCast_nonneg _
        · rw [hcur1]
          have hb := (values.val[iter.i+1]!).hBounds
          simp only [UScalar.max]
          omega
      apply WP.spec_bind (IScalar.hcast_inBounds_spec .Usize current1 hbnd)
      rintro i hi
      -- the pushed element equals the original value
      have hseq : i = values.val[iter.i+1]! := by
        apply uscalar_val_inj
        have hi' : (↑(i.val) : Int) = current1.val := hi
        rw [hcur1] at hi'
        exact_mod_cast hi'
      -- push onto the accumulator: decoded.len = i+1 ≤ s.length < n ≤ Usize.max
      have hpush : decoded.val.length < Usize.max := by
        calc decoded.val.length = iter.i + 1 := by exact_mod_cast hlen_dec
          _ ≤ s.length := Nat.succ_le_of_lt hlt
          _ = values.length - 1 := hslen
          _ < values.length := by omega
          _ ≤ Usize.max := Slice.length_ineq values
      apply WP.spec_bind (alloc.vec.Vec.push_spec decoded i hpush)
      rintro decoded1 hdec1
      simp only [WP.spec_ok]
      refine ⟨?_, by rw [hiter1i]; omega⟩
      dsimp [DecInv]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · -- iter1.slice = s
        rw [hslice1, hslice0]
      · -- decoded1.val.length = iter1.i + 1
        rw [hdec1, List.length_append]
        simp [hlen_dec, hiter1i]
      · -- iter1.i ≤ s.length
        rw [hiter1i]
        exact Nat.succ_le_of_lt hlt
      · -- elementwise: decoded1 holds the first iter1.i+1 values
        intro j hj
        rw [hdec1]
        by_cases hjs : j = iter.i + 1
        · subst hjs
          have hlen' : decoded.val.length ≤ iter.i + 1 := by omega
          rw [List.getElem!_append_right decoded.val [i] (iter.i+1) hlen']
          simp [hlen_dec] at *
          exact hseq
        · have hjl : j < iter.i + 1 := by omega
          have hsj : j < decoded.val.length := by omega
          rw [List.getElem!_append_left decoded.val [i] j hsj]
          exact helem j hjl
      · -- current1.val = ↑(values.val[iter1.i]!.val)
        rw [hiter1i]; exact hcur1
    | none =>
      obtain ⟨hge0, -⟩ := ho
      -- unification sees through the let-wrapped match (whnf zeta+iota) to
      -- `spec (ok (done decoded))`; spec_ok.mpr exposes the post directly
      refine (WP.spec_ok (done decoded)).mpr ?_
      have hge : s.length ≤ iter.i := by rw [← hslice0]; exact hge0
      refine List.eq_of_getElem!_eq ?hlen ?heq
      · -- decoded.val.length = values.length
        have hi_eq : iter.i = s.length := by omega
        calc decoded.val.length = iter.i + 1 := by exact_mod_cast hlen_dec
          _ = s.length + 1 := by rw [hi_eq]
          _ = values.length := by omega
      · intro j hjl
        exact helem j (by omega)

  case hInv =>
    exact hInv

-- ============================================================
-- Top-level decode spec
-- ============================================================

theorem delta_decode_spec
    (encoded : Slice Std.I64) (values : Slice Std.Usize)
    (hstruct : encoded.val.length = values.length ∧
      0 < values.length ∧
      encoded.val[0]! = UScalar.hcast .I64 values.val[0]! ∧
      ∀ j, 1 ≤ j → j < values.length → encoded.val[j]! = DeltaEncodeSpec.deltaEntry values j)
    (hbound : ∀ j < values.length, values.val[j]!.val < 2^62) :
    delta_decode encoded ⦃ r => r.val = values.val ⦄ := by
  obtain ⟨hlen_enc, hne, h0, htail_enc⟩ := hstruct
  unfold delta_decode
  apply WP.spec_bind (core.slice.Slice.is_empty_spec encoded)
  rintro b hb
  have hlenpos : 0 < encoded.val.length := by rw [hlen_enc]; exact hne
  have hbfalse : b = false := by
    cases b with
    | false => rfl
    | true =>
      exfalso
      -- hb : (true = true) = (encoded.length = 0); its mp sends rfl to the length equation
      have hlen0 : encoded.val.length = 0 := hb.mp rfl
      omega
  simp only [hbfalse]
  -- pure lets (i := Slice.len encoded; decoded := Vec.with_capacity _ i) are
  -- zeta-transparent to unification; spec_bind applies through them directly
  -- index at 0: current = encoded[0]!
  have hpos : (0#usize).val < encoded.val.length := by simpa using hlenpos
  apply WP.spec_bind (Slice.index_usize_spec encoded 0#usize hpos)
  rintro current hx1
  -- bridge checked getElem to getElem!
  have hx1' : current = encoded.val[0]! := by
    rw [hx1, List.Inhabited_getElem_eq_getElem!]
    · rfl
    · omega
  -- NOTE: do NOT simp [lift, bind_ok] here — hcast_inBounds_spec's LHS is
  -- `lift (hcast ...)`, so spec_bind consumes the lift bind directly;
  -- unfolding lift would substitute i1 into the continuation and break it.
  -- cast back: i1.val = current.val under bounds
  have hcur_val : current.val = ↑(values.val[0]!.val) := by
    rw [hx1', h0]
    -- current = hcast_I64 v₀; its .val = bmod ↑v₀ 2^64 = ↑v₀ because
    -- v₀ < 2^62 (hbound) puts it in the balanced-mod positive branch
    have hb62 : (values.val[0]!).val < 2^62 := hbound 0 hne
    have hlt62 : (↑(values.val[0]!.val) : Int) < 4611686018427387904 := by
      exact_mod_cast hb62
    have hhalf : ((2^64 : Nat) : Int) = 18446744073709551616 := by norm_num
    simp only [UScalar.hcast_val_eq, show IScalarTy.I64.numBits = 64 from rfl]
    -- goal: Int.bmod ↑v₀ (2^64) = ↑v₀
    have hmain : Int.bmod ↑(values.val[0]!.val) (2^64) = ↑(values.val[0]!.val) := by
      rw [Int.bmod_eq_emod_of_lt]
      · -- main: ↑v₀ % ↑(2^64) = ↑v₀; normalize the modulus to a literal first
        rw [hhalf, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)]
      · -- side condition: ↑v₀ % ↑(2^64) < (↑(2^64)+1)/2
        rw [hhalf, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)]
        omega
    exact hmain
  have hbnd : 0 ≤ current.val ∧ current.val ≤ UScalar.max .Usize := by
    constructor
    · rw [hcur_val]; exact Int.natCast_nonneg _
    · rw [hcur_val]
      have hb := (values.val[0]!).hBounds
      simp only [UScalar.max]
      omega
  apply WP.spec_bind (IScalar.hcast_inBounds_spec .Usize current hbnd)
  rintro i1 hi1
  -- push: decoded1.val = [] ++ [i1] = [i1]
  have hpush : (alloc.vec.Vec.with_capacity Std.Usize (Slice.len encoded)).val.length < Usize.max := by
    have hpos : 0 < Usize.max := by
      rw [Usize.max_def, Usize.numBits_def, UScalarTy.Usize_numBits_eq]
      have h2 : 2 ≤ 2^System.Platform.numBits := by
        calc 2 = 2^1 := by norm_num
          _ ≤ 2^System.Platform.numBits :=
            Nat.pow_le_pow_of_le (by decide) (Nat.succ_le_of_lt System.Platform.numBits_pos)
      omega
    simp only [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, alloc.vec.Vec.from_val]
    exact hpos
  apply WP.spec_bind (alloc.vec.Vec.push_spec _ i1 hpush)
  rintro decoded1 hdec1
  -- s = encoded.drop 1
  have hrange : (1#usize) ≤ encoded.val.length := by
    simpa using (Nat.succ_le_of_lt hlenpos : 1 ≤ encoded.val.length)
  apply WP.spec_bind
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
      { start := 1#usize } encoded (by simpa using hrange))
  rintro s ⟨hs_val, hs_len⟩
  -- iter over s
  apply WP.spec_bind (core.slice.SharedSlice.into_iter.spec s)
  rintro iter ⟨hislice, hii⟩
  -- assemble the invariant for the loop
  have hInv : DecInv values s (iter, decoded1, current) := by
    dsimp [DecInv]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact hislice
    · -- decoded1.val.length = iter.i + 1 = 1
      rw [hdec1]
      simp [hii, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, alloc.vec.Vec.from_val]
    · -- iter.i ≤ s.length
      rw [hii]; simp
    · -- elementwise: only j = 0
      intro j hj
      have hj0 : j = 0 := by
        rw [hii] at hj
        simp at hj
        omega
      subst hj0
      rw [hdec1]
      simp
      -- [i1][0]! = i1 = values.val[0]!
      have : i1 = values.val[0]! := by
        apply uscalar_val_inj
        -- goal: i1.val = (values.val[0]!.val)  (Nat level)
        have hcast_eq : (↑(i1.val) : Int) = ↑(values.val[0]!.val) := by
          rw [hi1, hcur_val]
        exact_mod_cast hcast_eq
      rw [this]
      simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, alloc.vec.Vec.from_val]
    · -- current.val = ↑(values.val[iter.i]!.val) = ↑(values.val[0]!.val)
      rw [hii, hcur_val]
  -- loop spec
  have hs' : s.val = encoded.val.drop 1 := hs_val
  have htail_s : ∀ k < s.length, s.val[k]! = DeltaEncodeSpec.deltaEntry values (k+1) := by
    intro k hk
    have hkn : k + 1 < values.length := by
      have hlen_s : s.val.length = encoded.val.length - 1 := by
        rw [hs', List.length_drop]
      have hk' : k < s.val.length := hk
      omega
    calc s.val[k]! = (encoded.val.drop 1)[k]! := by rw [hs']
      _ = encoded.val[k+1]! := by
        rw [List.getElem!_drop, show 1 + k = k + 1 from by omega]
      _ = DeltaEncodeSpec.deltaEntry values (k+1) := htail_enc (k+1) (by omega) hkn
  exact delta_decode_loop_spec values encoded s hne hlen_enc hs' htail_s hbound
    (iter, decoded1, current) hInv

end DeltaDecodeSpec