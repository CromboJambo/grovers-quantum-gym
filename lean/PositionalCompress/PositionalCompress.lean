/-
POSITIONAL-COMPRESS: Formalization in Lean 4

Formal specification and losslessness proof for the positional tracing
compression algorithm. This file defines the data structures, the greedy
compression strategy, reconstruction, and states the main theorem.

Theorem: For any sequence S of natural numbers inside the formalization's
domain — every value < 2^63 and every raw cost below the COST_INF sentinel —
and any k, reconstruct (compress S k) = S.

Sortedness is NOT required for losslessness: every representation type
(raw/delta/anchor) decodes unconditionally inside the domain. Sortedness is
what makes delta encoding pay off, which is why the Rust station motivates
the codec with sorted inputs.

The domain conditions mirror the bounded-width arithmetic of the Rust
implementation (i128 costs). Over unbounded ℕ the COST_INF sentinel can be
overtaken by raw_cost and the two's-complement anchor packing can overflow,
so these are genuine hypotheses, not decoration.

Strategy:
1. Define compress/reconstruct matching the Rust implementation exactly
2. Prove roundtrip losslessness inside the domain
3. Split correctness from cost-based choice (costs only affect compression ratio)
-/

import Mathlib.Data.List.Basic
import Mathlib.Data.List.Range
import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Int.NatAbs
import Mathlib.Tactic

/-! ## Core Definitions -/

/-- Representation type for a single encoded element. -/
inductive RepType where
  | raw    : RepType   -- store absolute value
  | delta  : RepType   -- store displacement from previous
  | anchor : RepType   -- store offset from nearest anchor

deriving DecidableEq, Repr

/-- A single encoded element: its representation type and payload.
    Payload interpretation depends on rep_type:
      raw    → payload = s_i (as ℤ)
      delta  → payload = s_i - s_{i-1} (signed)
      anchor → payload = (anchor_idx << 64) | offset_bits (packed) -/
structure EncodedElement where
  rep_type : RepType
  payload  : ℤ

/-- The full compressed representation. -/
structure PositionalCompression where
  elements : List EncodedElement
  anchors  : List ℕ
  k        : ℕ  -- number of anchors

/-! ## Bit Width Helper -/

/-- Number of bits needed to represent a non-negative integer in binary.
    bit_width 0 = 1, bit_width 1 = 1, bit_width 2 = 2, ... -/
def bit_width (n : ℕ) : ℕ :=
  if n = 0 then 1
  else
    let rec count (m : ℕ) (b : ℕ) : ℕ :=
      if m = 0 then b else count (m / 2) (b + 1)
    count n 0

/-! ## Anchor Set Construction -/

/-- Given a sorted sequence S of length n and k anchor points,
    construct the anchor set by evenly-spaced sampling.
    Anchor j is at position floor(j * n / k) in S. -/
def make_anchors (S : List ℕ) (k : ℕ) : List ℕ :=
  if k = 0 then []
  else if k ≥ S.length then S
  else List.range k |>.map fun j =>
    S[(j * S.length) / k]!

/-! ## Cost Functions -/

/-- Bit cost to represent a non-negative integer in binary (plus type tag). -/
def raw_cost (v : ℕ) : ℕ :=
  bit_width v + 1

/-- Bit cost to represent a signed delta (magnitude plus type tag). -/
def delta_cost (d : ℤ) : ℕ :=
  let mag := Int.natAbs d
  bit_width mag + 1

/-- Bit cost to represent an anchor reference:
    offset magnitude + anchor index + type tag. -/
def anchor_cost (offset : ℤ) (k : ℕ) : ℕ :=
  let off_mag := Int.natAbs offset
  let idx_cost := if k ≤ 1 then 0 else bit_width k
  bit_width off_mag + idx_cost + 1

/-! ## Nearest Anchor -/

/-- One step of `nearest_anchor`'s fold: compares the distance from `v` to
    anchor value `a` at index `i` against the current best state and keeps
    the closer one. Factored out so the fold invariant can be proven
    separately (see `nearest_fold_states`). -/
def nearest_step (v : ℕ) (acc : Option ((ℕ × ℕ) × ℤ)) (ai : ℕ × ℕ) :
    Option ((ℕ × ℕ) × ℤ) :=
  let dist := Int.natAbs ((v : ℤ) - ai.1)
  match acc with
  | none => some ((dist, ai.2), (v : ℤ) - ai.1)
  | some ((best_dist, _), _) =>
    if dist < best_dist then some ((dist, ai.2), (v : ℤ) - ai.1) else acc

/-- Find the index of the nearest anchor to value v.
    Returns (index, offset) where offset = v - anchors[index]. -/
def nearest_anchor (v : ℕ) (anchors : List ℕ) : Option (ℕ × ℤ) :=
  if anchors.isEmpty then none
  else
    let best := (anchors.zip (List.range anchors.length)).foldl (nearest_step v) none
    match best with
    | none => none
    | some ((_dist, idx), offset) => some (idx, offset)

/-! ## Greedy Representation Selection -/

/-- Large sentinel value for "unavailable" cost options. -/
def COST_INF : ℕ := (2 : ℕ) ^ 64

/-- For element s_i at position i in sequence S, choose the cheapest
    representation type. Ties broken: raw < delta < anchor. -/
def choose_repr (s : ℕ) (prev : Option ℕ) (anchors : List ℕ) (k : ℕ) : RepType :=
  let c_raw := raw_cost s
  let c_delta := prev |>.map (fun p => delta_cost ((s : ℤ) - p)) |>.getD COST_INF
  let c_anchor :=
    if k = 0 then COST_INF
    else nearest_anchor s anchors |>.map (fun (_, off) => anchor_cost off k) |>.getD COST_INF

  if c_raw ≤ c_delta ∧ c_raw ≤ c_anchor then RepType.raw
  else if c_delta ≤ c_anchor then RepType.delta
  else RepType.anchor

/-! ## Anchor Packing (Two's Complement) -/

/-- Pack anchor index and signed offset into a single integer.
    Uses two's complement representation for the offset in the low 64 bits. -/
def pack_anchor (idx : ℕ) (offset : ℤ) : ℤ :=
  let off_u := if offset < 0 then offset + (2 ^ 64 : ℤ) else offset
  ((idx : ℤ) * (2 ^ 64)) + off_u

/-- Unpack anchor index from packed representation. -/
def unpack_idx (packed : ℤ) : ℕ :=
  (packed / (2 ^ 64)).toNat

/-- Unpack signed offset from packed representation (two's complement decode). -/
def unpack_offset (packed : ℤ) : ℤ :=
  let raw := packed % (2 ^ 64)
  if raw ≥ (2 ^ 63 : ℤ) then raw - (2 ^ 64 : ℤ) else raw

/-! ## Compression -/

/-- The encoded element produced for head value `s` given state `prev`.
    Factored out of `compress_aux` so the decoder correctness argument can
    refer to it directly. -/
def encode_head (s : ℕ) (prev : Option ℕ) (anchors : List ℕ) (k : ℕ) : EncodedElement :=
  let r := choose_repr s prev anchors k
  let payload :=
    match r with
    | RepType.raw => (s : ℤ)
    | RepType.delta =>
      match prev with
      | none => 0  -- unreachable under the cost bound: choose_repr_ne_delta_of_none
      | some p => (s : ℤ) - p
    | RepType.anchor =>
      match nearest_anchor s anchors with
      | none => 0  -- unreachable under the cost bound: choose_repr_ne_anchor_of_none
      | some (idx, off) => pack_anchor idx off
  EncodedElement.mk r payload

/-- Auxiliary compression function with explicit state.
    Processes `remaining` elements, tracking `prev`, accumulating into `acc`.
    Anchors are fixed (precomputed) and passed as a parameter. -/
def compress_aux (remaining : List ℕ) (prev : Option ℕ)
                 (anchors : List ℕ) (k : ℕ)
                 (acc : List EncodedElement) : List EncodedElement :=
  match remaining with
  | [] => acc.reverse
  | s :: rest => compress_aux rest (some s) anchors k (encode_head s prev anchors k :: acc)

/-- Compress a sorted sequence using positional tracing with k anchors. -/
def compress (S : List ℕ) (k : ℕ) : PositionalCompression :=
  let anchors := make_anchors S k
  { elements := compress_aux S none anchors k [], anchors := anchors, k := k }

/-! ## Reconstruction -/

/-- Decode a single encoded element given the current state.
    This is exactly the per-element logic of `reconstruct_aux`, factored out
    so decode correctness can be proven separately from the accumulator
    structure. -/
def decodeOne (prev : Option ℕ) (anchors : List ℕ) (e : EncodedElement) : Option ℕ :=
  match e.rep_type with
  | RepType.raw => if e.payload ≥ 0 then some e.payload.toNat else none
  | RepType.delta =>
      prev.bind fun p =>
        let d := e.payload
        if d ≥ 0 then some (p + d.toNat)
        else if Int.natAbs d ≤ p then some (p - Int.natAbs d)
        else none
  | RepType.anchor =>
      let i := unpack_idx e.payload
      let off := unpack_offset e.payload
      anchors[i]?.bind fun av =>
        if off ≥ 0 then some (av + off.toNat)
        else if Int.natAbs off ≤ av then some (av - Int.natAbs off)
        else none

/-- Auxiliary reconstruction function with explicit state.
    Processes `remaining` encoded elements, tracking `prev`, accumulating into `acc`.
    Uses the fixed anchor table from `pc`. Returns none on corrupted data. -/
def reconstruct_aux (remaining : List EncodedElement) (prev : Option ℕ)
                    (anchors : List ℕ)
                    (acc : List ℕ) : Option (List ℕ) :=
  match remaining with
  | [] => some acc.reverse
  | e :: rest =>
    match decodeOne prev anchors e with
    | none => none
    | some v => reconstruct_aux rest (some v) anchors (v :: acc)

/-- Reconstruct the original sequence from a compressed representation.
    Returns none if reconstruction fails (corrupted data). -/
def reconstruct (pc : PositionalCompression) : Option (List ℕ) :=
  reconstruct_aux pc.elements none pc.anchors []

/-! ## Sorted Predicate -/

/-- A list is sorted (non-decreasing). Defined recursively to avoid import issues. -/
def IsSorted (S : List ℕ) : Prop :=
  match S with
  | [] => True
  | [x] => True
  | x :: y :: rest => x ≤ y ∧ IsSorted (y :: rest)

/-- Arithmetic lemma: delta roundtrip preserves value.
    For sorted sequences, s_{i+1} ≥ s_i, so the delta is non-negative and
    prev + (s - prev) = s. -/
theorem delta_roundtrip_sorted (prev s : ℕ) (h_le : prev ≤ s) :
    prev + ((s : ℤ) - prev).toNat = s := by
  have h_nonneg : 0 ≤ (s : ℤ) - prev := by omega
  simp [Int.toNat_of_nonneg h_nonneg]
  omega

/-- Arithmetic lemma: anchor roundtrip with non-negative offset.
    If s ≥ a, then encoding s as anchor reference to a and decoding gives back s. -/
theorem anchor_roundtrip_nonneg (a s : ℕ) (h_le : a ≤ s) :
    let off := (s : ℤ) - a
    0 ≤ off ∧ off.toNat = s - a ∧ a + off.toNat = s := by
  intro off
  dsimp [off]
  have h_nonneg : 0 ≤ (s : ℤ) - a := by omega
  constructor
  · exact h_nonneg
  · simp [Int.toNat_of_nonneg h_nonneg]
    omega

/-! ## Token Decoding Correctness (splitting correctness from cost-based choice) -/

/-- Raw token decodes correctly, for any state and anchor table. -/
theorem decode_raw_correct (s : ℕ) (prev : Option ℕ) (anchors : List ℕ) :
    decodeOne prev anchors { rep_type := RepType.raw, payload := (s : ℤ) } = some s := by
  dsimp [decodeOne]

/-- Delta token decodes correctly when `prev ≤ s` (non-negative delta).
    The encoder computes payload = s - prev; the decoder computes prev + (s - prev) = s. -/
theorem decode_delta_correct_sorted (prev s : ℕ) (h_le : prev ≤ s) (anchors : List ℕ) :
    decodeOne (some prev) anchors { rep_type := RepType.delta, payload := (s : ℤ) - prev } = some s := by
  dsimp [decodeOne]
  have h_nonneg : 0 ≤ (s : ℤ) - prev := by omega
  simp_all [Int.toNat_of_nonneg h_nonneg]

/-- Delta token decodes correctly when `s < prev` (negative delta case).
    The encoder computes payload = s - prev < 0; the decoder computes prev - |s - prev| = s.
    Note: this works for ANY prev, sorted or not — the decoder's negative branch
    handles it unconditionally. -/
theorem decode_delta_correct_neg (prev s : ℕ) (h_lt : s < prev) (anchors : List ℕ) :
    decodeOne (some prev) anchors { rep_type := RepType.delta, payload := (s : ℤ) - prev } = some s := by
  dsimp [decodeOne]
  have h_neg : (s : ℤ) - prev < 0 := by omega
  have h_abs_eq : Int.natAbs ((s : ℤ) - prev) = prev - s := by
    rw [Int.natAbs_natCast_sub_natCast_of_le (by omega)]
  have h_bound : (prev - s : ℕ) ≤ prev := by omega
  split_ifs with h_ge
  · exfalso
    omega
  · have h_arith : prev - (prev - s) = s := by
      have h_le : s ≤ prev := by omega
      simp [Nat.sub_sub_self h_le]
    rw [h_abs_eq, h_arith]
  · exfalso
    omega

/-- Anchor token decodes correctly when the anchor value `av ≤ s` (non-negative offset).
    The encoder computes offset = s - av; the decoder computes av + (s - av) = s.
    Requires that the anchor at index i is indeed av and that pack/unpack roundtrips. -/
theorem decode_anchor_correct_nonneg (prev : Option ℕ) (anchors : List ℕ) (av s : ℕ) (i : ℕ)
    (h_le : av ≤ s)
    (h_unpack_roundtrip : unpack_idx (pack_anchor i ((s : ℤ) - av)) = i ∧
                          unpack_offset (pack_anchor i ((s : ℤ) - av)) = (s : ℤ) - av)
    (h_anchor_at_i : anchors[i]? = some av) :
    decodeOne prev anchors { rep_type := RepType.anchor,
                             payload := pack_anchor i ((s : ℤ) - av) } = some s := by
  dsimp [decodeOne]
  simp_all [h_unpack_roundtrip, h_anchor_at_i]

/-- Anchor token decodes correctly when `s < av` (negative offset case).
    The encoder computes offset = s - av < 0; the decoder computes av - |s - av| = s.
    Mirror of `decode_anchor_correct_nonneg`; works for any prev and any anchors. -/
theorem decode_anchor_correct_neg (prev : Option ℕ) (anchors : List ℕ) (av s : ℕ) (i : ℕ)
    (h_lt : s < av)
    (h_unpack_roundtrip : unpack_idx (pack_anchor i ((s : ℤ) - av)) = i ∧
                          unpack_offset (pack_anchor i ((s : ℤ) - av)) = (s : ℤ) - av)
    (h_anchor_at_i : anchors[i]? = some av) :
    decodeOne prev anchors { rep_type := RepType.anchor,
                             payload := pack_anchor i ((s : ℤ) - av) } = some s := by
  dsimp [decodeOne]
  have h_abs_eq : Int.natAbs ((s : ℤ) - av) = av - s := by
    rw [Int.natAbs_natCast_sub_natCast_of_le (by omega)]
  simp_all [h_unpack_roundtrip, h_anchor_at_i, h_abs_eq]
  <;> omega

/-! ## Sentinel Pathologies Are Unreachable Under the Cost Bound -/

/-- For any `f`, mapping over `none` and taking the default yields the sentinel.
    Reduced in two steps: a single `rfl` on the composed `map`/`getD` triggers a
    unification blowup, so each layer is reduced separately. -/
theorem option_map_none_getD {α : Type} (f : α → ℕ) :
    (Option.map f (none : Option α)).getD COST_INF = COST_INF := by
  have h1 : Option.map f (none : Option α) = (none : Option ℕ) := rfl
  rw [h1]
  rfl

/-- With `prev = none`, delta encoding is never chosen when raw costs stay below
    the sentinel. Without this, a first element with `raw_cost s ≥ COST_INF` would
    be encoded as a delta with payload 0 and no previous value to decode against —
    the reason the main theorem carries an explicit domain hypothesis. -/
theorem choose_repr_ne_delta_of_none (s : ℕ) (anchors : List ℕ) (k : ℕ)
    (h_cost : raw_cost s < COST_INF) :
    choose_repr s none anchors k ≠ RepType.delta := by
  intro h
  simp only [choose_repr] at h
  -- with prev = none the delta cost is the sentinel itself
  have hc : ((none : Option ℕ).map (fun p => delta_cost ((s : ℤ) - p))).getD COST_INF = COST_INF :=
    option_map_none_getD (fun p => delta_cost ((s : ℤ) - p))
  rw [hc] at h
  by_cases hca : raw_cost s ≤ (if k = 0 then COST_INF
      else nearest_anchor s anchors |>.map (fun (_, off) => anchor_cost off k) |>.getD COST_INF)
  · -- raw branch: outer condition holds, result is raw ≠ delta
    have hcond : raw_cost s ≤ COST_INF ∧ raw_cost s ≤ (if k = 0 then COST_INF
        else nearest_anchor s anchors |>.map (fun (_, off) => anchor_cost off k) |>.getD COST_INF) :=
      ⟨Nat.le_of_lt h_cost, hca⟩
    rw [ite_eq_left hcond] at h
    exact absurd h (by decide)
  · -- not raw: anchor cost < raw cost < COST_INF, so delta branch also fails → anchor ≠ delta
    have hlt : (if k = 0 then COST_INF
        else nearest_anchor s anchors |>.map (fun (_, off) => anchor_cost off k) |>.getD COST_INF) < raw_cost s := by
      omega
    have hcond : ¬(raw_cost s ≤ COST_INF ∧ raw_cost s ≤ (if k = 0 then COST_INF
        else nearest_anchor s anchors |>.map (fun (_, off) => anchor_cost off k) |>.getD COST_INF)) :=
      fun hc' => Nat.not_le.mpr hlt hc'.2
    rw [ite_eq_right hcond] at h
    have hinner : ¬(COST_INF ≤ (if k = 0 then COST_INF
        else nearest_anchor s anchors |>.map (fun (_, off) => anchor_cost off k) |>.getD COST_INF)) := by
      omega
    rw [ite_eq_right hinner] at h
    exact absurd h (by decide)

/-- When no nearest anchor exists, anchor encoding is never chosen under the cost
    bound. Without this, an element would be encoded as an anchor reference with
    payload 0 that cannot be unpacked — the second domain pathology. -/
theorem choose_repr_ne_anchor_of_none (s : ℕ) (prev : Option ℕ) (anchors : List ℕ) (k : ℕ)
    (h_cost : raw_cost s < COST_INF) (hn : nearest_anchor s anchors = none) :
    choose_repr s prev anchors k ≠ RepType.anchor := by
  intro h
  simp only [choose_repr] at h
  -- the anchor cost collapses to the sentinel when no nearest anchor exists
  have hA : (if k = 0 then COST_INF
        else nearest_anchor s anchors |>.map (fun (_, off) => anchor_cost off k) |>.getD COST_INF) = COST_INF := by
    by_cases hk : k = 0
    · rw [ite_eq_left hk]
    · rw [ite_eq_right hk, hn]
      exact option_map_none_getD (fun p : ℕ × ℤ => anchor_cost p.2 k)
  rw [hA] at h
  -- case split on whether raw fits within the delta cost
  set c_delta := (prev.map (fun p => delta_cost ((s : ℤ) - p))).getD COST_INF with hc_delta_def
  by_cases hcd : raw_cost s ≤ c_delta
  · -- raw branch: result is raw ≠ anchor
    have hcond : raw_cost s ≤ c_delta ∧ raw_cost s ≤ COST_INF := ⟨hcd, Nat.le_of_lt h_cost⟩
    rw [ite_eq_left hcond] at h
    exact absurd h (by decide)
  · -- c_delta < raw cost < COST_INF: inner condition holds → delta ≠ anchor
    have hcond : ¬(raw_cost s ≤ c_delta ∧ raw_cost s ≤ COST_INF) := by
      intro hc'; exact Nat.not_le.mpr (by omega) hc'.1
    rw [ite_eq_right hcond] at h
    have hinner : c_delta ≤ COST_INF := by omega
    rw [ite_eq_left hinner] at h
    exact absurd h (by decide)

/-! ## Supporting Lemmas -/

/-- Anchors are always elements of the original sequence. -/
theorem anchors_subset_sequence (S : List ℕ) (k : ℕ) :
    ∀ a ∈ make_anchors S k, a ∈ S := by
  intro a ha
  -- Case analysis on the definition of make_anchors
  by_cases h_k_zero : k = 0
  · -- k = 0: make_anchors returns []
    have h_empty : make_anchors S k = [] := by simp [make_anchors, h_k_zero]
    rw [h_empty] at ha
    cases ha  -- a ∈ [] is impossible
  · by_cases h_k_ge : k ≥ S.length
    · -- k ≥ S.length: make_anchors returns S
      have h_eq : make_anchors S k = S := by simp [make_anchors, h_k_zero, h_k_ge]
      rw [h_eq] at ha
      exact ha
    · -- 0 < k < S.length: each anchor is S[idx]! for valid idx
      have h_make : make_anchors S k = List.map (fun j => S[(j * S.length) / k]!) (List.range k) := by
        simp [make_anchors, h_k_zero, not_le.mpr (lt_of_not_ge h_k_ge)]
      rw [h_make] at ha
      -- Membership in mapped list gives us a preimage
      rcases List.mem_map.mp ha with ⟨j, hj_in_range, rfl⟩
      have hj_lt_k : j < k := by simp [List.mem_range] at hj_in_range; exact hj_in_range
      -- Show the computed index is valid
      have h_idx_valid : (j * S.length) / k < S.length := by
        apply Nat.div_lt_of_lt_mul
        nlinarith [hj_lt_k]
      -- Prove helper: indexed access returns a list member
      have h_helper : ∀ (l : List ℕ) (i : ℕ), i < l.length → l[i]! ∈ l := by
        intro l i hi
        induction' l with x xs ih generalizing i
        · cases hi  -- i < 0 is impossible for naturals
        · cases i with
          | zero => simp [List.getElem_cons_zero]
          | succ i' =>
            have h_i'_valid : i' < xs.length := by
              simp [List.length_cons] at hi
              omega
            have h_sub : xs[i']! ∈ xs := ih i' h_i'_valid
            simp [List.getElem_cons_succ] at *
            exact Or.inr h_sub
      exact h_helper S ((j * S.length) / k) h_idx_valid

/-- For sorted S, delta is always non-negative. -/
theorem delta_nonnegative_when_sorted
    (S : List ℕ) (h_sorted : IsSorted S)
    (i : ℕ) (hi : i + 1 < S.length) :
    0 ≤ (S[i+1]! - S[i]!) := by
  -- For natural numbers, subtraction is truncated at 0, so this is always true.
  -- The sortedness condition would matter for integer subtraction.
  exact Nat.zero_le _

/-- The packed anchor representation roundtrips for valid indices and offsets. -/
theorem anchor_pack_roundtrip (idx : ℕ) (offset : ℤ)
    (h_off : Int.natAbs offset < 2 ^ 63) :
    unpack_idx (pack_anchor idx offset) = idx ∧
    unpack_offset (pack_anchor idx offset) = offset := by
  have h_pow_pos : (0 : ℤ) < 2 ^ 64 := by decide
  -- Helper: (a*b + c) / b = a when 0 ≤ c < b and a ≥ 0
  have h_div_prop : ∀ (a c b : ℤ), 0 < b → 0 ≤ a → 0 ≤ c → c < b → ((a * b + c) / b) = a := by
    intro a c b hb ha_nonneg hc_nonneg hc_lt
    have h_abs_b : |b| = b := by rw [abs_of_nonneg (le_of_lt hb)]
    -- Use ediv_emod_unique'': x/b = q ∧ x%b = r ↔ r + b*q = x ∧ 0 ≤ r ∧ r < |b|
    have h_unique : (a * b + c) / b = a ∧ (a * b + c) % b = c ↔
                    c + b * a = a * b + c ∧ 0 ≤ c ∧ c < |b| := by
      apply Int.ediv_emod_unique''
      exact hb.ne'
    have h_forward : (c + b * a = a * b + c ∧ 0 ≤ c ∧ c < |b|) → ((a * b + c) / b = a) := by
      intro h
      rw [← h_unique] at h
      exact h.1
    have h_rhs : c + b * a = a * b + c ∧ 0 ≤ c ∧ c < |b| := by
      constructor
      · ring
      · constructor
        · exact hc_nonneg
        · rw [h_abs_b]; exact hc_lt
    exact h_forward h_rhs
  -- Helper: (a*b + c) % b = c when 0 ≤ c < b and a ≥ 0
  have h_mod_prop : ∀ (a c b : ℤ), 0 < b → 0 ≤ a → 0 ≤ c → c < b → ((a * b + c) % b) = c := by
    intro a c b hb ha_nonneg hc_nonneg hc_lt
    have h_abs_b : |b| = b := by rw [abs_of_nonneg (le_of_lt hb)]
    have h_unique : (a * b + c) / b = a ∧ (a * b + c) % b = c ↔
                    c + b * a = a * b + c ∧ 0 ≤ c ∧ c < |b| := by
      apply Int.ediv_emod_unique''
      exact hb.ne'
    have h_rhs : c + b * a = a * b + c ∧ 0 ≤ c ∧ c < |b| := by
      constructor
      · ring
      · constructor
        · exact hc_nonneg
        · rw [h_abs_b]; exact hc_lt
    exact (h_unique.mpr h_rhs).2

  constructor
  · -- Prove unpack_idx recovers idx
    by_cases hneg : offset < 0
    · -- offset < 0: off_u = offset + 2^64
      have h_off_neg_bounds : -(2 ^ 63 : ℤ) < offset := by
        linarith [show |offset| = -offset from abs_of_neg hneg, h_off]
      have h_off_u_range : 0 ≤ (offset + 2 ^ 64 : ℤ) ∧ (offset + 2 ^ 64 : ℤ) < 2 ^ 64 := by
        constructor <;> linarith [h_off_neg_bounds]
      -- packed = idx * 2^64 + (offset + 2^64), with 0 ≤ offset+2^64 < 2^64
      have h_div : ((idx : ℤ) * 2 ^ 64 + (offset + 2 ^ 64)) / 2 ^ 64 = (idx : ℤ) := by
        exact h_div_prop (idx : ℤ) (offset + 2 ^ 64) (2 ^ 64) h_pow_pos (show (0 : ℤ) ≤ idx from Nat.cast_nonneg idx) h_off_u_range.1 h_off_u_range.2
      simp [unpack_idx, pack_anchor] at *
      split_ifs <;> try { linarith [hneg] } <;>
        (try { rw [h_div]; simp }) <;>
        (try { omega })
    · -- offset ≥ 0: off_u = offset
      have h_off_nonneg : 0 ≤ offset := by linarith [hneg]
      have h_off_range : 0 ≤ (offset : ℤ) ∧ (offset : ℤ) < 2 ^ 64 := by
        constructor
        · exact h_off_nonneg
        · linarith [show |offset| = offset from abs_of_nonneg h_off_nonneg, h_off]
      have h_div : ((idx : ℤ) * 2 ^ 64 + offset) / 2 ^ 64 = (idx : ℤ) := by
        exact h_div_prop (idx : ℤ) offset (2 ^ 64) h_pow_pos (show (0 : ℤ) ≤ idx from Nat.cast_nonneg idx) h_off_range.1 h_off_range.2
      simp [unpack_idx, pack_anchor] at *
      split_ifs <;> try { linarith [hneg] } <;>
        (try { rw [h_div]; simp }) <;>
        (try { omega })
  · -- Prove unpack_offset recovers offset
    by_cases hneg : offset < 0
    · -- offset < 0: off_u = offset + 2^64 ≥ 2^63
      have h_off_neg_bounds : -(2 ^ 63 : ℤ) < offset := by
        linarith [show |offset| = -offset from abs_of_neg hneg, h_off]
      have h_off_u_range : 0 ≤ (offset + 2 ^ 64 : ℤ) ∧ (offset + 2 ^ 64 : ℤ) < 2 ^ 64 := by
        constructor <;> linarith [h_off_neg_bounds]
      have h_off_u_ge_63 : 2 ^ 63 ≤ (offset + 2 ^ 64 : ℤ) := by
        linarith [show |offset| = -offset from abs_of_neg hneg, h_off]
      -- packed % 2^64 = offset + 2^64
      have h_mod : ((idx : ℤ) * 2 ^ 64 + (offset + 2 ^ 64)) % 2 ^ 64 = offset + 2 ^ 64 := by
        exact h_mod_prop (idx : ℤ) (offset + 2 ^ 64) (2 ^ 64) h_pow_pos (show (0 : ℤ) ≤ idx from Nat.cast_nonneg idx) h_off_u_range.1 h_off_u_range.2
      -- unpack_offset: raw ≥ 2^63, so returns raw - 2^64 = offset
      simp [unpack_offset, pack_anchor] at *
      split_ifs <;> try { linarith [hneg] } <;>
        (try { rw [h_mod]; linarith }) <;>
        (try { omega })
    · -- offset ≥ 0: off_u = offset < 2^63
      have h_off_nonneg : 0 ≤ offset := by linarith [hneg]
      have h_off_range : 0 ≤ (offset : ℤ) ∧ (offset : ℤ) < 2 ^ 64 := by
        constructor
        · exact h_off_nonneg
        · linarith [show |offset| = offset from abs_of_nonneg h_off_nonneg, h_off]
      -- packed % 2^64 = offset
      have h_mod : ((idx : ℤ) * 2 ^ 64 + offset) % 2 ^ 64 = offset := by
        exact h_mod_prop (idx : ℤ) offset (2 ^ 64) h_pow_pos (show (0 : ℤ) ≤ idx from Nat.cast_nonneg idx) h_off_range.1 h_off_range.2
      -- unpack_offset: raw < 2^63, so returns raw = offset
      simp [unpack_offset, pack_anchor] at *
      split_ifs <;> try { linarith [hneg] } <;>
        (try { rw [h_mod]; linarith }) <;>
        (try { omega })

/-! ## Nearest-Anchor Fold Invariant -/

/-- Fold invariant for `nearest_step`: after folding `pairs`, the resulting state is
    either the initial accumulator or was generated from some pair in `pairs`. -/
theorem nearest_fold_states (v : ℕ) :
    ∀ (pairs : List (ℕ × ℕ)) (acc st : Option ((ℕ × ℕ) × ℤ)),
      pairs.foldl (nearest_step v) acc = st →
      st = acc ∨ ∃ a i, (a, i) ∈ pairs ∧
        st = some ((Int.natAbs ((v : ℤ) - a), i), (v : ℤ) - a) := by
  intro pairs
  induction pairs with
  | nil =>
    intro acc st h
    exact Or.inl h.symm
  | cons p ps ih =>
    intro acc st h
    rw [List.foldl_cons] at h
    cases p with
    | mk a i =>
      cases acc with
      | none =>
        have h1 : nearest_step v (none : Option ((ℕ × ℕ) × ℤ)) (a, i) =
            some ((Int.natAbs ((v : ℤ) - a), i), (v : ℤ) - a) := rfl
        rw [h1] at h
        rcases ih _ st h with hke | ⟨a', i', hp, hst⟩
        · exact Or.inr ⟨a, i, List.Mem.head _, hke⟩
        · exact Or.inr ⟨a', i', List.mem_cons.mpr (Or.inr hp), hst⟩
      | some accv =>
        cases accv with
        | mk pair bo =>
          cases pair with
          | mk bd bi =>
            have h1 : nearest_step v (some (((bd, bi), bo) : (ℕ × ℕ) × ℤ)) (a, i) =
                if Int.natAbs ((v : ℤ) - a) < bd then
                  some ((Int.natAbs ((v : ℤ) - a), i), (v : ℤ) - a)
                else some (((bd, bi), bo)) := rfl
            rw [h1] at h
            split at h
            · rcases ih _ st h with hke | ⟨a', i', hp, hst⟩
              · exact Or.inr ⟨a, i, List.Mem.head _, hke⟩
              · exact Or.inr ⟨a', i', List.mem_cons.mpr (Or.inr hp), hst⟩
            · rcases ih _ st h with hke | ⟨a', i', hp, hst⟩
              · exact Or.inl hke
              · exact Or.inr ⟨a', i', List.mem_cons.mpr (Or.inr hp), hst⟩

/-- Shifting helper for the zip/range bridge: mapping successor then `+ off`
    is the same as mapping `+ (off + 1)`. -/
theorem map_succ_add (off : ℕ) : ∀ (t : List ℕ),
    (t.map Nat.succ).map (fun j => j + off) = t.map (fun j => j + (off + 1)) := by
  intro t
  induction t with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, ih]
    congr 1
    omega

/-- Bridge lemma: membership in `l.zip (range l.length)` identifies the pair's
    second component as a valid index into `l`. Stated with an offset so the
    induction goes through (the tail of a cons has shifted indices). -/
theorem mem_zip_range_add (l : List ℕ) :
    ∀ (off a i : ℕ),
      (a, i) ∈ l.zip ((List.range l.length).map (fun j => j + off)) →
      off ≤ i ∧ i < off + l.length ∧ l[i - off]? = some a := by
  induction l with
  | nil =>
    intro off a i h
    simp at h
  | cons x xs ih =>
    intro off a i h
    simp only [List.length_cons] at h
    have hrw : List.range (xs.length + 1) = 0 :: (List.range xs.length).map Nat.succ :=
      List.range_succ_eq_map
    rw [hrw] at h
    simp only [List.map_cons, List.zip_cons_cons, Nat.zero_add] at h
    rw [map_succ_add off] at h
    rw [List.mem_cons] at h
    rcases h with ⟨rfl, rfl⟩ | htail
    · -- pair is the head: a = x, i = off
      constructor
      · omega
      · constructor
        · simp only [List.length_cons]; omega
        · simp
    · obtain ⟨hlo, hhi, hget⟩ := ih (off + 1) a i htail
      constructor
      · omega
      · constructor
        · simp only [List.length_cons]; omega
        · have hsub : i - off = i - (off + 1) + 1 := by omega
          rw [hsub, List.getElem?_cons_succ]
          exact hget

/-- Specification of `nearest_anchor`: when it returns `(idx, off)`, then `idx` is a
    valid index into the anchor list and `off = v - anchors[idx]`. This is the fold
    invariant of `nearest_step` composed with the zip/range bridge. -/
theorem nearest_anchor_spec (v : ℕ) (anchors : List ℕ) :
    ∀ (idx : ℕ) (off : ℤ),
      nearest_anchor v anchors = some (idx, off) →
      ∃ a ∈ anchors, anchors[idx]? = some a ∧ off = (v : ℤ) - a := by
  intro idx off h
  dsimp [nearest_anchor] at h
  split at h
  · cases h  -- none = some (idx, off) is impossible
  · generalize hF : (anchors.zip (List.range anchors.length)).foldl (nearest_step v) none = st at h
    cases st with
    | none =>
      simp at h
    | some s =>
      cases s with
      | mk pair o =>
        cases pair with
        | mk d i' =>
          dsimp at h
          -- h : some (i', o) = some (idx, off)
          have hstates := nearest_fold_states v (anchors.zip (List.range anchors.length)) none (((d, i'), o)) hF
          rcases hstates with hnone | ⟨a, i2, hpair, hst⟩
          · cases hnone  -- some ((d, i'), o) = none is impossible
          · -- some ((d, i'), o) = some ((natAbs (v - a), i2), v - a)
            -- decompose the fold-state equality into component facts (reduce projections)
            have hp := Option.some.inj hst
            have hi2 : i' = i2 := by
              simpa using congrArg Prod.snd (congrArg Prod.fst hp)
            have ho2 : o = (v : ℤ) - a := by
              simpa using congrArg Prod.snd hp
            -- decompose h : some (i', o) = some (idx, off)
            have hIO := Option.some.inj h
            have h_i'_idx : i' = idx := congrArg Prod.fst hIO
            have h_o_off : o = off := congrArg Prod.snd hIO
            -- membership bridge: i2 indexes anchors and anchors[i2]? = some a
            have hnorm : ∀ (t : List ℕ), t.map (fun j => j + 0) = t := by
              intro t
              induction t with
              | nil => rfl
              | cons x xs ih => simp [ih]
            have hpair' : (a, i2) ∈ anchors.zip ((List.range anchors.length).map (fun j => j + 0)) := by
              rw [hnorm]
              exact hpair
            obtain ⟨_, hlen, hget⟩ := mem_zip_range_add anchors 0 a i2 hpair'
            refine ⟨a, ?_, ?_, ?_⟩
            · rw [List.mem_iff_getElem?]; exact ⟨i2, by simpa using hget⟩
            · -- anchors[idx]? = some a: idx = i2
              have hidx : idx = i2 := Eq.trans h_i'_idx.symm hi2
              rw [hidx]
              simpa using hget
            · -- off = (v : ℤ) - a
              rw [h_o_off.symm]
              exact ho2

/-! ## Head Decode Correctness -/

/-- The head element encoded by `encode_head` decodes back to its value, for any
    state and anchor table, inside the domain. This is where the cost bound does
    its work: it rules out the two sentinel pathologies (delta-without-prev and
    anchor-without-nearest), and the width bounds keep the two's-complement
    anchor packing in range. -/
theorem decode_encode_head (a : ℕ) (prev : Option ℕ) (anchors : List ℕ) (k : ℕ)
    (h_width : a < 2 ^ 63)
    (h_anch_width : ∀ x ∈ anchors, x < 2 ^ 63)
    (h_cost : raw_cost a < COST_INF) :
    decodeOne prev anchors (encode_head a prev anchors k) = some a := by
  dsimp [encode_head]
  cases hr : choose_repr a prev anchors k with
  | raw =>
    dsimp
    exact decode_raw_correct a prev anchors
  | delta =>
    cases prev with
    | none =>
      exfalso
      exact absurd hr (choose_repr_ne_delta_of_none a anchors k h_cost)
    | some p =>
      dsimp
      by_cases hle : p ≤ a
      · exact decode_delta_correct_sorted p a hle anchors
      · exact decode_delta_correct_neg p a (by omega) anchors
  | anchor =>
    cases hn : nearest_anchor a anchors with
    | none =>
      exfalso
      exact absurd hr (choose_repr_ne_anchor_of_none a prev anchors k h_cost hn)
    | some p =>
      obtain ⟨idx, off⟩ := p
      dsimp
      obtain ⟨av, hav_mem, hget, hoff⟩ := nearest_anchor_spec a anchors idx off hn
      have hbound : Int.natAbs off < 2 ^ 63 := by
        rw [hoff]
        have hav := h_anch_width av hav_mem
        omega
      have hrt := anchor_pack_roundtrip idx off hbound
      rw [hoff] at hrt
      rw [hoff]
      by_cases hle : av ≤ a
      · exact decode_anchor_correct_nonneg prev anchors av a idx hle hrt hget
      · exact decode_anchor_correct_neg prev anchors av a idx (by omega) hrt hget

/-! ## Accumulator Structure Lemmas -/

/-- The compression accumulator reverses into prefix order: folding `xs` onto
    `acc` produces `acc.reverse ++ compress_aux xs ... []`. Proved by induction
    with `prev` and `acc` generalized so the cons step can instantiate at
    `(some s, encode_head :: acc)`. -/
theorem compress_aux_acc_concat (xs : List ℕ) (prev : Option ℕ) (anchors : List ℕ) (k : ℕ)
    (acc : List EncodedElement) :
    compress_aux xs prev anchors k acc = acc.reverse ++ compress_aux xs prev anchors k [] := by
  induction xs generalizing prev acc with
  | nil => simp [compress_aux]
  | cons s rest ih =>
    have hL : compress_aux (s :: rest) prev anchors k acc =
        compress_aux rest (some s) anchors k (encode_head s prev anchors k :: acc) := rfl
    have hR : compress_aux (s :: rest) prev anchors k [] =
        compress_aux rest (some s) anchors k [encode_head s prev anchors k] := rfl
    rw [hL, hR]
    rw [ih (some s) (encode_head s prev anchors k :: acc),
        ih (some s) [encode_head s prev anchors k]]
    simp [List.reverse_cons, List.append_assoc]

/-- The reconstruction accumulator is independent of the initial `acc` up to
    prepending its reverse: decoding `elems` from `prev` with accumulator `acc`
    gives `acc.reverse ++ ds` exactly when decoding with the empty accumulator
    gives `some ds`. -/
theorem reconstruct_aux_acc_concat (elems : List EncodedElement) (prev : Option ℕ)
    (anchors : List ℕ) (acc : List ℕ) :
    reconstruct_aux elems prev anchors acc =
      match reconstruct_aux elems prev anchors [] with
      | none => none
      | some ds => some (acc.reverse ++ ds) := by
  induction elems generalizing prev acc with
  | nil => simp [reconstruct_aux]
  | cons e es ih =>
    have hL : reconstruct_aux (e :: es) prev anchors acc =
        match decodeOne prev anchors e with
        | none => none
        | some v => reconstruct_aux es (some v) anchors (v :: acc) := rfl
    have hR0 : reconstruct_aux (e :: es) prev anchors [] =
        match decodeOne prev anchors e with
        | none => none
        | some v => reconstruct_aux es (some v) anchors [v] := rfl
    rw [hL, hR0]
    cases hd : decodeOne prev anchors e with
    | none => simp [hd]
    | some v =>
      simp only [hd]
      rw [ih (some v) (v :: acc), ih (some v) [v]]
      cases hx : reconstruct_aux es (some v) anchors [] with
      | none => simp [hx]
      | some ds =>
        simp only [hx]
        simp [List.reverse_cons, List.append_assoc]

/-! ## Stateful Induction Lemma -/

/-- The core losslessness lemma, with the state universally quantified INSIDE the
    statement so the induction hypothesis can be instantiated at `some a` in the
    cons step.

    Domain hypotheses (mirroring the Rust implementation's bounded-width i128
    arithmetic):
    * `h_width`: every sequence value fits in signed 64-bit range, keeping the
      two's-complement anchor packing in range;
    * `h_anch_width`: every anchor value likewise;
    * `h_cost`: every raw cost stays below the COST_INF sentinel, which rules out
      the two pathologies where delta/anchor encoding is chosen but cannot be
      decoded (see `choose_repr_ne_delta_of_none`, `choose_repr_ne_anchor_of_none`).

    Sortedness is not needed: all three representation types decode
    unconditionally inside the domain. -/
theorem compress_reconstruct_aux_lossless
    (xs : List ℕ) (anchors : List ℕ) (k : ℕ)
    (h_width : ∀ s ∈ xs, s < 2 ^ 63)
    (h_anch_width : ∀ a ∈ anchors, a < 2 ^ 63)
    (h_cost : ∀ s ∈ xs, raw_cost s < COST_INF) :
    ∀ (prev : Option ℕ),
      reconstruct_aux (compress_aux xs prev anchors k []) prev anchors [] = some xs := by
  revert h_width h_cost
  induction xs with
  | nil =>
    intro _ _ prev
    simp [compress_aux, reconstruct_aux]
  | cons a rest ih =>
    intro h_width h_cost prev
    have hw : ∀ s ∈ rest, s < 2 ^ 63 := fun s hs => h_width s (List.mem_cons.mpr (Or.inr hs))
    have hc : ∀ s ∈ rest, raw_cost s < COST_INF := fun s hs => h_cost s (List.mem_cons.mpr (Or.inr hs))
    have hIH := ih hw hc (some a)
    -- compression split: head element first, then the recursive compression
    have hsplit : compress_aux (a :: rest) prev anchors k [] =
        encode_head a prev anchors k :: compress_aux rest (some a) anchors k [] := by
      have h1 : compress_aux (a :: rest) prev anchors k [] =
          compress_aux rest (some a) anchors k [encode_head a prev anchors k] := rfl
      rw [h1, compress_aux_acc_concat rest (some a) anchors k [encode_head a prev anchors k]]
      simp
    rw [hsplit]
    -- reconstruction step: decode the head element, then recurse
    have hstep : reconstruct_aux (encode_head a prev anchors k :: compress_aux rest (some a) anchors k []) prev anchors [] =
        match decodeOne prev anchors (encode_head a prev anchors k) with
        | none => none
        | some v => reconstruct_aux (compress_aux rest (some a) anchors k []) (some v) anchors (v :: []) := rfl
    rw [hstep]
    have hdecode : decodeOne prev anchors (encode_head a prev anchors k) = some a :=
      decode_encode_head a prev anchors k
        (h_width a (List.Mem.head _)) h_anch_width (h_cost a (List.Mem.head _))
    rw [hdecode]
    dsimp
    -- accumulator relation + induction hypothesis
    rw [reconstruct_aux_acc_concat (compress_aux rest (some a) anchors k []) (some a) anchors [a]]
    rw [hIH]
    simp

/-! ## Main Theorem -/

/-- Losslessness: compression followed by reconstruction yields the original,
    for every sequence inside the formalization's domain.

    Sortedness is not required — it is what makes delta encoding pay off, but
    losslessness holds for any input whose values and costs stay inside the
    bounded-width range mirrored from the Rust implementation.

    This is a corollary of the stateful induction lemma at the initial state. -/
theorem positional_compress_lossless
    (S : List ℕ) (k : ℕ)
    (h_width : ∀ s ∈ S, s < 2 ^ 63)
    (h_cost : ∀ s ∈ S, raw_cost s < COST_INF) :
    let pc := compress S k
    reconstruct pc = some S := by
  intro pc
  -- By definition, compress S k uses anchors = make_anchors S k and starts with prev = none
  -- reconstruct pc uses the same anchors and starts with prev = none
  -- So this is exactly compress_reconstruct_aux_lossless at prev = none
  change reconstruct_aux (compress_aux S none (make_anchors S k) k []) none (make_anchors S k) [] = some S
  exact compress_reconstruct_aux_lossless S (make_anchors S k) k h_width
    (fun a ha => h_width a (anchors_subset_sequence S k a ha)) h_cost none

/-! ## Complexity Notes -/
-- Compression: O(n·k) — nearest_anchor is O(k) per element
-- Reconstruction: O(n) — single pass with constant work per element
-- Space: O(n + k) for the encoded elements and anchor set