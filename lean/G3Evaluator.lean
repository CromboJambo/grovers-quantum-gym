import PvsNP

/-!
# G3 evaluator: SimpleTM formula evaluator for `SAT_in_NP`

Work file for repair-plan gap **G3** (discharging the `?sim` sorry of
`SAT_in_NP`, `PvsNP.lean:5130`). Architecture and increment plan:
`docs/state/g3-evaluator-design.md` (v2).

Epistemology follows `CookLevinControls.lean`: every subroutine lands as
delta-table definition → `native_decide` controls on tiny instances → formal
lemmas. Controls *suggest* correctness, never prove it — but they catch broken
gadgets before formal induction wastes effort on them.

Note: `stepN` is noncomputable, so trajectory controls iterate the computable
`Config.step` via `runSteps` below (a definitional twin of `stepN`), bridged by
`runSteps_eq_stepN`.

## Landed milestones

- **G3.0** (this file): header-scan phase S2 — walk right from position 0
  through `false` cells until the `pairEncode` separator (`true`) is read, then
  accept. On its own this accepts every `pairEncode w c` (the separator always
  exists); its value is validating the phase-state pattern and the control
  harness against real tape geometry before the counter/parser phases are added.
- **G3.1** (this file): counter subroutine S1 — binary increment (`incTM`, with
  the first formal lemma of the series, `incTM_increment`), bounded zero-test
  (`zeroTestTM`), and a toy interleaved-band copy (`copyTM`). Increment and
  zero-test/copy are control-validated prototypes; scratch *organization*
  (§5.2) stays open until G3.3. See the G3.1 section below.
- **G3.2a** (this file): parser S3 first step — `scanLenPrefTM` terminator
  walker with consumed-cell marking (design doc §9). Design investigation
  recorded in §9: decoder leniency correction, exact-match divergence tapes,
  monotonicity → marking legality, shuttle-distance problem (open). See the
  G3.2a section below.
-/

/-! ## Control harness -/

/-- Computable twin of `stepN`: iterate `Config.step` exactly T times from the
    initial configuration. Structurally recursive, so it compiles for
    `native_decide` (unlike the noncomputable `stepN`). -/
def runSteps (M : SimpleTM) (tape : BitString) : ℕ → Config M
  | 0 => Config.initial M tape
  | T + 1 => (runSteps M tape T).step M

theorem runSteps_eq_stepN (M : SimpleTM) (tape : BitString) :
    ∀ T : ℕ, runSteps M tape T = stepN M tape T := by
  intro T
  induction T with
  | zero => rfl
  | succ k ih =>
    show (runSteps M tape k).step M = (stepN M tape k).step M
    rw [ih]

/-! ## G3.0: header-scan phase machine (design doc §5, S2) -/

/-- Two states: state 0 scans right through `false` cells rewriting them; on
    reading `true` (the pairEncode separator at position p) it enters accept
    state 1 and steps into the w region. State 1 is a harmless self-loop (the
    full evaluator will only reach acceptance at the very end, after
    evaluation — this milestone machine exists to validate the pattern). -/
def headerScanTM : SimpleTM := {
  q := 2,
  start := ⟨0, by decide⟩,
  accept := ⟨1, by decide⟩,
  blank := false,
  delta := fun q s =>
    match q.val with
    | 0 => if s
             then (⟨1, by decide⟩, true, HeadDir.R)   -- separator found → accept
             else (⟨0, by decide⟩, false, HeadDir.R)  -- keep scanning
    | _ => (⟨1, by decide⟩, s, HeadDir.R)             -- post-accept self-loop
}

/-! ## Controls -/

-- pairEncode [true] [] = [F, T, T]: separator at position 1.
private def ex1 : BitString := pairEncode [true] []

-- pairEncode [] [false] = [T, F]: separator at position 0 (empty w).
private def ex0 : BitString := pairEncode [] [false]

-- pairEncode [F,F,T] [T] = [F,F,F,T,F,F,T,T]: separator at position 3.
private def ex3 : BitString := pairEncode [false, false, true] [true]

-- No separator anywhere: the scan must loop forever without accepting.
private def noSep : BitString := [false, false, false]

/-- Positive control (p = 1): accepts after stepping over the single header zero. -/
theorem ctrl_scan_ex1_accepts :
    (runSteps headerScanTM ex1 2).isAccepting = true := by native_decide

/-- Trajectory shape: after 1 step still scanning at position 1; acceptance
    happens exactly at the separator cell, not before. -/
theorem ctrl_scan_ex1_midscan :
    (runSteps headerScanTM ex1 1).isAccepting = false ∧
    (runSteps headerScanTM ex1 1).head = 1 := by native_decide

/-- Positive control (p = 0): immediate acceptance at position 0. -/
theorem ctrl_scan_ex0_accepts :
    (runSteps headerScanTM ex0 1).isAccepting = true := by native_decide

/-- Positive control (p = 3): accepts after 4 steps, head advanced into w. -/
theorem ctrl_scan_ex3_accepts :
    (runSteps headerScanTM ex3 4).isAccepting = true ∧
    (runSteps headerScanTM ex3 4).head = 4 := by native_decide

/-- Negative control: a tape with no separator never accepts, and the head
    advances monotonically (scan loop is well-behaved). -/
theorem ctrl_scan_noSep_loops :
    (runSteps headerScanTM noSep 5).isAccepting = false ∧
    (runSteps headerScanTM noSep 5).head = 5 := by native_decide

/-- The harness agrees with the real semantics. -/
example (M : SimpleTM) (tape : BitString) (T : ℕ) :
    runSteps M tape T = stepN M tape T := runSteps_eq_stepN M tape T

/-! ## G3.1: counter subroutine (design doc §5, S1)

Binary increment / zero-test / copy prototypes on scratch. Per the house rule
(§7), each lands as a delta-table definition validated by `native_decide`
controls; increment additionally carries the first *formal* lemma of the G3
series (`incTM_increment`). Scratch *organization* (§5.2 — where persistent
regions live on a real `pairEncode` tape) stays open until G3.3; the machines
below use the simplest tractable geometry so the logic can be validated and
proved independently of that decision. The ripple δ never references tape
positions, so increment correctness is layout-independent and transfers to any
base once an approach phase positions the head (G3.5). -/

/-- Bit held at cell `i` when the counter is presented LSB-first as `bs`
    (cells at or past `bs.length` read blank). -/
def origBit (bs : BitString) (i : ℕ) : Bool :=
  if i < bs.length then bs[i]! else false

/-- Length of the maximal `true`-prefix of an LSB-first bit list: the number of
    carry steps a binary increment must perform before the ripple resolves. -/
def onesPrefix : BitString → ℕ
  | [] => 0
  | true :: rest => onesPrefix rest + 1
  | false :: _ => 0

theorem onesPrefix_cons_true (rest : BitString) :
    onesPrefix (true :: rest) = onesPrefix rest + 1 := rfl

theorem onesPrefix_cons_false (rest : BitString) :
    onesPrefix (false :: rest) = 0 := rfl

/-- Reading cell `0` of a cons bit list yields the head bit. -/
theorem origBit_cons_zero (b : Bool) (rest : BitString) :
    origBit (b :: rest) 0 = b := by
  simp [origBit]

/-- Reading cell `k+1` of a cons bit list is reading cell `k` of the tail. -/
theorem origBit_cons_succ (b : Bool) (rest : BitString) (k : ℕ) :
    origBit (b :: rest) (k + 1) = origBit rest k := by
  simp [origBit]

/-- Every cell strictly inside the `true`-prefix reads `1`. -/
theorem origBit_eq_true_of_lt_onesPrefix (bs : BitString) :
    ∀ j < onesPrefix bs, origBit bs j = true := by
  induction bs with
  | nil => intro j hj; simp [onesPrefix] at hj
  | cons b rest ih =>
    cases b with
    | false => intro j hj; simp [onesPrefix_cons_false] at hj
    | true =>
      intro j hj
      rw [onesPrefix_cons_true] at hj
      cases j with
      | zero => exact origBit_cons_zero true rest
      | succ j' =>
        rw [origBit_cons_succ]
        exact ih j' (by omega)

/-- The cell where the carry ripple stops reads `0` (or is blank past the tape). -/
theorem origBit_onesPrefix_eq_false (bs : BitString) :
    origBit bs (onesPrefix bs) = false := by
  induction bs with
  | nil => simp [origBit, onesPrefix]
  | cons b rest ih =>
    cases b with
    | false => simp [onesPrefix_cons_false, origBit]
    | true =>
      rw [onesPrefix_cons_true, origBit_cons_succ]
      exact ih

/-! ### Increment -/

/-- Counter machine: ripple binary increment. Cell `i` holds bit `i` of the value
    (LSB at cell 0); the head starts on the LSB in state 0 (`qRun`). A `1` read is
    flipped to `0` and the carry moves right; a `0` read becomes `1`, resolving the
    carry, and the machine halts in accept state 1 (`qHalt`). Prototype geometry:
    the counter coincides with the input tape (base 0) so `Config.initial` loads it
    directly; the δ never references positions, so correctness is layout-independent. -/
def incTM : SimpleTM := {
  q := 2,
  start := ⟨0, by decide⟩,
  accept := ⟨1, by decide⟩,
  blank := false,
  delta := fun q s =>
    match q.val with
    | 0 => if s
             then (⟨0, by decide⟩, false, HeadDir.R)   -- carry: 1 → 0, move right
             else (⟨1, by decide⟩, true, HeadDir.R)    -- resolve: 0 → 1, halt
    | _ => (⟨1, by decide⟩, s, HeadDir.R)              -- parked in qHalt
}

/-- Every `incTM` transition moves the head right: all δ branches return `R`. -/
theorem incTM_delta_dir_R (q : Fin 2) (s : Bool) : (incTM.delta q s).2.2 = HeadDir.R := by
  have hq : q.val = 0 ∨ q.val = 1 := by
    have := q.isLt
    omega
  cases hq with
  | inl h =>
    have : q = ⟨0, by decide⟩ := Fin.eq_of_val_eq (by simp [h])
    subst this; simp [incTM]; split <;> rfl
  | inr h =>
    have : q = ⟨1, by decide⟩ := Fin.eq_of_val_eq (by simp [h])
    subst this; simp [incTM]

/-- Every `incTM` step moves the head one cell right. -/
theorem incTM_step_head (c : Config incTM) : (c.step incTM).head = c.head + 1 := by
  by_cases h : (incTM.delta c.state (Config.tapeAt incTM c c.head)).2.2 = HeadDir.L
  · exfalso
    have hR := incTM_delta_dir_R c.state (Config.tapeAt incTM c c.head)
    exact absurd (h.symm.trans hR) (by decide)
  · rw [Config.step_head, ite_eq_right h]

/-- The initial tape reads exactly the presented bits. -/
theorem tapeAt_initial_incTM (bs : BitString) (i : ℕ) :
    Config.tapeAt incTM (Config.initial incTM bs) i = origBit bs i := by
  simp [Config.tapeAt, Config.initial, origBit, incTM]

/-! #### Increment controls

Concrete `native_decide` sanity checks on the δ table. `incTM_increment` below proves
correctness for *all* inputs; these controls are the cheap regression guard that the
delta table does what the proof assumes before any formal reasoning leans on it. -/

/-- Control: `1 + 1 = 2`. LSB-first `[true]` (value 1) increments to `[false, true]`
    (value 2): one carry step flips the LSB, the second resolves onto blank and halts. -/
theorem ctrl_inc_1_plus_1 :
    (runSteps incTM [true] 2).state.val = 1 ∧
    (runSteps incTM [true] 2).head = 2 ∧
    Config.tapeAt incTM (runSteps incTM [true] 2) 0 = false ∧
    Config.tapeAt incTM (runSteps incTM [true] 2) 1 = true := by
  native_decide

/-- Control: `3 + 1 = 4`. `[true, true]` (value 3) has a two-cell carry prefix; after
    three steps the tape reads `[false, false, true]` and the head parks at cell 3. -/
theorem ctrl_inc_3_plus_1 :
    (runSteps incTM [true, true] 3).state.val = 1 ∧
    (runSteps incTM [true, true] 3).head = 3 ∧
    Config.tapeAt incTM (runSteps incTM [true, true] 3) 0 = false ∧
    Config.tapeAt incTM (runSteps incTM [true, true] 3) 1 = false ∧
    Config.tapeAt incTM (runSteps incTM [true, true] 3) 2 = true := by
  native_decide

/-- Control: `2 + 1 = 3`. `[false, true]` (value 2) resolves immediately: the LSB is
    already `0`, so one step writes `1` and halts. -/
theorem ctrl_inc_2_plus_1 :
    (runSteps incTM [false, true] 1).state.val = 1 ∧
    (runSteps incTM [false, true] 1).head = 1 ∧
    Config.tapeAt incTM (runSteps incTM [false, true] 1) 0 = true ∧
    Config.tapeAt incTM (runSteps incTM [false, true] 1) 1 = true := by
  native_decide

/-- Control: `5 + 1 = 6`. `[true, false, true]` (value 5) carries once then resolves,
    ending in `[false, true, true]` (value 6). -/
theorem ctrl_inc_5_plus_1 :
    (runSteps incTM [true, false, true] 2).state.val = 1 ∧
    (runSteps incTM [true, false, true] 2).head = 2 ∧
    Config.tapeAt incTM (runSteps incTM [true, false, true] 2) 0 = false ∧
    Config.tapeAt incTM (runSteps incTM [true, false, true] 2) 1 = true ∧
    Config.tapeAt incTM (runSteps incTM [true, false, true] 2) 2 = true := by
  native_decide

/-- Control: `0 + 1 = 1` on the empty counter; the blank cell becomes the new LSB. -/
theorem ctrl_inc_0_plus_1 :
    (runSteps incTM [] 1).state.val = 1 ∧
    (runSteps incTM [] 1).head = 1 ∧
    Config.tapeAt incTM (runSteps incTM [] 1) 0 = true := by
  native_decide

/-- Invariant during the carry phase: after `t` steps (with `t ≤ onesPrefix bs`)
    the head is at cell `t`, the machine is still in `qRun`, cells `0..t-1` have
    been flipped to `0`, and every cell from `t` onward still holds its original bit. -/
def IncCarry (bs : BitString) (c : Config incTM) (t : ℕ) : Prop :=
  c.head = (t : Int) ∧
  c.state.val = 0 ∧
  (∀ i : ℕ, i < t → Config.tapeAt incTM c i = false) ∧
  (∀ i : ℕ, t ≤ i → Config.tapeAt incTM c i = origBit bs i)

theorem incTM_carry (bs : BitString) :
    ∀ t : ℕ, t ≤ onesPrefix bs → IncCarry bs (runSteps incTM bs t) t := by
  intro t
  induction t with
  | zero =>
    intro _
    have h0 : runSteps incTM bs 0 = Config.initial incTM bs := rfl
    rw [h0]
    refine ⟨rfl, rfl, fun i hi => by omega, ?_⟩
    intro i _
    exact tapeAt_initial_incTM bs i
  | succ t ih =>
    intro h  -- h : t + 1 ≤ onesPrefix bs
    have ht : t < onesPrefix bs := by omega
    have hc : IncCarry bs (runSteps incTM bs t) t := ih (by omega)
    have hstep : runSteps incTM bs (t + 1) = (runSteps incTM bs t).step incTM := rfl
    rw [hstep]
    rcases hc with ⟨hhead, hstate, hlow, hhigh⟩
    -- The cell under the head is `true`, so δ carries: state stays qRun, writes false.
    have hsym : Config.tapeAt incTM (runSteps incTM bs t)
        (runSteps incTM bs t).head = true := by
      rw [hhead]
      have hgt := hhigh t (by omega)
      rw [hgt, origBit_eq_true_of_lt_onesPrefix bs t ht]
    -- The machine is still in qRun (state value 0), represented as `⟨0, _⟩`.
    have hst : (runSteps incTM bs t).state = ⟨0, by decide⟩ :=
      Fin.eq_of_val_eq (by simp [hstate])
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- head: every incTM transition moves right
      rw [incTM_step_head, hhead]
      omega
    · -- state stays in qRun (val 0) while carrying
      rw [Config.step_state, hst, hsym]
      simp [incTM]
    · -- cells below t+1 are false: head cell rewritten to false, rest by ih
      intro i hi
      rw [Config.tapeAt_step]
      by_cases hpos : (i : Int) = (runSteps incTM bs t).head
      · rw [ite_eq_left hpos, hsym, hst]
        simp [incTM]
      · rw [ite_eq_right hpos]
        rw [hhead] at hpos
        exact hlow i (by omega)
    · -- cells from t+1 onward keep their original bits
      intro i hi
      rw [Config.tapeAt_step]
      by_cases hpos : (i : Int) = (runSteps incTM bs t).head
      · rw [hhead] at hpos
        exfalso
        omega
      · rw [ite_eq_right hpos]
        exact hhigh i (by omega)

/-- **Increment correctness** (first formal lemma of the G3 series). Running
    `incTM` for `onesPrefix bs + 1` steps on an LSB-first bit list `bs` halts in
    `qHalt` with the head one cell past the stop position, cells below the stop
    flipped to `0`, the stop cell set to `1`, and every higher cell untouched —
    exactly the binary increment `bs ↦ bs + 1`. -/
theorem incTM_increment (bs : BitString) :
    let c := runSteps incTM bs (onesPrefix bs + 1)
    c.state.val = 1 ∧
    c.head = (onesPrefix bs : Int) + 1 ∧
    (∀ i : ℕ, i < onesPrefix bs → Config.tapeAt incTM c i = false) ∧
    (Config.tapeAt incTM c (onesPrefix bs) = true) ∧
    (∀ i : ℕ, onesPrefix bs < i → Config.tapeAt incTM c i = origBit bs i) := by
  dsimp only
  have hc := incTM_carry bs (onesPrefix bs) (by omega)
  rcases hc with ⟨hhead, hstate, hlow, hhigh⟩
  have hstep : runSteps incTM bs (onesPrefix bs + 1)
      = (runSteps incTM bs (onesPrefix bs)).step incTM := rfl
  rw [hstep]
  -- The stop cell reads `false`, so δ resolves: state becomes qHalt, writes true.
  have hsym : Config.tapeAt incTM (runSteps incTM bs (onesPrefix bs))
      (runSteps incTM bs (onesPrefix bs)).head = false := by
    rw [hhead, hhigh (onesPrefix bs) (by omega)]
    exact origBit_onesPrefix_eq_false bs
  -- The machine is still in qRun (state value 0), represented as `⟨0, _⟩`.
  have hst : (runSteps incTM bs (onesPrefix bs)).state = ⟨0, by decide⟩ :=
    Fin.eq_of_val_eq (by simp [hstate])
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- state becomes qHalt (val 1)
    rw [Config.step_state, hst, hsym]
    simp [incTM]
  · -- head lands one cell past the stop position
    simp [incTM_step_head, hhead]
  · -- cells below the stop position stay false
    intro i hi
    rw [Config.tapeAt_step]
    by_cases hpos : (i : Int) = (runSteps incTM bs (onesPrefix bs)).head
    · rw [hhead] at hpos
      exfalso
      omega
    · rw [ite_eq_right hpos]
      exact hlow i hi
  · -- the stop cell is set to true
    rw [Config.tapeAt_step]
    have hpos : (onesPrefix bs : Int)
        = (runSteps incTM bs (onesPrefix bs)).head := hhead.symm
    rw [ite_eq_left hpos, hsym, hst]
    simp [incTM]
  · -- cells above the stop position keep their original bits
    intro i hi
    rw [Config.tapeAt_step]
    by_cases hpos : (i : Int) = (runSteps incTM bs (onesPrefix bs)).head
    · rw [hhead] at hpos
      exfalso
      omega
    · rw [ite_eq_right hpos]
      exact hhigh i (by omega)

/-! ### Zero-test -/

/-- Bounded zero-test: with the counter width `W` as a parameter, walk right over
    cells `0..W-1`; reach accept (`qZero`) iff every cell is blank/`false`, else
    divert to `qNonzero`. State value `r ∈ {1..W}` means "r cells left to check";
    the head starts at cell 0 in state `W`. A *bounded* test (width supplied as a
    parameter) is the honest prototype: an unbounded zero-test cannot halt on an
    all-blank tape with no end-marker, which is exactly the §5.2 geometry gap. -/
def zeroTestTM (W : ℕ) : SimpleTM := {
  q := W + 3,
  start := ⟨W, by omega⟩,
  accept := ⟨W + 2, by omega⟩,
  blank := false,
  delta := fun q s =>
    if h : q.val ≤ W ∧ 1 ≤ q.val then
      if s then (⟨W + 1, by omega⟩, s, HeadDir.R)             -- found a 1: nonzero
      else if q.val = 1 then (⟨W + 2, by omega⟩, s, HeadDir.R) -- last cell was 0: zero
      else (⟨q.val - 1, by omega⟩, s, HeadDir.R)               -- keep walking right
    else (q, s, HeadDir.R)                                      -- halt/parked: self-loop
}

theorem ctrl_zeroTest_allZero_accepts :
    (runSteps (zeroTestTM 3) [false, false, false] 3).isAccepting = true ∧
    (runSteps (zeroTestTM 3) [false, false, false] 2).isAccepting = false := by
  native_decide

theorem ctrl_zeroTest_lsbOne_nonzero :
    (runSteps (zeroTestTM 3) [true, false, false] 1).state.val = 4 ∧
    (runSteps (zeroTestTM 3) [true, false, false] 1).isAccepting = false := by
  native_decide

theorem ctrl_zeroTest_midBit_nonzero :
    (runSteps (zeroTestTM 3) [false, true, false] 2).state.val = 4 ∧
    (runSteps (zeroTestTM 3) [false, true, false] 1).isAccepting = false := by
  native_decide

theorem ctrl_zeroTest_W1 :
    (runSteps (zeroTestTM 1) [false] 1).isAccepting = true ∧
    (runSteps (zeroTestTM 1) [true] 1).state.val = 2 := by
  native_decide

/-! ### Copy -/

/-- Toy interleaved-band copy, width 3. Source bit `j` lives at cell `2j`, its
    destination copy at cell `2j+1`; the head sweeps right one step per cell, so a
    single pass copies without any shuttle travel. States: `0` = halt/accept,
    `1+j` = read source `j`, `4+2j+b` = write destination `j` carrying bit `b`.
    This is a *pattern validation* only — interleaved bands waste half the tape and
    would never survive §5.2 scrutiny; contiguous-band copy with shuttle travel is
    G3.3+ work. -/
def copyTM : SimpleTM := {
  q := 10,
  start := ⟨1, by decide⟩,
  accept := ⟨0, by decide⟩,
  blank := false,
  delta := fun q s =>
    match q.val with
    | 0 => (⟨0, by decide⟩, s, HeadDir.R)   -- parked halt/accept
    | 1 => if s then (⟨5, by decide⟩, true, HeadDir.R) else (⟨4, by decide⟩, false, HeadDir.R)
    | 2 => if s then (⟨7, by decide⟩, true, HeadDir.R) else (⟨6, by decide⟩, false, HeadDir.R)
    | 3 => if s then (⟨9, by decide⟩, true, HeadDir.R) else (⟨8, by decide⟩, false, HeadDir.R)
    | 4 => (⟨2, by decide⟩, false, HeadDir.R)
    | 5 => (⟨2, by decide⟩, true, HeadDir.R)
    | 6 => (⟨3, by decide⟩, false, HeadDir.R)
    | 7 => (⟨3, by decide⟩, true, HeadDir.R)
    | 8 => (⟨0, by decide⟩, false, HeadDir.R)
    | 9 => (⟨0, by decide⟩, true, HeadDir.R)
    | _ => (⟨0, by decide⟩, s, HeadDir.R)   -- unreachable: q < 10
}

/-- Source bits (b₀,b₁,b₂) = (T,F,T) stored at interleaved src cells 0,2,4. -/
private def copyEx : BitString := [true, false, false, false, true]

theorem ctrl_copy_interleaved :
    (runSteps copyTM copyEx 6).state.val = 0 ∧
    (runSteps copyTM copyEx 6).head = 6 ∧
    Config.tapeAt copyTM (runSteps copyTM copyEx 6) 1 = true ∧
    Config.tapeAt copyTM (runSteps copyTM copyEx 6) 3 = false ∧
    Config.tapeAt copyTM (runSteps copyTM copyEx 6) 5 = true ∧
    Config.tapeAt copyTM (runSteps copyTM copyEx 6) 0 = true ∧
    Config.tapeAt copyTM (runSteps copyTM copyEx 6) 2 = false ∧
    Config.tapeAt copyTM (runSteps copyTM copyEx 6) 4 = true := by
  native_decide

/-- Source bits (b₀,b₁,b₂) = (F,T,F). -/
private def copyEx2 : BitString := [false, false, true, false, false]

theorem ctrl_copy_interleaved2 :
    Config.tapeAt copyTM (runSteps copyTM copyEx2 6) 1 = false ∧
    Config.tapeAt copyTM (runSteps copyTM copyEx2 6) 3 = true ∧
    Config.tapeAt copyTM (runSteps copyTM copyEx2 6) 5 = false := by
  native_decide

/-! ## G3.2a: lenPref terminator walker with consumed-cell marking

First concrete step of parser S3 (design doc §9). `scanLenPrefTM` walks right
from cell 0 over `false` cells, MARKING each consumed zero `true`, and halts on
the first original `true` (the lenPref terminator). Marking is safe here because
the parse pass is monotonic — consumed cells are never re-read (§9.3) — and it
gives later phases a boundary-detection primitive: walking left from any
consumed position, the first `false` cell is the boundary with pristine
scratch/input (§9.4).

This milestone validates the walker + marking discipline only. Counting the
lenPref value into a scratch counter (and the shuttle-distance problem that
requires) is G3.2b — see §9.5 for candidate resolutions; window-bounded tag
dispatch after that (§9.2, §9.6).
-/

/-- Two states: state 0 scans right, marking every consumed `false` cell
    `true`; on reading an original `true` (terminator) it enters accept state 1
    and preserves the terminator cell. State 1 is a harmless self-loop. -/
def scanLenPrefTM : SimpleTM := {
  q := 2,
  start := ⟨0, by decide⟩,
  accept := ⟨1, by decide⟩,
  blank := false,
  delta := fun q s =>
    match q.val with
    | 0 => if s
             then (⟨1, by decide⟩, true, HeadDir.R)   -- terminator → accept, cell preserved
             else (⟨0, by decide⟩, true, HeadDir.R)   -- mark consumed zero, advance
    | _ => (⟨1, by decide⟩, s, HeadDir.R)             -- post-accept self-loop
}

/-- m = 0: the tape starts with the terminator. -/
private def spEx0 : BitString := [true, false]

/-- m = 3 with junk after the terminator. -/
private def spEx3 : BitString := [false, false, false, true, true]

/-- m = 1 followed by `false` junk — marks must STOP at the terminator. -/
private def spEx1Junk : BitString := [false, true, false, false]

/-- No terminator: the walk must loop forever without accepting. -/
private def spNoTerm : BitString := [false, false, false]

/-- Positive control (m = 0): immediate acceptance at position 0; terminator
    preserved; nothing marked. -/
theorem ctrl_scanpref_ex0_accepts :
    (runSteps scanLenPrefTM spEx0 1).isAccepting = true ∧
    (runSteps scanLenPrefTM spEx0 1).head = 1 ∧
    Config.tapeAt scanLenPrefTM (runSteps scanLenPrefTM spEx0 1) 0 = true := by
  native_decide

/-- Positive control (m = 3): accepts after 4 steps; cells 0..2 marked, cell 3
    (terminator) preserved. -/
theorem ctrl_scanpref_ex3_accepts :
    (runSteps scanLenPrefTM spEx3 4).isAccepting = true ∧
    (runSteps scanLenPrefTM spEx3 4).head = 4 ∧
    Config.tapeAt scanLenPrefTM (runSteps scanLenPrefTM spEx3 4) 0 = true ∧
    Config.tapeAt scanLenPrefTM (runSteps scanLenPrefTM spEx3 4) 1 = true ∧
    Config.tapeAt scanLenPrefTM (runSteps scanLenPrefTM spEx3 4) 2 = true ∧
    Config.tapeAt scanLenPrefTM (runSteps scanLenPrefTM spEx3 4) 3 = true := by
  native_decide

/-- Marking stops at the terminator: cells after it keep their original bits. -/
theorem ctrl_scanpref_ex1Junk_marksStop :
    (runSteps scanLenPrefTM spEx1Junk 2).isAccepting = true ∧
    Config.tapeAt scanLenPrefTM (runSteps scanLenPrefTM spEx1Junk 2) 0 = true ∧
    Config.tapeAt scanLenPrefTM (runSteps scanLenPrefTM spEx1Junk 2) 2 = false ∧
    Config.tapeAt scanLenPrefTM (runSteps scanLenPrefTM spEx1Junk 2) 3 = false := by
  native_decide

/-- Negative control: a tape with no terminator never accepts; the walk marks
    everything it passes and the head advances monotonically. -/
theorem ctrl_scanpref_noTerm_loops :
    (runSteps scanLenPrefTM spNoTerm 5).isAccepting = false ∧
    (runSteps scanLenPrefTM spNoTerm 5).head = 5 ∧
    Config.tapeAt scanLenPrefTM (runSteps scanLenPrefTM spNoTerm 5) 0 = true ∧
    Config.tapeAt scanLenPrefTM (runSteps scanLenPrefTM spNoTerm 5) 4 = true := by
  native_decide