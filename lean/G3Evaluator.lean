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
- **G3.2b** (this file): burn-down shuttle counter `countLenPrefTM` — produces
  the binary value of a lenPref field in a sentinel-framed scratch counter
  using only boundary detection; resolves the §9.5 shuttle-distance problem
  (R1′: counter within one fixed step of the sentinel, carry depth encoded in
  states). Width-parameterized with overflow rejection; 10 controls green.
  See the G3.2b section below.
- **G3.2c** (this file): first deployment-geometry controls — `countLenPrefTM`
  on real `pairEncode w c` tapes *is* phase S2 (header count p); post-state
  counter = p, head at w-start, header net-restored, tail untouched. 5
  controls green (§9.7 compliance). Blind-skip problem and assembly knots
  recorded in design doc §9.10. See the G3.2c section below.
- **G3.2e** (this file): N2 ruler-laying machine `layRulerTM` — first machine
  of the R-B line (§9.11/§9.12): one header mark per event via leftward
  excursions over the TRUE-sea invariant, peek-before-consume sentinel
  halting; ruler grows right-to-left with no countdown. 6 controls green on
  deployment geometry, plus 5 post-parse composition controls (§9.13, K5
  resolved: parse leaves FALSE markers + sentinel breadcrumb; laying phase =
  `layRulerTM` on the post-parse tape). See the G3.2e section below.
- **G3.2f** (this file): ruler-consumption machine `consumeRulerTM` — K1
  resolved (§9.14): exhaustion via erase-and-peek chaining on gap-augmented
  ruler geometry; approach recognizes the gap as the unique length-1 false
  run with finite memory. The fetch sweep itself is proved blocked (per-index
  c access, bit storage, distant-region compare — the information-flow wall,
  §9.14b). 5 controls green. See the G3.2f section below.
- **Band-write fragment** (this file): `bandWriteTM` — K7 storage side (§9.15a
  queued, §9.15f braid analysis): reads each c bit and deposits it Δ=3 cells
  behind the head, building the interleaved band in one pass; exact-T
  execution (halting discipline deferred to assembly's certificate-format
  decision). 3 controls green on first elaboration; the mixed-bit control's
  four flips distinguish deposition from pass-through. See the band-write
  section below.
- **G3.3 prep** (this file): Tier-1 locality filter — `validTable_head_bound`
  (reachability costs steps: `|head_t| ≤ t` in any valid table) and the
  encoding-honesty pair `pairEncode_local_ctrl` + universal `pairEncode_local`
  (every cell is a positional constant or one input bit at a fixed offset;
  design doc §9.16). Guards `simulates` against answer-embedding
  trivializations of the encoding.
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

/-! ## G3.2b: burn-down shuttle counter (`countLenPrefTM`)

The keystone counting primitive of parser S3 (design doc §9.5 resolution R1′):
produces the *binary* value `m` of a lenPref field `0^m 1` in a scratch counter,
using only boundary detection — no position arithmetic, no end-markers.

**Geometry** (standalone contract; head starts at cell 0):

- lenPref zeros occupy `[0..m)`, the terminator (first original `true`) sits at
  `m`; cells after it are untouched junk.
- Cell `-1` is a pristine sentinel (`false`, never written). The counter lives
  at cells `-2 .. -(W+1)`: cell `-(2+k)` holds bit `k` (LSB at `-2`, higher
  bits further left), so the carry ripple runs *leftward* — the mirror of
  `incTM`'s rightward convention. Width `W` is a parameter (`zeroTestTM`
  pattern); values `m ≥ 2^W` divert to a reject state (overflow).

**Algorithm** (burn-down shuttle; one cycle per counted zero):

1. *Pass 1* (= `scanLenPrefTM`): walk right from 0 marking each zero `true`,
   halt on the terminator at `m`. The marked run `[0..m)` is the unary ruler.
2. Each cycle erases one ruler cell, right to left (cycle `j` erases `m-1-j`),
   and increments the counter once:
   - *Find target*: from the sentinel, walk right until the first `false` —
     that is `target+1` (the leftmost erased cell); step left once onto the
     target. Cycle 0 skips this search: its target is the cell just left of
     the terminator, reached by the single step the terminator transition
     already takes.
   - *Erase*: write `false` at the target, walk left over the remaining marked
     ruler until the first `false` (the sentinel), step left onto the LSB.
   - *Increment*: mirror-ripple from the LSB (leftward carry; state encodes
     the carry depth); resolve writes `1`, then transit right exactly
     `depth+1` steps — a state-known distance — back to the sentinel.
3. *Termination*: after the last erasure cell 0 reads `false`; the exhaustion
   check (first cell right of the sentinel) diverts to a walk-right-until-
   first-`true`, which halts on the still-present terminator → accept, head at
   the terminator, counter = binary `m`.

Every leg ends at a *detectable* boundary (marked-run → sentinel `false`,
erased prefix → first `true`, …), which is exactly what §9.4's navigation
pattern provides; the shuttle-distance problem of §9.5 is solved by keeping
the counter within one fixed step of the sentinel and encoding carry depth in
states. Cost: `O(m·W)` steps per lenPref — polynomial, prototype-grade.

**Contract caveat**: this primitive assumes the consumed region left of the
lenPref is fully marked (true) so the leftward legs see a contiguous marked run
down to the sentinel. On a real `pairEncode` tape that region includes the
header (marked by S2′) and the erased separator — the parser assembly must
maintain that invariant (§9.3 marking discipline). -/

/-- Burn-down shuttle counter, width parameter `W ≥ 1`. State layout:
    `0` qStart (first lenPref cell), `1` qScan (pass-1 walk), `2` qC0 (cycle-0
    target), `3` qLeftWalk (left to sentinel), `4+k` ripple depth `k`
    (`k = 0..W-1`; LSB at `4`), `4+W+j` transit `qT{j}` (`j = 0..W-1`),
    then `findR0`, `findR`, `erase`, `findT`, reject, accept. -/
def countLenPrefTM (W : ℕ) : SimpleTM := {
  q := 2 * W + 10,
  start := ⟨0, by omega⟩,
  accept := ⟨2 * W + 9, by omega⟩,
  blank := false,
  delta := fun q s =>
    if h0 : q.val = 0 then                                 -- qStart: first lenPref cell
      if s then (⟨2 * W + 9, by omega⟩, s, HeadDir.R)     -- m = 0: terminator at cell 0
      else (⟨1, by omega⟩, true, HeadDir.R)               -- mark zero, advance
    else if h1 : q.val = 1 then                            -- qScan: pass-1 walk right
      if s then (⟨2, by omega⟩, s, HeadDir.L)             -- terminator: step onto cycle-0 target
      else (⟨1, by omega⟩, true, HeadDir.R)               -- mark zero, advance
    else if h2 : q.val = 2 then                            -- qC0: erase cycle-0 target
      (⟨3, by omega⟩, false, HeadDir.L)
    else if h3 : q.val = 3 then                            -- qLeftWalk: left to sentinel
      if s then (⟨3, by omega⟩, s, HeadDir.L)             -- keep walking over marked ruler
      else (⟨4, by omega⟩, s, HeadDir.L)                  -- sentinel: step onto LSB
    else if hR : q.val ≤ 3 + W then                        -- ripple depth k = q.val - 4
      if s then
        if ho : q.val = 3 + W then (⟨2 * W + 8, by omega⟩, false, HeadDir.L)  -- carry past MSB: overflow
        else (⟨q.val + 1, by omega⟩, false, HeadDir.L)                          -- carry left
      else (⟨q.val + W, by omega⟩, true, HeadDir.R)                                -- resolve: transit k steps
    else if hT : q.val ≤ 3 + 2 * W then                    -- transit qT{j}, j = q.val - (4+W)
      if ht0 : q.val = 4 + W then (⟨4 + 2 * W, by omega⟩, s, HeadDir.R)         -- at sentinel: check cell 0
      else (⟨q.val - 1, by omega⟩, s, HeadDir.R)                                   -- one more right step
    else if hf0 : q.val = 4 + 2 * W then                    -- findR0: exhaustion check on cell 0
      if s then (⟨5 + 2 * W, by omega⟩, s, HeadDir.R)      -- cell 0 true: normal cycle target search
      else (⟨7 + 2 * W, by omega⟩, s, HeadDir.R)           -- exhausted: walk right until first true
    else if hfr : q.val = 5 + 2 * W then                    -- findR: right until first false
      if s then (⟨5 + 2 * W, by omega⟩, s, HeadDir.R)
      else (⟨6 + 2 * W, by omega⟩, s, HeadDir.L)           -- first false: step left onto target
    else if her : q.val = 6 + 2 * W then                    -- erase: at target cell
      (⟨3, by omega⟩, false, HeadDir.L)
    else if hft : q.val = 7 + 2 * W then                    -- findT: right until first true
      if s then (⟨2 * W + 9, by omega⟩, s, HeadDir.R)      -- terminator: done
      else (⟨7 + 2 * W, by omega⟩, s, HeadDir.R)
    else (q, s, HeadDir.R)                                  -- reject/accept self-loops
}

/-! #### Burn-down shuttle controls

Exact step counts come from a Python prototype of the δ table (the trace for
`m = 3` was checked by hand cycle-by-cycle before transcription). Counter bit
assertions read cells `-2, -3, -4` (LSB-first) via `Config.tapeAt`. -/

private def clp0 : BitString := [true, false]                         -- m = 0
private def clp1 : BitString := [false, true]                          -- m = 1
private def clp2 : BitString := [false, false, true]                   -- m = 2
private def clp3 : BitString := [false, false, false, true]            -- m = 3
private def clp5 : BitString := [false, false, false, false, false, true]  -- m = 5
private def clp7 : BitString := List.replicate 7 false ++ [true]       -- m = 7
private def clp8 : BitString := List.replicate 8 false ++ [true]       -- m = 8 (overflow at W = 3)
private def clpJunk : BitString := [false, false, false, true, true, false]  -- m = 3 + junk
private def clpNoTerm : BitString := [false, false, false]             -- no terminator

/-- m = 0: immediate acceptance; counter stays zero. -/
theorem ctrl_clp_m0 :
    (runSteps (countLenPrefTM 3) clp0 1).isAccepting = true ∧
    (runSteps (countLenPrefTM 3) clp0 1).head = 1 ∧
    Config.tapeAt (countLenPrefTM 3) (runSteps (countLenPrefTM 3) clp0 1) (-2) = false ∧
    Config.tapeAt (countLenPrefTM 3) (runSteps (countLenPrefTM 3) clp0 1) (-3) = false := by
  native_decide

/-- m = 1: accepts in 8 steps; counter bit 0 set. -/
theorem ctrl_clp_m1 :
    (runSteps (countLenPrefTM 3) clp1 8).isAccepting = true ∧
    (runSteps (countLenPrefTM 3) clp1 8).head = 2 ∧
    Config.tapeAt (countLenPrefTM 3) (runSteps (countLenPrefTM 3) clp1 8) (-2) = true ∧
    Config.tapeAt (countLenPrefTM 3) (runSteps (countLenPrefTM 3) clp1 8) (-3) = false := by
  native_decide

/-- m = 2: accepts in 19 steps; counter = 010₂ (bit 1 set). -/
theorem ctrl_clp_m2 :
    (runSteps (countLenPrefTM 3) clp2 19).isAccepting = true ∧
    (runSteps (countLenPrefTM 3) clp2 19).head = 3 ∧
    Config.tapeAt (countLenPrefTM 3) (runSteps (countLenPrefTM 3) clp2 19) (-2) = false ∧
    Config.tapeAt (countLenPrefTM 3) (runSteps (countLenPrefTM 3) clp2 19) (-3) = true := by
  native_decide

/-- m = 3: accepts in 30 steps; counter = 011₂. -/
theorem ctrl_clp_m3 :
    (runSteps (countLenPrefTM 3) clp3 30).isAccepting = true ∧
    (runSteps (countLenPrefTM 3) clp3 30).head = 4 ∧
    Config.tapeAt (countLenPrefTM 3) (runSteps (countLenPrefTM 3) clp3 30) (-2) = true ∧
    Config.tapeAt (countLenPrefTM 3) (runSteps (countLenPrefTM 3) clp3 30) (-3) = true ∧
    Config.tapeAt (countLenPrefTM 3) (runSteps (countLenPrefTM 3) clp3 30) (-4) = false := by
  native_decide

/-- m = 5: accepts in 62 steps; counter = 101₂. -/
theorem ctrl_clp_m5 :
    (runSteps (countLenPrefTM 3) clp5 62).isAccepting = true ∧
    (runSteps (countLenPrefTM 3) clp5 62).head = 6 ∧
    Config.tapeAt (countLenPrefTM 3) (runSteps (countLenPrefTM 3) clp5 62) (-2) = true ∧
    Config.tapeAt (countLenPrefTM 3) (runSteps (countLenPrefTM 3) clp5 62) (-3) = false ∧
    Config.tapeAt (countLenPrefTM 3) (runSteps (countLenPrefTM 3) clp5 62) (-4) = true := by
  native_decide

/-- m = 7 (max at W = 3): accepts in 100 steps; counter = 111₂. -/
theorem ctrl_clp_m7 :
    (runSteps (countLenPrefTM 3) clp7 100).isAccepting = true ∧
    (runSteps (countLenPrefTM 3) clp7 100).head = 8 ∧
    Config.tapeAt (countLenPrefTM 3) (runSteps (countLenPrefTM 3) clp7 100) (-2) = true ∧
    Config.tapeAt (countLenPrefTM 3) (runSteps (countLenPrefTM 3) clp7 100) (-4) = true := by
  native_decide

/-- Junk after the terminator is never touched. -/
theorem ctrl_clp_junk :
    (runSteps (countLenPrefTM 3) clpJunk 30).isAccepting = true ∧
    Config.tapeAt (countLenPrefTM 3) (runSteps (countLenPrefTM 3) clpJunk 30) 4 = true ∧
    Config.tapeAt (countLenPrefTM 3) (runSteps (countLenPrefTM 3) clpJunk 30) 5 = false := by
  native_decide

/-- Overflow: m = 8 ≥ 2³ diverts to the reject state (self-looping, never
    accepting). -/
theorem ctrl_clp_overflow :
    (runSteps (countLenPrefTM 3) clp8 120).isAccepting = false ∧
    (runSteps (countLenPrefTM 3) clp8 120).state.val = 14 := by
  native_decide

/-- No terminator: pass 1 loops forever marking; never accepts. -/
theorem ctrl_clp_noTerm :
    (runSteps (countLenPrefTM 3) clpNoTerm 200).isAccepting = false := by
  native_decide

/-- Width sensitivity: at W = 1 the counter holds only m ≤ 1 — m = 1 accepts
    (8 steps), m = 2 overflows to reject. -/
theorem ctrl_clp_W1 :
    (runSteps (countLenPrefTM 1) clp1 8).isAccepting = true ∧
    (runSteps (countLenPrefTM 1) clp2 13).isAccepting = false ∧
    (runSteps (countLenPrefTM 1) clp2 13).state.val = 10 := by
  native_decide

/-! ## G3.2c: first deployment-geometry controls — S2 on real `pairEncode` tapes

Observation that scopes this milestone: **`countLenPrefTM` run on a
`pairEncode w c` tape *is* phase S2** (header scan + count). The header is
`0^p 1` with the separator as terminator, so pass 1 halts exactly at the
separator and no burn-down cycle ever crosses it. Post-state: counter = `p`,
head at `p+1` = w-start, header cells net-restored to `false` (mark → erase
round-trips), separator and the whole `w ++ c` tail untouched.

These are the first controls on deployment geometry (§9.7: raw tapes have no
detectable end, so parser-relevant machines must be controlled on
`pairEncode`). Trajectory identity with the standalone instances was verified
in a Python prototype before transcription — the machine provably never reads
past the separator, so step counts carry over exactly (p=2 → 19, p=3 → 30,
p=5 → 62 steps).

Width caveat for assembly: W = 3 rejects p ≥ 8 (overflow control below). The
assembled machine needs counter width ~log₂(p)+2 (§5.1), but the simulating TM
is fixed before the input is known — the fixed-width scaling question is
recorded in design doc §9.10. -/

/-- p = 0: empty w — immediate acceptance at the separator; c untouched. -/
theorem ctrl_pe_p0 :
    (runSteps (countLenPrefTM 3) (pairEncode [] [true]) 1).isAccepting = true ∧
    (runSteps (countLenPrefTM 3) (pairEncode [] [true]) 1).head = 1 ∧
    Config.tapeAt (countLenPrefTM 3) (runSteps (countLenPrefTM 3) (pairEncode [] [true]) 1) 1 = true ∧
    Config.tapeAt (countLenPrefTM 3) (runSteps (countLenPrefTM 3) (pairEncode [] [true]) 1) (-2) = false := by
  native_decide

/-- p = 2: counter = 2, head at w-start, separator + tail untouched, header
    net-restored to false. -/
theorem ctrl_pe_p2 :
    let M := countLenPrefTM 3
    let c0 := runSteps M (pairEncode [false, true] [true]) 19
    c0.isAccepting = true ∧
    c0.head = 3 ∧
    Config.tapeAt M c0 (-2) = false ∧
    Config.tapeAt M c0 (-3) = true ∧
    Config.tapeAt M c0 0 = false ∧
    Config.tapeAt M c0 1 = false ∧
    Config.tapeAt M c0 2 = true ∧
    Config.tapeAt M c0 3 = false ∧
    Config.tapeAt M c0 4 = true ∧
    Config.tapeAt M c0 5 = true := by
  native_decide

/-- p = 3 with mixed w bits: counter = 3, tail `w ++ c` bit-for-bit intact. -/
theorem ctrl_pe_p3mixed :
    let M := countLenPrefTM 3
    let c0 := runSteps M (pairEncode [false, true, false] [true, true]) 30
    c0.isAccepting = true ∧
    c0.head = 4 ∧
    Config.tapeAt M c0 (-2) = true ∧
    Config.tapeAt M c0 (-3) = true ∧
    Config.tapeAt M c0 (-4) = false ∧
    Config.tapeAt M c0 3 = true ∧
    Config.tapeAt M c0 4 = false ∧
    Config.tapeAt M c0 5 = true ∧
    Config.tapeAt M c0 6 = false ∧
    Config.tapeAt M c0 7 = true ∧
    Config.tapeAt M c0 8 = true := by
  native_decide

/-- p = 5: counter = 5 (101₂), head at w-start, all tail cells intact
    (w = cells 6..10, c bit at 11). -/
theorem ctrl_pe_p5 :
    let M := countLenPrefTM 3
    let c0 := runSteps M (pairEncode [false, true, false, true, false] [true]) 62
    c0.isAccepting = true ∧
    c0.head = 6 ∧
    Config.tapeAt M c0 (-2) = true ∧
    Config.tapeAt M c0 (-3) = false ∧
    Config.tapeAt M c0 (-4) = true ∧
    Config.tapeAt M c0 5 = true ∧
    Config.tapeAt M c0 6 = false ∧
    Config.tapeAt M c0 7 = true ∧
    Config.tapeAt M c0 8 = false ∧
    Config.tapeAt M c0 9 = true ∧
    Config.tapeAt M c0 10 = false ∧
    Config.tapeAt M c0 11 = true := by
  native_decide

/-- Overflow on deployment geometry: p = 8 ≥ 2³ rejects; the tail is still
    untouched (the machine never reads past the separator, even while
    overflowing). Tape layout: header cells 0..7, separator at 8, w = cells
    9..16 (all false), c bit at 17. -/
theorem ctrl_pe_overflow :
    let M := countLenPrefTM 3
    let c0 := runSteps M (pairEncode (List.replicate 8 false) [true]) 120
    c0.isAccepting = false ∧
    c0.state.val = 14 ∧
    Config.tapeAt M c0 8 = true ∧
    Config.tapeAt M c0 9 = false ∧
    Config.tapeAt M c0 17 = true := by
  native_decide

/-! ## G3.2e: N2 ruler-laying machine `layRulerTM` (§9.12)

First machine of the R-B line (header ruler + monotone fetch sweep, §9.11).
Validates the two navigability claims that the fetch sweep will stand on:

- **N1**: from any position in the visited w region, a leftward walk crosses a
  uniform TRUE sea (visited cells are original `true`s or consumed events) and
  finds the separator, then the header write frontier — no distance knowledge.
- **N2**: one mark is laid per event at the TRUE-run frontier, growing the
  ruler right-to-left from `p-1` with NO countdown: D-length structures grow
  incrementally.

Cycle structure (6 states): qEnter walks the header `false`s and steps into w
at the separator; qScan walks right, and each `false` cell is an *event* —
peek-before-consume: qPeek reads x+1 first (`false` there = adjacent-false
sentinel → accept untouched; `true` = isolated event), qBackL consumes the
event cell (write `true`), qLeftWalk crosses the TRUE sea leftward and lays a
mark at the first header `false` (the write frontier), then turns right and
resumes scanning. Post-state invariants: ruler = m marks at `p-m .. p-1`
(m = number of `false` cells in w), entire w region normalized to `true`,
separator/c/sentinel untouched.

Contract restrictions (mechanism prototype, §9.12): events are original
`false` cells of w with no two adjacent; c is an all-`true` prefix followed by
the adjacent-false sentinel pair that provides the halting condition. General
termination and integration with structural parse (event markers must survive
destructive marking — knot K5) remain open; this machine validates the
excursion mechanism in isolation on deployment geometry (§9.7). -/

def layRulerTM : SimpleTM := {
  q := 6,
  start := ⟨0, by omega⟩,
  accept := ⟨5, by omega⟩,
  blank := false,
  delta := fun q s =>
    if h0 : q.val = 0 then                                 -- qEnter: walk header false's
      if s then (⟨1, by omega⟩, s, HeadDir.R)              -- separator: step into w
      else (⟨0, by omega⟩, s, HeadDir.R)                   -- pass through header false
    else if h1 : q.val = 1 then                            -- qScan: rightward event walk
      if s then (⟨1, by omega⟩, s, HeadDir.R)              -- true cell: keep scanning
      else (⟨2, by omega⟩, s, HeadDir.R)                   -- false cell: peek right (no write)
    else if h2 : q.val = 2 then                            -- qPeek: at x+1
      if s then (⟨3, by omega⟩, s, HeadDir.L)              -- true: isolated event; step back
      else (⟨5, by omega⟩, s, HeadDir.R)                   -- false: sentinel pair; accept untouched
    else if h3 : q.val = 3 then                            -- qBackL: at event cell x (original false)
      (⟨4, by omega⟩, true, HeadDir.L)                     -- consume (write true), turn left
    else if h4 : q.val = 4 then                            -- qLeftWalk: over uniform TRUE sea
      if s then (⟨4, by omega⟩, s, HeadDir.L)              -- pass through marked/true cells
      else (⟨1, by omega⟩, true, HeadDir.R)                -- write frontier: lay mark, turn right
    else (q, s, HeadDir.R)                                 -- accept self-loop
}

/-! #### Ruler-laying controls

Exact step counts and full-tape invariants come from a Python prototype of the
δ table (first transcription had a pass-through bug — qLeftWalk erased cells
instead of preserving them; caught by the prototype before Lean). Control tapes:
`pairEncode w (true^cLen)` + adjacent-false sentinel pair. -/

/-- Control tape: all-true c prefix keeps the event walk inside w until the
    sentinel (§9.12 contract). -/
private def lrTape (w : BitString) (cLen : ℕ) : BitString :=
  pairEncode w (List.replicate cLen true) ++ [false, false]

/-- p = 3, events at w₀ and w₂: two marks at cells 1..2, w normalized, tail
    untouched. -/
theorem ctrl_lr_p3mixed :
    let M := layRulerTM
    let c0 := runSteps M (lrTape [false, true, false] 3) 30
    c0.isAccepting = true ∧
    c0.state.val = 5 ∧
    c0.head = 12 ∧
    Config.tapeAt M c0 0 = false ∧
    Config.tapeAt M c0 1 = true ∧
    Config.tapeAt M c0 2 = true ∧
    Config.tapeAt M c0 3 = true ∧
    Config.tapeAt M c0 4 = true ∧
    Config.tapeAt M c0 5 = true ∧
    Config.tapeAt M c0 6 = true ∧
    Config.tapeAt M c0 10 = false ∧
    Config.tapeAt M c0 11 = false := by
  native_decide

/-- p = 5, alternating events: three marks at cells 2..4. -/
theorem ctrl_lr_p5alt :
    let M := layRulerTM
    let c0 := runSteps M (lrTape [false, true, false, true, false] 5) 54
    c0.isAccepting = true ∧
    c0.state.val = 5 ∧
    c0.head = 18 ∧
    Config.tapeAt M c0 0 = false ∧
    Config.tapeAt M c0 1 = false ∧
    Config.tapeAt M c0 2 = true ∧
    Config.tapeAt M c0 3 = true ∧
    Config.tapeAt M c0 4 = true ∧
    Config.tapeAt M c0 5 = true ∧
    Config.tapeAt M c0 16 = false ∧
    Config.tapeAt M c0 17 = false := by
  native_decide

/-- p = 0: empty w — no events, no marks; machine walks c and halts at the
    sentinel. -/
theorem ctrl_lr_p0 :
    let M := layRulerTM
    let c0 := runSteps M (lrTape [] 3) 6
    c0.isAccepting = true ∧
    c0.state.val = 5 ∧
    c0.head = 6 ∧
    Config.tapeAt M c0 0 = true ∧
    Config.tapeAt M c0 4 = false ∧
    Config.tapeAt M c0 5 = false := by
  native_decide

/-- No events (w all true): zero marks, header untouched. -/
theorem ctrl_lr_noev :
    let M := layRulerTM
    let c0 := runSteps M (lrTape [true, true, true, true] 4) 15
    c0.isAccepting = true ∧
    c0.state.val = 5 ∧
    c0.head = 15 ∧
    Config.tapeAt M c0 0 = false ∧
    Config.tapeAt M c0 3 = false ∧
    Config.tapeAt M c0 4 = true ∧
    Config.tapeAt M c0 13 = false ∧
    Config.tapeAt M c0 14 = false := by
  native_decide

/-- Events at both w edges (first and last cell): marks still land contiguously
    at p-m..p-1. -/
theorem ctrl_lr_edges :
    let M := layRulerTM
    let c0 := runSteps M (lrTape [false, true, true, true, true, false] 6) 45
    c0.isAccepting = true ∧
    c0.state.val = 5 ∧
    c0.head = 21 ∧
    Config.tapeAt M c0 3 = false ∧
    Config.tapeAt M c0 4 = true ∧
    Config.tapeAt M c0 5 = true ∧
    Config.tapeAt M c0 6 = true ∧
    Config.tapeAt M c0 19 = false ∧
    Config.tapeAt M c0 20 = false := by
  native_decide

/-- p = 7, three interior events: marks at cells 4..6, all seven header cells
    pinned. -/
theorem ctrl_lr_p7 :
    let M := layRulerTM
    let c0 := runSteps M (lrTape [true, false, true, false, true, true, false] 7) 68
    c0.isAccepting = true ∧
    c0.state.val = 5 ∧
    c0.head = 24 ∧
    Config.tapeAt M c0 0 = false ∧
    Config.tapeAt M c0 1 = false ∧
    Config.tapeAt M c0 2 = false ∧
    Config.tapeAt M c0 3 = false ∧
    Config.tapeAt M c0 4 = true ∧
    Config.tapeAt M c0 5 = true ∧
    Config.tapeAt M c0 6 = true ∧
    Config.tapeAt M c0 7 = true ∧
    Config.tapeAt M c0 22 = false ∧
    Config.tapeAt M c0 23 = false := by
  native_decide

/-! #### Post-parse composition controls (§9.13, K5 resolution)

The K5 design pass resolved how structural parse composes with excursion
laying: parse marks consumed cells `true` but leaves a FALSE marker at each
var-tag start (overwriting the already-read tag bit), then writes a
FALSE-FALSE sentinel at `[2p-1..2p]` via a fixed-distance breadcrumb from
c-start. The laying phase is then `layRulerTM` run on the post-parse tape —
δ unchanged; FALSE events now come from parse discipline instead of original
data. Geometry: var nodes are ≥ 6 cells (tag 3 + lenPref ≥ 2 + numeral ≥ 1),
so tag starts sit at cells ≤ 2p-5, markers are ≥ 6 apart, and the sentinel is
separated from the nearest marker by ≥ 3 TRUE cells. -/

/-- Post-parse tape geometry: header `false^p`, separator, w = TRUE sea with
FALSE markers at w-relative positions `markers` (cell `p+1+i`), parse-written
sentinel pair at w-positions `p-2, p-1` (cells `2p-1, 2p`), then all-true c. -/
private def postParseTape (p : ℕ) (markers : List ℕ) (cLen : ℕ) : BitString :=
  let wCell (i : ℕ) : Bool :=
    if markers.contains i then false
    else if i ≥ p - 2 then false
    else true
  List.replicate p false ++ [true] ++ (List.range p).map wCell ++
    List.replicate cLen true

/-- Two markers at the minimum-var-node spacing (w-pos 0 and 6, p = 12):
two marks at cells 10..11, both marker cells consumed. -/
theorem ctrl_lrpp_two :
    let M := layRulerTM
    let c0 := runSteps M (postParseTape 12 [0, 6] 2) 51
    c0.isAccepting = true ∧
    c0.state.val = 5 ∧
    c0.head = 25 ∧
    Config.tapeAt M c0 9 = false ∧
    Config.tapeAt M c0 10 = true ∧
    Config.tapeAt M c0 11 = true ∧
    Config.tapeAt M c0 12 = true ∧
    Config.tapeAt M c0 13 = true ∧
    Config.tapeAt M c0 19 = true ∧
    Config.tapeAt M c0 23 = false ∧
    Config.tapeAt M c0 24 = false := by
  native_decide

/-- Single marker at w-pos 0 (p = 8): one mark at cell 7, marker consumed. -/
theorem ctrl_lrpp_one :
    let M := layRulerTM
    let c0 := runSteps M (postParseTape 8 [0] 2) 23
    c0.isAccepting = true ∧
    c0.state.val = 5 ∧
    c0.head = 17 ∧
    Config.tapeAt M c0 6 = false ∧
    Config.tapeAt M c0 7 = true ∧
    Config.tapeAt M c0 8 = true ∧
    Config.tapeAt M c0 9 = true ∧
    Config.tapeAt M c0 15 = false ∧
    Config.tapeAt M c0 16 = false := by
  native_decide

/-- No markers (p = 6): zero marks; machine walks the sea and halts at the
sentinel, which stays untouched. -/
theorem ctrl_lrpp_none :
    let M := layRulerTM
    let c0 := runSteps M (postParseTape 6 [] 2) 13
    c0.isAccepting = true ∧
    c0.state.val = 5 ∧
    c0.head = 13 ∧
    Config.tapeAt M c0 4 = false ∧
    Config.tapeAt M c0 5 = false ∧
    Config.tapeAt M c0 6 = true ∧
    Config.tapeAt M c0 11 = false ∧
    Config.tapeAt M c0 12 = false := by
  native_decide

/-- Edge case: marker at cell 7 = 2p-5, the LAST position a var tag can start
(p = 6) — closest legal approach to the sentinel; still one clean mark. -/
theorem ctrl_lrpp_edge :
    let M := layRulerTM
    let c0 := runSteps M (postParseTape 6 [0] 2) 19
    c0.isAccepting = true ∧
    c0.state.val = 5 ∧
    c0.head = 13 ∧
    Config.tapeAt M c0 4 = false ∧
    Config.tapeAt M c0 5 = true ∧
    Config.tapeAt M c0 6 = true ∧
    Config.tapeAt M c0 7 = true ∧
    Config.tapeAt M c0 11 = false ∧
    Config.tapeAt M c0 12 = false := by
  native_decide

/-- Interior marker (w-pos 4, p = 12): mark at cell 11, marker cell 17
consumed. -/
theorem ctrl_lrpp_interior :
    let M := layRulerTM
    let c0 := runSteps M (postParseTape 12 [4] 2) 39
    c0.isAccepting = true ∧
    c0.state.val = 5 ∧
    c0.head = 25 ∧
    Config.tapeAt M c0 10 = false ∧
    Config.tapeAt M c0 11 = true ∧
    Config.tapeAt M c0 17 = true ∧
    Config.tapeAt M c0 23 = false ∧
    Config.tapeAt M c0 24 = false := by
  native_decide

/-! ## G3.2f: ruler-consumption machine `consumeRulerTM` — K1 resolved (§9.14)

The fetch-sweep design pass (§9.14) split the K1/K3 pair cleanly: exhaustion
detection (K1) is resolvable and lands here; bit storage (K3) and per-index c
access are proved blocked for the R-B sweep as specified (§9.14b). This
machine consumes ruler marks right-to-left by an erase-and-peek chain — O(1)
work per mark, exhaustion detected locally when the peek finds the unwritten
header `false`. No long discovery walks, no overshoot into negative cells.

**Why a gap cell is load-bearing.** On the contiguous ruler `layRulerTM`
produces (marks at `p-m..p-1`, separator adjacent), no consumption discipline
works from cell 0: left-to-right chaining peeks into the separator (TRUE) and
eats it; right-to-left chaining cannot find its start, because marks +
separator + sea merge into one TRUE run with no discoverable right end. The
fix is geometric: a FALSE **gap** at cell `p-1`, marks at `p-m-1..p-2`. Then
the gap is the *unique length-1 false run* on the tape (unwritten header and
mark runs are uniform; sentinel is length 2), so a single rightward approach
walk recognizes it with finite memory: state qC reading `true` confirms the
gap (T-F-T pattern); state qC reading `false` means false-run ≥ 2 after a true
run = the sentinel → m = 0, accept untouched. Two leftward transit steps land
on the rightmost mark; the chain erases leftward until the first unwritten
`false` = exhaustion.

**Step counts** (Python prototype, verified): m ≥ 1 → `p + m + 3`, head ends
at `p-m-1`; m = 0 → `2p + 1`, head at `2p+1`. The first δ-table draft had a
pass-through bug (gap confirmation erased the separator) — caught by the
prototype before Lean, same failure class as G3.2e's qLeftWalk.

**Contract**: gap-augmented post-lay tape (`gapLayTape`). `layRulerTM` lays
marks contiguously with no gap; the assembly needs a layRulerTM variant whose
leftward excursion skips the first header false after the separator (one added
state) — §9.14d assembly work item. This machine resolves K1 only: the fetch
sweep's per-index c access (K2/K4) and bit storage (K3) remain blocked — see
§9.14b's information-flow wall. -/

def consumeRulerTM : SimpleTM := {
  q := 6,
  start := ⟨0, by omega⟩,
  accept := ⟨5, by omega⟩,
  blank := false,
  delta := fun q s =>
    if h0 : q.val = 0 then                                 -- qA: walk unwritten header false's
      if s then (⟨1, by omega⟩, s, HeadDir.R)              -- first true: mark run starts
      else (⟨0, by omega⟩, s, HeadDir.R)                   -- pass through unwritten false
    else if h1 : q.val = 1 then                            -- qB: inside a true run
      if s then (⟨1, by omega⟩, s, HeadDir.R)              -- keep walking the run
      else (⟨2, by omega⟩, s, HeadDir.R)                   -- false after true: gap candidate
    else if h2 : q.val = 2 then                            -- qC: candidate cell is behind
      if s then (⟨3, by omega⟩, s, HeadDir.L)              -- true: gap confirmed; transit left
      else (⟨5, by omega⟩, s, HeadDir.R)                   -- false-run ≥ 2 = sentinel: m=0 accept
    else if h3 : q.val = 3 then                            -- qD: second left step (pass-through)
      (⟨4, by omega⟩, s, HeadDir.L)                        -- land on rightmost mark
    else if h4 : q.val = 4 then                            -- qChain: erase-and-peek consumption
      if s then (⟨4, by omega⟩, false, HeadDir.L)          -- erase mark, continue leftward
      else (⟨5, by omega⟩, s, HeadDir.R)                   -- unwritten false: exhaustion, accept
    else (q, s, HeadDir.R)                                 -- accept self-loop
}

/-! #### Ruler-consumption controls

Exact step counts and heads from the Python prototype of the δ table. Control
tapes: `gapLayTape p m cLen` — gap-augmented post-lay geometry. -/

/-- Gap-augmented post-lay tape (consumeRulerTM contract): unwritten header
    `false^(p-m-1)` at cells 0..p-m-2, m marks at p-m-1..p-2, gap cell p-1 =
    false, separator p = true, w = TRUE sea, sentinel pair at 2p-1..2p, then
    all-true c. -/
private def gapLayTape (p m cLen : ℕ) : BitString :=
  List.replicate (p - m - 1) false ++
    List.replicate m true ++
    [false] ++
    [true] ++
    List.replicate (p - 2) true ++
    [false, false] ++
    List.replicate cLen true

/-- p = 8, one mark at cell 6: erased by the chain; header all false, gap and
    separator untouched. -/
theorem ctrl_cr_p8m1 :
    let M := consumeRulerTM
    let c0 := runSteps M (gapLayTape 8 1 2) 12
    c0.isAccepting = true ∧
    c0.state.val = 5 ∧
    c0.head = 6 ∧
    Config.tapeAt M c0 0 = false ∧
    Config.tapeAt M c0 5 = false ∧
    Config.tapeAt M c0 6 = false ∧
    Config.tapeAt M c0 7 = false ∧
    Config.tapeAt M c0 8 = true ∧
    Config.tapeAt M c0 15 = false ∧
    Config.tapeAt M c0 16 = false ∧
    Config.tapeAt M c0 17 = true := by
  native_decide

/-- p = 8, three marks at cells 4..6: all erased; unwritten cell 3 and gap 7
    untouched, separator intact. -/
theorem ctrl_cr_p8m3 :
    let M := consumeRulerTM
    let c0 := runSteps M (gapLayTape 8 3 2) 14
    c0.isAccepting = true ∧
    c0.state.val = 5 ∧
    c0.head = 4 ∧
    Config.tapeAt M c0 3 = false ∧
    Config.tapeAt M c0 4 = false ∧
    Config.tapeAt M c0 5 = false ∧
    Config.tapeAt M c0 6 = false ∧
    Config.tapeAt M c0 7 = false ∧
    Config.tapeAt M c0 8 = true ∧
    Config.tapeAt M c0 15 = false ∧
    Config.tapeAt M c0 16 = false := by
  native_decide

/-- p = 6, no marks: approach walks the header and sea, rejects the sentinel
    (false-run ≥ 2 after a true run) and accepts untouched. -/
theorem ctrl_cr_p6m0 :
    let M := consumeRulerTM
    let c0 := runSteps M (gapLayTape 6 0 2) 13
    c0.isAccepting = true ∧
    c0.state.val = 5 ∧
    c0.head = 13 ∧
    Config.tapeAt M c0 0 = false ∧
    Config.tapeAt M c0 5 = false ∧
    Config.tapeAt M c0 6 = true ∧
    Config.tapeAt M c0 11 = false ∧
    Config.tapeAt M c0 12 = false ∧
    Config.tapeAt M c0 13 = true := by
  native_decide

/-- p = 12, two marks at cells 9..10: erased; sea cell 13 and c cell 25
    untouched. -/
theorem ctrl_cr_p12m2 :
    let M := consumeRulerTM
    let c0 := runSteps M (gapLayTape 12 2 2) 17
    c0.isAccepting = true ∧
    c0.state.val = 5 ∧
    c0.head = 9 ∧
    Config.tapeAt M c0 8 = false ∧
    Config.tapeAt M c0 9 = false ∧
    Config.tapeAt M c0 10 = false ∧
    Config.tapeAt M c0 11 = false ∧
    Config.tapeAt M c0 12 = true ∧
    Config.tapeAt M c0 13 = true ∧
    Config.tapeAt M c0 23 = false ∧
    Config.tapeAt M c0 24 = false ∧
    Config.tapeAt M c0 25 = true := by
  native_decide

/-- Empty-c edge (p = 6, m = 0, cLen = 0): tape ends at the sentinel; machine
    accepts at step 13 with head on blank. -/
theorem ctrl_cr_p6m0c0 :
    let M := consumeRulerTM
    let c0 := runSteps M (gapLayTape 6 0 0) 13
    c0.isAccepting = true ∧
    c0.state.val = 5 ∧
    c0.head = 13 ∧
    Config.tapeAt M c0 6 = true ∧
    Config.tapeAt M c0 11 = false ∧
    Config.tapeAt M c0 12 = false := by
  native_decide

/-! ### Band-write fragment — K7 storage side (§9.15a queued, §9.15f braid analysis)

The diagonal-band idea's only realizable form: a walk that reads each c bit at
its source cell and deposits it Δ cells behind the head, building an
interleaved band in one pass. This is the deposition primitive — the fragment
any future K7 solution needs (§9.15f: braids are creatable only by walks
depositing both operands adjacently at write time).

**Locality filter compliance**: every write is head-relative — the W state
writes at x−Δ after exactly Δ left steps from the read position at x. The
single-position principle (`Config.tapeAt_step`) is satisfied by construction:
transit states pass through writing the read value back, so no cell other than
the target changes.

**Why exact-T execution**: halting discipline requires an end-of-c signal,
which requires the certificate-format decision (self-delimiting escaped bits +
terminator, §9.15f lever) or a sentinel geometry incompatible with mixed-bit
validation — qRead must cycle on `false` data bits, so a false stopper is
indistinguishable from data. Controls therefore run an exact step budget and
assert tape state at T; the `accept` field is vestigial for this fragment.
Halting discipline lands at assembly.

**Contract geometry**: `false^p · true (separator) · false^p (w-sea) · c-bits`.
Entry: qEnter1 walks the header false-run and crosses the separator on the
first true; qEnter2 walks the w-sea false-run and begins the cycle on the
first true (c_0 must be true — entry discipline; deployment re-derives entry
at assembly). Per-bit cycle (7 steps for Δ=3): qRead branches on the bit,
Δ−1 left transit states carry it in the state alphabet, W overwrites x−Δ with
the carried bit (deposition), Δ right transit states return, one step right to
the next source cell. Step budget: T = 2p + 1 + (2Δ+1)·L lands on qRead one
past the last c bit.

**K7 status**: storage side validated; combination side (structure records +
bits at one navigable position) remains walled — the §9.15c trilemma is
unchanged by this fragment. -/

def bandWriteTM : SimpleTM := {
  q := 12,
  start := ⟨0, by omega⟩,
  accept := ⟨0, by omega⟩,   -- vestigial: exact-T fragment, no halting discipline
  blank := false,
  delta := fun q s =>
    if h0 : q.val = 0 then                                 -- qEnter1: walk header false's
      if s then (⟨1, by omega⟩, s, HeadDir.R)              -- separator true: cross right
      else (⟨0, by omega⟩, s, HeadDir.R)                   -- pass through header false
    else if h1 : q.val = 1 then                            -- qEnter2: walk w-sea false's
      if s then (⟨2, by omega⟩, s, HeadDir.L)              -- c-start true: cycle bit 0 begins
      else (⟨1, by omega⟩, s, HeadDir.R)                   -- pass through sea false
    else if h2 : q.val = 2 then                            -- L1_T: left transit carrying true
      (⟨3, by omega⟩, s, HeadDir.L)                        -- pass through
    else if h3 : q.val = 3 then                            -- L2_T: second left step
      (⟨4, by omega⟩, s, HeadDir.L)                        -- arrive at target x−Δ
    else if h4 : q.val = 4 then                            -- W_T: deposition
      (⟨5, by omega⟩, true, HeadDir.R)                     -- overwrite target with carried bit
    else if h5 : q.val = 5 then                            -- R1: right transit (bit-blind)
      (⟨6, by omega⟩, s, HeadDir.R)
    else if h6 : q.val = 6 then                            -- R2
      (⟨7, by omega⟩, s, HeadDir.R)
    else if h7 : q.val = 7 then                            -- R3: back at source cell x
      (⟨11, by omega⟩, s, HeadDir.R)                       -- step right to x+1
    else if h8 : q.val = 8 then                            -- L1_F: left transit carrying false
      (⟨9, by omega⟩, s, HeadDir.L)
    else if h9 : q.val = 9 then                            -- L2_F
      (⟨10, by omega⟩, s, HeadDir.L)
    else if h10 : q.val = 10 then                          -- W_F: deposition
      (⟨5, by omega⟩, false, HeadDir.R)                    -- overwrite target with carried bit
    else                                                   -- qRead (11): branch on next bit
      if s then (⟨2, by omega⟩, s, HeadDir.L)              -- true: carry through L path
      else (⟨8, by omega⟩, s, HeadDir.L)                   -- false: carry through F path
}

/-! #### Band-write controls

Exact step counts and heads from the Python prototype of the δ table. Control
tapes: `bwTape p cbits` — contract geometry. -/

/-- Band-write contract tape: `false^p · true · false^p · cbits`. -/
private def bwTape (p : ℕ) (cbits : BitString) : BitString :=
  List.replicate p false ++ [true] ++ List.replicate p false ++ cbits

/-- p = 4, L = 5 all-true c: band cells 6..10 deposited (sea flips visible);
    separator, sea cell 5, and remaining c bits untouched. T = 9 + 7·5 = 44;
    head on qRead one past the last c bit. -/
theorem ctrl_bw_p4l5_alltrue :
    let M := bandWriteTM
    let c0 := runSteps M (bwTape 4 (List.replicate 5 true)) 44
    c0.state.val = 11 ∧
    c0.head = 14 ∧
    Config.tapeAt M c0 0 = false ∧
    Config.tapeAt M c0 4 = true ∧
    Config.tapeAt M c0 5 = false ∧
    Config.tapeAt M c0 6 = true ∧
    Config.tapeAt M c0 7 = true ∧
    Config.tapeAt M c0 8 = true ∧
    Config.tapeAt M c0 9 = true ∧
    Config.tapeAt M c0 10 = true ∧
    Config.tapeAt M c0 11 = true ∧
    Config.tapeAt M c0 12 = true ∧
    Config.tapeAt M c0 13 = true := by
  native_decide

/-- p = 4, mixed c = [T,F,T,F,T]: band = [T,F,T,F,T] at cells 6..10. Four
    flips (6: F→T, 8: F→T, 9: T→F, 10: F→T) distinguish deposition from
    pass-through — a bit-loss bug in the transit states would fail here;
    sea cell 5 and c bits 11..13 preserved. -/
theorem ctrl_bw_p4l5_mixed :
    let M := bandWriteTM
    let c0 := runSteps M (bwTape 4 [true, false, true, false, true]) 44
    c0.state.val = 11 ∧
    c0.head = 14 ∧
    Config.tapeAt M c0 5 = false ∧
    Config.tapeAt M c0 6 = true ∧
    Config.tapeAt M c0 7 = false ∧
    Config.tapeAt M c0 8 = true ∧
    Config.tapeAt M c0 9 = false ∧
    Config.tapeAt M c0 10 = true ∧
    Config.tapeAt M c0 11 = true ∧
    Config.tapeAt M c0 12 = false ∧
    Config.tapeAt M c0 13 = true := by
  native_decide

/-- p = 4, L = 3: T = 9 + 7·3 = 30; band cells 6..8 deposited entirely within
    the sea/boundary zone (targets 6..8 < c-start 9), head at 12. -/
theorem ctrl_bw_p4l3 :
    let M := bandWriteTM
    let c0 := runSteps M (bwTape 4 (List.replicate 3 true)) 30
    c0.state.val = 11 ∧
    c0.head = 12 ∧
    Config.tapeAt M c0 5 = false ∧
    Config.tapeAt M c0 6 = true ∧
    Config.tapeAt M c0 7 = true ∧
    Config.tapeAt M c0 8 = true ∧
    Config.tapeAt M c0 9 = true ∧
    Config.tapeAt M c0 10 = true ∧
    Config.tapeAt M c0 11 = true := by
  native_decide

/-!
## G3.3 prep — Tier-1 locality filter (design doc §9.15g/§9.16)

The locality filter (§9.15g) demands that every primitive relationship name
which operand is local at each write/compare step. Its step-level foundation
is partially in `PvsNP.lean` already: `Config.tapeAt_step` (only the old head
position changes per step — the single-position principle as a theorem),
`Config.step_head` (head moves ±1), and the tableau-specific reach bound at
the Cook-Levin gadget. Two generalizations are landed here.
-/

/-- **Reachability costs steps.** In any valid computation table, the head
after `t` steps is within distance `t` of its start (the initial configuration
places it at 0). Contrapositive: reaching a cell at distance `d` takes at
least `d` steps — every leg between two tape positions is paid for out of the
step budget. This is the formal core behind the NR1 argument (§9.14b): legs
whose length scales with the input consume input-many steps, so a machine
cannot pair distant operands without paying for the traversal — and cannot
even *discover* where to walk without boundary structure in the cells it
crosses. -/
theorem validTable_head_bound (M : SimpleTM) (T : ℕ) (w : BitString)
    (table : ComputationTable M T) (hv : validTable M T w table)
    (t : ℕ) (ht : t ≤ T) :
    Int.natAbs (table[t]!.head) ≤ t := by
  revert ht
  induction t with
  | zero =>
      intro _
      have h0 : table[0]! = Config.initial M w := hv.2.1
      rw [h0]
      simp [Config.initial]
  | succ t ih =>
      intro ht1  -- ht1 : t + 1 ≤ T
      have hlt : t < T := by omega
      have hstep : table[t + 1]! = (table[t]!).step M := hv.2.2.1 t hlt
      have ihT : t ≤ T := by omega
      have hb := ih ihT
      rw [hstep, Config.step_head]
      split <;> omega

/-- **Encoding honesty (local derivability).** Every cell of `pairEncode w c`
is determined by position alone (header/separator framing) or equals exactly
one input bit at an offset fixed by the position and `|w|`. No cell depends on
any global computation over the inputs.

This property is what makes the `simulates` field meaningful (§9.16). A
redefinition of `pairEncode` that embeds `verify w c` itself — an
*answer-embedding* encoding — would let a one-state machine read the answer
and trivially discharge any `simulates` obligation whose `verify` is
classically poly-time decidable, restoring the pre-repair trivialization
("without it every problem was in NP") through the back door of the encoding
definition. Such an encoding cannot satisfy an analogous locality theorem:
fix `w`, vary `c` across inputs with different answers; any fixed offset reads
a constant bit while the answer flips.

The universal form is proved immediately below (`pairEncode_local`); this
control pins the same decomposition where `native_decide` can reach it — a
fast tripwire against accidental redefinitions of the encoding. -/
theorem pairEncode_local_ctrl :
    let t := pairEncode [false, true, false] [true, false]
    t.length = 9 ∧
    t[0]! = false ∧ t[1]! = false ∧ t[2]! = false ∧  -- header (positional)
    t[3]! = true ∧                                     -- separator (positional)
    t[4]! = false ∧ t[5]! = true ∧ t[6]! = false ∧    -- w-region bits
    t[7]! = true ∧ t[8]! = false := by                 -- c-region bits
  native_decide

/-- **Encoding honesty, universal form** (Tier-1b; design doc §9.16). Every
cell of `pairEncode w c` is determined by position alone (header/separator
framing) or equals exactly one input bit at an offset fixed by the position
and `|w|`. No cell depends on any global computation over the inputs — the
property answer-embedding encodings cannot satisfy. -/
theorem pairEncode_local (w c : BitString) (i : Nat) :
    (pairEncode w c)[i]! =
      if i < w.length then false
      else if i = w.length then true
      else if i ≤ 2 * w.length then w[i - w.length - 1]!
      else c[i - 2 * w.length - 1]! := by
  -- Indexing helpers, self-proved in the file's existing style (no reliance
  -- on cons-indexing lemma names).
  have hz : ∀ (x : Bool) (l : List Bool), (x :: l)[0]! = x := by simp
  have hs : ∀ (x : Bool) (l : List Bool) (m : Nat), (x :: l)[m + 1]! = l[m]! := by
    simp
  have happ : ∀ (l₁ l₂ : List Bool) (j : Nat), (l₁ ++ l₂)[j]! =
      if j < l₁.length then l₁[j]! else l₂[j - l₁.length]! := by
    intro l₁ l₂ j
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append]
    by_cases h : j < l₁.length <;> simp [h]
  -- Right-associate the body so the header splits off at exactly |w| cells.
  have hre : pairEncode w c = List.replicate w.length false ++ ([true] ++ (w ++ c)) := by
    simp [pairEncode, List.append_assoc]
  rw [hre]
  by_cases h1 : i < w.length
  · -- header cell: positional constant false
    simp [happ, h1]
  · by_cases h2 : i = w.length
    · -- separator cell: positional constant true
      subst h2
      simp
    · by_cases h3 : i ≤ 2 * w.length
      · -- w-region cell at offset i − |w| − 1
        have hw : w.length < i := by omega
        obtain ⟨m, hm⟩ : ∃ m, i - w.length = m + 1 := ⟨i - w.length - 1, by omega⟩
        by_cases hmlt : m < w.length
        · simp [happ, h1, h2, h3, hmlt, hm, hs]
        · -- m ≥ p with i ≤ 2p would give i ≥ 2p+1: contradiction
          exfalso
          omega
      · -- c-region cell (or blank default past the tape end)
        have hi : 2 * w.length < i := by omega
        obtain ⟨m, hm⟩ : ∃ m, i - w.length = m + 1 := ⟨i - w.length - 1, by omega⟩
        have hnm : ¬(m < w.length) := by omega
        have hidx : m - w.length = i - 2 * w.length - 1 := by omega
        simp [happ, h1, h2, h3, hnm, hm, hs, hidx]

/-! # Option (ii) honesty audit — scratch development copy (§9.18e item 3) -/

open Computability Turing List Polynomial Nat


/-- **Option (ii) layout** (§9.18d): occurrence-indexed certificate bits placed
at fixed offsets from their tags. `tags` is the occurrence-tag stream, `bits`
the certificate-bit stream; the output interleaves `[tag₀, bit₀, tag₁, bit₁, …]`,
truncating at the shorter stream (occurrences beyond the certificate length are
dropped — the layout never invents content). -/
def occInterleave : BitString → BitString → BitString
  | [], _ => []
  | _, [] => []
  | t :: ts, b :: bs => t :: b :: occInterleave ts bs

-- ============ controls on the layout ============

-- Control 1: truncation semantics (min length wins; extra tags dropped).
example : occInterleave [true, false, true] [false, true]
    = [true, false, false, true] := by native_decide

-- Control 2: concrete projection decomposition (in-range cells only —
-- out-of-range `l[i]!` panics under native_decide even when rfl-provable).
example : ∀ j < 4,
    (occInterleave [true, false, true, false] [false, true, true, false])[2*j]! =
      [true, false, true, false][j]! ∧
    (occInterleave [true, false, true, false] [false, true, true, false])[2*j+1]! =
      [false, true, true, false][j]! := by native_decide

-- Control 3: past-the-end cells are positional constants (blank default).
-- Kernel-level control — see the note on Control 2.
example : (occInterleave [true, false] [false])[4]! = false := by rfl
example : (occInterleave [true, false] [false]).length = 2 := by native_decide

-- ============ local derivability (structural relocation) ============

/-- The interleaved layout's extent: exactly `2 · min |t| |b|` cells. -/
theorem occInterleave_length (t b : BitString) :
    (occInterleave t b).length = 2 * min t.length b.length := by
  induction t generalizing b with
  | nil => simp [occInterleave]
  | cons t' ts ih =>
    cases b with
    | nil => simp [occInterleave]
    | cons b' bs =>
      have hunfold : occInterleave (t' :: ts) (b' :: bs) = t' :: b' :: occInterleave ts bs := rfl
      rw [hunfold, List.length_cons, List.length_cons, ih bs]
      simp only [List.length_cons]
      omega

/-- **Locality, even cells**: cell `2j` of the interleaved layout is exactly
the tag stream's bit `j` (in-range). -/
theorem occInterleave_get_even (t b : BitString) :
    ∀ j, j < min t.length b.length → (occInterleave t b)[2 * j]! = t[j]! := by
  have hs : ∀ (x y : Bool) (l : List Bool) (m : Nat), (x :: y :: l)[m + 2]! = l[m]! := by
    intro x y l m
    simp
  induction t generalizing b with
  | nil =>
    intro j h
    simp at h
  | cons t' ts ih =>
    intro j h
    cases b with
    | nil =>
      simp at h
    | cons b' bs =>
      have hunfold : occInterleave (t' :: ts) (b' :: bs) = t' :: b' :: occInterleave ts bs := rfl
      rw [hunfold]
      rcases j with _ | j'
      · -- j = 0: cell 0 is the tag head
        simp
      · -- j = j'+1: peel two cells down to the tail, then apply ih
        have hmin : j' < min ts.length bs.length := by
          simp only [List.length_cons] at h
          omega
        have hidx : 2 * (j' + 1) = 2 * j' + 2 := by omega
        rw [hidx, hs, ih bs j' hmin]
        · -- RHS: (t' :: ts)[j'+1]! = ts[j']!
          simp

/-- **Locality, odd cells**: cell `2j+1` is exactly the bit stream's bit `j`. -/
theorem occInterleave_get_odd (t b : BitString) :
    ∀ j, j < min t.length b.length → (occInterleave t b)[2 * j + 1]! = b[j]! := by
  have hs : ∀ (x y : Bool) (l : List Bool) (m : Nat), (x :: y :: l)[m + 2]! = l[m]! := by
    intro x y l m
    simp
  induction t generalizing b with
  | nil =>
    intro j h
    simp at h
  | cons t' ts ih =>
    intro j h
    cases b with
    | nil =>
      simp at h
    | cons b' bs =>
      have hunfold : occInterleave (t' :: ts) (b' :: bs) = t' :: b' :: occInterleave ts bs := rfl
      rw [hunfold]
      rcases j with _ | j'
      · -- j = 0: cell 1 is the bit head
        simp
      · -- j = j'+1: index 2(j'+1)+1 = (2j'+1)+2 → peel to tail, apply ih
        have hmin : j' < min ts.length bs.length := by
          simp only [List.length_cons] at h
          omega
        have hidx : 2 * (j' + 1) + 1 = (2 * j' + 1) + 2 := by omega
        rw [hidx, hs, ih bs j' hmin]
        · -- RHS: (b' :: bs)[j'+1]! = bs[j']!
          simp

/-- **Locality, past-the-end cells**: positional constants (blank default). -/
theorem occInterleave_past_end (t b : BitString) (i : ℕ)
    (h : 2 * min t.length b.length ≤ i) : (occInterleave t b)[i]! = false := by
  have hl : (occInterleave t b).length = 2 * min t.length b.length := occInterleave_length t b
  rw [List.getElem!_eq_getElem?_getD]
  have hnone : (occInterleave t b)[i]? = none := by
    rw [List.getElem?_eq_none]
    omega
  rw [hnone]
  rfl

-- ============ answer-embedding exclusion (the criterion has teeth) ============

/-- **The refined honesty criterion's negative side** (§9.21): if `verify` is
not determined by any single certificate position — for every `(w, c, q)` there
is a variant `c'` agreeing with `c` at `q` but flipping the answer — then no
fixed cell of `pairEncode` embeds it. Every cell reads a source position fixed
by `(i, |w|)` (`pairEncode_local`); the variant agrees at that position while
the embedded answer flips — contradiction. This excludes answer-embedding for
any verify that genuinely depends on ≥ 2 certificate positions (SAT_verify's
shape), while permitting the honest case: a verify that IS a projection of one
input bit (the tape contains the answer as input; reading it is not cheating).
The argument transfers verbatim to any locally derivable encoding, `occInterleave` included. -/
theorem pairEncode_no_answer_embedding
    (verify : BitString → BitString → Bool)
    (h_nonproj : ∀ (w c : BitString) (q : ℕ),
      ∃ c' , c'[q]! = c[q]! ∧ verify w c' ≠ verify w c) :
    ∀ (i : ℕ), ¬ ∀ (w c : BitString), (pairEncode w c)[i]! = verify w c := by
  intro i h_emb
  -- Contradiction schema: agreeing cells + differing answers refute any embedding.
  have contra : ∀ (w c₁ c₂ : BitString),
      (pairEncode w c₁)[i]! = (pairEncode w c₂)[i]! →
      verify w c₁ ≠ verify w c₂ → False := fun w c₁ c₂ hcell hne =>
    hne ((h_emb w c₁).symm.trans (hcell.trans (h_emb w c₂)))
  -- Region analysis on cell i, with w := [false] fixed (|w| = 1).
  by_cases hreg : i < 1
  · -- header region: cell 0 is the positional constant false, independent of c
    have hi0 : i = 0 := by omega
    subst hi0
    obtain ⟨c₂, _, hc₂ne⟩ := h_nonproj [false] [true] 0
    have hcell : (pairEncode [false] [true])[0]! = (pairEncode [false] c₂)[0]! := by
      simp [pairEncode]
    exact contra [false] [true] c₂ hcell (Ne.symm hc₂ne)
  · by_cases hsep : i = 1
    · -- separator region: cell 1 is the positional constant true
      subst hsep
      obtain ⟨c₂, _, hc₂ne⟩ := h_nonproj [false] [true] 0
      have hcell : (pairEncode [false] [true])[1]! = (pairEncode [false] c₂)[1]! := by
        simp [pairEncode]
      exact contra [false] [true] c₂ hcell (Ne.symm hc₂ne)
    · by_cases hw : i ≤ 2
      · -- w-region: i = 2 forced; cell is w[0]!, independent of c
        have hi2 : i = 2 := by omega
        subst hi2
        obtain ⟨c₂, _, hc₂ne⟩ := h_nonproj [false] [true] 0
        have hcell : (pairEncode [false] [true])[2]! = (pairEncode [false] c₂)[2]! := by
          simp [pairEncode]
        exact contra [false] [true] c₂ hcell (Ne.symm hc₂ne)
      · -- c-region: cell reads c[i − 2·|w| − 1]!; flip the verify AT THE SOURCE
        obtain ⟨c₂, hc₂q, hc₂ne⟩ := h_nonproj [false] [true] (i - 2 * 1 - 1)
        have h1 := pairEncode_local [false] [true] i
        have h3 := pairEncode_local [false] c₂ i
        have hcell : (pairEncode [false] [true])[i]! = (pairEncode [false] c₂)[i]! := by
          simp [hreg, hsep, hw, h1, h3, hc₂q]
        exact contra [false] [true] c₂ hcell (Ne.symm hc₂ne)