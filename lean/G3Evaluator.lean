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