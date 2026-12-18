import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Fintype.Prod

open Turing StateTransition TM2 Stmt

/-!
# Probe: tape peels + blank-selection materialization (M3′c-1, §9.34 staging — P6)

§9.34.F's P6 stage: the last unvalidated walk-layer mechanics, isolated per the
owner ruling of 2026-12-18 ("Don't expand P6 into a premature WalkPhase
integration test"). Closes §9.34.E gaps 1–3:

1. **qBlock tape peel** → Q markers (setupTM S0 idiom composed with marker
   push — both halves production-validated, the composition new).
2. **blankBlock tape peel** → BLANK@26 park (§9.34 D-C dedicated slot;
   delimiter-first pop).
3. **Blank-selection materialization**, at BOTH entry sites: L-MAT and R-MAT
   are verbatim twin clusters (branch on BLANK via the SKEL_G pop/push-back
   idiom → two-pass copy PF or PT → CONST). P7 transcribes both copies, so
   both are probed here.

Acceptance criteria (owner ruling 2026-12-18): both blank values tested;
qBlock consumption verified; blankBlock peeling verified; L/R materialization
verified; native execution + halt behavior pinned; frozen-intactness checked.

## Stack layout (K := Fin 27 — WalkPhase census indices, §9.34.C)

Indices mirror the assembled walk exactly so P6's label bodies transcribe into
P7 with zero re-indexing risk: 0 = TAPE, 8 = Q (peeled qBlock markers),
11 = SCR (copy scratch), 12 = PF, 13 = PT, 16 = CONST, 26 = BLANK. Unused
slots stay empty. k₀/k₁ are vestigial here (uniform Bool stacks; every probe
uses arbitrary values — derivePSVTM ships k₀=4, k₁=1).

## Labels (Λ := Fin 14)

0  PEEL_Q        pop TAPE bits → push false markers@Q; terminator [t] → 1
                 (setupTM S0 idiom verbatim: pred = none∨true exits)
1  PEEL_DELIM    pop blankBlock delimiter; some true → 2; malformed → halt
2  PEEL_BLANK    pop blank bit → BLANK@26; goto 3
3  MAT_L_BRANCH  read BLANK via pop/push-back (SKEL_G idiom — the bit survives
                 for R-MAT's re-read); false → 4 (PF), true → 6 (PT)
4  MAT_PF_A      drain PF@12 → SCR@11; exhaustion → 5
5  MAT_PF_B      drain SCR@11 → CONST@16 + PF@12 (dual-push, PF preserved);
                 exhaustion → 8 (CONST_DRAIN)
6  MAT_PT_A      drain PT@13 → SCR@11; exhaustion → 7
7  MAT_PT_B      dual-push SCR → CONST + PT; exhaustion → 8
8  CONST_DRAIN   discard CONST@16 (pop, never push); exhaustion → 9. Models
                 the real walk's handoff guarantee: region A's generic cells
                 end with RESTORE_C drain-to-discard and region B never touches
                 CONST, so R entry sees an empty CONST. Also a fixture: if the
                 drain were skipped, R-MAT's dual-push would mix onto residue
                 and the final pins would catch it.
9  MAT_R_BRANCH  twin of 3; false → 10, true → 12
10 MAT_PF2_A     drain PF@12 → SCR@11; exhaustion → 11
11 MAT_PF2_B     dual-push SCR → CONST + PF; exhaustion → halt (R-MAT done —
                 P7 retargets this exit to R_DRIVER)
12 MAT_PT2_A     drain PT@13 → SCR@11; exhaustion → 13
13 MAT_PT2_B     dual-push SCR → CONST + PT; exhaustion → halt

## Instance and expected values

q = 3 (P2's instance): PF = bin(q+1) = bin(4) = [f,f,t], PT = bin(q+2) =
bin(5) = [t,f,t] LSB-first — the exact P2 PAT literals. Entry tape head-first:
encLenUnary(3) ++ blankBlock(b) ++ residue = [f,f,f,t] ++ [t,b] ++ [f,t,f].
blank = false → CONST = PF; blank = true → CONST = PT (§9.33.B step 6's
region L/R blank-selected const).

Hand-traced step ledger (scan-authoritative before any pin — Gate-1 rhythm):
PEEL_Q 4 (3 markers + terminator) + PEEL_DELIM 1 + PEEL_BLANK 1 + branch 1 +
MAT cluster 8 (width-3 pattern: drain 3+1, dual-push 3+1 — P2's "MAT 4+4") +
CONST_DRAIN 4 + branch 1 + R-MAT cluster 8 = **28 total**; L-MAT complete at
step **15**. Both blank values share the counts (PF/PT both width 3).

## Frozen-intactness scope (criterion 6)

Pinned: PF/PT preserved through both dual-pushes; TAPE below the peel point =
residue only (both blocks fully consumed); BLANK@26 survives two pop/push-back
reads; SCR fully drained. START/ACCEPT are out of P6 scope — no PSV derivation
here (that rides P7's prelude section, §9.34.E gap list).

## Malformed edges (totality documented, unpinned)

PEEL_DELIM on non-true → graceful halt; PEEL_BLANK on empty tape → defensive
false default into BLANK; MAT branches on empty BLANK → graceful halt. The
machine stays total over all inputs (D-w0 principle); only well-formed tapes
are pinned.
-/

/-- **P6 machine: tape peels + blank-selection materialization.** qBlock → Q,
blankBlock → BLANK@26, then the L-entry and R-entry materialization clusters
(branch on BLANK → two-pass copy PF or PT → CONST). See header for layout. -/
def peelMatTM : FinTM2 where
  K := Fin 27
  k₀ := 0
  k₁ := 16
  Γ _ := Bool
  Λ := Fin 14
  main := 0
  σ := Option Bool
  initialState := none
  m := fun ph =>
    match ph.val with
    | 0 =>
        -- PEEL_Q: pop TAPE bits → push false markers@Q; terminator [t] → 1.
        -- setupTM S0 idiom verbatim (production-validated unary peel).
        pop (0 : Fin 27) (fun _ h => h)
          (branch (fun st => match st with | none => true | some b => b)
            (goto (fun _ => (1 : Fin 14)))
            (push (8 : Fin 27) (fun _ => false)
              (goto (fun _ => (0 : Fin 14)))))
    | 1 =>
        -- PEEL_DELIM: pop blankBlock delimiter; must be true → 2; malformed → halt.
        pop (0 : Fin 27) (fun _ h => h)
          (branch (fun st => match st with | some true => true | _ => false)
            (goto (fun _ => (2 : Fin 14)))
            halt)
    | 2 =>
        -- PEEL_BLANK: pop blank bit → BLANK@26 (dedicated slot, §9.34 D-C).
        pop (0 : Fin 27) (fun _ h => h)
          (push (26 : Fin 27)
              (fun st => match st with | some b => b | none => false)
            (goto (fun _ => (3 : Fin 14))))
    | 3 =>
        -- MAT_L_BRANCH: read BLANK via pop/push-back (SKEL_G idiom — the bit
        -- survives for R-MAT's re-read); dispatch on value.
        pop (26 : Fin 27) (fun _ h => h)
          (branch (fun st => match st with | none => true | _ => false)
            halt
            (push (26 : Fin 27)
                (fun st => match st with | some b => b | none => false)
              (branch (fun st => match st with | some b => b | none => false)
                (goto (fun _ => (6 : Fin 14)))
                (goto (fun _ => (4 : Fin 14))))))
    | 4 =>
        -- MAT_PF_A: drain PF@12 → SCR@11; exhaustion → MAT_PF_B.
        pop (12 : Fin 27) (fun _ h => h)
          (branch (fun st => match st with | none => true | _ => false)
            (goto (fun _ => (5 : Fin 14)))
            (push (11 : Fin 27)
                (fun st => match st with | some b => b | none => false)
              (goto (fun _ => (4 : Fin 14)))))
    | 5 =>
        -- MAT_PF_B: drain SCR@11 → CONST@16 + PF@12 (dual-push, PF preserved);
        -- exhaustion → CONST_DRAIN.
        pop (11 : Fin 27) (fun _ h => h)
          (branch (fun st => match st with | none => true | _ => false)
            (goto (fun _ => (8 : Fin 14)))
            (push (16 : Fin 27)
                (fun st => match st with | some b => b | none => false)
              (push (12 : Fin 27)
                  (fun st => match st with | some b => b | none => false)
                (goto (fun _ => (5 : Fin 14))))))
    | 6 =>
        -- MAT_PT_A: drain PT@13 → SCR@11; exhaustion → MAT_PT_B.
        pop (13 : Fin 27) (fun _ h => h)
          (branch (fun st => match st with | none => true | _ => false)
            (goto (fun _ => (7 : Fin 14)))
            (push (11 : Fin 27)
                (fun st => match st with | some b => b | none => false)
              (goto (fun _ => (6 : Fin 14)))))
    | 7 =>
        -- MAT_PT_B: drain SCR@11 → CONST@16 + PT@13 (dual-push, PT preserved);
        -- exhaustion → CONST_DRAIN.
        pop (11 : Fin 27) (fun _ h => h)
          (branch (fun st => match st with | none => true | _ => false)
            (goto (fun _ => (8 : Fin 14)))
            (push (16 : Fin 27)
                (fun st => match st with | some b => b | none => false)
              (push (13 : Fin 27)
                  (fun st => match st with | some b => b | none => false)
                (goto (fun _ => (7 : Fin 14))))))
    | 8 =>
        -- CONST_DRAIN: discard CONST@16 (pop, never push); exhaustion → 9.
        pop (16 : Fin 27) (fun _ h => h)
          (branch (fun st => match st with | none => true | _ => false)
            (goto (fun _ => (9 : Fin 14)))
            (goto (fun _ => (8 : Fin 14))))
    | 9 =>
        -- MAT_R_BRANCH: twin of MAT_L_BRANCH; false → 10, true → 12.
        pop (26 : Fin 27) (fun _ h => h)
          (branch (fun st => match st with | none => true | _ => false)
            halt
            (push (26 : Fin 27)
                (fun st => match st with | some b => b | none => false)
              (branch (fun st => match st with | some b => b | none => false)
                (goto (fun _ => (12 : Fin 14)))
                (goto (fun _ => (10 : Fin 14))))))
    | 10 =>
        -- MAT_PF2_A: drain PF@12 → SCR@11; exhaustion → MAT_PF2_B.
        pop (12 : Fin 27) (fun _ h => h)
          (branch (fun st => match st with | none => true | _ => false)
            (goto (fun _ => (11 : Fin 14)))
            (push (11 : Fin 27)
                (fun st => match st with | some b => b | none => false)
              (goto (fun _ => (10 : Fin 14)))))
    | 11 =>
        -- MAT_PF2_B: dual-push SCR → CONST + PF; exhaustion → halt. P7 retargets
        -- this exit to R_DRIVER.
        pop (11 : Fin 27) (fun _ h => h)
          (branch (fun st => match st with | none => true | _ => false)
            halt
            (push (16 : Fin 27)
                (fun st => match st with | some b => b | none => false)
              (push (12 : Fin 27)
                  (fun st => match st with | some b => b | none => false)
                (goto (fun _ => (11 : Fin 14))))))
    | 12 =>
        -- MAT_PT2_A: drain PT@13 → SCR@11; exhaustion → MAT_PT2_B.
        pop (13 : Fin 27) (fun _ h => h)
          (branch (fun st => match st with | none => true | _ => false)
            (goto (fun _ => (13 : Fin 14)))
            (push (11 : Fin 27)
                (fun st => match st with | some b => b | none => false)
              (goto (fun _ => (12 : Fin 14)))))
    | 13 =>
        -- MAT_PT2_B: dual-push SCR → CONST + PT; exhaustion → halt.
        pop (11 : Fin 27) (fun _ h => h)
          (branch (fun st => match st with | none => true | _ => false)
            halt
            (push (16 : Fin 27)
                (fun st => match st with | some b => b | none => false)
              (push (13 : Fin 27)
                  (fun st => match st with | some b => b | none => false)
                (goto (fun _ => (13 : Fin 14))))))
    | _ => halt

/-- peelMatTM stack layout helper — WalkPhase census indices (§9.34.C). -/
def pbStk (tape q scr pf pt const blank : List Bool) : Fin 27 → List Bool :=
  fun k => if k = 0 then tape else if k = 8 then q else if k = 11 then scr
    else if k = 12 then pf else if k = 13 then pt else if k = 16 then const
    else if k = 26 then blank else []

/-- Ascribed projections (probe-multiplication lesson). -/
def tapeAtPB (c : peelMatTM.Cfg) : List Bool := c.stk (0 : Fin 27)
def qAtPB (c : peelMatTM.Cfg) : List Bool := c.stk (8 : Fin 27)
def scrAtPB (c : peelMatTM.Cfg) : List Bool := c.stk (11 : Fin 27)
def pfAtPB (c : peelMatTM.Cfg) : List Bool := c.stk (12 : Fin 27)
def ptAtPB (c : peelMatTM.Cfg) : List Bool := c.stk (13 : Fin 27)
def constAtPB (c : peelMatTM.Cfg) : List Bool := c.stk (16 : Fin 27)
def blankAtPB (c : peelMatTM.Cfg) : List Bool := c.stk (26 : Fin 27)
def labelAtPB (c : peelMatTM.Cfg) : Option (Fin 14) := c.l

/-- Step count until halt (None if maxN exhausted first) — P2/P5 idiom. -/
partial def haltStep (M : FinTM2) (maxN : Nat) (cfg : M.Cfg) : Option Nat :=
  if maxN = 0 then none
  else
    match M.step cfg with
    | none => some 0
    | some c =>
        match haltStep M (maxN - 1) c with
        | none => none
        | some r => some (r + 1)

/-- Run to halt (or maxN); Some final config iff halted. -/
partial def finalPB (cfg : peelMatTM.Cfg) (maxN : Nat := 200) :
    Option peelMatTM.Cfg :=
  if maxN = 0 then none
  else match peelMatTM.step cfg with
    | none => some cfg
    | some c' => finalPB c' (maxN - 1)

-- ================= expected values =================

/-- PF = bin(q+1) = bin(4) LSB-first — the exact P2 PAT literal (blank=false). -/
def pbPF : List Bool := [false, false, true]

/-- PT = bin(q+2) = bin(5) LSB-first — the exact P2 blank=true literal. -/
def pbPT : List Bool := [true, false, true]

/-- Q = 3 machine-pushed false markers (qBlock fully peeled, terminator dropped). -/
def pbQ : List Bool := [false, false, false]

/-- TAPE residue below the peel point — never consumed by the initial family. -/
def pbResidue : List Bool := [false, true, false]

/-- Entry tape head-first: encLenUnary(3) ++ blankBlock(b) ++ residue. -/
def pbTape (b : Bool) : List Bool :=
  [false, false, false, true] ++ [true, b] ++ pbResidue

-- ================= configs =================

/-- PB(b): q=3 tape with blank bit b; Q/SCR/CONST empty; PF/PT parked. -/
def cfgPB (b : Bool) : peelMatTM.Cfg :=
  ⟨some (0 : Fin 14), none, pbStk (pbTape b) [] [] pbPF pbPT [] []⟩

-- ================= haltStep scan (gate-1: authoritative before pinning) =================

#eval haltStep peelMatTM 200 (cfgPB false)   -- ledger predicted some 28
#eval haltStep peelMatTM 200 (cfgPB true)    -- ledger predicted some 28

-- ================= output dumps (pass 1 verification) =================

#eval do
  for b in [false, true] do
    let mid := (flip bind peelMatTM.step)^[15] (cfgPB b)
    IO.println s!"PB({b}): after-LMAT(15) CONST={Option.map constAtPB mid} BLANK={Option.map blankAtPB mid} label={Option.map labelAtPB mid}"
    match finalPB (cfgPB b) with
    | none => IO.println s!"PB({b}): did not halt within budget"
    | some cur =>
        IO.println s!"PB({b}): FINAL CONST={constAtPB cur} BLANK={blankAtPB cur} Q={qAtPB cur}"
        IO.println s!"PB({b}):   TAPE={tapeAtPB cur} PF={pfAtPB cur} PT={ptAtPB cur} SCR={scrAtPB cur} label={labelAtPB cur}"

-- ================= pins (native_decide; N = scan-authoritative) =================

/-- **PB L-MAT, blank=false.** At step 15 the L-entry materialization has
written CONST = PF = bin(4), and BLANK@26 survives the pop/push-back read. -/
theorem pb_lmat_false :
    Option.map constAtPB ((flip bind peelMatTM.step)^[15] (cfgPB false)) = some pbPF ∧
    Option.map blankAtPB ((flip bind peelMatTM.step)^[15] (cfgPB false)) = some [false] := by
  native_decide

/-- **PB L-MAT, blank=true.** CONST = PT = bin(5); BLANK survives. -/
theorem pb_lmat_true :
    Option.map constAtPB ((flip bind peelMatTM.step)^[15] (cfgPB true)) = some pbPT ∧
    Option.map blankAtPB ((flip bind peelMatTM.step)^[15] (cfgPB true)) = some [true] := by
  native_decide

/-- **PB peels consumed, blank=false.** qBlock fully peeled (Q = 3 markers,
terminator dropped), blankBlock fully peeled (BLANK = [false], delimiter
consumed), TAPE = residue only. -/
theorem pb_peels_false :
    Option.map qAtPB ((flip bind peelMatTM.step)^[28] (cfgPB false)) = some pbQ ∧
    Option.map tapeAtPB ((flip bind peelMatTM.step)^[28] (cfgPB false)) = some pbResidue ∧
    Option.map blankAtPB ((flip bind peelMatTM.step)^[28] (cfgPB false)) = some [false] := by
  native_decide

/-- **PB peels consumed, blank=true.** Same with BLANK = [true]. -/
theorem pb_peels_true :
    Option.map qAtPB ((flip bind peelMatTM.step)^[28] (cfgPB true)) = some pbQ ∧
    Option.map tapeAtPB ((flip bind peelMatTM.step)^[28] (cfgPB true)) = some pbResidue ∧
    Option.map blankAtPB ((flip bind peelMatTM.step)^[28] (cfgPB true)) = some [true] := by
  native_decide

/-- **PB final materialization, blank=false.** After CONST_DRAIN + R-MAT,
CONST = PF again — the R-entry cluster rewrites cleanly from the drained
state, and the machine is halted. -/
theorem pb_final_false :
    Option.map constAtPB ((flip bind peelMatTM.step)^[28] (cfgPB false)) = some pbPF ∧
    Option.map labelAtPB ((flip bind peelMatTM.step)^[28] (cfgPB false)) = some none := by
  native_decide

/-- **PB final materialization, blank=true.** CONST = PT; halted. -/
theorem pb_final_true :
    Option.map constAtPB ((flip bind peelMatTM.step)^[28] (cfgPB true)) = some pbPT ∧
    Option.map labelAtPB ((flip bind peelMatTM.step)^[28] (cfgPB true)) = some none := by
  native_decide

/-- **PB frozen-intactness, blank=false.** PF/PT preserved through both
dual-pushes; SCR fully drained. -/
theorem pb_frozen_false :
    Option.map pfAtPB ((flip bind peelMatTM.step)^[28] (cfgPB false)) = some pbPF ∧
    Option.map ptAtPB ((flip bind peelMatTM.step)^[28] (cfgPB false)) = some pbPT ∧
    Option.map scrAtPB ((flip bind peelMatTM.step)^[28] (cfgPB false)) = some [] := by
  native_decide

/-- **PB frozen-intactness, blank=true.** Same with the PT path exercised. -/
theorem pb_frozen_true :
    Option.map pfAtPB ((flip bind peelMatTM.step)^[28] (cfgPB true)) = some pbPF ∧
    Option.map ptAtPB ((flip bind peelMatTM.step)^[28] (cfgPB true)) = some pbPT ∧
    Option.map scrAtPB ((flip bind peelMatTM.step)^[28] (cfgPB true)) = some [] := by
  native_decide