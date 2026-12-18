import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Fintype.Prod
import PvsNP

open Turing StateTransition TM2 Stmt

/-!
# Probe: region B walk (M3′c-1, §9.33 staging — P4 stage)

§9.33.E stage P4: the tt-padding region. B cells driven by BRUN markers, each
emitting **skeleton and-tag ++ reduced cell unit** into O under the D2 raw-order
convention (final global reversal is the walk layer's business). The reduced
cycle (§9.33.C) drops the sym-sum half entirely: symClause is the constant tt,
so there is no CONST pop, no SumS/lenS, no FIN — only the advance sum
(Ctr + stride → new counter) and the head-node emission.

## Reduced cycle vs full cycle (§9.33.C; cellCycleTM transcription)

    FUSED_B(0)   pop Ctr→d?, stride→s? (no const pop); allNone → FIN_C. The
                 full-cycle allNone test is reused verbatim: y? ≡ none here, so
                 it reduces exactly to d?=none ∧ s?=none. Skip FIN — no sym
                 carry-out exists in region B.
    RETAIN_B(1)  H ← d, lenH marker (d? always some under the width invariant);
                 Rs ← s? on some-pops only. No Rc branch: const is never popped.
    COMPUTE_B(2) advance sum → SumC only; carryS dead (loaded false). No SumS
                 push, no lenS marker.
    FIN_C(3)     shared body verbatim; exit rewired RESTORE_C → RESTORE_S
                 (Rc is never written in region B — nothing to discard).
    RESTORE_S(4)   shared body verbatim (cellCycleTM label 6).
    NEWCTR(5)      cellCycleTM label 7 + P3's cell-entry carry reset at
                   exhaustion (load carries := false before B1) — without it
                   a FIN_C-firing cell poisons the next cell's bit-0 sum.
    B1(6)        cell-and tag [f,t,f] (= E1 verbatim).
    B2(7)        tt literal [t,f,f] — REPLACES E2..E5 (sym var tag, lenS drain,
                 terminator t, SumS digits): symClause is constant tt.
    E6..E10      shared bodies verbatim (not-tag [f,f,t], head var tag [f,f,f],
                 lenH falses, terminator t, H digits MSB-first); E10 exhaustion
                 → DRIVER instead of halt — the one routing change vs
                 cellCycleTM (the walk loop).
    DRIVER(13)   pop BRUN; some → SKELETON_B; none → halt (region B end).
    SKELETON_B(14) foldr and-tag [f,t,f] → O before each cell unit.

Entry (main := 13) is DRIVER directly — no materialization pass (CONST is dead
in region B), so B = 0 degrades gracefully: pop none → halt, O empty, counter
untouched (the D-w0-style edge, now forced by construction rather than ruled).

## Stack layout (K := Fin 12)

Indices 0–10 identical to cellCycleTM (Ctr, CONST†, O, H, SumS†, SumC, lenH,
lenS†, Rc†, Rs, stride) so the shared labels transcribe with only type-
annotation retargeting; † = dead slots in region B (kept for alignment).
11 = BRUN (driver fuel: B markers, values irrelevant — P2's TMARK discipline).

## Step-cost ledger (criterion B)

Per cell at counter width w with FIN_C carry digit cd ∈ {0,1}:

    wrapper   DRIVER 1 + SKELETON_B 1                =  2
    loop      w × (FUSED_B+RETAIN_B+COMPUTE_B) + 1  = 3w + 1
    FIN_C     1                                       =  1
    RESTORE_S r + 1 (r = stride width = 3)            =  4
    NEWCTR    w + cd + 1                              = w + cd + 1
    B1+B2+E6+E7+E9                                    =  5
    E8        w + 1;  E10  w + 1                      = 2w + 2
    cell total                                       = 6w + 16 + cd

Cross-validated against two ground truths: cellCycleTM CC1 = 49 (cycle body
only, no wrapper) and P2's pinned region-L cell-0 block = 51 (= 49 + 2
wrapper). Region B differs by the reduced body (no FIN/RESTORE_C/E2..E5;
B2 replaces them with 1 step).

## Instance and expected streams

q = 3 → stride = q+3 = 6; entry counter = bin(48) = headIdx(7), the region-A
handoff for |w|=2, T=2 (P3's pinned raCtrA2); BRUN = B markers. Heads advance
by 6 per cell: B=2 → 48, 54; B=4 → 48, 54, 60, 66 — the fourth cell crosses
the 2³ width boundary (bin(66) is 7 bits), exercising FIN_C's carry-out digit
path and lenH/H width extension mid-walk (P1/P3 discipline).

Per-cell stream: skel [f,t,f] ++ and-tag [f,t,f] ++ tt [t,f,f] ++ not-tag
[f,f,t] ++ varNode(head), where varNode(h) = [f,f,f] ++ [f×bitlen(h), t] ++
MSB-first(h) — encodeFormula's var case (PvsNP.lean:4309). Stream literals are
machine-generated from that model; the model reproduces P3's pinned
raStreamA0/A1/A2 exactly (51/127/209 bits), so the grounding is
cross-validated against machine-checked output, not hand arithmetic.

Expected haltStep (scan-authoritative before pinning): RB0 → 1, RB2 → 105,
RB4 → 216 (= 52 + 52 + 1 / 52 + 52 + 53 + 58 + 1; cell 3 carries the FIN_C
digit, cell 4 is width-7).
-/

/-- Full adder at the term level (probe-addition's validated definitions). -/
def faSum (a b c : Bool) : Bool := (a != b) != c

def faCarry (a b c : Bool) : Bool := (a && b) || ((a != b) && c)

/-- Cell-cycle register: (d?, y?, s?, carryS, carryC). In region B, y? is
always none and carryS is dead; both are kept for verbatim transcription of
the shared labels. -/
abbrev CCReg := Option Bool × Option Bool × Option Bool × Bool × Bool

/-- FUSED termination test (cellCycleTM verbatim): all three operand pops
returned none. In region B, y? ≡ none, so it reduces exactly to d?=none ∧
s?=none — reused unchanged. -/
def allNone (s : CCReg) : Bool :=
  match s.1, s.2.1, s.2.2.1 with
  | none, none, none => true
  | _, _, _ => false

/-- Sum digit with Option defaulting to false (unified-loop pass-through). -/
def faSumO (a o : Option Bool) (cin : Bool) : Bool :=
  match a, o with
  | some x, some y => faSum x y cin
  | some x, none => faSum x false cin
  | none, some y => faSum false y cin
  | none, none => false

/-- Carry-out with Option defaulting to false; both-none leaves carry
unchanged (emitTM's `| _, _ => s` discipline). -/
def faCarryO (a o : Option Bool) (cin : Bool) : Bool :=
  match a, o with
  | some x, some y => faCarry x y cin
  | some x, none => faCarry x false cin
  | none, some y => faCarry false y cin
  | none, none => cin

/-- **Region-B walk machine (§9.33.C reduced cycle).** Stacks:
0 = Ctr counter (input bin(48) LSB-first; OUTPUT after NEWCTR = advanced
counter), 1 = CONST† (dead), 2 = O output accumulator (raw stream order),
3 = H (head-index digit retention; drained MSB-first at E10), 4 = SumS†
(dead), 5 = SumC (advance-sum scratch; drained at NEWCTR → becomes Ctr),
6 = lenH markers, 7 = lenS† (dead), 8 = Rc† (dead), 9 = Rs (stride retention),
10 = stride bin(q+3) LSB-first (input; restored by RESTORE_S),
11 = BRUN driver fuel (B markers).

Labels: 0 = FUSED_B, 1 = RETAIN_B, 2 = COMPUTE_B, 3 = FIN_C, 4 = RESTORE_S,
5 = NEWCTR, 6 = B1 (cell-and tag), 7 = B2 (tt literal — replaces E2..E5),
8..12 = E6..E10 (shared head-node emission), 13 = DRIVER (BRUN pop; halt at
exhaustion), 14 = SKELETON_B (foldr and-tag before each cell). -/
def regionBTM : FinTM2 where
  K := Fin 12
  k₀ := 0
  k₁ := 2
  Γ _ := Bool
  Λ := Fin 15
  main := 13
  σ := CCReg
  initialState := (none, none, none, false, false)
  m := fun ph =>
    match ph.val with
    | 0 =>
        -- FUSED_B: pop Ctr→d?, stride→s?; all none → FIN_C (skip FIN: no sym
        -- carry-out), else RETAIN_B. y? ≡ none, so allNone is exact.
        pop (0 : Fin 12) (fun s h => (h, s.2))
          (pop (10 : Fin 12) (fun s h => (s.1, s.2.1, h, s.2.2.2.1, s.2.2.2.2))
            (branch allNone
              (goto (fun _ => (3 : Fin 15)))
              (goto (fun _ => (1 : Fin 15)))))
    | 1 =>
        -- RETAIN_B: H ← d, lenH marker (d? always some here); Rs ← s? on
        -- some-pops only. No Rc branch: const is never popped in region B.
        push (3 : Fin 12) (fun s => match s.1 with | some b => b | none => false)
          (push (6 : Fin 12) (fun _ => false)
            (branch (fun s => match s.2.2.1 with | some _ => true | none => false)
              (push (9 : Fin 12) (fun s => match s.2.2.1 with | some b => b | none => false)
                (goto (fun _ => (2 : Fin 15))))
              (goto (fun _ => (2 : Fin 15)))))
    | 2 =>
        -- COMPUTE_B: advance sum → SumC only; carryS dead (loaded false).
        -- No SumS push, no lenS marker (§9.33.C).
        push (5 : Fin 12) (fun s => faSumO s.1 s.2.2.1 s.2.2.2.2)
          (load (fun s => (s.1, s.2.1, s.2.2.1, false,
                      faCarryO s.1 s.2.2.1 s.2.2.2.2))
            (goto (fun _ => (0 : Fin 15))))
    | 3 =>
        -- FIN_C: advance carry-out digit → SumC when set; goto RESTORE_S
        -- (no RESTORE_C: Rc is never written in region B).
        branch (fun s => s.2.2.2.2)
          (push (5 : Fin 12) (fun _ => true)
            (goto (fun _ => (4 : Fin 15))))
          (goto (fun _ => (4 : Fin 15)))
    | 4 =>
        -- RESTORE_S: drain Rs → stride; exhaustion → NEWCTR (cellCycleTM 6)
        pop (9 : Fin 12) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (5 : Fin 15)))
            (push (10 : Fin 12)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (4 : Fin 15)))))
    | 5 =>
        -- NEWCTR: drain SumC (MSB-head) → Ctr (LSB-first); exhaustion → reset
        -- carries → B1. The carry reset is the cell-entry discipline (P3's
        -- regionATM NEWCTR, generalizing P2's stale-carry lesson): COMPUTE
        -- loads, FIN_C consumes, and between cells the register carries are
        -- dead — without this reset the next cell's first COMPUTE iteration
        -- starts from a stale carryC (RB4 cell 3 fires FIN_C; without the
        -- reset cell 4's bit-0 sum is poisoned while step counts stay
        -- unchanged — termination is carry-independent). Mirrors buildTM's
        -- LOOP per-increment reset.
        pop (5 : Fin 12) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (load (fun s => (s.1, s.2.1, s.2.2.1, false, false))
              (goto (fun _ => (6 : Fin 15))))
            (push (0 : Fin 12)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (5 : Fin 15)))))
    | 6 =>
        -- B1: cell-and tag [f,t,f] (= E1 verbatim)
        push (2 : Fin 12) (fun _ => false)
          (push (2 : Fin 12) (fun _ => true)
            (push (2 : Fin 12) (fun _ => false)
              (goto (fun _ => (7 : Fin 15)))))
    | 7 =>
        -- B2: tt literal [t,f,f] — replaces E2..E5 (symClause is constant;
        -- no sym var tag, no lenS drain, no terminator, no SumS digits)
        push (2 : Fin 12) (fun _ => true)
          (push (2 : Fin 12) (fun _ => false)
            (push (2 : Fin 12) (fun _ => false)
              (goto (fun _ => (8 : Fin 15)))))
    | 8 =>
        -- E6: not tag [f,f,t] (headClause = not var) — shared with full cycle
        push (2 : Fin 12) (fun _ => false)
          (push (2 : Fin 12) (fun _ => false)
            (push (2 : Fin 12) (fun _ => true)
              (goto (fun _ => (9 : Fin 15)))))
    | 9 =>
        -- E7: head var tag [f,f,f]
        push (2 : Fin 12) (fun _ => false)
          (push (2 : Fin 12) (fun _ => false)
            (push (2 : Fin 12) (fun _ => false)
              (goto (fun _ => (10 : Fin 15)))))
    | 10 =>
        -- E8: lenH falses → O; exhaustion → E9
        pop (6 : Fin 12) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (11 : Fin 15)))
            (push (2 : Fin 12) (fun _ => false)
              (goto (fun _ => (10 : Fin 15)))))
    | 11 =>
        -- E9: lenPref terminator t
        push (2 : Fin 12) (fun _ => true)
          (goto (fun _ => (12 : Fin 15)))
    | 12 =>
        -- E10: head digits MSB-first → O; exhaustion → DRIVER (walk loop —
        -- the one routing change vs cellCycleTM's halt)
        pop (3 : Fin 12) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (13 : Fin 15)))
            (push (2 : Fin 12)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (12 : Fin 15)))))
    | 13 =>
        -- DRIVER: pop BRUN; some → SKELETON_B; none → halt (region B end)
        pop (11 : Fin 12) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            halt
            (goto (fun _ => (14 : Fin 15))))
    | 14 =>
        -- SKELETON_B: foldr and-tag [f,t,f] → O before each cell unit
        push (2 : Fin 12) (fun _ => false)
          (push (2 : Fin 12) (fun _ => true)
            (push (2 : Fin 12) (fun _ => false)
              (goto (fun _ => (0 : Fin 15)))))
    | _ => halt

/-- Region-B stack constructor: (ctr const o h sumS sumC lenH lenS rc rs
stride brun). Dead slots (const, sumS, lenS, rc) are kept for index alignment
with cellCycleTM. -/
def rbStk (ctr const o h sumS sumC lenH lenS rc rs stride brun : List Bool) :
    Fin 12 → List Bool :=
  fun k => if k = 0 then ctr else if k = 1 then const else if k = 2 then o
    else if k = 3 then h else if k = 4 then sumS else if k = 5 then sumC
    else if k = 6 then lenH else if k = 7 then lenS else if k = 8 then rc
    else if k = 9 then rs else if k = 10 then stride else brun

def outAtRB (c : regionBTM.Cfg) : List Bool := c.stk (2 : Fin 12)
def ctrAtRB (c : regionBTM.Cfg) : List Bool := c.stk (0 : Fin 12)
def strAtRB (c : regionBTM.Cfg) : List Bool := c.stk (10 : Fin 12)
def brunAtRB (c : regionBTM.Cfg) : List Bool := c.stk (11 : Fin 12)
def labelAtRB (c : regionBTM.Cfg) : Option (Fin 15) := c.l

/-- Step count until halt (None if maxN exhausted first) — P2/P3 idiom. -/
partial def haltStep (M : FinTM2) (maxN : Nat) (cfg : M.Cfg) : Option Nat :=
  if maxN = 0 then none
  else
    match M.step cfg with
    | none => some 0
    | some c =>
        match haltStep M (maxN - 1) c with
        | none => none
        | some r => some (r + 1)

-- ================= expected streams (machine-generated) =================

-- Region-B stream model: per cell, skel [f,t,f] ++ and-tag [f,t,f] ++ tt
-- [t,f,f] ++ not-tag [f,f,t] ++ varNode(head), where varNode(h) = [f,f,f] ++
-- [f×bitlen(h), t] ++ MSB-first(h) — encodeFormula's var case. Literals are
-- machine-generated from that model; the model reproduces P3's pinned
-- raStreamA0/A1/A2 exactly (51/127/209 bits).

/-- B = 0: no cells, empty stream (D-w0-style edge — graceful by construction). -/
def rbStreamB0 : List Bool := []

/-- B = 2: heads 48, 54 (entry Ctr bin(48), stride 6). 2 × 28 = 56 bits. -/
def rbStreamB2 : List Bool :=
  [false, true, false, false, true, false, true, false, false, false, false, true, false, false, false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, true, false, false, true, false, true, false, false, false, false, true, false, false, false, false, false, false, false, false, false, true, true, true, false, true, true, false]

/-- B = 4: heads 48, 54, 60, 66 — cell 4 crosses the 2³ width boundary
(bin(66) is 7 bits; unit lengths 28/28/28/30). 114 bits. -/
def rbStreamB4 : List Bool :=
  [false, true, false, false, true, false, true, false, false, false, false, true, false, false, false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, true, false, false, true, false, true, false, false, false, false, true, false, false, false, false, false, false, false, false, false, true, true, true, false, true, true, false, false, true, false, false, true, false, true, false, false, false, false, true, false, false, false, false, false, false, false, false, false, true, true, true, true, true, false, false, false, true, false, false, true, false, true, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, true, false]

/-- Final counter after B=2: 48 + 12 = bin(60) LSB-first. -/
def rbCtrB2 : List Bool := [false, false, true, true, true, true]

/-- Final counter after B=4: 48 + 24 = bin(72) LSB-first (7 bits). -/
def rbCtrB4 : List Bool := [false, false, false, true, false, false, true]

-- ================= configs =================

/-- RB0: entry Ctr bin(48), stride bin(6), BRUN empty — zero-cell edge. -/
def cfgRB0 : regionBTM.Cfg :=
  ⟨some (13 : Fin 15), (none, none, none, false, false),
    rbStk [false, false, false, false, true, true] [] [] [] [] [] [] [] [] []
      [false, true, true] []⟩

/-- RB2: B = 2 markers; heads 48, 54. -/
def cfgRB2 : regionBTM.Cfg :=
  ⟨some (13 : Fin 15), (none, none, none, false, false),
    rbStk [false, false, false, false, true, true] [] [] [] [] [] [] [] [] []
      [false, true, true] [false, false]⟩

/-- RB4: B = 4 markers; heads 48, 54, 60, 66 (width extension at cell 4). -/
def cfgRB4 : regionBTM.Cfg :=
  ⟨some (13 : Fin 15), (none, none, none, false, false),
    rbStk [false, false, false, false, true, true] [] [] [] [] [] [] [] [] []
      [false, true, true] [false, false, false, false]⟩

-- ================= haltStep scans (gate-1: authoritative before pinning) =================

#eval haltStep regionBTM 3000 cfgRB0   -- expect some 1
#eval haltStep regionBTM 3000 cfgRB2   -- expect some 105
#eval haltStep regionBTM 3000 cfgRB4   -- expect some 216

-- ================= output dumps (pass 1 verification) =================

#eval do
  let mut cur := cfgRB2
  let mut steps := 0
  let mut done := false
  while !done && steps < 3000 do
    match regionBTM.step cur with
    | none => done := true
    | some c' => cur := c'; steps := steps + 1
  IO.println s!"RB2 halted={done} steps={steps}"
  IO.println s!"RB2 O={outAtRB cur}"
  IO.println s!"RB2 Ctr={ctrAtRB cur}"
  IO.println s!"RB2 STR={strAtRB cur}"
  IO.println s!"RB2 BRUN={brunAtRB cur}"

#eval do
  let mut cur := cfgRB4
  let mut steps := 0
  let mut done := false
  while !done && steps < 3000 do
    match regionBTM.step cur with
    | none => done := true
    | some c' => cur := c'; steps := steps + 1
  IO.println s!"RB4 halted={done} steps={steps}"
  IO.println s!"RB4 O-len={(outAtRB cur).length} (expect {rbStreamB4.length})"
  IO.println s!"RB4 Ctr={ctrAtRB cur}"
  IO.println s!"RB4 STR={strAtRB cur}"
  IO.println s!"RB4 BRUN={brunAtRB cur}"

#eval do
  let mut cur := cfgRB0
  let mut steps := 0
  let mut done := false
  while !done && steps < 3000 do
    match regionBTM.step cur with
    | none => done := true
    | some c' => cur := c'; steps := steps + 1
  IO.println s!"RB0 halted={done} steps={steps}"
  IO.println s!"RB0 O={outAtRB cur}"
  IO.println s!"RB0 Ctr={ctrAtRB cur}"
  IO.println s!"RB0 STR={strAtRB cur}"

/-- Run to halt; return the final config. -/
partial def finalRB (cfg : regionBTM.Cfg) (maxN : Nat := 3000) :
    Option regionBTM.Cfg :=
  if maxN = 0 then none
  else match regionBTM.step cfg with
    | none => some cfg
    | some c' => finalRB c' (maxN - 1)

-- ================= stream verification (pass 1) =================

#eval do
  let r2 := finalRB cfgRB2
  let r4 := finalRB cfgRB4
  let r0 := finalRB cfgRB0
  IO.println s!"B2: O-match={match r2 with | some c => outAtRB c == rbStreamB2.reverse | none => false} Ctr-match={match r2 with | some c => ctrAtRB c == rbCtrB2 | none => false}"
  IO.println s!"B4: O-match={match r4 with | some c => outAtRB c == rbStreamB4.reverse | none => false} Ctr-match={match r4 with | some c => ctrAtRB c == rbCtrB4 | none => false}"
  IO.println s!"B0: O-empty={match r0 with | some c => outAtRB c == [] | none => false} Ctr-unchanged={match r0 with | some c => ctrAtRB c == [false, false, false, false, true, true] | none => false}"

-- ================= native_decide pins =================

/-- **RB0: zero-cell edge.** haltStep 1 (DRIVER pop-none → halt). O empty,
counter untouched, stride untouched. -/
theorem rb0_out_empty :
    Option.map outAtRB ((flip bind regionBTM.step)^[1] cfgRB0) =
      some [] := by
  native_decide

theorem rb0_ctr_unchanged :
    Option.map ctrAtRB ((flip bind regionBTM.step)^[1] cfgRB0) =
      some [false, false, false, false, true, true] := by
  native_decide

theorem rb0_halted :
    Option.map labelAtRB ((flip bind regionBTM.step)^[1] cfgRB0) =
      some none := by
  native_decide

/-- **RB2: two B cells.** haltStep 105 (52 + 52 + 1). O = reverse of the
56-bit expected stream; counter handoff bin(60); stride restored; BRUN
consumed. -/
theorem rb2_out :
    Option.map outAtRB ((flip bind regionBTM.step)^[105] cfgRB2) =
      some (List.reverse rbStreamB2) := by
  native_decide

theorem rb2_counter_handoff :
    Option.map ctrAtRB ((flip bind regionBTM.step)^[105] cfgRB2) =
      some rbCtrB2 := by
  native_decide

theorem rb2_stride_restored :
    Option.map strAtRB ((flip bind regionBTM.step)^[105] cfgRB2) =
      some [false, true, true] := by
  native_decide

theorem rb2_brun_consumed :
    Option.map brunAtRB ((flip bind regionBTM.step)^[105] cfgRB2) =
      some [] := by
  native_decide

theorem rb2_halted :
    Option.map labelAtRB ((flip bind regionBTM.step)^[105] cfgRB2) =
      some none := by
  native_decide

/-- **RB4: four B cells, width extension.** haltStep 216 (52 + 52 + 53 + 58 +
1; cell 3 carries the FIN_C digit, cell 4 is width-7). O = reverse of the
114-bit expected stream; counter handoff bin(72). -/
theorem rb4_out :
    Option.map outAtRB ((flip bind regionBTM.step)^[216] cfgRB4) =
      some (List.reverse rbStreamB4) := by
  native_decide

theorem rb4_counter_handoff :
    Option.map ctrAtRB ((flip bind regionBTM.step)^[216] cfgRB4) =
      some rbCtrB4 := by
  native_decide

theorem rb4_halted :
    Option.map labelAtRB ((flip bind regionBTM.step)^[216] cfgRB4) =
      some none := by
  native_decide