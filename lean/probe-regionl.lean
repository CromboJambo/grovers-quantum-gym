import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Fintype.Prod
import PvsNP

open Turing StateTransition TM2 Stmt

/-!
# Probe: region L walk (M3′c-1, §9.33 staging — P2 stage)

§9.33.E stage P2: the first region walk. T left-padding cells (i ∈ [−T, −1])
driven by TMARK markers, each emitting **skeleton and-tag ++ cell unit** into O
under the D2 raw-order convention, with CONST materialized once at region entry
from a pattern source (two-pass copy, PAT preserved — the idiom P1 pinned).

## Composition

The 18 cycle labels are probe-cellcycle's `cellCycleTM` body retargeted
(Fin 11 → Fin 14 stacks, Fin 18 → Fin 22 labels) with ONE routing change: E10's
exhaustion gotos DRIVER instead of halting. Four walk-layer labels join it:

    18 MAT_A     drain PAT → SCR; exhaustion → MAT_B
    19 MAT_B     drain SCR → CONST + PAT (dual-push); exhaustion → DRIVER
    20 DRIVER    pop TMARK; some → SKELETON; none → halt (region end)
    21 SKELETON  push foldr and-tag [f,t,f] → O; goto FUSED

Entry (main := 18) materializes CONST first, so T = 0 degrades gracefully
(materialize, then DRIVER exhausts immediately). The skeleton tag rides BEFORE
each cell unit in push order, so O = reverse((skel ++ unit₁) ++ (skel ++ unit₂)
++ ...) — the foldr skeleton of §9.33.A with the base tt and later regions
deferred to P5.

## Stack layout (K := Fin 14)

0–10 identical to cellCycleTM (Ctr, CONST, O, H, SumS, SumC, lenH, lenS, Rc,
Rs, STR) so the inlined cycle needed only type-annotation retargeting; plus
11 = TMARK (driver fuel), 12 = PAT (pattern source, preserved), 13 = SCR.

## Instance and expected streams

q = 3 → stride = q+3 = 6, C₀ = headIdx(0) = 6 = [f,t,t]; T = 2 → TMARK = [f,f].
Region-L const = bin(1+q+blank): blank=false → PAT = bin(4) = [f,f,t] (cell
units are EXACTLY probe-cellcycle's CC1/CC2: symIdx 10 then 16 with width
extension); blank=true → PAT = bin(5) = [t,f,t] (symIdx 11, 17). Final counter
after T cells = bin((T+1)·stride) = bin(18) = [f,t,f,f,t] — the handoff value
for region A's special cell (headIdx(T)).

Hand-traced step estimate for T=2: MAT 4+4, then per cell DRIVER 1 + SKELETON 1
+ cycle (CC1-shape 49 / CC2-shape 57), final DRIVER 1 → ≈ 119. haltStep is
authoritative before any pin is written (Gate-1 rhythm).
-/

/-- Full adder at the term level (probe-addition's validated definitions). -/
def faSum (a b c : Bool) : Bool := (a != b) != c

def faCarry (a b c : Bool) : Bool := (a && b) || ((a != b) && c)

/-- Cell-cycle register: (d?, y?, s?, carryS, carryC) — d? = counter digit,
y? = const digit, s? = stride digit. Two independent carries let the sym sum
and the advance sum be computed in ONE pass from one pop of the original
counter digits (obligation 1's structural preview). -/
abbrev CCReg := Option Bool × Option Bool × Option Bool × Bool × Bool

/-- FUSED termination test: all three operand pops returned none. Exact under
the width invariant (operands never outlive the counter). -/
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

/-- Carry-out with Option defaulting to false; both-none leaves carry unchanged
(emitTM's `| _, _ => s` discipline). -/
def faCarryO (a o : Option Bool) (cin : Bool) : Bool :=
  match a, o with
  | some x, some y => faCarry x y cin
  | some x, none => faCarry x false cin
  | none, some y => faCarry false y cin
  | none, none => cin

/-- **Region-L walk machine.** cellCycleTM's cycle inlined with the walk-layer
driver, skeleton-tag push, and CONST materialization. See header for layout. -/
def regionLTM : FinTM2 where
  K := Fin 14
  k₀ := 0
  k₁ := 2
  Γ _ := Bool
  Λ := Fin 22
  main := 18
  σ := CCReg
  initialState := (none, none, none, false, false)
  m := fun ph =>
    match ph.val with
    | 0 =>
        -- FUSED: pop Ctr→d?, const→y?, stride→s?; all none → FIN, else RETAIN
        pop (0 : Fin 14) (fun s h => (h, s.2))
          (pop (1 : Fin 14) (fun s h => (s.1, h, s.2.2))
            (pop (10 : Fin 14) (fun s h => (s.1, s.2.1, h, s.2.2.2.1, s.2.2.2.2))
              (branch allNone
                (goto (fun _ => (3 : Fin 22)))
                (goto (fun _ => (1 : Fin 22))))))
    | 1 =>
        -- RETAIN: H ← d, lenH marker (d? always some here); Rc/Rs only on some-pops
        push (3 : Fin 14) (fun s => match s.1 with | some b => b | none => false)
          (push (6 : Fin 14) (fun _ => false)
            (branch (fun s => match s.2.1 with | some _ => true | none => false)
              (push (8 : Fin 14) (fun s => match s.2.1 with | some b => b | none => false)
                (branch (fun s => match s.2.2.1 with | some _ => true | none => false)
                  (push (9 : Fin 14) (fun s => match s.2.2.1 with | some b => b | none => false)
                    (goto (fun _ => (2 : Fin 22))))
                  (goto (fun _ => (2 : Fin 22)))))
              (branch (fun s => match s.2.2.1 with | some _ => true | none => false)
                (push (9 : Fin 14) (fun s => match s.2.2.1 with | some b => b | none => false)
                  (goto (fun _ => (2 : Fin 22))))
                (goto (fun _ => (2 : Fin 22))))))
    | 2 =>
        -- COMPUTE: sym sum → SumS + lenS marker; advance sum → SumC; load carries
        push (4 : Fin 14) (fun s => faSumO s.1 s.2.1 s.2.2.2.1)
          (push (7 : Fin 14) (fun _ => false)
            (push (5 : Fin 14) (fun s => faSumO s.1 s.2.2.1 s.2.2.2.2)
              (load (fun s => (s.1, s.2.1, s.2.2.1,
                          faCarryO s.1 s.2.1 s.2.2.2.1,
                          faCarryO s.1 s.2.2.1 s.2.2.2.2))
                (goto (fun _ => (0 : Fin 22))))))
    | 3 =>
        -- FIN: sym carry-out digit → SumS + lenS when set; goto FIN_C
        branch (fun s => s.2.2.2.1)
          (push (4 : Fin 14) (fun _ => true)
            (push (7 : Fin 14) (fun _ => false)
              (goto (fun _ => (4 : Fin 22)))))
          (goto (fun _ => (4 : Fin 22)))
    | 4 =>
        -- FIN_C: advance carry-out digit → SumC when set; goto RESTORE_C
        branch (fun s => s.2.2.2.2)
          (push (5 : Fin 14) (fun _ => true)
            (goto (fun _ => (5 : Fin 22))))
          (goto (fun _ => (5 : Fin 22)))
    | 5 =>
        -- RESTORE_C: drain Rc → const; exhaustion → RESTORE_S
        pop (8 : Fin 14) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (6 : Fin 22)))
            (push (1 : Fin 14)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (5 : Fin 22)))))
    | 6 =>
        -- RESTORE_S: drain Rs → stride; exhaustion → NEWCTR
        pop (9 : Fin 14) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (7 : Fin 22)))
            (push (10 : Fin 14)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (6 : Fin 22)))))
    | 7 =>
        -- NEWCTR: drain SumC (MSB-head) → Ctr (LSB-first); exhaustion → reset
        -- carries → E1. The carry reset is the cell-entry discipline: COMPUTE
        -- loads, FIN/FIN_C consume, and between cells the register carries are
        -- dead — without this reset the next cell's first COMPUTE iteration
        -- starts from stale carries (P2 round-1 defect: cell 0 of CC1 shape
        -- ends with carryS=carryC=true, poisoning cell 1's sums while leaving
        -- step counts unchanged — termination is carry-independent). Mirrors
        -- buildTM's LOOP per-increment reset; placed here so every cycle
        -- variant (region-B reduced, special cell) inherits it.
        pop (5 : Fin 14) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (load (fun s => (s.1, s.2.1, s.2.2.1, false, false))
              (goto (fun _ => (8 : Fin 22))))
            (push (0 : Fin 14)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (7 : Fin 22)))))
    | 8 =>
        -- E1: cell-and tag [f,t,f]
        push (2 : Fin 14) (fun _ => false)
          (push (2 : Fin 14) (fun _ => true)
            (push (2 : Fin 14) (fun _ => false)
              (goto (fun _ => (9 : Fin 22)))))
    | 9 =>
        -- E2: sym var tag [f,f,f]
        push (2 : Fin 14) (fun _ => false)
          (push (2 : Fin 14) (fun _ => false)
            (push (2 : Fin 14) (fun _ => false)
              (goto (fun _ => (10 : Fin 22)))))
    | 10 =>
        -- E3: lenS falses → O; exhaustion → E4
        pop (7 : Fin 14) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (11 : Fin 22)))
            (push (2 : Fin 14) (fun _ => false)
              (goto (fun _ => (10 : Fin 22)))))
    | 11 =>
        -- E4: lenPref terminator t
        push (2 : Fin 14) (fun _ => true)
          (goto (fun _ => (12 : Fin 22)))
    | 12 =>
        -- E5: sym digits MSB-first → O; exhaustion → E6
        pop (4 : Fin 14) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (13 : Fin 22)))
            (push (2 : Fin 14)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (12 : Fin 22)))))
    | 13 =>
        -- E6: not tag [f,f,t]
        push (2 : Fin 14) (fun _ => false)
          (push (2 : Fin 14) (fun _ => false)
            (push (2 : Fin 14) (fun _ => true)
              (goto (fun _ => (14 : Fin 22)))))
    | 14 =>
        -- E7: head var tag [f,f,f]
        push (2 : Fin 14) (fun _ => false)
          (push (2 : Fin 14) (fun _ => false)
            (push (2 : Fin 14) (fun _ => false)
              (goto (fun _ => (15 : Fin 22)))))
    | 15 =>
        -- E8: lenH falses → O; exhaustion → E9
        pop (6 : Fin 14) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (16 : Fin 22)))
            (push (2 : Fin 14) (fun _ => false)
              (goto (fun _ => (15 : Fin 22)))))
    | 16 =>
        -- E9: lenPref terminator t
        push (2 : Fin 14) (fun _ => true)
          (goto (fun _ => (17 : Fin 22)))
    | 17 =>
        -- E10: head digits MSB-first → O; exhaustion → DRIVER (next cell / region end)
        pop (3 : Fin 14) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (20 : Fin 22)))
            (push (2 : Fin 14)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (17 : Fin 22)))))
    | 18 =>
        -- MAT_A: drain PAT → SCR; exhaustion → MAT_B
        pop (12 : Fin 14) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (19 : Fin 22)))
            (push (13 : Fin 14)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (18 : Fin 22)))))
    | 19 =>
        -- MAT_B: drain SCR → CONST + PAT (dual-push, PAT preserved); exhaustion → DRIVER
        pop (13 : Fin 14) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (20 : Fin 22)))
            (push (1 : Fin 14)
                (fun s => match s.1 with | some b => b | none => false)
              (push (12 : Fin 14)
                  (fun s => match s.1 with | some b => b | none => false)
                (goto (fun _ => (19 : Fin 22))))))
    | 20 =>
        -- DRIVER: pop TMARK; some → SKELETON; none → halt (region end)
        pop (11 : Fin 14) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            halt
            (goto (fun _ => (21 : Fin 22))))
    | 21 =>
        -- SKELETON: foldr skeleton and-tag [f,t,f] → O; goto FUSED
        push (2 : Fin 14) (fun _ => false)
          (push (2 : Fin 14) (fun _ => true)
            (push (2 : Fin 14) (fun _ => false)
              (goto (fun _ => (0 : Fin 22)))))
    | _ => halt

/-- regionLTM stack layout helper. -/
def rlStk (ctr const o h sumS sumC lenH lenS rc rs stride tmark pat scr : List Bool)
    : Fin 14 → List Bool :=
  fun k => if k = 0 then ctr else if k = 1 then const else if k = 2 then o
    else if k = 3 then h else if k = 4 then sumS else if k = 5 then sumC
    else if k = 6 then lenH else if k = 7 then lenS else if k = 8 then rc
    else if k = 9 then rs else if k = 10 then stride else if k = 11 then tmark
    else if k = 12 then pat else scr

/-- Ascribed projections (probe-multiplication lesson). -/
def outAtRL (c : regionLTM.Cfg) : List Bool := c.stk (2 : Fin 14)
def ctrAtRL (c : regionLTM.Cfg) : List Bool := c.stk (0 : Fin 14)
def constAtRL (c : regionLTM.Cfg) : List Bool := c.stk (1 : Fin 14)
def tmarkAtRL (c : regionLTM.Cfg) : List Bool := c.stk (11 : Fin 14)
def patAtRL (c : regionLTM.Cfg) : List Bool := c.stk (12 : Fin 14)
def labelAtRL (c : regionLTM.Cfg) : Option (Fin 22) := c.l

/-- Exploration harness: exact step count to halt, as `Option Nat`. -/
partial def haltStep (M : FinTM2) (maxN : Nat) (cfg : M.Cfg) : Option Nat :=
  if maxN = 0 then none
  else
    match M.step cfg with
    | none => some 0
    | some c =>
        match haltStep M (maxN - 1) c with
        | none => none
        | some r => some (r + 1)

-- ================= expected streams (hand-computed, §9.33.A structure) =================

/-- Foldr skeleton and-tag — one per cell, before the cell unit. -/
def rlSkel : List Bool := [false, true, false]

/-- Cell k=0 unit (C=6, c=4, symIdx=10) — probe-cellcycle's cc1Stream verbatim. -/
def rlUnit10 : List Bool :=
  [false, true, false]
  ++ [false, false, false]
  ++ [false, false, false, false, true]
  ++ [true, false, true, false]
  ++ [false, false, true]
  ++ [false, false, false]
  ++ [false, false, false, true]
  ++ [true, true, false]

/-- Cell k=1 unit (C=12, c=4, symIdx=16 width extension) — cc2Stream verbatim. -/
def rlUnit16 : List Bool :=
  [false, true, false]
  ++ [false, false, false]
  ++ [false, false, false, false, false, true]
  ++ [true, false, false, false, false]
  ++ [false, false, true]
  ++ [false, false, false]
  ++ [false, false, false, false, true]
  ++ [true, true, false, false]

/-- blank=false region-L stream: skel ++ unit₁₀ ++ skel ++ unit₁₆. -/
def rlStreamFalse : List Bool := rlSkel ++ rlUnit10 ++ rlSkel ++ rlUnit16

/-- Cell unit for symIdx=11 (C=6, c=5): lenPref(11) L=4, encNat(11) = 1011₂. -/
def rlUnit11 : List Bool :=
  [false, true, false]
  ++ [false, false, false]
  ++ [false, false, false, false, true]
  ++ [true, false, true, true]
  ++ [false, false, true]
  ++ [false, false, false]
  ++ [false, false, false, true]
  ++ [true, true, false]

/-- Cell unit for symIdx=17 (C=12, c=5): lenPref(17) L=5, encNat(17) = 10001₂. -/
def rlUnit17 : List Bool :=
  [false, true, false]
  ++ [false, false, false]
  ++ [false, false, false, false, false, true]
  ++ [true, false, false, false, true]
  ++ [false, false, true]
  ++ [false, false, false]
  ++ [false, false, false, false, true]
  ++ [true, true, false, false]

/-- blank=true region-L stream: skel ++ unit₁₁ ++ skel ++ unit₁₇. -/
def rlStreamTrue : List Bool := rlSkel ++ rlUnit11 ++ rlSkel ++ rlUnit17

-- ================= configs and haltStep scans =================

-- q=3, T=2, blank=false: PAT = bin(4) = [f,f,t]
#eval haltStep regionLTM 500 ⟨some (18 : Fin 22), (none, none, none, false, false),
  rlStk [false, true, true] [] [] [] [] [] [] [] [] [] [false, true, true]
    [false, false] [false, false, true] []⟩

-- q=3, T=2, blank=true: PAT = bin(5) = [t,f,t]
#eval haltStep regionLTM 500 ⟨some (18 : Fin 22), (none, none, none, false, false),
  rlStk [false, true, true] [] [] [] [] [] [] [] [] [] [false, true, true]
    [false, false] [true, false, true] []⟩

-- T=0 edge: TMARK empty; materialize then halt immediately
#eval haltStep regionLTM 500 ⟨some (18 : Fin 22), (none, none, none, false, false),
  rlStk [false, true, true] [] [] [] [] [] [] [] [] [] [false, true, true]
    [] [false, false, true] []⟩

-- ================= native_decide pins =================

/-- **RLF: region L, blank=false (q=3, T=2).** haltStep: 119 = MAT 4+4 +
(DRIVER 1 + SKELETON 1 + CC1-shape cycle 49) + (DRIVER 1 + SKELETON 1 +
CC2-shape cycle 57) + final DRIVER 1. O = reverse(skel ++ unit₁₀ ++ skel ++
unit₁₆); the counter hands off bin(18) for region A's special cell; CONST and
PAT restored; TMARK consumed. -/
def cfgRLF : regionLTM.Cfg :=
  ⟨some (18 : Fin 22), (none, none, none, false, false),
    rlStk [false, true, true] [] [] [] [] [] [] [] [] [] [false, true, true]
      [false, false] [false, false, true] []⟩

theorem rlf_out :
    Option.map outAtRL ((flip bind regionLTM.step)^[119] cfgRLF) =
      some (List.reverse rlStreamFalse) := by
  native_decide

theorem rlf_counter_handoff :
    Option.map ctrAtRL ((flip bind regionLTM.step)^[119] cfgRLF) =
      some [false, true, false, false, true] := by
  native_decide

theorem rlf_const_restored :
    Option.map constAtRL ((flip bind regionLTM.step)^[119] cfgRLF) =
      some [false, false, true] := by
  native_decide

theorem rlf_pat_preserved :
    Option.map patAtRL ((flip bind regionLTM.step)^[119] cfgRLF) =
      some [false, false, true] := by
  native_decide

theorem rlf_tmark_consumed :
    Option.map tmarkAtRL ((flip bind regionLTM.step)^[119] cfgRLF) =
      some [] := by
  native_decide

theorem rlf_halted :
    Option.map labelAtRL ((flip bind regionLTM.step)^[119] cfgRLF) =
      some none := by
  native_decide

/-- **RLT: region L, blank=true (q=3, T=2).** Same step count (the operand
widths coincide); symIdx 11/17 streams; CONST restored to PAT = bin(5). -/
def cfgRLT : regionLTM.Cfg :=
  ⟨some (18 : Fin 22), (none, none, none, false, false),
    rlStk [false, true, true] [] [] [] [] [] [] [] [] [] [false, true, true]
      [false, false] [true, false, true] []⟩

theorem rlt_out :
    Option.map outAtRL ((flip bind regionLTM.step)^[119] cfgRLT) =
      some (List.reverse rlStreamTrue) := by
  native_decide

theorem rlt_counter_handoff :
    Option.map ctrAtRL ((flip bind regionLTM.step)^[119] cfgRLT) =
      some [false, true, false, false, true] := by
  native_decide

theorem rlt_const_restored :
    Option.map constAtRL ((flip bind regionLTM.step)^[119] cfgRLT) =
      some [true, false, true] := by
  native_decide

/-- **RL0: T=0 edge.** Materialize (8 steps) then DRIVER exhausts (1 step);
O stays empty — the walk layer degrades gracefully when verifyTime = 0. -/
def cfgRL0 : regionLTM.Cfg :=
  ⟨some (18 : Fin 22), (none, none, none, false, false),
    rlStk [false, true, true] [] [] [] [] [] [] [] [] [] [false, true, true]
      [] [false, false, true] []⟩

theorem rl0_out_empty :
    Option.map outAtRL ((flip bind regionLTM.step)^[9] cfgRL0) = some [] := by
  native_decide

theorem rl0_halted :
    Option.map labelAtRL ((flip bind regionLTM.step)^[9] cfgRL0) =
      some none := by
  native_decide
