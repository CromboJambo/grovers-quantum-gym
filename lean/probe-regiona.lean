import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Fintype.Prod
import PvsNP

open Turing StateTransition TM2 Stmt

/-!
# P3 — Region-A walk: special cell + A_f + A_true + A_w

§9.33.E staging, stage P3. Two machines:

* `derivePSVTM` — P_sv = bin(1+s): copy the START marker run to scratch
  (START preserved — the frozen-stack invariant), push one machine marker,
  and convert s+1 markers through buildTM's validated LOOP/ADV/FIN/FLIP
  chain. Output: P_acc = exact-width bin(s+1), LSB-first.
* `regionATM` — the region-A walk proper: the special cell (i=0, extended
  cluster with SV pass and three-node emission) followed by the generic
  cells A_f/A_true/A_w driven by a unified GENFUEL stack.

## Layout

Stacks (K := Fin 22): 0 Ctr, 1 CONST, 2 O, 3 H, 4 SumS, 5 SumC, 6 lenH,
7 lenS, 8 Rc, 9 Rs, 10 STR, 11 RUNW, 12 PF, 13 PT, 14 RFWD, 15 PSV,
16 C0KEEP, 17 SumSV, 18 lenSV, 19 SCR, 20 MODE, 21 GENFUEL.

Labels (Λ := Fin 56):

* 0–17: shared generic core — probe-regionl's cycle verbatim, with E10's
  exhaustion retargeted from DRIVER to MAT_SEL(55).
* 18 ENTRY: pop one RUNW marker — some → MODE=false (|w|≥1), none →
  MODE=true (|w|=0). The entry pop doubles as the mode-bit source (D-w0
  ruling, §9.33.F.5).
* 19–22 MF_A/MF_B/MT_A/MT_B: PF/PT materialization (two-pass drain→SCR→
  CONST+pattern dual-push; patterns frozen across the walk). Shared by the
  entry and by per-cell selection — their only exit is SKEL_G.
* 23 SKEL_G: foldr skeleton and-tag [f,t,f] → O, then dispatch on MODE by
  pop/push-back (the bit survives until POST_S consumes it): alive →
  special path (CC_A), consumed → generic core FUSED(0). Zero step tax —
  the dispatch rides inside SKEL_G's single application.
* 24–28 GENFUEL build + POST_S. Build order is AW → BF_B → BF_A because
  pushes prepend: GENFUEL ends head→tail = [false×(|w|−1), true, w₀, …] =
  x₀[1..2|w|], popped in emission order by MAT_SEL. AW_A/AW_B are the
  orientation-restoring two-pass copy of RFWD (head=w₀ preserved). POST_S
  consumes the mode bit: true → halt (region-B stub), false → build.
* 29–30 CC_A/CC_B: C₀ two-pass copy — Ctr → SCR → C0KEEP+Ctr dual-push.
  C0KEEP ends LSB-first, aligned with PSV for the SV pass; Ctr restored.
  Pre-copy (not in-loop retention) keeps RETAIN_S a plain mirror.
* 31–37 special cluster: FUSED_S/RETAIN_S/COMPUTE_S loop + FIN_S/FIN_C_S/
  RESTORE_S_S/NEWCTR_S spine — parallel copies of the shared spine with
  rewired exits (the generic chain is rigid: entering a shared label forces
  its exit, and special diverges after counter advance). RESTORE_C is
  deliberately skipped: CONST is dead after the special cell because every
  generic cell materializes it via MAT_SEL before running — and RETAIN_S
  correspondingly skips the Rc save, so no residue leaks into the first
  generic cell's RESTORE_C (pass-1 round-2 lesson). NEWCTR_S resets carries
  (P2 cell-entry discipline) then enters the SV pass.
* 38–40 SV pass: FUSED_SV pops C0KEEP+PSV; COMPUTE_SV pushes one sum digit
  → SumSV + lenSV marker and loads the SV carry (carryC stays false — dead);
  FIN_SV emits the carry-out digit when set and RESETS carries before
  exiting — the P2 stale-carry lesson generalized: without it the first
  generic cell after the SV pass would start from stale SV carries.
* 41–54 SE emission tail: and-tag₁ + sym node (var tag, lenS falses, term,
  SumS digits) + and-tag₂ + head node (var tag, lenH falses, term, H digits)
  + stateVar node (var tag, lenSV falses, term, SumSV digits). The special
  cell's head clause is and(headVar, stateVar) — two and-tags, not E6's
  not-tag — hence the fully parallel tail. SE14 exhaustion → POST_S.
* 55 MAT_SEL: per-cell CONST selection — pop one GENFUEL bit (driver +
  source in one pop, §9.33.C); none → halt (region A end); some → branch on
  the bit: false → PF materialization, true → PT materialization. MAT_SEL is
  CONST's SOLE writer: RESTORE_C (label 5) drains Rc to discard instead of
  restoring — P2's self-maintaining CONST does not survive region A's PF/PT
  alternation (pass-1 round-3 defect).

## Index arithmetic (grounded in PvsNP.lean)

Row 0 (t=0): headIdx(k) = (k+1)(q+3) via cellIndex·cellSize; symVar(b) =
headIdx + 1 + q + b, so CONST = bin(q+1) = PF for x₀[i]=false and bin(q+2) =
PT for x₀[i]=true; stateVar(s) = headIdx + 1 + s, so the SV pass computes
stateVar_start = C₀ + P_sv with P_sv = bin(1+s). Region A cells are exactly
i ∈ [0, 2|w|] of row 0: special (i=0), A_f (i ∈ [1,|w|−1]), A_true (i=|w|),
A_w (i = |w|+j for w[j], j ∈ [0,|w|−1]).

## Invariants carried from P2

* Exact-width operands (MSB=1, no leading zeros); LSB-first stacks with the
  reversed-push emission convention (final O = reverse of stream order).
* Cell-entry carry discipline: NEWCTR resets carries at exhaustion; FIN_SV
  does the same before exiting the SV pass.
* haltStep counts are authoritative over hand-traces; content pins catch
  what step counts cannot (P2's stale-carry lesson).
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

/-- Conversion register (buildTM's): (x?, y?, carry). -/
abbrev AddReg := Option Bool × Option Bool × Bool

/-- **P_sv derivation machine** (§9.33.B step 7). Stacks: 0 = FUEL (s+1 markers
after the copy; consumed by LOOP), 1 = P_acc (input [false] = 0; output exact-width
bin(s+1) LSB-first), 2 = stride slot S, 3 = sums R (flip source), 4 = START (input
marker run — preserved: the frozen-stack invariant), 5 = TMP (copy scratch).

Labels: 0 = CP_A, 1 = CP_B (preserving copy START → FUEL via TMP), 2 = PUSH_ONE
(machine marker), 3–6 = buildTM's LOOP/ADV/FIN/FLIP verbatim (retargeted Fin 4→6
stacks, labels renumbered +3). Termination: LOOP exhaustion with P_acc = bin(s+1). -/
def derivePSVTM : FinTM2 where
  K := Fin 6
  k₀ := 4
  k₁ := 1
  Γ _ := Bool
  Λ := Fin 7
  main := 0
  σ := AddReg
  initialState := (none, none, false)
  m := fun ph =>
    match ph.val with
    | 0 =>
        -- CP_A: drain START → TMP (pass 1 of the preserving copy); exhaustion → CP_B
        pop (4 : Fin 6) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (1 : Fin 7)))
            (push (5 : Fin 6)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (0 : Fin 7)))))
    | 1 =>
        -- CP_B: drain TMP → START + FUEL (dual-push; START restored exactly,
        -- FUEL fed); exhaustion → PUSH_ONE
        pop (5 : Fin 6) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (2 : Fin 7)))
            (push (4 : Fin 6)
                (fun s => match s.1 with | some b => b | none => false)
              (push (0 : Fin 6)
                  (fun s => match s.1 with | some b => b | none => false)
                (goto (fun _ => (1 : Fin 7))))))
    | 2 =>
        -- PUSH_ONE: machine marker → FUEL (s+1 markers total); goto LOOP
        push (0 : Fin 6) (fun _ => true)
          (goto (fun _ => (3 : Fin 7)))
    | 3 =>
        -- LOOP: consume one fuel marker per increment; exhaustion → halt
        pop (0 : Fin 6) (fun s h => (h, s.2.1, s.2.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            halt
            (push (2 : Fin 6) (fun _ => true)
              (load (fun s => (s.1, s.2.1, false))
                (goto (fun _ => (4 : Fin 7))))))
    | 4 =>
        -- ADV: one digit per step; both exhausted → FIN
        pop (1 : Fin 6) (fun s h => (h, s.2.1, s.2.2))
          (pop (2 : Fin 6) (fun s h => (s.1, h, s.2.2))
            (branch (fun s => match s.1, s.2.1 with
                | none, none => true
                | _, _ => false)
              (goto (fun _ => (5 : Fin 7)))
              (push (3 : Fin 6)
                  (fun s => match s.1, s.2.1 with
                    | some a, some b => faSum a b s.2.2
                    | some a, none => faSum a false s.2.2
                    | none, some b => faSum false b s.2.2
                    | none, none => false)
                (load (fun s => match s.1, s.2.1 with
                    | some a, some b => (s.1, s.2.1, faCarry a b s.2.2)
                    | some a, none => (s.1, s.2.1, faCarry a false s.2.2)
                    | none, some b => (s.1, s.2.1, faCarry false b s.2.2)
                    | none, none => s)
                  (goto (fun _ => (4 : Fin 7)))))))
    | 5 =>
        -- FIN: carry-out digit → R when set; goto FLIP
        branch (fun s => s.2.2)
          (push (3 : Fin 6) (fun _ => true)
            (goto (fun _ => (6 : Fin 7))))
          (goto (fun _ => (6 : Fin 7)))
    | 6 =>
        -- FLIP: drain R → P_acc (double-reversal restores LSB-first); exhaustion → LOOP
        pop (3 : Fin 6) (fun s h => (h, s.2.1, s.2.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (3 : Fin 7)))
            (push (1 : Fin 6)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (6 : Fin 7)))))
    | _ => halt

/-- **Region-A walk machine** (§9.33.E stage P3). The special cell (i=0) with
its extended cluster — C₀ pre-copy, SV pass (SumSV = C₀ + P_sv), and the
three-node emission (sym node ++ head node ++ stateVar node under two and-tags)
— followed by the generic cells A_f/A_true/A_w driven by GENFUEL = x₀[1..2|w|].
The shared generic core (labels 0–17) is probe-regionl's cycle verbatim with E10
retargeted to MAT_SEL; the special cluster runs in parallel so the core stays
pristine for regions B/L/R in the full walk. See the file header for the full
layout and design rationale. -/
def regionATM : FinTM2 where
  K := Fin 22
  k₀ := 0
  k₁ := 2
  Γ _ := Bool
  Λ := Fin 56
  main := 18
  σ := CCReg
  initialState := (none, none, none, false, false)
  m := fun ph =>
    match ph.val with
    | 0 =>
        -- FUSED: pop Ctr→d?, const→y?, stride→s?; all none → FIN, else RETAIN
        pop (0 : Fin 22) (fun s h => (h, s.2))
          (pop (1 : Fin 22) (fun s h => (s.1, h, s.2.2))
            (pop (10 : Fin 22) (fun s h => (s.1, s.2.1, h, s.2.2.2.1, s.2.2.2.2))
              (branch allNone
                (goto (fun _ => (3 : Fin 56)))
                (goto (fun _ => (1 : Fin 56))))))
    | 1 =>
        -- RETAIN: H ← d, lenH marker (d? always some here); Rc/Rs only on some-pops
        push (3 : Fin 22) (fun s => match s.1 with | some b => b | none => false)
          (push (6 : Fin 22) (fun _ => false)
            (branch (fun s => match s.2.1 with | some _ => true | none => false)
              (push (8 : Fin 22) (fun s => match s.2.1 with | some b => b | none => false)
                (branch (fun s => match s.2.2.1 with | some _ => true | none => false)
                  (push (9 : Fin 22) (fun s => match s.2.2.1 with | some b => b | none => false)
                    (goto (fun _ => (2 : Fin 56))))
                  (goto (fun _ => (2 : Fin 56)))))
              (branch (fun s => match s.2.2.1 with | some _ => true | none => false)
                (push (9 : Fin 22) (fun s => match s.2.2.1 with | some b => b | none => false)
                  (goto (fun _ => (2 : Fin 56))))
                (goto (fun _ => (2 : Fin 56))))))
    | 2 =>
        -- COMPUTE: sym sum → SumS + lenS marker; advance sum → SumC; load carries
        push (4 : Fin 22) (fun s => faSumO s.1 s.2.1 s.2.2.2.1)
          (push (7 : Fin 22) (fun _ => false)
            (push (5 : Fin 22) (fun s => faSumO s.1 s.2.2.1 s.2.2.2.2)
              (load (fun s => (s.1, s.2.1, s.2.2.1,
                          faCarryO s.1 s.2.1 s.2.2.2.1,
                          faCarryO s.1 s.2.2.1 s.2.2.2.2))
                (goto (fun _ => (0 : Fin 56))))))
    | 3 =>
        -- FIN: sym carry-out digit → SumS + lenS when set; goto FIN_C
        branch (fun s => s.2.2.2.1)
          (push (4 : Fin 22) (fun _ => true)
            (push (7 : Fin 22) (fun _ => false)
              (goto (fun _ => (4 : Fin 56)))))
          (goto (fun _ => (4 : Fin 56)))
    | 4 =>
        -- FIN_C: advance carry-out digit → SumC when set; goto RESTORE_C
        branch (fun s => s.2.2.2.2)
          (push (5 : Fin 22) (fun _ => true)
            (goto (fun _ => (5 : Fin 56))))
          (goto (fun _ => (5 : Fin 56)))
    | 5 =>
        -- RESTORE_C (region-A variant): drain Rc → DISCARD; exhaustion →
        -- RESTORE_S. Region A re-materializes CONST per cell via MAT_SEL, so
        -- the retired pattern must NOT persist: P2's uniform walk kept CONST
        -- self-maintaining (materialize once, restore every cell), but region
        -- A's PF/PT alternation makes RESTORE_C's push a second writer — MT_B
        -- would dual-push onto the restored pattern and double CONST width
        -- (pass-1 round-3 defect: visit-2 CONST = PT++PT, corrupting every
        -- downstream sym sum). Here MAT_SEL is CONST's sole writer: FUSED
        -- always exhausts CONST before cell end, so it is empty at every MAT.
        pop (8 : Fin 22) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (6 : Fin 56)))
            (goto (fun _ => (5 : Fin 56))))
    | 6 =>
        -- RESTORE_S: drain Rs → stride; exhaustion → NEWCTR
        pop (9 : Fin 22) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (7 : Fin 56)))
            (push (10 : Fin 22)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (6 : Fin 56)))))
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
        pop (5 : Fin 22) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (load (fun s => (s.1, s.2.1, s.2.2.1, false, false))
              (goto (fun _ => (8 : Fin 56))))
            (push (0 : Fin 22)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (7 : Fin 56)))))
    | 8 =>
        -- E1: cell-and tag [f,t,f]
        push (2 : Fin 22) (fun _ => false)
          (push (2 : Fin 22) (fun _ => true)
            (push (2 : Fin 22) (fun _ => false)
              (goto (fun _ => (9 : Fin 56)))))
    | 9 =>
        -- E2: sym var tag [f,f,f]
        push (2 : Fin 22) (fun _ => false)
          (push (2 : Fin 22) (fun _ => false)
            (push (2 : Fin 22) (fun _ => false)
              (goto (fun _ => (10 : Fin 56)))))
    | 10 =>
        -- E3: lenS falses → O; exhaustion → E4
        pop (7 : Fin 22) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (11 : Fin 56)))
            (push (2 : Fin 22) (fun _ => false)
              (goto (fun _ => (10 : Fin 56)))))
    | 11 =>
        -- E4: lenPref terminator t
        push (2 : Fin 22) (fun _ => true)
          (goto (fun _ => (12 : Fin 56)))
    | 12 =>
        -- E5: sym digits MSB-first → O; exhaustion → E6
        pop (4 : Fin 22) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (13 : Fin 56)))
            (push (2 : Fin 22)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (12 : Fin 56)))))
    | 13 =>
        -- E6: not tag [f,f,t]
        push (2 : Fin 22) (fun _ => false)
          (push (2 : Fin 22) (fun _ => false)
            (push (2 : Fin 22) (fun _ => true)
              (goto (fun _ => (14 : Fin 56)))))
    | 14 =>
        -- E7: head var tag [f,f,f]
        push (2 : Fin 22) (fun _ => false)
          (push (2 : Fin 22) (fun _ => false)
            (push (2 : Fin 22) (fun _ => false)
              (goto (fun _ => (15 : Fin 56)))))
    | 15 =>
        -- E8: lenH falses → O; exhaustion → E9
        pop (6 : Fin 22) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (16 : Fin 56)))
            (push (2 : Fin 22) (fun _ => false)
              (goto (fun _ => (15 : Fin 56)))))
    | 16 =>
        -- E9: lenPref terminator t
        push (2 : Fin 22) (fun _ => true)
          (goto (fun _ => (17 : Fin 56)))
    | 17 =>
        -- E10: head digits MSB-first → O; exhaustion → DRIVER (next cell / region end)
        pop (3 : Fin 22) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (55 : Fin 56)))
            (push (2 : Fin 22)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (17 : Fin 56)))))
    | 18 =>
        -- ENTRY: pop one RUNW marker — some → mode=false (|w|≥1, special CONST=PF),
        -- none → mode=true (|w|=0, special CONST=PT; region A = special cell only).
        pop (11 : Fin 22) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (push (20 : Fin 22) (fun _ => true)
              (goto (fun _ => (21 : Fin 56))))
            (push (20 : Fin 22) (fun _ => false)
              (goto (fun _ => (19 : Fin 56)))))
    | 19 =>
        -- MF_A: drain PF → SCR (pass 1 of CONST materialization); exhaustion → MF_B
        pop (12 : Fin 22) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (20 : Fin 56)))
            (push (19 : Fin 22)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (19 : Fin 56)))))
    | 20 =>
        -- MF_B: drain SCR → CONST + PF (dual-push; PF frozen across the walk);
        -- exhaustion → SKEL_G
        pop (19 : Fin 22) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (23 : Fin 56)))
            (push (1 : Fin 22)
                (fun s => match s.1 with | some b => b | none => false)
              (push (12 : Fin 22)
                  (fun s => match s.1 with | some b => b | none => false)
                (goto (fun _ => (20 : Fin 56))))))
    | 21 =>
        -- MT_A: drain PT → SCR; exhaustion → MT_B
        pop (13 : Fin 22) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (22 : Fin 56)))
            (push (19 : Fin 22)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (21 : Fin 56)))))
    | 22 =>
        -- MT_B: drain SCR → CONST + PT; exhaustion → SKEL_G
        pop (19 : Fin 22) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (23 : Fin 56)))
            (push (1 : Fin 22)
                (fun s => match s.1 with | some b => b | none => false)
              (push (13 : Fin 22)
                  (fun s => match s.1 with | some b => b | none => false)
                (goto (fun _ => (22 : Fin 56))))))
    | 23 =>
        -- SKEL_G: foldr skeleton and-tag [f,t,f] → O; dispatch on MODE by
        -- pop/push-back — the bit survives until POST_S consumes it. Alive →
        -- special cell (CC_A copies C₀, then FUSED_S); consumed → generic core.
        push (2 : Fin 22) (fun _ => false)
          (push (2 : Fin 22) (fun _ => true)
            (push (2 : Fin 22) (fun _ => false)
              (pop (20 : Fin 22) (fun s h => (h, s.2))
                (branch (fun s => match s.1 with | none => true | _ => false)
                  (goto (fun _ => (0 : Fin 56)))
                  (push (20 : Fin 22)
                      (fun s => match s.1 with | some b => b | none => false)
                    (goto (fun _ => (29 : Fin 56))))))))
    | 24 =>
        -- BF_A: drain remaining RUNW → push false → GENFUEL (A_f portion,
        -- |w|−1 cells); exhaustion → MAT_SEL (GENFUEL build complete)
        pop (11 : Fin 22) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (55 : Fin 56)))
            (push (21 : Fin 22) (fun _ => false)
              (goto (fun _ => (24 : Fin 56)))))
    | 25 =>
        -- BF_B: machine-constant true → GENFUEL (A_true portion, x₀[|w|]=true);
        -- goto BF_A. Build order AW → BF_B → BF_A because pushes prepend: the
        -- last push lands at GENFUEL's head = first pop = first generic cell.
        push (21 : Fin 22) (fun _ => true)
          (goto (fun _ => (24 : Fin 56)))
    | 26 =>
        -- AW_A: drain RFWD → SCR (pass 1 of the orientation-restoring copy);
        -- exhaustion → AW_B
        pop (14 : Fin 22) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (27 : Fin 56)))
            (push (19 : Fin 22)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (26 : Fin 56)))))
    | 27 =>
        -- AW_B: drain SCR → GENFUEL (pass 2 restores forward order: head=w₀);
        -- exhaustion → BF_B
        pop (19 : Fin 22) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (25 : Fin 56)))
            (push (21 : Fin 22)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (27 : Fin 56)))))
    | 28 =>
        -- POST_S: consume the mode bit; true (|w|=0) → halt (region-B stub in
        -- this probe); false → build GENFUEL (AW first, then BF_B, then BF_A).
        pop (20 : Fin 22) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | some b => b | none => true)
            halt
            (goto (fun _ => (26 : Fin 56))))
    | 29 =>
        -- CC_A: drain Ctr → SCR (pass 1 of the C₀ copy); exhaustion → CC_B
        pop (0 : Fin 22) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (30 : Fin 56)))
            (push (19 : Fin 22)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (29 : Fin 56)))))
    | 30 =>
        -- CC_B: drain SCR → C0KEEP + Ctr (dual-push; Ctr restored, C0KEEP ends
        -- LSB-first — aligned with PSV for the SV pass); exhaustion → FUSED_S
        pop (19 : Fin 22) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (31 : Fin 56)))
            (push (16 : Fin 22)
                (fun s => match s.1 with | some b => b | none => false)
              (push (0 : Fin 22)
                  (fun s => match s.1 with | some b => b | none => false)
                (goto (fun _ => (30 : Fin 56))))))
    | 31 =>
        -- FUSED: pop Ctr→d?, const→y?, stride→s?; all none → FIN, else RETAIN
        pop (0 : Fin 22) (fun s h => (h, s.2))
          (pop (1 : Fin 22) (fun s h => (s.1, h, s.2.2))
            (pop (10 : Fin 22) (fun s h => (s.1, s.2.1, h, s.2.2.2.1, s.2.2.2.2))
              (branch allNone
                (goto (fun _ => (34 : Fin 56)))
                (goto (fun _ => (32 : Fin 56))))))
    | 32 =>
        -- RETAIN_S: H ← d, lenH marker, Rs ← s? only. The Rc save is deliberately
        -- SKIPPED: the special cell skips RESTORE_C by design (CONST dies after
        -- it — every generic cell re-materializes via MAT_SEL), so saving CONST
        -- digits to Rc would leave residue that the FIRST generic cell's
        -- RESTORE_C pours into CONST on top of its own digits. Pass-1 round-2
        -- defect: visit-2 CONST = PF++PT residue (6 bits), corrupting every
        -- downstream cell's sym sum, lenS width, and counter handoff.
        push (3 : Fin 22) (fun s => match s.1 with | some b => b | none => false)
          (push (6 : Fin 22) (fun _ => false)
            (branch (fun s => match s.2.2.1 with | some _ => true | none => false)
              (push (9 : Fin 22) (fun s => match s.2.2.1 with | some b => b | none => false)
                (goto (fun _ => (33 : Fin 56))))
              (goto (fun _ => (33 : Fin 56)))))
    | 33 =>
        -- COMPUTE: sym sum → SumS + lenS marker; advance sum → SumC; load carries
        push (4 : Fin 22) (fun s => faSumO s.1 s.2.1 s.2.2.2.1)
          (push (7 : Fin 22) (fun _ => false)
            (push (5 : Fin 22) (fun s => faSumO s.1 s.2.2.1 s.2.2.2.2)
              (load (fun s => (s.1, s.2.1, s.2.2.1,
                          faCarryO s.1 s.2.1 s.2.2.2.1,
                          faCarryO s.1 s.2.2.1 s.2.2.2.2))
                (goto (fun _ => (31 : Fin 56))))))
    | 34 =>
        -- FIN: sym carry-out digit → SumS + lenS when set; goto FIN_C
        branch (fun s => s.2.2.2.1)
          (push (4 : Fin 22) (fun _ => true)
            (push (7 : Fin 22) (fun _ => false)
              (goto (fun _ => (35 : Fin 56)))))
          (goto (fun _ => (35 : Fin 56)))
    | 35 =>
        -- FIN_C: advance carry-out digit → SumC when set; goto RESTORE_C
        branch (fun s => s.2.2.2.2)
          (push (5 : Fin 22) (fun _ => true)
            (goto (fun _ => (36 : Fin 56))))
          (goto (fun _ => (36 : Fin 56)))
    | 36 =>
        -- RESTORE_S: drain Rs → stride; exhaustion → NEWCTR
        pop (9 : Fin 22) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (37 : Fin 56)))
            (push (10 : Fin 22)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (36 : Fin 56)))))
    | 37 =>
        -- NEWCTR: drain SumC (MSB-head) → Ctr (LSB-first); exhaustion → reset
        -- carries → E1. The carry reset is the cell-entry discipline: COMPUTE
        -- loads, FIN/FIN_C consume, and between cells the register carries are
        -- dead — without this reset the next cell's first COMPUTE iteration
        -- starts from stale carries (P2 round-1 defect: cell 0 of CC1 shape
        -- ends with carryS=carryC=true, poisoning cell 1's sums while leaving
        -- step counts unchanged — termination is carry-independent). Mirrors
        -- buildTM's LOOP per-increment reset; placed here so every cycle
        -- variant (region-B reduced, special cell) inherits it.
        pop (5 : Fin 22) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (load (fun s => (s.1, s.2.1, s.2.2.1, false, false))
              (goto (fun _ => (38 : Fin 56))))
            (push (0 : Fin 22)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (37 : Fin 56)))))
    | 38 =>
        -- FUSED_SV: SV-pass loop head — pop C0KEEP + PSV; both none → FIN_SV,
        -- else COMPUTE_SV. One sum (no advance): stateVar_start = C₀ + P_sv.
        pop (16 : Fin 22) (fun s h => (h, s.2))
          (pop (15 : Fin 22) (fun s h => (s.1, h, s.2.2))
            (branch (fun s => match s.1, s.2.1 with | none, none => true | _, _ => false)
              (goto (fun _ => (40 : Fin 56)))
              (goto (fun _ => (39 : Fin 56)))))
    | 39 =>
        -- COMPUTE_SV: SV sum digit → SumSV + lenSV marker; load the SV carry
        -- (carryC stays false — dead for this pass); goto FUSED_SV
        push (17 : Fin 22) (fun s => faSumO s.1 s.2.1 s.2.2.2.1)
          (push (18 : Fin 22) (fun _ => false)
            (load (fun s => (s.1, s.2.1, s.2.2.1,
                        faCarryO s.1 s.2.1 s.2.2.2.1,
                        false))
              (goto (fun _ => (38 : Fin 56)))))
    | 40 =>
        -- FIN_SV: SV carry-out digit → SumSV + lenSV when set; RESET carries
        -- before exiting — the cell-entry discipline for the first generic cell
        -- after the SV pass (P2's stale-carry lesson, generalized); goto SE1
        branch (fun s => s.2.2.2.1)
          (push (17 : Fin 22) (fun _ => true)
            (push (18 : Fin 22) (fun _ => false)
              (load (fun s => (s.1, s.2.1, s.2.2.1, false, false))
                (goto (fun _ => (41 : Fin 56))))))
          (load (fun s => (s.1, s.2.1, s.2.2.1, false, false))
            (goto (fun _ => (41 : Fin 56))))
    | 41 =>
        -- SE1: special head-clause and-tag₁ [f,t,f] (replaces E6's not-tag)
        push (2 : Fin 22) (fun _ => false)
          (push (2 : Fin 22) (fun _ => true)
            (push (2 : Fin 22) (fun _ => false)
              (goto (fun _ => (42 : Fin 56)))))
    | 42 =>
        -- SE2: sym var tag [f,f,f]
        push (2 : Fin 22) (fun _ => false)
          (push (2 : Fin 22) (fun _ => false)
            (push (2 : Fin 22) (fun _ => false)
              (goto (fun _ => (43 : Fin 56)))))
    | 43 =>
        -- SE3: lenS falses → O; exhaustion → SE4
        pop (7 : Fin 22) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (44 : Fin 56)))
            (push (2 : Fin 22)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (43 : Fin 56)))))
    | 44 =>
        -- SE4: lenPref terminator t
        push (2 : Fin 22) (fun _ => true)
          (goto (fun _ => (45 : Fin 56)))
    | 45 =>
        -- SE5: sym digits MSB-first → O; exhaustion → SE6
        pop (4 : Fin 22) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (46 : Fin 56)))
            (push (2 : Fin 22)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (45 : Fin 56)))))
    | 46 =>
        -- SE6: and-tag₂ [f,t,f] (head clause: and(headVar, stateVar))
        push (2 : Fin 22) (fun _ => false)
          (push (2 : Fin 22) (fun _ => true)
            (push (2 : Fin 22) (fun _ => false)
              (goto (fun _ => (47 : Fin 56)))))
    | 47 =>
        -- SE7: head var tag [f,f,f]
        push (2 : Fin 22) (fun _ => false)
          (push (2 : Fin 22) (fun _ => false)
            (push (2 : Fin 22) (fun _ => false)
              (goto (fun _ => (48 : Fin 56)))))
    | 48 =>
        -- SE8: lenH falses → O; exhaustion → SE9
        pop (6 : Fin 22) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (49 : Fin 56)))
            (push (2 : Fin 22)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (48 : Fin 56)))))
    | 49 =>
        -- SE9: lenPref terminator t
        push (2 : Fin 22) (fun _ => true)
          (goto (fun _ => (50 : Fin 56)))
    | 50 =>
        -- SE10: head digits MSB-first → O; exhaustion → SE11
        pop (3 : Fin 22) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (51 : Fin 56)))
            (push (2 : Fin 22)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (50 : Fin 56)))))
    | 51 =>
        -- SE11: stateVar var tag [f,f,f]
        push (2 : Fin 22) (fun _ => false)
          (push (2 : Fin 22) (fun _ => false)
            (push (2 : Fin 22) (fun _ => false)
              (goto (fun _ => (52 : Fin 56)))))
    | 52 =>
        -- SE12: lenSV falses → O; exhaustion → SE13
        pop (18 : Fin 22) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (53 : Fin 56)))
            (push (2 : Fin 22)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (52 : Fin 56)))))
    | 53 =>
        -- SE13: lenPref terminator t
        push (2 : Fin 22) (fun _ => true)
          (goto (fun _ => (54 : Fin 56)))
    | 54 =>
        -- SE14: SV digits MSB-first → O; exhaustion → POST_S (mode branch)
        pop (17 : Fin 22) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (28 : Fin 56)))
            (push (2 : Fin 22)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (54 : Fin 56)))))
    | 55 =>
        -- MAT_SEL: per-cell CONST selection — pop one GENFUEL bit (driver +
        -- source in one pop, §9.33.C); none → halt (region A end; region-B stub
        -- in this probe); some → branch on the bit: false → PF, true → PT.
        pop (21 : Fin 22) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            halt
            (branch (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (21 : Fin 56)))
              (goto (fun _ => (19 : Fin 56)))))
    | _ => halt

/-- derivePSVTM stack layout helper. -/
def psvStk (fuel pacc sslot r start tmp : List Bool) : Fin 6 → List Bool :=
  fun k => if k = 0 then fuel else if k = 1 then pacc else if k = 2 then sslot
    else if k = 3 then r else if k = 4 then start else tmp

/-- Ascribed projections (probe-multiplication lesson). -/
def paccAtPSV (c : derivePSVTM.Cfg) : List Bool := c.stk (1 : Fin 6)
def startAtPSV (c : derivePSVTM.Cfg) : List Bool := c.stk (4 : Fin 6)
def labelAtPSV (c : derivePSVTM.Cfg) : Option (Fin 7) := c.l

/-- regionATM stack layout helper. -/
def raStk (ctr const o h sumS sumC lenH lenS rc rs stride runw pf pt rfwd psv
    c0keep sumsv lensv scr mode genfuel : List Bool) : Fin 22 → List Bool :=
  fun k => if k = 0 then ctr else if k = 1 then const else if k = 2 then o
    else if k = 3 then h else if k = 4 then sumS else if k = 5 then sumC
    else if k = 6 then lenH else if k = 7 then lenS else if k = 8 then rc
    else if k = 9 then rs else if k = 10 then stride else if k = 11 then runw
    else if k = 12 then pf else if k = 13 then pt else if k = 14 then rfwd
    else if k = 15 then psv else if k = 16 then c0keep else if k = 17 then sumsv
    else if k = 18 then lensv else if k = 19 then scr else if k = 20 then mode
    else genfuel

/-- Ascribed projections (probe-multiplication lesson). -/
def outAtRA (c : regionATM.Cfg) : List Bool := c.stk (2 : Fin 22)
def ctrAtRA (c : regionATM.Cfg) : List Bool := c.stk (0 : Fin 22)
def constAtRA (c : regionATM.Cfg) : List Bool := c.stk (1 : Fin 22)
def runwAtRA (c : regionATM.Cfg) : List Bool := c.stk (11 : Fin 22)
def genfuelAtRA (c : regionATM.Cfg) : List Bool := c.stk (21 : Fin 22)
def modeAtRA (c : regionATM.Cfg) : List Bool := c.stk (20 : Fin 22)
def rfwdAtRA (c : regionATM.Cfg) : List Bool := c.stk (14 : Fin 22)
def psvAtRA (c : regionATM.Cfg) : List Bool := c.stk (15 : Fin 22)
def c0keepAtRA (c : regionATM.Cfg) : List Bool := c.stk (16 : Fin 22)
def labelAtRA (c : regionATM.Cfg) : Option (Fin 56) := c.l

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
def raSkel : List Bool := [false, true, false]

/-- |w|=0 stream (q=3, T=2, s=2): skel ++ special unit (symIdx=23, head=18, stateVar=21). -/
def raStreamA0 : List Bool := [false, true, false, false, true, false, false, false, false, false, false, false, false, false, true, true, false, true, true, true, false, true, false, false, false, false, false, false, false, false, false, true, true, false, false, true, false, false, false, false, false, false, false, false, false, true, true, false, true, false, true]

/-- |w|=1, w=[t] stream: skel ++ special(22,18,21) ++ skel ++ A_true(29,24) ++ skel ++ A_w(35,30). -/
def raStreamA1 : List Bool := [false, true, false, false, true, false, false, false, false, false, false, false, false, false, true, true, false, true, true, false, false, true, false, false, false, false, false, false, false, false, false, true, true, false, false, true, false, false, false, false, false, false, false, false, false, true, true, false, true, false, true, false, true, false, false, true, false, false, false, false, false, false, false, false, false, true, true, true, true, false, true, false, false, true, false, false, false, false, false, false, false, false, true, true, true, false, false, false, false, true, false, false, true, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, true, true, false, false, true, false, false, false, false, false, false, false, false, true, true, true, true, true, false]

/-- |w|=2, w=[t,f] stream: skel ++ special(22,18,21) ++ skel ++ A_f(28,24) ++ skel ++ A_true(35,30) ++ skel ++ A_w(41,36) ++ skel ++ A_w(46,42). -/
def raStreamA2 : List Bool := [false, true, false, false, true, false, false, false, false, false, false, false, false, false, true, true, false, true, true, false, false, true, false, false, false, false, false, false, false, false, false, true, true, false, false, true, false, false, false, false, false, false, false, false, false, true, true, false, true, false, true, false, true, false, false, true, false, false, false, false, false, false, false, false, false, true, true, true, true, false, false, false, false, true, false, false, false, false, false, false, false, false, true, true, true, false, false, false, false, true, false, false, true, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, true, true, false, false, true, false, false, false, false, false, false, false, false, true, true, true, true, true, false, false, true, false, false, true, false, false, false, false, false, false, false, false, false, false, true, true, false, true, false, false, true, false, false, true, false, false, false, false, false, false, false, false, false, true, true, false, false, true, false, false, false, true, false, false, true, false, false, false, false, false, false, false, false, false, false, true, true, false, true, true, true, false, false, false, true, false, false, false, false, false, false, false, false, false, true, true, false, true, false, true, false]

/-- Final counter, |w|=0: headIdx(3) = bin(24) LSB-first. -/
def raCtrA0 : List Bool := [false, false, false, true, true]

/-- Final counter, |w|=1: headIdx(5) = bin(36) LSB-first. -/
def raCtrA1 : List Bool := [false, false, true, false, false, true]

/-- Final counter, |w|=2: headIdx(7) = bin(48) LSB-first — region B handoff. -/
def raCtrA2 : List Bool := [false, false, false, false, true, true]

-- ================= configs and haltStep scans (P3 pass 1) =================

-- Config literals (q=3, T=2, s=2): Ctr₀ = bin(18) = headIdx(T) — the region-L
-- handoff value P2 pinned as its final counter (stream cell k=T is the special
-- cell, i = k−T = 0 per §9.33.A); stride = bin(q+3) = bin(6); PF = bin(q+1) = bin(4); PT = bin(q+2) = bin(5);
-- PSV = bin(s+1) = bin(3) = [t,t]  (derivePSVTM's verified output — NOT the
-- stride literal; pass-1 round 1 caught exactly this confusion: 18+6=24 instead
-- of 18+3=21 in the stateVar node).

-- derivePSVTM: s=0 → P_acc = bin(1) = [t]
#eval haltStep derivePSVTM 200 ⟨some (0 : Fin 7), (none, none, false), psvStk [] [false] [] [] [] []⟩

-- derivePSVTM: s=2 → P_acc = bin(3) LSB-first = [t,t]
#eval haltStep derivePSVTM 400 ⟨some (0 : Fin 7), (none, none, false), psvStk [] [false] [] [] [false, false] []⟩

-- derivePSVTM: s=7 → P_acc = bin(8) = [f,f,f,t] (width extension at 2^3)
#eval haltStep derivePSVTM 800 ⟨some (0 : Fin 7), (none, none, false), psvStk [] [false] [] [] [false, false, false, false, false, false, false] []⟩

-- regionATM cfgA2: q=3, T=2, s=2, w=[t,f] — full region A
#eval haltStep regionATM 3000 ⟨some (18 : Fin 56), (none, none, none, false, false),
  raStk [false, true, false, false, true] [] [] [] [] [] [] [] [] [] [false, true, true]
    [false, false] [false, false, true] [true, false, true] [true, false] [true, true]
    [] [] [] [] [] []⟩

-- regionATM cfgA1: |w|=1, w=[t] — A_f empty edge (RUNW remainder 0)
#eval haltStep regionATM 3000 ⟨some (18 : Fin 56), (none, none, none, false, false),
  raStk [false, true, false, false, true] [] [] [] [] [] [] [] [] [] [false, true, true]
    [false] [false, false, true] [true, false, true] [true] [true, true]
    [] [] [] [] [] []⟩

-- regionATM cfgA0: |w|=0 — mode=true path (special cell only)
#eval haltStep regionATM 3000 ⟨some (18 : Fin 56), (none, none, none, false, false),
  raStk [false, true, false, false, true] [] [] [] [] [] [] [] [] [] [false, true, true]
    [] [false, false, true] [true, false, true] [] [true, true]
    [] [] [] [] [] []⟩

-- ================= output dumps (pass 1 verification) =================

#eval do
  let cfg : regionATM.Cfg := ⟨some (18 : Fin 56), (none, none, none, false, false),
    raStk [false, true, false, false, true] [] [] [] [] [] [] [] [] [] [false, true, true]
      [false, false] [false, false, true] [true, false, true] [true, false] [true, true]
      [] [] [] [] [] []⟩
  let mut cur := cfg
  let mut steps := 0
  let mut done := false
  while !done && steps < 3000 do
    match regionATM.step cur with
    | none => done := true
    | some c' => cur := c'; steps := steps + 1
  IO.println s!"A2 halted={done} steps={steps}"
  IO.println s!"A2 O={outAtRA cur}"
  IO.println s!"A2 Ctr={ctrAtRA cur}"
  IO.println s!"A2 CONST={constAtRA cur}"
  IO.println s!"A2 RUNW={runwAtRA cur}"
  IO.println s!"A2 GENFUEL={genfuelAtRA cur}"
  IO.println s!"A2 MODE={modeAtRA cur}"

#eval do
  let cfg : regionATM.Cfg := ⟨some (18 : Fin 56), (none, none, none, false, false),
    raStk [false, true, false, false, true] [] [] [] [] [] [] [] [] [] [false, true, true]
      [false] [false, false, true] [true, false, true] [true] [true, true]
      [] [] [] [] [] []⟩
  let mut cur := cfg
  let mut steps := 0
  let mut done := false
  while !done && steps < 3000 do
    match regionATM.step cur with
    | none => done := true
    | some c' => cur := c'; steps := steps + 1
  IO.println s!"A1 halted={done} steps={steps}"
  IO.println s!"A1 O={outAtRA cur}"
  IO.println s!"A1 Ctr={ctrAtRA cur}"

#eval do
  let cfg : regionATM.Cfg := ⟨some (18 : Fin 56), (none, none, none, false, false),
    raStk [false, true, false, false, true] [] [] [] [] [] [] [] [] [] [false, true, true]
      [] [false, false, true] [true, false, true] [] [true, true]
      [] [] [] [] [] []⟩
  let mut cur := cfg
  let mut steps := 0
  let mut done := false
  while !done && steps < 3000 do
    match regionATM.step cur with
    | none => done := true
    | some c' => cur := c'; steps := steps + 1
  IO.println s!"A0 halted={done} steps={steps}"
  IO.println s!"A0 O={outAtRA cur}"
  IO.println s!"A0 Ctr={ctrAtRA cur}"

#eval do
  let cfg : derivePSVTM.Cfg := ⟨some (0 : Fin 7), (none, none, false), psvStk [] [false] [] [] [false, false] []⟩
  let mut cur := cfg
  let mut steps := 0
  let mut done := false
  while !done && steps < 400 do
    match derivePSVTM.step cur with
    | none => done := true
    | some c' => cur := c'; steps := steps + 1
  IO.println s!"PSV(s=2) halted={done} steps={steps} P_acc={paccAtPSV cur} START={startAtPSV cur}"

/-- Run to halt; return the final config. -/
partial def finalRA (cfg : regionATM.Cfg) (maxN : Nat := 3000) : Option regionATM.Cfg :=
  if maxN = 0 then none
  else match regionATM.step cfg with
    | none => some cfg
    | some c' => finalRA c' (maxN - 1)

-- ================= stream verification (pass 1, round 4) =================

#eval do
  let cfgA2 : regionATM.Cfg := ⟨some (18 : Fin 56), (none, none, none, false, false),
    raStk [false, true, false, false, true] [] [] [] [] [] [] [] [] [] [false, true, true]
      [false, false] [false, false, true] [true, false, true] [true, false] [true, true]
      [] [] [] [] [] []⟩
  let cfgA1 : regionATM.Cfg := ⟨some (18 : Fin 56), (none, none, none, false, false),
    raStk [false, true, false, false, true] [] [] [] [] [] [] [] [] [] [false, true, true]
      [false] [false, false, true] [true, false, true] [true] [true, true]
      [] [] [] [] [] []⟩
  let cfgA0 : regionATM.Cfg := ⟨some (18 : Fin 56), (none, none, none, false, false),
    raStk [false, true, false, false, true] [] [] [] [] [] [] [] [] [] [false, true, true]
      [] [false, false, true] [true, false, true] [] [true, true]
      [] [] [] [] [] []⟩
  let r2 := finalRA cfgA2
  let r1 := finalRA cfgA1
  let r0 := finalRA cfgA0
  IO.println s!"A2: O-match={match r2 with | some c => outAtRA c == raStreamA2.reverse | none => false} Ctr-match={match r2 with | some c => ctrAtRA c == raCtrA2 | none => false}"
  IO.println s!"A1: O-match={match r1 with | some c => outAtRA c == raStreamA1.reverse | none => false} Ctr-match={match r1 with | some c => ctrAtRA c == raCtrA1 | none => false}"
  IO.println s!"A0: O-match={match r0 with | some c => outAtRA c == raStreamA0.reverse | none => false} Ctr-match={match r0 with | some c => ctrAtRA c == raCtrA0 | none => false}"

-- ================= PSV final-state dumps (pass 1 verification, s=0/s=7) =================

#eval do
  let cfg : derivePSVTM.Cfg := ⟨some (0 : Fin 7), (none, none, false), psvStk [] [false] [] [] [] []⟩
  let mut cur := cfg
  let mut steps := 0
  let mut done := false
  while !done && steps < 200 do
    match derivePSVTM.step cur with
    | none => done := true
    | some c' => cur := c'; steps := steps + 1
  IO.println s!"PSV(s=0) halted={done} steps={steps} P_acc={paccAtPSV cur} START={startAtPSV cur}"

#eval do
  let cfg : derivePSVTM.Cfg := ⟨some (0 : Fin 7), (none, none, false), psvStk [] [false] [] [] [false, false, false, false, false, false, false] []⟩
  let mut cur := cfg
  let mut steps := 0
  let mut done := false
  while !done && steps < 800 do
    match derivePSVTM.step cur with
    | none => done := true
    | some c' => cur := c'; steps := steps + 1
  IO.println s!"PSV(s=7) halted={done} steps={steps} P_acc={paccAtPSV cur} START={startAtPSV cur}"

-- ================= native_decide pins =================

/-- **PSV0: derivePSVTM, s=0.** haltStep 10 (copy of empty START, PUSH_ONE,
conversion over one marker). P_acc = bin(1) = [t] exact-width; halted. -/
def cfgPSV0 : derivePSVTM.Cfg :=
  ⟨some (0 : Fin 7), (none, none, false), psvStk [] [false] [] [] [] []⟩

theorem psv0_acc :
    Option.map paccAtPSV ((flip bind derivePSVTM.step)^[10] cfgPSV0) =
      some [true] := by
  native_decide

theorem psv0_halted :
    Option.map labelAtPSV ((flip bind derivePSVTM.step)^[10] cfgPSV0) =
      some none := by
  native_decide

/-- **PSV2: derivePSVTM, s=2.** haltStep 29. P_acc = bin(3) = [t,t]; START
preserved — the frozen-stack invariant (the machine copies the marker run, never
consumes it). -/
def cfgPSV2 : derivePSVTM.Cfg :=
  ⟨some (0 : Fin 7), (none, none, false), psvStk [] [false] [] [] [false, false] []⟩

theorem psv2_acc :
    Option.map paccAtPSV ((flip bind derivePSVTM.step)^[29] cfgPSV2) =
      some [true, true] := by
  native_decide

theorem psv2_start_preserved :
    Option.map startAtPSV ((flip bind derivePSVTM.step)^[29] cfgPSV2) =
      some [false, false] := by
  native_decide

theorem psv2_halted :
    Option.map labelAtPSV ((flip bind derivePSVTM.step)^[29] cfgPSV2) =
      some none := by
  native_decide

/-- **PSV7: derivePSVTM, s=7.** haltStep 89. P_acc = bin(8) = [f,f,f,t] — the
2^3 width-extension boundary (P1's discipline: the carry-out digit path is
exercised, not assumed); START = [f×7] preserved. -/
def cfgPSV7 : derivePSVTM.Cfg :=
  ⟨some (0 : Fin 7), (none, none, false),
    psvStk [] [false] [] [] [false, false, false, false, false, false, false] []⟩

theorem psv7_acc :
    Option.map paccAtPSV ((flip bind derivePSVTM.step)^[89] cfgPSV7) =
      some [false, false, false, true] := by
  native_decide

theorem psv7_start_preserved :
    Option.map startAtPSV ((flip bind derivePSVTM.step)^[89] cfgPSV7) =
      some [false, false, false, false, false, false, false] := by
  native_decide

theorem psv7_halted :
    Option.map labelAtPSV ((flip bind derivePSVTM.step)^[89] cfgPSV7) =
      some none := by
  native_decide

/-- **RA2: region A, |w|=2 (q=3, T=2, s=2, w=[t,f]).** haltStep 424. Five cells
= 2|w|+1: special (symIdx 22, head 18 — x₀[0]=false since |w|≥1), A_f(28,24),
A_true(35,30), A_w(41,36), A_w(46,42). Counter hands off bin(48) = headIdx(7)
to region B. RUNW (entry-pop fuel) and GENFUEL (per-cell CONST selection fuel)
fully consumed — MAT_SEL's exhaustion IS the halt. -/
def cfgRA2 : regionATM.Cfg :=
  ⟨some (18 : Fin 56), (none, none, none, false, false),
    raStk [false, true, false, false, true] [] [] [] [] [] [] [] [] [] [false, true, true]
      [false, false] [false, false, true] [true, false, true] [true, false] [true, true]
      [] [] [] [] [] []⟩

theorem ra2_out :
    Option.map outAtRA ((flip bind regionATM.step)^[424] cfgRA2) =
      some (List.reverse raStreamA2) := by
  native_decide

theorem ra2_counter_handoff :
    Option.map ctrAtRA ((flip bind regionATM.step)^[424] cfgRA2) =
      some raCtrA2 := by
  native_decide

theorem ra2_runw_consumed :
    Option.map runwAtRA ((flip bind regionATM.step)^[424] cfgRA2) =
      some [] := by
  native_decide

theorem ra2_genfuel_exhausted :
    Option.map genfuelAtRA ((flip bind regionATM.step)^[424] cfgRA2) =
      some [] := by
  native_decide

theorem ra2_halted :
    Option.map labelAtRA ((flip bind regionATM.step)^[424] cfgRA2) =
      some none := by
  native_decide

/-- **RA1: |w|=1, w=[t].** haltStep 261. The A_f range is empty (|w|−1 = 0):
special(22,18) ++ A_true(29,24) ++ A_w(35,30); counter hands off bin(36) =
headIdx(5). -/
def cfgRA1 : regionATM.Cfg :=
  ⟨some (18 : Fin 56), (none, none, none, false, false),
    raStk [false, true, false, false, true] [] [] [] [] [] [] [] [] [] [false, true, true]
      [false] [false, false, true] [true, false, true] [true] [true, true]
      [] [] [] [] [] []⟩

theorem ra1_out :
    Option.map outAtRA ((flip bind regionATM.step)^[261] cfgRA1) =
      some (List.reverse raStreamA1) := by
  native_decide

theorem ra1_counter_handoff :
    Option.map ctrAtRA ((flip bind regionATM.step)^[261] cfgRA1) =
      some raCtrA1 := by
  native_decide

theorem ra1_halted :
    Option.map labelAtRA ((flip bind regionATM.step)^[261] cfgRA1) =
      some none := by
  native_decide

/-- **RA0: |w|=0 — the D-w0 mode-bit edge (§9.33.F.5).** haltStep 107. ENTRY's
RUNW pop returns none → MODE=true → special cell only (symIdx 23, head 18,
stateVar 21: x₀ = [t] so b=true); counter hands off bin(24) = headIdx(3). The
machine stays total over the edge P1/P2 flagged veto-able. -/
def cfgRA0 : regionATM.Cfg :=
  ⟨some (18 : Fin 56), (none, none, none, false, false),
    raStk [false, true, false, false, true] [] [] [] [] [] [] [] [] [] [false, true, true]
      [] [false, false, true] [true, false, true] [] [true, true]
      [] [] [] [] [] []⟩

theorem ra0_out :
    Option.map outAtRA ((flip bind regionATM.step)^[107] cfgRA0) =
      some (List.reverse raStreamA0) := by
  native_decide

theorem ra0_counter_handoff :
    Option.map ctrAtRA ((flip bind regionATM.step)^[107] cfgRA0) =
      some raCtrA0 := by
  native_decide

theorem ra0_halted :
    Option.map labelAtRA ((flip bind regionATM.step)^[107] cfgRA0) =
      some none := by
  native_decide
