import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Fintype.Prod
import PvsNP

open Turing StateTransition TM2 Stmt

/-!
# Probe: per-cell emission cycle (M3′c-1, D2 walk — Gate-1 style validation)

Owner ruling 2026-12-18 (§9.32.F): **G1 = D2** (forward walk, increment-only
arithmetic), **G2 = per-cell recomputation** ("explicitly prove that
recomputation starts from the original cell counter, not an already advanced
state"), **G3 = machine constant**. Two proof obligations carried into
assembly:

1. **Dual-index correspondence** — headIdx and symIdx both derive from the
   same original counter value (including variable b in the x₀ region).
2. **Output-order correspondence** — the final reversal produces exactly the
   foldr ordering of `encodeFormula`, not merely the correct collection of
   clauses.

This probe validates the per-cell fused cycle both obligations rest on: ONE
generic cell (i ≠ 0, symVar shape) is emitted into O in raw stream order while
the SAME pass computes the advance sum — obligation 1's structural preview:
symIdx = C + c and C' = C + stride are derived from one pop of the original
counter digits; the new counter is drained from the advance-sum scratch, never
from an advanced state.

## D2 emission convention (differs from probe-emission's direct-O=S)

probe-emission pushed segments reversed so O would hold them in stream-order
list form directly. D2 pushes RAW stream order and repairs globally with a
final drain-reversal pass ("the two reversal passes are representation costs").
Digits must therefore reach O MSB-first: sums are computed LSB-first into
scratch stacks (pushed as computed → head = MSB) and drained to O in that
order. Length prefixes: lenS/lenH marker stacks counted during the fused pass,
drained as falses before their terminator `t`.

Per-cell raw stream (generic i ≠ 0; the foldr skeleton's outer and-tags A_k
are the walk layer's business, not this cycle's):

    [f,t,f]            cell-and tag (and(symClause, headClause))
    [f,f,f]            sym var tag
    [f×L_sym, t]       sym lenPref
    encNat(symIdx)     MSB-first digits,  symIdx = headIdx + c
    [f,f,t]            not tag (headClause = not(var headVar))
    [f,f,f]            head var tag
    [f×L_head, t]      head lenPref
    encNat(headIdx)    MSB-first digits

Region B cells (tt shape) and the i=0 special cell (stateVar-start index from
stack 2) are walk-layer variants; this cycle owns the symVar generic shape.

## Width invariant (load-bearing)

c = 1+q+b ≤ q+2 < q+3 = stride ≤ headIdx(k) for all k ≥ 0 (headIdx(0) =
stride, strictly increasing). Hence bl(c), bl(stride) ≤ bl(headIdx): operands
never outlive the counter, and no pass-through iteration sees d? = none while
an operand continues. Consequences:

- FUSED's all-none termination test is exact under the invariant (d?-none ⟹
  all-none).
- RETAIN's unconditional H/lenH push is safe: d? = some on every RETAIN visit.
- Operand retentions (Rc/Rs) stay branch-duplicated anyway (emitTM lesson #2):
  spurious falses during operand-exhausted iterations would corrupt the
  restore width and cascade into the next cell's addition.

## Pass structure and step cost (criterion B)

Labels: FUSED(0) RETAIN(1) COMPUTE(2) FIN(3) FIN_C(4) RESTORE_C(5) RESTORE_S(6)
NEWCTR(7) E1..E10(8..17). Per digit iteration: 3 steps (FUSED pops+branch,
RETAIN retentions, COMPUTE sums+load). Every loop's termination is a visible
pop-returns-none iteration (+1 each — exhaustion detection explicit in the
cost accounting per obligation B, carried into M4′ as ledger terms).

Hand-traced counts (the #eval harness `haltStep` confirms before pinning):

| Pin | C | c | stride | symIdx | C' | Steps |
|-----|---|---|--------|--------|----|-------|
| CC1 | 6 | 4 | 6 | 10 | 12 | 49 |
| CC2 | 12 | 4 | 6 | 16 (width extension) | 18 | 57 |
| CC3 | 12 | 2 | 6 | 14 (pass-through) | 18 | 54 |

CC1 = equal widths + carry-out on both sums; CC2 = sym-sum width extension via
carry-out; CC3 = const exhausts first (pass-through iterations). Parse-error
lesson carried from probe-addition: deeply nested Stmt chains need explicit
paren-depth accounting.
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

/-- **Per-cell emission cycle machine (D2 convention).** Stacks:
0 = Ctr counter (input bin(headIdx) LSB-first; OUTPUT after NEWCTR = new
counter bin(C+stride) — drained from the advance-sum scratch, obligation 1),
1 = const bin(c) LSB-first (input; restored by RESTORE_C),
2 = O output accumulator (raw stream order; final global reversal is the walk
layer's business),
3 = H (C_k digit retention during FUSED/RETAIN; drained MSB-first at E10),
4 = SumS (sym-sum scratch, MSB-head after pushes; drained at E5),
5 = SumC (advance-sum scratch; drained at NEWCTR → becomes the new Ctr),
6 = lenH markers, 7 = lenS markers,
8 = Rc (const retention), 9 = Rs (stride retention),
10 = stride bin(q+3) LSB-first (input; restored by RESTORE_S).

Labels: 0 = FUSED (three pops; all-none → FIN); 1 = RETAIN (H/lenH
unconditional — d? always some here under the width invariant; Rc/Rs
branch-duplicated); 2 = COMPUTE (both sums + lenS marker + carry load);
3 = FIN (sym carry-out digit → SumS + lenS); 4 = FIN_C (advance carry-out →
SumC); 5 = RESTORE_C, 6 = RESTORE_S (operand retention drains); 7 = NEWCTR
(SumC → Ctr, MSB-head drain → LSB-first); 8..17 = E1..E10 (raw stream-order
emission: cell-and tag, sym var tag, lenS falses, t, sym digits MSB-first,
not tag, head var tag, lenH falses, t, head digits MSB-first → halt). -/
def cellCycleTM : FinTM2 where
  K := Fin 11
  k₀ := 0
  k₁ := 2
  Γ _ := Bool
  Λ := Fin 18
  main := 0
  σ := CCReg
  initialState := (none, none, none, false, false)
  m := fun ph =>
    match ph.val with
    | 0 =>
        -- FUSED: pop Ctr→d?, const→y?, stride→s?; all none → FIN, else RETAIN
        pop (0 : Fin 11) (fun s h => (h, s.2))
          (pop (1 : Fin 11) (fun s h => (s.1, h, s.2.2))
            (pop (10 : Fin 11) (fun s h => (s.1, s.2.1, h, s.2.2.2.1, s.2.2.2.2))
              (branch allNone
                (goto (fun _ => (3 : Fin 18)))
                (goto (fun _ => (1 : Fin 18))))))
    | 1 =>
        -- RETAIN: H ← d, lenH marker (d? always some here); Rc/Rs only on some-pops
        push (3 : Fin 11) (fun s => match s.1 with | some b => b | none => false)
          (push (6 : Fin 11) (fun _ => false)
            (branch (fun s => match s.2.1 with | some _ => true | none => false)
              (push (8 : Fin 11) (fun s => match s.2.1 with | some b => b | none => false)
                (branch (fun s => match s.2.2.1 with | some _ => true | none => false)
                  (push (9 : Fin 11) (fun s => match s.2.2.1 with | some b => b | none => false)
                    (goto (fun _ => (2 : Fin 18))))
                  (goto (fun _ => (2 : Fin 18)))))
              (branch (fun s => match s.2.2.1 with | some _ => true | none => false)
                (push (9 : Fin 11) (fun s => match s.2.2.1 with | some b => b | none => false)
                  (goto (fun _ => (2 : Fin 18))))
                (goto (fun _ => (2 : Fin 18))))))
    | 2 =>
        -- COMPUTE: sym sum → SumS + lenS marker; advance sum → SumC; load carries
        push (4 : Fin 11) (fun s => faSumO s.1 s.2.1 s.2.2.2.1)
          (push (7 : Fin 11) (fun _ => false)
            (push (5 : Fin 11) (fun s => faSumO s.1 s.2.2.1 s.2.2.2.2)
              (load (fun s => (s.1, s.2.1, s.2.2.1,
                          faCarryO s.1 s.2.1 s.2.2.2.1,
                          faCarryO s.1 s.2.2.1 s.2.2.2.2))
                (goto (fun _ => (0 : Fin 18))))))
    | 3 =>
        -- FIN: sym carry-out digit → SumS + lenS when set; goto FIN_C
        branch (fun s => s.2.2.2.1)
          (push (4 : Fin 11) (fun _ => true)
            (push (7 : Fin 11) (fun _ => false)
              (goto (fun _ => (4 : Fin 18)))))
          (goto (fun _ => (4 : Fin 18)))
    | 4 =>
        -- FIN_C: advance carry-out digit → SumC when set; goto RESTORE_C
        branch (fun s => s.2.2.2.2)
          (push (5 : Fin 11) (fun _ => true)
            (goto (fun _ => (5 : Fin 18))))
          (goto (fun _ => (5 : Fin 18)))
    | 5 =>
        -- RESTORE_C: drain Rc → const; exhaustion → RESTORE_S
        pop (8 : Fin 11) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (6 : Fin 18)))
            (push (1 : Fin 11)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (5 : Fin 18)))))
    | 6 =>
        -- RESTORE_S: drain Rs → stride; exhaustion → NEWCTR
        pop (9 : Fin 11) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (7 : Fin 18)))
            (push (10 : Fin 11)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (6 : Fin 18)))))
    | 7 =>
        -- NEWCTR: drain SumC (MSB-head) → Ctr (LSB-first); exhaustion → E1
        pop (5 : Fin 11) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (8 : Fin 18)))
            (push (0 : Fin 11)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (7 : Fin 18)))))
    | 8 =>
        -- E1: cell-and tag [f,t,f]
        push (2 : Fin 11) (fun _ => false)
          (push (2 : Fin 11) (fun _ => true)
            (push (2 : Fin 11) (fun _ => false)
              (goto (fun _ => (9 : Fin 18)))))
    | 9 =>
        -- E2: sym var tag [f,f,f]
        push (2 : Fin 11) (fun _ => false)
          (push (2 : Fin 11) (fun _ => false)
            (push (2 : Fin 11) (fun _ => false)
              (goto (fun _ => (10 : Fin 18)))))
    | 10 =>
        -- E3: lenS falses → O; exhaustion → E4
        pop (7 : Fin 11) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (11 : Fin 18)))
            (push (2 : Fin 11) (fun _ => false)
              (goto (fun _ => (10 : Fin 18)))))
    | 11 =>
        -- E4: lenPref terminator t
        push (2 : Fin 11) (fun _ => true)
          (goto (fun _ => (12 : Fin 18)))
    | 12 =>
        -- E5: sym digits MSB-first → O; exhaustion → E6
        pop (4 : Fin 11) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (13 : Fin 18)))
            (push (2 : Fin 11)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (12 : Fin 18)))))
    | 13 =>
        -- E6: not tag [f,f,t]
        push (2 : Fin 11) (fun _ => false)
          (push (2 : Fin 11) (fun _ => false)
            (push (2 : Fin 11) (fun _ => true)
              (goto (fun _ => (14 : Fin 18)))))
    | 14 =>
        -- E7: head var tag [f,f,f]
        push (2 : Fin 11) (fun _ => false)
          (push (2 : Fin 11) (fun _ => false)
            (push (2 : Fin 11) (fun _ => false)
              (goto (fun _ => (15 : Fin 18)))))
    | 15 =>
        -- E8: lenH falses → O; exhaustion → E9
        pop (6 : Fin 11) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (16 : Fin 18)))
            (push (2 : Fin 11) (fun _ => false)
              (goto (fun _ => (15 : Fin 18)))))
    | 16 =>
        -- E9: lenPref terminator t
        push (2 : Fin 11) (fun _ => true)
          (goto (fun _ => (17 : Fin 18)))
    | 17 =>
        -- E10: head digits MSB-first → O; exhaustion → halt
        pop (3 : Fin 11) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            halt
            (push (2 : Fin 11)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (17 : Fin 18)))))
    | _ => halt

-- ================= stack-layout helpers and pin projections =================

/-- cellCycleTM stack layout: 0 = Ctr, 1 = const, 2 = O, 3 = H, 4 = SumS,
5 = SumC, 6 = lenH, 7 = lenS, 8 = Rc, 9 = Rs, 10 = stride. -/
def ccStk (ctr const o h sumS sumC lenH lenS rc rs stride : List Bool) : Fin 11 → List Bool :=
  fun k => if k = 0 then ctr else if k = 1 then const else if k = 2 then o
    else if k = 3 then h else if k = 4 then sumS else if k = 5 then sumC
    else if k = 6 then lenH else if k = 7 then lenS else if k = 8 then rc
    else if k = 9 then rs else stride

/-- Ascribed projections (probe-multiplication lesson: structure-field projections
do not unfold during TC synthesis). -/
def outAtCC (c : cellCycleTM.Cfg) : List Bool := c.stk (2 : Fin 11)
def ctrAtCC (c : cellCycleTM.Cfg) : List Bool := c.stk (0 : Fin 11)
def constAtCC (c : cellCycleTM.Cfg) : List Bool := c.stk (1 : Fin 11)
def strideAtCC (c : cellCycleTM.Cfg) : List Bool := c.stk (10 : Fin 11)
def labelAtCC (c : cellCycleTM.Cfg) : Option (Fin 18) := c.l

/-- Exploration harness: exact step count to halt, as `Option Nat` (`none` =
budget exhausted without halting). Pure iteration — no typeclass constraints. -/
partial def haltStep (M : FinTM2) (maxN : Nat) (cfg : M.Cfg) : Option Nat :=
  if maxN = 0 then none
  else
    match M.step cfg with
    | none => some 0
    | some c =>
        match haltStep M (maxN - 1) c with
        | none => none
        | some r => some (r + 1)

-- CC1: C=6, c=4, stride=6
#eval haltStep cellCycleTM 200 ⟨some (0 : Fin 18), (none, none, none, false, false),
  ccStk [false, true, true] [false, false, true] [] [] [] [] [] [] [] [] [false, true, true]⟩
-- CC2: C=12, c=4, stride=6
#eval haltStep cellCycleTM 300 ⟨some (0 : Fin 18), (none, none, none, false, false),
  ccStk [false, false, true, true] [false, false, true] [] [] [] [] [] [] [] [] [false, true, true]⟩
-- CC3: C=12, c=2, stride=6
#eval haltStep cellCycleTM 300 ⟨some (0 : Fin 18), (none, none, none, false, false),
  ccStk [false, false, true, true] [false, true] [] [] [] [] [] [] [] [] [false, true, true]⟩

-- ================= expected cell streams (hand-computed) =================

/-- CC1 stream: and-tag ++ varNode(10) ++ not-tag ++ varNode(6), 28 bits. -/
def cc1Stream : List Bool :=
  [false, true, false]                                   -- cell-and tag
  ++ [false, false, false]                               -- sym var tag
  ++ [false, false, false, false, true]                  -- lenPref(10): L=4
  ++ [true, false, true, false]                          -- encNat 10 = 1010₂ MSB-first
  ++ [false, false, true]                                -- not tag
  ++ [false, false, false]                               -- head var tag
  ++ [false, false, false, true]                         -- lenPref(6): L=3
  ++ [true, true, false]                                 -- encNat 6 = 110₂ MSB-first

/-- CC2 stream: and-tag ++ varNode(16) ++ not-tag ++ varNode(12), 32 bits. -/
def cc2Stream : List Bool :=
  [false, true, false]
  ++ [false, false, false]
  ++ [false, false, false, false, false, true]           -- lenPref(16): L=5
  ++ [true, false, false, false, false]                  -- encNat 16 = 10000₂
  ++ [false, false, true]
  ++ [false, false, false]
  ++ [false, false, false, false, true]                   -- lenPref(12): L=4 → f×4 ++ t
  ++ [true, true, false, false]                          -- encNat 12 = 1100₂

/-- CC3 stream: and-tag ++ varNode(14) ++ not-tag ++ varNode(12), 30 bits. -/
def cc3Stream : List Bool :=
  [false, true, false]
  ++ [false, false, false]
  ++ [false, false, false, false, true]                  -- lenPref(14): L=4 → f×4 ++ t
  ++ [true, true, true, false]                           -- encNat 14 = 1110₂
  ++ [false, false, true]
  ++ [false, false, false]
  ++ [false, false, false, false, true]                   -- lenPref(12): L=4 → f×4 ++ t
  ++ [true, true, false, false]                          -- encNat 12 = 1100₂

-- ================= native_decide pins =================

/-- **CC1: equal widths + carry-out on both sums.** C = bin(6) = [f,t,t]
LSB-first, c = bin(4), stride = bin(6). symIdx = 10 (carry-out at FIN), C' =
bin(12) = [f,f,t,t]. O = reverse(cell stream) per the D2 convention. Steps:
3 digit iterations × 3 (FUSED/RETAIN/COMPUTE) + all-none(1) + FIN(1) + FIN_C(1)
+ RESTORE_C 3+1 + RESTORE_S 3+1 + NEWCTR 4+1 + E-chain (1+1+5+1+5+1+1+4+1+4)
= 49. -/
def cfgCC1 : cellCycleTM.Cfg :=
  ⟨some (0 : Fin 18), (none, none, none, false, false),
    ccStk [false, true, true] [false, false, true] [] [] [] [] [] [] [] [] [false, true, true]⟩

theorem cc1_out :
    Option.map outAtCC ((flip bind cellCycleTM.step)^[49] cfgCC1) =
      some (List.reverse cc1Stream) := by
  native_decide

/-- Obligation 1 preview: the new counter is bin(C + stride), drained from the
advance-sum scratch — derived from the ORIGINAL counter digits in the same run
that produced the sym digits. -/
theorem cc1_new_counter :
    Option.map ctrAtCC ((flip bind cellCycleTM.step)^[49] cfgCC1) =
      some [false, false, true, true] := by
  native_decide

theorem cc1_restored_const :
    Option.map constAtCC ((flip bind cellCycleTM.step)^[49] cfgCC1) =
      some [false, false, true] := by
  native_decide

theorem cc1_restored_stride :
    Option.map strideAtCC ((flip bind cellCycleTM.step)^[49] cfgCC1) =
      some [false, true, true] := by
  native_decide

theorem cc1_halted :
    Option.map labelAtCC ((flip bind cellCycleTM.step)^[49] cfgCC1) = some none := by
  native_decide

/-- **CC2: sym-sum width extension.** C = bin(12), c = bin(4): symIdx = 16
carries out at FIN (lenS = 5); C' = bin(18). Steps: 4 digit iterations × 3 +
all-none(1) + FIN(1) + FIN_C(1) + RESTORE_C 3+1 + RESTORE_S 3+1 + NEWCTR 5+1 +
E-chain (1+1+6+1+6+1+1+5+1+5) = 57. -/
def cfgCC2 : cellCycleTM.Cfg :=
  ⟨some (0 : Fin 18), (none, none, none, false, false),
    ccStk [false, false, true, true] [false, false, true] [] [] [] [] [] [] [] [] [false, true, true]⟩

theorem cc2_out :
    Option.map outAtCC ((flip bind cellCycleTM.step)^[57] cfgCC2) =
      some (List.reverse cc2Stream) := by
  native_decide

theorem cc2_new_counter :
    Option.map ctrAtCC ((flip bind cellCycleTM.step)^[57] cfgCC2) =
      some [false, true, false, false, true] := by
  native_decide

theorem cc2_halted :
    Option.map labelAtCC ((flip bind cellCycleTM.step)^[57] cfgCC2) = some none := by
  native_decide

/-- **CC3: pass-through.** C = bin(12), c = bin(2): const exhausts after digit
2; iterations 3–4 pass d? through with y? = false (symIdx = 14, no carry-out).
C' = bin(18). Steps: 4 digit iterations × 3 + all-none(1) + FIN(1) + FIN_C(1)
+ RESTORE_C 2+1 + RESTORE_S 3+1 + NEWCTR 5+1 + E-chain (1+1+5+1+5+1+1+5+1+5)
= 54. -/
def cfgCC3 : cellCycleTM.Cfg :=
  ⟨some (0 : Fin 18), (none, none, none, false, false),
    ccStk [false, false, true, true] [false, true] [] [] [] [] [] [] [] [] [false, true, true]⟩

theorem cc3_out :
    Option.map outAtCC ((flip bind cellCycleTM.step)^[54] cfgCC3) =
      some (List.reverse cc3Stream) := by
  native_decide

theorem cc3_new_counter :
    Option.map ctrAtCC ((flip bind cellCycleTM.step)^[54] cfgCC3) =
      some [false, true, false, false, true] := by
  native_decide

theorem cc3_halted :
    Option.map labelAtCC ((flip bind cellCycleTM.step)^[54] cfgCC3) = some none := by
  native_decide

-- ================= encoder cross-checks (criterion A, atomic shape) =================

/-- Var-node encoding exactly as `encodeFormula` produces it: tag ++ lenPref. -/
def varNode (v : Nat) : List Bool := [false, false, false] ++ encodeLenPref (encNat v)

/-- Generic-cell stream model: and(symVar(headIdx+off), not(var headIdx)).
Tied to PvsNP's own encoder definitions by the cross-check pins below — the
machine output equals the reverse of this, and this equals the encoder's
segment, so machine = encoder per bit (criterion A), not merely per size. -/
def cellStreamGen (h off : Nat) : List Bool :=
  [false, true, false] ++ varNode (h + off) ++ [false, false, true] ++ varNode h

theorem cc1_stream_is_encoder_output : cellStreamGen 6 4 = cc1Stream := by
  native_decide

theorem cc2_stream_is_encoder_output : cellStreamGen 12 4 = cc2Stream := by
  native_decide

theorem cc3_stream_is_encoder_output : cellStreamGen 12 2 = cc3Stream := by
  native_decide
/-!
## Probe verdict (GREEN round 2 — all pins pass, harness-confirmed counts)

Round 1 caught two defects before any pin could mislead:

1. **Orphaned restore phases (wiring).** FIN_C initially jumped directly to
   NEWCTR, making RESTORE_C/RESTORE_S unreachable: emission and the new
   counter were still correct, but const/stride were never restored — the
   cycle could not run a second cell. haltStep's count (41 vs. hand-traced
   49) exposed it; the label trace pinpointed labels 5/6 as never visited.
   Lesson: when the harness disagrees with the hand-trace, suspect phase
   wiring before arithmetic — the trace localizes orphaned phases exactly.
2. **encLenUnary L has L+1 elements** (L falses + terminator). The cc2/cc3
   hand literals initially used encLenUnary 3 for L=4; the encoder
   cross-check pins caught it immediately. Criterion A's two-path shape works
   as designed: machine pins ride on reverse(hand-literal), cross-checks tie
   literals to PvsNP's own encodeLenPref/encNat — one transitive equality,
   two independent computations.

After both fixes: haltStep confirms 49/57/54 exactly; all 11 machine pins and
all 3 encoder cross-checks pass with zero errors. The CC1 label trace shows
the full phase sequence: [FUSED,RETAIN,COMPUTE]×3 → FIN → FIN_C →
RESTORE_C×4 → RESTORE_S×4 → NEWCTR×5 → E1..E10 → halt.

Findings carried into emitInitialTM assembly:

1. **Obligation 1 is structurally previewed.** Both sums (symIdx = C+c and
   C' = C+stride) are computed from ONE pop of the original counter digits;
   the new counter drains from the advance-sum scratch (NEWCTR), never from
   an advanced state. The cc*_new_counter pins verify C' = bin(C+stride) in
   the same run that verifies O's sym digits encode C+c — dual-index
   correspondence at the instance level, ready to lift into the trace
   invariant.
2. **The width invariant holds in all three directions.** CC1: equal widths +
   carry-out on both sums. CC2: sym-sum width extension via carry-out
   (lenS = 5). CC3: pass-through (const exhausts first; d?=some, y?=none
   iterations). RETAIN's unconditional H/lenH push is safe under the
   invariant; branch-duplicated Rc/Rs retention keeps restores exact-width
   (cc1_restored_const / cc1_restored_stride).
3. **D2 raw-stream emission validated.** O = reverse(cell stream) with digits
   MSB-first from scratch drains and lenPref falses before terminators; the
   final global reversal is the walk layer's business (obligation 2's home).
   The cell-and tag here is the per-cell and(sym, ¬head); foldr skeleton A_k
   tags interleave at the walk layer. Region B (tt shape) and the i=0 special
   cell are walk-layer variants of the same cycle.
4. **Step-cost ledger (criterion B).** CC1 = 49: 3 digit iterations × 3
   (FUSED/RETAIN/COMPUTE) + all-none(1) + FIN(1) + FIN_C(1) + RESTORE_C 3+1 +
   RESTORE_S 3+1 + NEWCTR 4+1 + E-chain 24 (6 tag/terminator labels + drains
   5+5+4+4). Every exhaustion is a visible pop-returns-none iteration; M4′
   absorbs these as ledger terms, not informal constants.
5. **Next increment: the region walk.** Fuel consumption (T markers, |w|-run,
   B-run), per-region symIdx sources (x₀ bits vs. blank bit vs. tt shape for
   region B), the i=0 special cell (stateVar-start index from stack 2), x₀
   orientation repair (stack 4 reversal at start), T+1 right-padding marker,
   and the global drain-reversal pass (obligation 2's proof home).
-/
