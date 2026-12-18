import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Fintype.Prod
import PvsNP

open Turing StateTransition TM2 Stmt

/-!
# Probe: prelude pattern derivation (M3′c-1, §9.33.B — P1 stage)

§9.33 staging, stage P1: the prelude's arithmetic core. Given the qBlock fuel
run peeled into a reserve of `q` markers (probe-tape-peel's `peelTM`, validated
at q+1 steps), derive the three frozen binary patterns the walk consumes:

    PF  = bin(q+1)   -- b=false const pattern
    PT  = bin(q+2)   -- b=true  const pattern
    STR = bin(q+3)   -- stride, every cell (cellSize = q+3, §9.31.D Route R1)

## Method (§9.33.B steps 3–4, addition-only per G1=D2)

One conversion (buildTM's validated LOOP/ADV/FIN/FLIP chain inlined): consume
the `q` markers, each advancing ACC by +1, so after q advancements ACC = bin(q)
LSB-first exact-width. Then three explicit increment passes — each is one more
+1 through the SAME add chain (push true→S, ADV both-pop loop, FIN carry-out,
FLIP drain back to ACC) — with a **two-pass copy** parking each result:

    park X:  drain ACC → SCR   (reverse; SCR head = MSB)
             drain SCR → X + ACC (dual-push rebuilds BOTH, orientation kept)

The dual-push is emitTM's RESTORE generalized: popping one SCR bit and pushing
it onto the pattern stack AND onto ACC leaves ACC intact for the next increment
and the pattern LSB-first (push does not mutate the register, so both pushes
read the same popped bit). No subtraction anywhere; the only arithmetic is the
validated full-adder subset.

## Why increments rather than three conversions

bin(q+1), bin(q+2), bin(q+3) are consecutive. One conversion O(q·log q) plus
three O(log q) increments beats three independent O(q·log q) conversions, and
keeps the arithmetic inside the addition-only contract (G1=D2). STR is parked
once and maintained across every cell by the cycle's Rs retention (§9.33.C).

## Stack layout (K := Fin 8)

0 = Q   (q false markers, input; consumed by the conversion)
1 = ACC (accumulator, LSB-first; init [false] = bin(0))
2 = S   (increment slot; one `true` pushed per +1, consumed by ADV)
3 = R   (sums scratch for the ADV loop)
4 = PF  (output bin(q+1))
5 = PT  (output bin(q+2))
6 = STR (output bin(q+3))
7 = SCR (parking scratch)

## Labels (Λ := Fin 22)

0 QLOOP      pop Q; none → INC1, some → push true→S, ADV_c
1 ADV_c      unified both-pop ACC+S; both none → FIN_c; else sum→R, carry'
2 FIN_c      carry-out digit → R when set; → FLIP_c
3 FLIP_c     drain R → ACC (double reversal → LSB-first); exhaustion → QLOOP
4 INC1       push true→S, reset carry → ADV_1        (ACC += 1 → bin(q+1))
5 ADV_1 / 6 FIN_1 / 7 FLIP_1   add chain; FLIP_1 exhaustion → PARK_PF_A
8 PARK_PF_A  drain ACC → SCR; exhaustion → PARK_PF_B
9 PARK_PF_B  drain SCR → PF + ACC (dual-push); exhaustion → INC2
10 INC2 / 11 ADV_2 / 12 FIN_2 / 13 FLIP_2   → bin(q+2); FLIP_2 → PARK_PT_A
14 PARK_PT_A / 15 PARK_PT_B   park PT; → INC3
16 INC3 / 17 ADV_3 / 18 FIN_3 / 19 FLIP_3   → bin(q+3); FLIP_3 → PARK_STR_A
20 PARK_STR_A / 21 PARK_STR_B  park STR; exhaustion → halt

Register AddReg = (x?, y?, carry) exactly as buildTM: x? = ACC digit, y? = S
digit, carry. The add chains are byte-for-byte buildTM's with stack indices and
goto targets retargeted — the §9.31 unified both-pop loop is load-bearing (S
exhausts before ACC for value ≥ 2; the tail digits pass through with b := false).

Hand-traced step count is confirmed by the `haltStep` #eval scan BEFORE any
native_decide pin is written (Gate-1 rhythm; cellCycleTM round-1 lesson: trust
the harness over the hand-trace when they disagree).
-/

/-- Full adder at the term level (probe-addition's validated definitions). -/
def faSum (a b c : Bool) : Bool := (a != b) != c

def faCarry (a b c : Bool) : Bool := (a && b) || ((a != b) && c)

/-- buildTM's register: (ACC digit, S digit, carry). -/
abbrev AddReg := Option Bool × Option Bool × Bool

/-- **Prelude pattern-derivation machine.** Q markers → bin(q) → three
increment+park passes → PF = bin(q+1), PT = bin(q+2), STR = bin(q+3). -/
def derivePatternsTM : FinTM2 where
  K := Fin 8
  k₀ := 0
  k₁ := 4
  Γ _ := Bool
  Λ := Fin 22
  main := 0
  σ := AddReg
  initialState := (none, none, false)
  m := fun ph =>
    match ph.val with
    | 0 =>
        -- QLOOP: consume one q marker per +1; exhaustion → INC1
        pop (0 : Fin 8) (fun s h => (h, s.2.1, s.2.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (4 : Fin 22)))
            (push (2 : Fin 8) (fun _ => true)
              (load (fun s => (s.1, s.2.1, false))
                (goto (fun _ => (1 : Fin 22))))))
    | 1 =>
        -- ADV_c: one digit per step; both exhausted → FIN_c
        pop (1 : Fin 8) (fun s h => (h, s.2.1, s.2.2))
          (pop (2 : Fin 8) (fun s h => (s.1, h, s.2.2))
            (branch (fun s => match s.1, s.2.1 with
                | none, none => true
                | _, _ => false)
              (goto (fun _ => (2 : Fin 22)))
              (push (3 : Fin 8)
                  (fun s => match s.1, s.2.1 with
                    | some a, some b => faSum a b s.2.2
                    | some a, none => faSum a false s.2.2
                    | none, some b => faSum false b s.2.2
                    | _, _ => false)
                (load (fun s => match s.1, s.2.1 with
                    | some a, some b => (s.1, s.2.1, faCarry a b s.2.2)
                    | some a, none => (s.1, s.2.1, faCarry a false s.2.2)
                    | none, some b => (s.1, s.2.1, faCarry false b s.2.2)
                    | _, _ => s)
                  (goto (fun _ => (1 : Fin 22)))))))
    | 2 =>
        -- FIN_c: carry-out digit → R when set; goto FLIP_c
        branch (fun s => s.2.2)
          (push (3 : Fin 8) (fun _ => true)
            (goto (fun _ => (3 : Fin 22))))
          (goto (fun _ => (3 : Fin 22)))
    | 3 =>
        -- FLIP_c: drain R → ACC; exhaustion → QLOOP
        pop (3 : Fin 8) (fun s h => (h, s.2.1, s.2.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (0 : Fin 22)))
            (push (1 : Fin 8)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (3 : Fin 22)))))
    | 4 =>
        -- INC1: push true→S, reset carry → ADV_1  (ACC += 1)
        push (2 : Fin 8) (fun _ => true)
          (load (fun s => (s.1, s.2.1, false))
            (goto (fun _ => (5 : Fin 22))))
    | 5 =>
        -- ADV_1
        pop (1 : Fin 8) (fun s h => (h, s.2.1, s.2.2))
          (pop (2 : Fin 8) (fun s h => (s.1, h, s.2.2))
            (branch (fun s => match s.1, s.2.1 with
                | none, none => true
                | _, _ => false)
              (goto (fun _ => (6 : Fin 22)))
              (push (3 : Fin 8)
                  (fun s => match s.1, s.2.1 with
                    | some a, some b => faSum a b s.2.2
                    | some a, none => faSum a false s.2.2
                    | none, some b => faSum false b s.2.2
                    | _, _ => false)
                (load (fun s => match s.1, s.2.1 with
                    | some a, some b => (s.1, s.2.1, faCarry a b s.2.2)
                    | some a, none => (s.1, s.2.1, faCarry a false s.2.2)
                    | none, some b => (s.1, s.2.1, faCarry false b s.2.2)
                    | _, _ => s)
                  (goto (fun _ => (5 : Fin 22)))))))
    | 6 =>
        -- FIN_1
        branch (fun s => s.2.2)
          (push (3 : Fin 8) (fun _ => true)
            (goto (fun _ => (7 : Fin 22))))
          (goto (fun _ => (7 : Fin 22)))
    | 7 =>
        -- FLIP_1: drain R → ACC; exhaustion → PARK_PF_A
        pop (3 : Fin 8) (fun s h => (h, s.2.1, s.2.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (8 : Fin 22)))
            (push (1 : Fin 8)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (7 : Fin 22)))))
    | 8 =>
        -- PARK_PF_A: drain ACC → SCR; exhaustion → PARK_PF_B
        pop (1 : Fin 8) (fun s h => (h, s.2.1, s.2.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (9 : Fin 22)))
            (push (7 : Fin 8)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (8 : Fin 22)))))
    | 9 =>
        -- PARK_PF_B: drain SCR → PF + ACC (dual-push); exhaustion → INC2
        pop (7 : Fin 8) (fun s h => (h, s.2.1, s.2.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (10 : Fin 22)))
            (push (4 : Fin 8)
                (fun s => match s.1 with | some b => b | none => false)
              (push (1 : Fin 8)
                  (fun s => match s.1 with | some b => b | none => false)
                (goto (fun _ => (9 : Fin 22))))))
    | 10 =>
        -- INC2
        push (2 : Fin 8) (fun _ => true)
          (load (fun s => (s.1, s.2.1, false))
            (goto (fun _ => (11 : Fin 22))))
    | 11 =>
        -- ADV_2
        pop (1 : Fin 8) (fun s h => (h, s.2.1, s.2.2))
          (pop (2 : Fin 8) (fun s h => (s.1, h, s.2.2))
            (branch (fun s => match s.1, s.2.1 with
                | none, none => true
                | _, _ => false)
              (goto (fun _ => (12 : Fin 22)))
              (push (3 : Fin 8)
                  (fun s => match s.1, s.2.1 with
                    | some a, some b => faSum a b s.2.2
                    | some a, none => faSum a false s.2.2
                    | none, some b => faSum false b s.2.2
                    | _, _ => false)
                (load (fun s => match s.1, s.2.1 with
                    | some a, some b => (s.1, s.2.1, faCarry a b s.2.2)
                    | some a, none => (s.1, s.2.1, faCarry a false s.2.2)
                    | none, some b => (s.1, s.2.1, faCarry false b s.2.2)
                    | _, _ => s)
                  (goto (fun _ => (11 : Fin 22)))))))
    | 12 =>
        -- FIN_2
        branch (fun s => s.2.2)
          (push (3 : Fin 8) (fun _ => true)
            (goto (fun _ => (13 : Fin 22))))
          (goto (fun _ => (13 : Fin 22)))
    | 13 =>
        -- FLIP_2: drain R → ACC; exhaustion → PARK_PT_A
        pop (3 : Fin 8) (fun s h => (h, s.2.1, s.2.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (14 : Fin 22)))
            (push (1 : Fin 8)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (13 : Fin 22)))))
    | 14 =>
        -- PARK_PT_A: drain ACC → SCR; exhaustion → PARK_PT_B
        pop (1 : Fin 8) (fun s h => (h, s.2.1, s.2.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (15 : Fin 22)))
            (push (7 : Fin 8)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (14 : Fin 22)))))
    | 15 =>
        -- PARK_PT_B: drain SCR → PT + ACC; exhaustion → INC3
        pop (7 : Fin 8) (fun s h => (h, s.2.1, s.2.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (16 : Fin 22)))
            (push (5 : Fin 8)
                (fun s => match s.1 with | some b => b | none => false)
              (push (1 : Fin 8)
                  (fun s => match s.1 with | some b => b | none => false)
                (goto (fun _ => (15 : Fin 22))))))
    | 16 =>
        -- INC3
        push (2 : Fin 8) (fun _ => true)
          (load (fun s => (s.1, s.2.1, false))
            (goto (fun _ => (17 : Fin 22))))
    | 17 =>
        -- ADV_3
        pop (1 : Fin 8) (fun s h => (h, s.2.1, s.2.2))
          (pop (2 : Fin 8) (fun s h => (s.1, h, s.2.2))
            (branch (fun s => match s.1, s.2.1 with
                | none, none => true
                | _, _ => false)
              (goto (fun _ => (18 : Fin 22)))
              (push (3 : Fin 8)
                  (fun s => match s.1, s.2.1 with
                    | some a, some b => faSum a b s.2.2
                    | some a, none => faSum a false s.2.2
                    | none, some b => faSum false b s.2.2
                    | _, _ => false)
                (load (fun s => match s.1, s.2.1 with
                    | some a, some b => (s.1, s.2.1, faCarry a b s.2.2)
                    | some a, none => (s.1, s.2.1, faCarry a false s.2.2)
                    | none, some b => (s.1, s.2.1, faCarry false b s.2.2)
                    | _, _ => s)
                  (goto (fun _ => (17 : Fin 22)))))))
    | 18 =>
        -- FIN_3
        branch (fun s => s.2.2)
          (push (3 : Fin 8) (fun _ => true)
            (goto (fun _ => (19 : Fin 22))))
          (goto (fun _ => (19 : Fin 22)))
    | 19 =>
        -- FLIP_3: drain R → ACC; exhaustion → PARK_STR_A
        pop (3 : Fin 8) (fun s h => (h, s.2.1, s.2.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (20 : Fin 22)))
            (push (1 : Fin 8)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (19 : Fin 22)))))
    | 20 =>
        -- PARK_STR_A: drain ACC → SCR; exhaustion → PARK_STR_B
        pop (1 : Fin 8) (fun s h => (h, s.2.1, s.2.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (21 : Fin 22)))
            (push (7 : Fin 8)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (20 : Fin 22)))))
    | 21 =>
        -- PARK_STR_B: drain SCR → STR + ACC; exhaustion → halt
        pop (7 : Fin 8) (fun s h => (h, s.2.1, s.2.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            halt
            (push (6 : Fin 8)
                (fun s => match s.1 with | some b => b | none => false)
              (push (1 : Fin 8)
                  (fun s => match s.1 with | some b => b | none => false)
                (goto (fun _ => (21 : Fin 22))))))
    | _ => halt

/-- derivePatternsTM stack layout helper. -/
def dpStk (q acc s r pf pt str scr : List Bool) : Fin 8 → List Bool :=
  fun k => if k = 0 then q else if k = 1 then acc else if k = 2 then s
    else if k = 3 then r else if k = 4 then pf else if k = 5 then pt
    else if k = 6 then str else scr

/-- Ascribed projections (probe-multiplication lesson: structure-field
projections do not unfold during TC synthesis). -/
def pfAt (c : derivePatternsTM.Cfg) : List Bool := c.stk (4 : Fin 8)
def ptAt (c : derivePatternsTM.Cfg) : List Bool := c.stk (5 : Fin 8)
def strAt (c : derivePatternsTM.Cfg) : List Bool := c.stk (6 : Fin 8)
def accAt (c : derivePatternsTM.Cfg) : List Bool := c.stk (1 : Fin 8)
def labelAt (c : derivePatternsTM.Cfg) : Option (Fin 22) := c.l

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

-- q = 5: Q = [f,f,f,f,f]. bin(5)=101₂ → ACC [t,f,t]; PF=bin(6)=[f,t,t],
-- PT=bin(7)=[t,t,t], STR=bin(8)=[f,f,f,t] (width extension 7→8 exercises carry).
#eval haltStep derivePatternsTM 500
  ⟨some (0 : Fin 22), (none, none, false),
    dpStk [false, false, false, false, false] [false] [] [] [] [] [] []⟩

-- q = 1 edge: Q=[f]. bin(1)=[t]; PF=bin(2)=[f,f], PT=bin(3)=[t,t], STR=bin(4)=[f,f,f,t].
#eval haltStep derivePatternsTM 500
  ⟨some (0 : Fin 22), (none, none, false),
    dpStk [false] [false] [] [] [] [] [] []⟩

-- q = 3: Q=[f,f,f]. bin(3)=[t,t]; PF=bin(4)=[f,f,f,t], PT=bin(5)=[t,f,t], STR=bin(6)=[f,t,t].
#eval haltStep derivePatternsTM 500
  ⟨some (0 : Fin 22), (none, none, false),
    dpStk [false, false, false] [false] [] [] [] [] [] []⟩
-- ================= native_decide pins =================

/-- **DP5: q = 5.** Q = [f×5] → bin(5) = [t,f,t]; three increment+park passes
produce PF = bin(6) = [f,t,t], PT = bin(7) = [t,t,t], STR = bin(8) =
[f,f,f,t] (width extension 7→8 via the FIN carry-out digit). ACC is restored
to bin(8) by the last dual-push park. haltStep: 98. -/
def cfgDP5 : derivePatternsTM.Cfg :=
  ⟨some (0 : Fin 22), (none, none, false),
    dpStk [false, false, false, false, false] [false] [] [] [] [] [] []⟩

theorem dp5_pf :
    Option.map pfAt ((flip bind derivePatternsTM.step)^[98] cfgDP5) =
      some [false, true, true] := by
  native_decide

theorem dp5_pt :
    Option.map ptAt ((flip bind derivePatternsTM.step)^[98] cfgDP5) =
      some [true, true, true] := by
  native_decide

theorem dp5_str :
    Option.map strAt ((flip bind derivePatternsTM.step)^[98] cfgDP5) =
      some [false, false, false, true] := by
  native_decide

theorem dp5_acc_restored :
    Option.map accAt ((flip bind derivePatternsTM.step)^[98] cfgDP5) =
      some [false, false, false, true] := by
  native_decide

theorem dp5_halted :
    Option.map labelAt ((flip bind derivePatternsTM.step)^[98] cfgDP5) =
      some none := by
  native_decide

/-- **DP1: q = 1 edge.** bin(1) = [t]; PF = bin(2) = [f,t], PT = bin(3) =
[t,t], STR = bin(4) = [f,f,t] (width extension 3→4). haltStep: 51. -/
def cfgDP1 : derivePatternsTM.Cfg :=
  ⟨some (0 : Fin 22), (none, none, false),
    dpStk [false] [false] [] [] [] [] [] []⟩

theorem dp1_pf :
    Option.map pfAt ((flip bind derivePatternsTM.step)^[51] cfgDP1) =
      some [false, true] := by
  native_decide

theorem dp1_pt :
    Option.map ptAt ((flip bind derivePatternsTM.step)^[51] cfgDP1) =
      some [true, true] := by
  native_decide

theorem dp1_str :
    Option.map strAt ((flip bind derivePatternsTM.step)^[51] cfgDP1) =
      some [false, false, true] := by
  native_decide

/-- **DP3: q = 3.** bin(3) = [t,t]; PF = bin(4) = [f,f,t], PT = bin(5) =
[t,f,t], STR = bin(6) = [f,t,t]. haltStep: 75. -/
def cfgDP3 : derivePatternsTM.Cfg :=
  ⟨some (0 : Fin 22), (none, none, false),
    dpStk [false, false, false] [false] [] [] [] [] [] []⟩

theorem dp3_pf :
    Option.map pfAt ((flip bind derivePatternsTM.step)^[75] cfgDP3) =
      some [false, false, true] := by
  native_decide

theorem dp3_pt :
    Option.map ptAt ((flip bind derivePatternsTM.step)^[75] cfgDP3) =
      some [true, false, true] := by
  native_decide

theorem dp3_str :
    Option.map strAt ((flip bind derivePatternsTM.step)^[75] cfgDP3) =
      some [false, true, true] := by
  native_decide

-- ================= P1 part 2: orientation repair + TMARK duplication =================

/-!
## Orientation repair (§9.33.B step 5 — D2's "stack 4 reversal at x₀ start")

setupTM S1′ retains w reversed on its reserve stack (push prepends). The walk
consumes w forward (RFWD head = w₀), so the prelude reverses it back with a
single drain: pop WREV → push RFWD. Draining a reversed list and pushing
re-reverses it, so RFWD = reverse(WREV) = reverse(reverse(w)) = w. This is the
first of D2's two explicit linear reversal passes; the second (the global output
reversal) is P5's. No terminator: WREV is a bare bit run, drained until empty.

## TMARK duplication (§9.33.B step 6 — region R's T+1 fuel)

Region L consumes TMARK (T markers); region R needs T+1. The prelude copies
TMARK → TMARK2 with the two-pass copy (drain TMARK→SCR, then SCR dual-pushes
TMARK2 AND TMARK), preserving TMARK for region L. At the B→R boundary the walk
pushes one machine marker onto TMARK2 (§9.33.F.4, G3 layout arithmetic). Both
passes are recombination of validated idioms: repair = buildTM's FLIP drain;
dup = derivePatternsTM's park (dual-push), which DP5/DP1/DP3 already pinned.
-/

/-- **Orientation-repair machine.** Stack 0 = WREV (reversed w, input), stack
1 = RFWD (forward w, output). One label: drain WREV → RFWD until empty. -/
def repairTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 1
  Γ _ := Bool
  Λ := Fin 1
  main := 0
  σ := Option Bool
  initialState := none
  m := fun _ =>
    pop (0 : Fin 2) (fun _ h => h)
      (branch (fun v => match v with | none => true | some _ => false)
        halt
        (push (1 : Fin 2) (fun v => match v with | some b => b | none => false)
          (goto (fun _ => (0 : Fin 1)))))

def rStk (wrev rfwd : List Bool) : Fin 2 → List Bool :=
  fun k => if k = 0 then wrev else rfwd

def rfwdAt (c : repairTM.Cfg) : List Bool := c.stk (1 : Fin 2)

/-- **RP: orientation repair.** WREV = reverse([f,t,t]) = [t,t,f] → RFWD =
[f,t,t] = w. A no-op transfer would leave RFWD = [t,t,f]; the pin distinguishes
the reversal. Steps: 3 pushes + 1 exhaustion = 4. -/
def cfgRP : repairTM.Cfg := ⟨some (0 : Fin 1), none, rStk [true, true, false] []⟩

theorem rp_forward :
    Option.map rfwdAt ((flip bind repairTM.step)^[4] cfgRP) =
      some [false, true, true] := by
  native_decide

/-- **RP0: |w| = 0 edge.** Empty WREV → empty RFWD, halts immediately (1 step). -/
def cfgRP0 : repairTM.Cfg := ⟨some (0 : Fin 1), none, rStk [] []⟩

theorem rp0_empty :
    Option.map rfwdAt ((flip bind repairTM.step)^[1] cfgRP0) = some [] := by
  native_decide

/-- **Duplication machine.** Stack 0 = TMARK (input, preserved), stack 1 =
TMARK2 (copy), stack 2 = SCR. Two labels: DUP_A drains TMARK→SCR; DUP_B drains
SCR→TMARK2+TMARK (dual-push). -/
def dupTM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 1
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool
  initialState := none
  m := fun ph =>
    match ph.val with
    | 0 =>
        -- DUP_A: drain TMARK → SCR; exhaustion → DUP_B
        pop (0 : Fin 3) (fun _ h => h)
          (branch (fun v => match v with | none => true | some _ => false)
            (goto (fun _ => (1 : Fin 2)))
            (push (2 : Fin 3) (fun v => match v with | some b => b | none => false)
              (goto (fun _ => (0 : Fin 2)))))
    | 1 =>
        -- DUP_B: drain SCR → TMARK2 + TMARK; exhaustion → halt
        pop (2 : Fin 3) (fun _ h => h)
          (branch (fun v => match v with | none => true | some _ => false)
            halt
            (push (1 : Fin 3) (fun v => match v with | some b => b | none => false)
              (push (0 : Fin 3) (fun v => match v with | some b => b | none => false)
                (goto (fun _ => (1 : Fin 2))))))
    | _ => halt

def dStk (tmark tmark2 scr : List Bool) : Fin 3 → List Bool :=
  fun k => if k = 0 then tmark else if k = 1 then tmark2 else scr

def tmark2At (c : dupTM.Cfg) : List Bool := c.stk (1 : Fin 3)
def tmarkAt (c : dupTM.Cfg) : List Bool := c.stk (0 : Fin 3)

/-- **DU: TMARK duplication.** TMARK = [f,f,f] (T=3) → TMARK2 = [f,f,f], TMARK
preserved. Steps: DUP_A 3+1, DUP_B 3+1 = 8. -/
def cfgDU : dupTM.Cfg := ⟨some (0 : Fin 2), none, dStk [false, false, false] [] []⟩

theorem du_copy :
    Option.map tmark2At ((flip bind dupTM.step)^[8] cfgDU) =
      some [false, false, false] := by
  native_decide

theorem du_preserved :
    Option.map tmarkAt ((flip bind dupTM.step)^[8] cfgDU) =
      some [false, false, false] := by
  native_decide

/-- **DU0: T = 0 edge.** Empty TMARK → empty TMARK2, TMARK preserved (empty). -/
def cfgDU0 : dupTM.Cfg := ⟨some (0 : Fin 2), none, dStk [] [] []⟩

theorem du0_empty :
    Option.map tmark2At ((flip bind dupTM.step)^[2] cfgDU0) = some [] := by
  native_decide
