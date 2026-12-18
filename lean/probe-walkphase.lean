import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Fintype.Prod
import PvsNP
import StreamModel

open Turing StateTransition TM2 Stmt

/-!
# Probe: WalkPhase assembly — pass 1 prelude (M3′c-1, §9.35)

P7 assembles the region walk per §9.34.F's staging; **pass 1 lands the prelude**
(peels + conversion/parking + repair + dup + PSV derivation), frontier halt at
PSV LOOP exhaustion (pass 2 retargets it to L-BRANCH).

## Correction #5 (§9.35.A) — repair slot swap

§9.34.A's "repairTM converts in place @4" is mechanically impossible: P1's
repairTM is a drain-reverse (pop → push per bit), which requires source ≠
target. Resolution at zero K cost: entry-empty **@6** hosts RFWD post-repair;
dupTM retargets TMARK2 to the freed **@4**. Liveness verified across the full
span (§9.35.A); D-A/D-C untouched — K stays Fin 27.

## Seeding (P1/P3 harness contracts)

Both conversion machines were probe-validated with their accumulator
preloaded `[false]` ("init [false]", §9.33.B). WalkPhase enters with working
slots empty, so the machine seeds them itself via transparent pushes (+0
steps): **PEEL_BLANK's exit chain seeds ACC@9 := [false]** before QLOOP;
**DUP_B's exhaustion arm seeds P_acc@15 := [false]** before PSV CP_A. The
first increment consumes the seed digit (no residue — re-traced: q=1 → bin(1)
exact width).

## Pass 2 (+L): correction #7 — Ctr seeding gap

P2's probe mirror preloaded ctr=bin(q+3)=STR; the walk spec never says where
WalkPhase gets it (census 16–25 empty at entry; NEWCTR rebuilds only covers
cells ≥1). Fix: **CTR_SEED** (labels 159–160, slack allocation — 36–60 fully
committed), dupTM idiom verbatim: SEED_A drains STR@14→SCR@11 (reverse),
SEED_B drains SCR@11→dual-push(Ctr@17, STR@14) (reverse-of-reverse = original
order into both; STR preserved for region A). Placed between L-MAT cluster
exit and L-DRIVER: PF_B/PT_B exhaustion → SEED_A(159); SEED_B exhaustion →
**load carry-reset c4/c5 := false** + goto L-DRIVER(59) — reproduces P2's
entry σ contract for cell 0 (PSV residue would otherwise poison the first
COMPUTE; D-E pattern: rides the exhaustion chain, zero new labels).

## Correction #6 (§9.35, found by pass-1 boundary scan)

PARK_STR_B's copy-park idiom **restores** ACC (validated P1 behavior), leaving
the dead residue bin(q+3)@9 after conversion. That residue collides with
dup-SCR@9 (observed: TMARK2/TMARK polluted to 5 bits), PSV-S@9, and region-A
lenSV@9 (§9.35.B). Fix: explicit **ACC_DRAIN (label 25)** discards the residue
between conversion and repair — STR@14 holds the copy, so nothing downstream
needs it. Prelude bases shift +1: repair 26, dup 27–28, PSV 29–35.

## σ unification (§9.35.C)

AddReg/Option Bool bodies converted mechanically to CCReg = (c1,c2,c3,c4,c5)
with embedding x?↦c1, y?↦c2, carry↦c4: set-x?/set-y? constructions and
`(fun s h => (h, s.2))` pop continuations pass through type-correct as-is;
carry reads translate to `s.2.2.2.1`; carry-reset/update builds nest to
preserve c3/c5. Converter residual report: every remaining `s.2.2` is a
verified passthrough construction (conversion ×19, PSV ×4).

## Instance and ledger

q=3, |w|=2 (w=[t,f] → WREV@4=[f,t]), s=2, T=2, B=2; blank tested at both
values (the prelude is blank-independent except the BLANK@26 park). Ledger
prediction **123** steps: peels 6 + conversion 75 (P1 q=3 pin — matched
exactly by boundary scan) + ACC_DRAIN 4 + repair 3 (|w|+1) + dup 6 (2T+2) +
PSV 29 (P3 s=2 pin — matched exactly). **Scan-authoritative** (gate-1
rhythm): scans and dumps first, pins after verification. Boundary-scan
findings: conversion = exactly 75, PSV = exactly 29, repair = 3; P_sv =
bin(3) = [t,t] LSB-first (3 = 11b).

## Labels (Λ := Fin 168; pass-1 usage 0–34)

0–2   peels (P6 verbatim; PEEL_BLANK exit + ACC seed)
3–24  conversion/parking (P1 derivePatternsTM 0–21 + 3)
25    ACC_DRAIN (correction #6: discard dead residue bin(q+3)@9)
26    repair (P1 repairTM; WREV@4 → RFWD@6)
27–28 dup (P1 dupTM 0–1 + 27; TMARK@5 → TMARK2@4, TMARK restored for L fuel)
29–35 PSV derivation (P3 derivePSVTM 0–6 + 29; P_sv = bin(s+1) @15)
36+   reserved: L-MAT/L-core/A/B/R-MAT/R (passes 2–5, §9.35.D shifted +1)
-/

/-- CCReg: unified walk register (§9.34.A). AddReg embedding: x? ↦ c1, y? ↦ c2, carry ↦ c4; c3/c5 unused until the cycle's FUSED. -/
abbrev CCReg := Option Bool × Option Bool × Option Bool × Bool × Bool

def faSum (a b c : Bool) : Bool := (a != b) != c
def faCarry (a b c : Bool) : Bool := (a && b) || ((a != b) && c)
/-- FUSED termination test (P2 verbatim): all three operand pops returned none. -/
def allNone (s : CCReg) : Bool :=
  match s.1, s.2.1, s.2.2.1 with
  | none, none, none => true
  | _, _, _ => false

/-- Sum digit with Option defaulting to false (P2 verbatim; unified-loop pass-through). -/
def faSumO (a o : Option Bool) (cin : Bool) : Bool :=
  match a, o with
  | some x, some y => faSum x y cin
  | some x, none => faSum x false cin
  | none, some y => faSum false y cin
  | none, none => false

/-- Carry-out with Option defaulting to false (P2 verbatim); both-none leaves carry unchanged. -/
def faCarryO (a o : Option Bool) (cin : Bool) : Bool :=
  match a, o with
  | some x, some y => faCarry x y cin
  | some x, none => faCarry x false cin
  | none, some y => faCarry false y cin
  | none, none => cin
def walkPhaseTM : FinTM2 where
  K := Fin 27
  k₀ := 0
  k₁ := 16
  Γ _ := Bool
  Λ := Fin 168
  main := 0
  σ := CCReg
  initialState := (none, none, none, false, false)
  m := fun ph =>
    match ph.val with
    -- ===== peels (P6 labels 0-2; stacks already census-indexed) =====
    | 0 =>
        -- PEEL_Q: pop TAPE bits → push false markers@Q; terminator [t] → 1.
        -- setupTM S0 idiom verbatim (production-validated unary peel).
        pop (0 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | some b => b)
            (goto (fun _ => (1 : Fin 168)))
            (push (8 : Fin 27) (fun _ => false)
              (goto (fun _ => (0 : Fin 168)))))
    | 1 =>
        -- PEEL_DELIM: pop blankBlock delimiter; must be true → 2; malformed → halt.
        pop (0 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | some true => true | _ => false)
            (goto (fun _ => (2 : Fin 168)))
            halt)
    | 2 =>
        -- PEEL_BLANK: pop blank bit → BLANK@26 (dedicated slot, §9.34 D-C).
        pop (0 : Fin 27) (fun s h => (h, s.2))
          (push (26 : Fin 27)
              (fun s => match s.1 with | some b => b | none => false)
            (push (9 : Fin 27) (fun _ => false)
              (goto (fun _ => (3 : Fin 168)))))
    -- ===== conversion/parking (P1 derivePatternsTM 0-21 -> 3-24) =====
    | 3 =>
        -- QLOOP: consume one q marker per +1; exhaustion → INC1
        pop (8 : Fin 27) (fun s h => (h, s.2.1, s.2.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (7 : Fin 168)))
            (push (11 : Fin 27) (fun _ => true)
              (load (fun s => (s.1, (s.2.1, (s.2.2.1, (false, s.2.2.2.2)))))
                (goto (fun _ => (4 : Fin 168))))))
    | 4 =>
        -- ADV_c: one digit per step; both exhausted → FIN_c
        pop (9 : Fin 27) (fun s h => (h, s.2.1, s.2.2))
          (pop (11 : Fin 27) (fun s h => (s.1, h, s.2.2))
            (branch (fun s => match s.1, s.2.1 with
                | none, none => true
                | _, _ => false)
              (goto (fun _ => (5 : Fin 168)))
              (push (10 : Fin 27)
                  (fun s => match s.1, s.2.1 with
                    | some a, some b => faSum a b s.2.2.2.1
                    | some a, none => faSum a false s.2.2.2.1
                    | none, some b => faSum false b s.2.2.2.1
                    | _, _ => false)
                (load (fun s => match s.1, s.2.1 with
                    | some a, some b => (s.1, (s.2.1, (s.2.2.1, (faCarry a b s.2.2.2.1, s.2.2.2.2))))
                    | some a, none => (s.1, (s.2.1, (s.2.2.1, (faCarry a false s.2.2.2.1, s.2.2.2.2))))
                    | none, some b => (s.1, (s.2.1, (s.2.2.1, (faCarry false b s.2.2.2.1, s.2.2.2.2))))
                    | _, _ => s)
                  (goto (fun _ => (4 : Fin 168)))))))
    | 5 =>
        -- FIN_c: carry-out digit → R when set; goto FLIP_c
        branch (fun s => s.2.2.2.1)
          (push (10 : Fin 27) (fun _ => true)
            (goto (fun _ => (6 : Fin 168))))
          (goto (fun _ => (6 : Fin 168)))
    | 6 =>
        -- FLIP_c: drain R → ACC; exhaustion → QLOOP
        pop (10 : Fin 27) (fun s h => (h, s.2.1, s.2.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (3 : Fin 168)))
            (push (9 : Fin 27)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (6 : Fin 168)))))
    | 7 =>
        -- INC1: push true→S, reset carry → ADV_1  (ACC += 1)
        push (11 : Fin 27) (fun _ => true)
          (load (fun s => (s.1, (s.2.1, (s.2.2.1, (false, s.2.2.2.2)))))
            (goto (fun _ => (8 : Fin 168))))
    | 8 =>
        -- ADV_1
        pop (9 : Fin 27) (fun s h => (h, s.2.1, s.2.2))
          (pop (11 : Fin 27) (fun s h => (s.1, h, s.2.2))
            (branch (fun s => match s.1, s.2.1 with
                | none, none => true
                | _, _ => false)
              (goto (fun _ => (9 : Fin 168)))
              (push (10 : Fin 27)
                  (fun s => match s.1, s.2.1 with
                    | some a, some b => faSum a b s.2.2.2.1
                    | some a, none => faSum a false s.2.2.2.1
                    | none, some b => faSum false b s.2.2.2.1
                    | _, _ => false)
                (load (fun s => match s.1, s.2.1 with
                    | some a, some b => (s.1, (s.2.1, (s.2.2.1, (faCarry a b s.2.2.2.1, s.2.2.2.2))))
                    | some a, none => (s.1, (s.2.1, (s.2.2.1, (faCarry a false s.2.2.2.1, s.2.2.2.2))))
                    | none, some b => (s.1, (s.2.1, (s.2.2.1, (faCarry false b s.2.2.2.1, s.2.2.2.2))))
                    | _, _ => s)
                  (goto (fun _ => (8 : Fin 168)))))))
    | 9 =>
        -- FIN_1
        branch (fun s => s.2.2.2.1)
          (push (10 : Fin 27) (fun _ => true)
            (goto (fun _ => (10 : Fin 168))))
          (goto (fun _ => (10 : Fin 168)))
    | 10 =>
        -- FLIP_1: drain R → ACC; exhaustion → PARK_PF_A
        pop (10 : Fin 27) (fun s h => (h, s.2.1, s.2.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (11 : Fin 168)))
            (push (9 : Fin 27)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (10 : Fin 168)))))
    | 11 =>
        -- PARK_PF_A: drain ACC → SCR; exhaustion → PARK_PF_B
        pop (9 : Fin 27) (fun s h => (h, s.2.1, s.2.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (12 : Fin 168)))
            (push (10 : Fin 27)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (11 : Fin 168)))))
    | 12 =>
        -- PARK_PF_B: drain SCR → PF + ACC (dual-push); exhaustion → INC2
        pop (10 : Fin 27) (fun s h => (h, s.2.1, s.2.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (13 : Fin 168)))
            (push (12 : Fin 27)
                (fun s => match s.1 with | some b => b | none => false)
              (push (9 : Fin 27)
                  (fun s => match s.1 with | some b => b | none => false)
                (goto (fun _ => (12 : Fin 168))))))
    | 13 =>
        -- INC2
        push (11 : Fin 27) (fun _ => true)
          (load (fun s => (s.1, (s.2.1, (s.2.2.1, (false, s.2.2.2.2)))))
            (goto (fun _ => (14 : Fin 168))))
    | 14 =>
        -- ADV_2
        pop (9 : Fin 27) (fun s h => (h, s.2.1, s.2.2))
          (pop (11 : Fin 27) (fun s h => (s.1, h, s.2.2))
            (branch (fun s => match s.1, s.2.1 with
                | none, none => true
                | _, _ => false)
              (goto (fun _ => (15 : Fin 168)))
              (push (10 : Fin 27)
                  (fun s => match s.1, s.2.1 with
                    | some a, some b => faSum a b s.2.2.2.1
                    | some a, none => faSum a false s.2.2.2.1
                    | none, some b => faSum false b s.2.2.2.1
                    | _, _ => false)
                (load (fun s => match s.1, s.2.1 with
                    | some a, some b => (s.1, (s.2.1, (s.2.2.1, (faCarry a b s.2.2.2.1, s.2.2.2.2))))
                    | some a, none => (s.1, (s.2.1, (s.2.2.1, (faCarry a false s.2.2.2.1, s.2.2.2.2))))
                    | none, some b => (s.1, (s.2.1, (s.2.2.1, (faCarry false b s.2.2.2.1, s.2.2.2.2))))
                    | _, _ => s)
                  (goto (fun _ => (14 : Fin 168)))))))
    | 15 =>
        -- FIN_2
        branch (fun s => s.2.2.2.1)
          (push (10 : Fin 27) (fun _ => true)
            (goto (fun _ => (16 : Fin 168))))
          (goto (fun _ => (16 : Fin 168)))
    | 16 =>
        -- FLIP_2: drain R → ACC; exhaustion → PARK_PT_A
        pop (10 : Fin 27) (fun s h => (h, s.2.1, s.2.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (17 : Fin 168)))
            (push (9 : Fin 27)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (16 : Fin 168)))))
    | 17 =>
        -- PARK_PT_A: drain ACC → SCR; exhaustion → PARK_PT_B
        pop (9 : Fin 27) (fun s h => (h, s.2.1, s.2.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (18 : Fin 168)))
            (push (10 : Fin 27)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (17 : Fin 168)))))
    | 18 =>
        -- PARK_PT_B: drain SCR → PT + ACC; exhaustion → INC3
        pop (10 : Fin 27) (fun s h => (h, s.2.1, s.2.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (19 : Fin 168)))
            (push (13 : Fin 27)
                (fun s => match s.1 with | some b => b | none => false)
              (push (9 : Fin 27)
                  (fun s => match s.1 with | some b => b | none => false)
                (goto (fun _ => (18 : Fin 168))))))
    | 19 =>
        -- INC3
        push (11 : Fin 27) (fun _ => true)
          (load (fun s => (s.1, (s.2.1, (s.2.2.1, (false, s.2.2.2.2)))))
            (goto (fun _ => (20 : Fin 168))))
    | 20 =>
        -- ADV_3
        pop (9 : Fin 27) (fun s h => (h, s.2.1, s.2.2))
          (pop (11 : Fin 27) (fun s h => (s.1, h, s.2.2))
            (branch (fun s => match s.1, s.2.1 with
                | none, none => true
                | _, _ => false)
              (goto (fun _ => (21 : Fin 168)))
              (push (10 : Fin 27)
                  (fun s => match s.1, s.2.1 with
                    | some a, some b => faSum a b s.2.2.2.1
                    | some a, none => faSum a false s.2.2.2.1
                    | none, some b => faSum false b s.2.2.2.1
                    | _, _ => false)
                (load (fun s => match s.1, s.2.1 with
                    | some a, some b => (s.1, (s.2.1, (s.2.2.1, (faCarry a b s.2.2.2.1, s.2.2.2.2))))
                    | some a, none => (s.1, (s.2.1, (s.2.2.1, (faCarry a false s.2.2.2.1, s.2.2.2.2))))
                    | none, some b => (s.1, (s.2.1, (s.2.2.1, (faCarry false b s.2.2.2.1, s.2.2.2.2))))
                    | _, _ => s)
                  (goto (fun _ => (20 : Fin 168)))))))
    | 21 =>
        -- FIN_3
        branch (fun s => s.2.2.2.1)
          (push (10 : Fin 27) (fun _ => true)
            (goto (fun _ => (22 : Fin 168))))
          (goto (fun _ => (22 : Fin 168)))
    | 22 =>
        -- FLIP_3: drain R → ACC; exhaustion → PARK_STR_A
        pop (10 : Fin 27) (fun s h => (h, s.2.1, s.2.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (23 : Fin 168)))
            (push (9 : Fin 27)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (22 : Fin 168)))))
    | 23 =>
        -- PARK_STR_A: drain ACC → SCR; exhaustion → PARK_STR_B
        pop (9 : Fin 27) (fun s h => (h, s.2.1, s.2.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (24 : Fin 168)))
            (push (10 : Fin 27)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (23 : Fin 168)))))
    | 24 =>
        -- PARK_STR_B: drain SCR → STR + ACC; exhaustion → halt
        pop (10 : Fin 27) (fun s h => (h, s.2.1, s.2.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (25 : Fin 168)))
            (push (14 : Fin 27)
                (fun s => match s.1 with | some b => b | none => false)
              (push (9 : Fin 27)
                  (fun s => match s.1 with | some b => b | none => false)
                (goto (fun _ => (24 : Fin 168))))))
    -- ===== ACC drain (correction #6: dead residue bin(q+3)@9 after PARK_STR_B restore) =====
    | 25 =>
            -- ACC_DRAIN: discard the dead conversion residue in @9. PARK_STR_B's
            -- copy-park idiom RESTORES ACC (validated P1 behavior), leaving
            -- bin(q+3)@9; STR@14 holds the copy, so the residue is dead — but it
            -- collides with dup-SCR@9, PSV-S@9, and region-A lenSV@9 downstream.
            -- Exhaustion -> repair(26). +4 steps for |residue|=3.
            pop (9 : Fin 27) (fun s h => (h, s.2))
              (branch (fun s => match s.1 with | none => true | some _ => false)
                (goto (fun _ => (26 : Fin 168)))
                (goto (fun _ => (25 : Fin 168))))
    -- ===== repair (P1 repairTM -> 26; WREV@4 -> RFWD@6, correction #5) =====
    | 26 =>
            pop (4 : Fin 27) (fun s h => (h, s.2))
                  (branch (fun s => match s.1 with | none => true | some _ => false)
                    (goto (fun _ => (27 : Fin 168)))
                    (push (6 : Fin 27) (fun s => match s.1 with | some b => b | none => false)
                      (goto (fun _ => (26 : Fin 168)))))
    -- ===== dup (P1 dupTM 0-1 -> 26-27; TMARK@5 -> TMARK2@4, correction #5) =====
    | 27 =>
        -- DUP_A: drain TMARK → SCR; exhaustion → DUP_B
        pop (5 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | some _ => false)
            (goto (fun _ => (28 : Fin 168)))
            (push (9 : Fin 27) (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (27 : Fin 168)))))
    | 28 =>
        -- DUP_B: drain SCR → TMARK2 + TMARK; exhaustion → halt
        pop (9 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | some _ => false)
            (push (15 : Fin 27) (fun _ => false)
              (goto (fun _ => (29 : Fin 168))))
            (push (4 : Fin 27) (fun s => match s.1 with | some b => b | none => false)
              (push (5 : Fin 27) (fun s => match s.1 with | some b => b | none => false)
                (goto (fun _ => (28 : Fin 168))))))
    -- ===== PSV derivation (P3 derivePSVTM 0-6 -> 29-35; P_sv=bin(s+1)@15) =====
    | 29 =>
        -- CP_A: drain START → TMP (pass 1 of the preserving copy); exhaustion → CP_B
        pop (2 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (30 : Fin 168)))
            (push (11 : Fin 27)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (29 : Fin 168)))))
    | 30 =>
        -- CP_B: drain TMP → START + FUEL (dual-push; START restored exactly,
        -- FUEL fed); exhaustion → PUSH_ONE
        pop (11 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (31 : Fin 168)))
            (push (2 : Fin 27)
                (fun s => match s.1 with | some b => b | none => false)
              (push (8 : Fin 27)
                  (fun s => match s.1 with | some b => b | none => false)
                (goto (fun _ => (30 : Fin 168))))))
    | 31 =>
        -- PUSH_ONE: machine marker → FUEL (s+1 markers total); goto LOOP
        push (8 : Fin 27) (fun _ => true)
          (goto (fun _ => (32 : Fin 168)))
    | 32 =>
        -- LOOP: consume one fuel marker per increment; exhaustion → halt
        pop (8 : Fin 27) (fun s h => (h, s.2.1, s.2.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (36 : Fin 168)))
            (push (9 : Fin 27) (fun _ => true)
              (load (fun s => (s.1, (s.2.1, (s.2.2.1, (false, s.2.2.2.2)))))
                (goto (fun _ => (33 : Fin 168))))))
    | 33 =>
        -- ADV: one digit per step; both exhausted → FIN
        pop (15 : Fin 27) (fun s h => (h, s.2.1, s.2.2))
          (pop (9 : Fin 27) (fun s h => (s.1, h, s.2.2))
            (branch (fun s => match s.1, s.2.1 with
                | none, none => true
                | _, _ => false)
              (goto (fun _ => (34 : Fin 168)))
              (push (10 : Fin 27)
                  (fun s => match s.1, s.2.1 with
                    | some a, some b => faSum a b s.2.2.2.1
                    | some a, none => faSum a false s.2.2.2.1
                    | none, some b => faSum false b s.2.2.2.1
                    | none, none => false)
                (load (fun s => match s.1, s.2.1 with
                    | some a, some b => (s.1, (s.2.1, (s.2.2.1, (faCarry a b s.2.2.2.1, s.2.2.2.2))))
                    | some a, none => (s.1, (s.2.1, (s.2.2.1, (faCarry a false s.2.2.2.1, s.2.2.2.2))))
                    | none, some b => (s.1, (s.2.1, (s.2.2.1, (faCarry false b s.2.2.2.1, s.2.2.2.2))))
                    | none, none => s)
                  (goto (fun _ => (33 : Fin 168)))))))
    | 34 =>
        -- FIN: carry-out digit → R when set; goto FLIP
        branch (fun s => s.2.2.2.1)
          (push (10 : Fin 27) (fun _ => true)
            (goto (fun _ => (35 : Fin 168))))
          (goto (fun _ => (35 : Fin 168)))
    | 35 =>
        -- FLIP: drain R → P_acc (double-reversal restores LSB-first); exhaustion → LOOP
        pop (10 : Fin 27) (fun s h => (h, s.2.1, s.2.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (32 : Fin 168)))
            (push (15 : Fin 27)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (35 : Fin 168)))))
    -- ===== L selection MAT (P6 labels 3-7 -> 36-40; correction #7 retargets) =====
    | 36 =>
        -- MAT_L_BRANCH: read BLANK via pop/push-back (SKEL_G idiom — the bit
        -- survives for R-MAT's re-read); dispatch on value.
        pop (26 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            halt
            (push (26 : Fin 27)
                (fun s => match s.1 with | some b => b | none => false)
              (branch (fun s => match s.1 with | some b => b | none => false)
                (goto (fun _ => (39 : Fin 168)))
                (goto (fun _ => (37 : Fin 168))))))
    | 37 =>
        -- MAT_PF_A: drain PF@12 → SCR@11; exhaustion → MAT_PF_B.
        pop (12 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (38 : Fin 168)))
            (push (11 : Fin 27)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (37 : Fin 168)))))
    | 38 =>
        -- MAT_PF_B: drain SCR@11 → CONST@16 + PF@12 (dual-push, PF preserved);
        -- exhaustion → CONST_DRAIN.
        pop (11 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (159 : Fin 168)))
            (push (16 : Fin 27)
                (fun s => match s.1 with | some b => b | none => false)
              (push (12 : Fin 27)
                  (fun s => match s.1 with | some b => b | none => false)
                (goto (fun _ => (38 : Fin 168))))))
    | 39 =>
        -- MAT_PT_A: drain PT@13 → SCR@11; exhaustion → MAT_PT_B.
        pop (13 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (40 : Fin 168)))
            (push (11 : Fin 27)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (39 : Fin 168)))))
    | 40 =>
        -- MAT_PT_B: drain SCR@11 → CONST@16 + PT@13 (dual-push, PT preserved);
        -- exhaustion → CONST_DRAIN.
        pop (11 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (159 : Fin 168)))
            (push (16 : Fin 27)
                (fun s => match s.1 with | some b => b | none => false)
              (push (13 : Fin 27)
                  (fun s => match s.1 with | some b => b | none => false)
                (goto (fun _ => (40 : Fin 168))))))
    -- ===== CTR_SEED (new, 159-160; correction #7: dupTM idiom STR->Ctr + carry reset) =====
    | 159 =>
            -- CTR_SEED pass 1 (correction #7): drain STR@14 -> SCR@11 (reverse).
            -- dupTM pass-1 idiom verbatim. P2's probe mirror preloaded
            -- ctr=bin(q+3)=STR; WalkPhase seeds it in-machine (census 16-25 empty
            -- at entry; STR is the only bin(q+3) source post-conversion).
            pop (14 : Fin 27) (fun s h => (h, s.2))
              (branch (fun s => match s.1 with | none => true | _ => false)
                (goto (fun _ => (160 : Fin 168)))
                (push (11 : Fin 27)
                    (fun s => match s.1 with | some b => b | none => false)
                  (goto (fun _ => (159 : Fin 168)))))
    | 160 =>
            -- CTR_SEED pass 2: drain SCR@11 -> dual-push (Ctr@17, STR@14):
            -- reverse-of-reverse = original order into BOTH; STR preserved for
            -- region A. Exhaustion: reset carries c4/c5 := false (P2 entry sigma
            -- contract - cell 0 inherits carry-in; NEWCTR's per-cell reset does
            -- not cover cell 0) and goto L-DRIVER(59). D-E pattern: rides the
            -- exhaustion chain, zero new labels.
            pop (11 : Fin 27) (fun s h => (h, s.2))
              (branch (fun s => match s.1 with | none => true | _ => false)
                (load (fun s => (s.1, (s.2.1, (s.2.2.1, (false, false)))))
                  (goto (fun _ => (59 : Fin 168))))
                (push (17 : Fin 27)
                    (fun s => match s.1 with | some b => b | none => false)
                  (push (14 : Fin 27)
                      (fun s => match s.1 with | some b => b | none => false)
                    (goto (fun _ => (160 : Fin 168))))))
    -- ===== L core+driver+skel (P2 regionLTM 0-17 -> 41-58, DRIVER 59, SKELETON 60) =====
    | 41 =>
        -- FUSED: pop Ctr→d?, const→y?, stride→s?; all none → FIN, else RETAIN
        pop (17 : Fin 27) (fun s h => (h, s.2))
          (pop (16 : Fin 27) (fun s h => (s.1, h, s.2.2))
            (pop (14 : Fin 27) (fun s h => (s.1, s.2.1, h, s.2.2.2.1, s.2.2.2.2))
              (branch allNone
                (goto (fun _ => (44 : Fin 168)))
                (goto (fun _ => (42 : Fin 168))))))
    | 42 =>
        -- RETAIN: H ← d, lenH marker (d? always some here); Rc/Rs only on some-pops
        push (19 : Fin 27) (fun s => match s.1 with | some b => b | none => false)
          (push (22 : Fin 27) (fun _ => false)
            (branch (fun s => match s.2.1 with | some _ => true | none => false)
              (push (24 : Fin 27) (fun s => match s.2.1 with | some b => b | none => false)
                (branch (fun s => match s.2.2.1 with | some _ => true | none => false)
                  (push (25 : Fin 27) (fun s => match s.2.2.1 with | some b => b | none => false)
                    (goto (fun _ => (43 : Fin 168))))
                  (goto (fun _ => (43 : Fin 168)))))
              (branch (fun s => match s.2.2.1 with | some _ => true | none => false)
                (push (25 : Fin 27) (fun s => match s.2.2.1 with | some b => b | none => false)
                  (goto (fun _ => (43 : Fin 168))))
                (goto (fun _ => (43 : Fin 168))))))
    | 43 =>
        -- COMPUTE: sym sum → SumS + lenS marker; advance sum → SumC; load carries
        push (20 : Fin 27) (fun s => faSumO s.1 s.2.1 s.2.2.2.1)
          (push (23 : Fin 27) (fun _ => false)
            (push (21 : Fin 27) (fun s => faSumO s.1 s.2.2.1 s.2.2.2.2)
              (load (fun s => (s.1, s.2.1, s.2.2.1,
                          faCarryO s.1 s.2.1 s.2.2.2.1,
                          faCarryO s.1 s.2.2.1 s.2.2.2.2))
                (goto (fun _ => (41 : Fin 168))))))
    | 44 =>
        -- FIN: sym carry-out digit → SumS + lenS when set; goto FIN_C
        branch (fun s => s.2.2.2.1)
          (push (20 : Fin 27) (fun _ => true)
            (push (23 : Fin 27) (fun _ => false)
              (goto (fun _ => (45 : Fin 168)))))
          (goto (fun _ => (45 : Fin 168)))
    | 45 =>
        -- FIN_C: advance carry-out digit → SumC when set; goto RESTORE_C
        branch (fun s => s.2.2.2.2)
          (push (21 : Fin 27) (fun _ => true)
            (goto (fun _ => (46 : Fin 168))))
          (goto (fun _ => (46 : Fin 168)))
    | 46 =>
        -- RESTORE_C: drain Rc → const; exhaustion → RESTORE_S
        pop (24 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (47 : Fin 168)))
            (push (16 : Fin 27)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (46 : Fin 168)))))
    | 47 =>
        -- RESTORE_S: drain Rs → stride; exhaustion → NEWCTR
        pop (25 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (48 : Fin 168)))
            (push (14 : Fin 27)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (47 : Fin 168)))))
    | 48 =>
        -- NEWCTR: drain SumC (MSB-head) → Ctr (LSB-first); exhaustion → reset
        -- carries → E1. The carry reset is the cell-entry discipline: COMPUTE
        -- loads, FIN/FIN_C consume, and between cells the register carries are
        -- dead — without this reset the next cell's first COMPUTE iteration
        -- starts from stale carries (P2 round-1 defect: cell 0 of CC1 shape
        -- ends with carryS=carryC=true, poisoning cell 1's sums while leaving
        -- step counts unchanged — termination is carry-independent). Mirrors
        -- buildTM's LOOP per-increment reset; placed here so every cycle
        -- variant (region-B reduced, special cell) inherits it.
        pop (21 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (load (fun s => (s.1, s.2.1, s.2.2.1, false, false))
              (goto (fun _ => (49 : Fin 168))))
            (push (17 : Fin 27)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (48 : Fin 168)))))
    | 49 =>
        -- E1: cell-and tag [f,t,f]
        push (18 : Fin 27) (fun _ => false)
          (push (18 : Fin 27) (fun _ => true)
            (push (18 : Fin 27) (fun _ => false)
              (goto (fun _ => (50 : Fin 168)))))
    | 50 =>
        -- E2: sym var tag [f,f,f]
        push (18 : Fin 27) (fun _ => false)
          (push (18 : Fin 27) (fun _ => false)
            (push (18 : Fin 27) (fun _ => false)
              (goto (fun _ => (51 : Fin 168)))))
    | 51 =>
        -- E3: lenS falses → O; exhaustion → E4
        pop (23 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (52 : Fin 168)))
            (push (18 : Fin 27) (fun _ => false)
              (goto (fun _ => (51 : Fin 168)))))
    | 52 =>
        -- E4: lenPref terminator t
        push (18 : Fin 27) (fun _ => true)
          (goto (fun _ => (53 : Fin 168)))
    | 53 =>
        -- E5: sym digits MSB-first → O; exhaustion → E6
        pop (20 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (54 : Fin 168)))
            (push (18 : Fin 27)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (53 : Fin 168)))))
    | 54 =>
        -- E6: not tag [f,f,t]
        push (18 : Fin 27) (fun _ => false)
          (push (18 : Fin 27) (fun _ => false)
            (push (18 : Fin 27) (fun _ => true)
              (goto (fun _ => (55 : Fin 168)))))
    | 55 =>
        -- E7: head var tag [f,f,f]
        push (18 : Fin 27) (fun _ => false)
          (push (18 : Fin 27) (fun _ => false)
            (push (18 : Fin 27) (fun _ => false)
              (goto (fun _ => (56 : Fin 168)))))
    | 56 =>
        -- E8: lenH falses → O; exhaustion → E9
        pop (22 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (57 : Fin 168)))
            (push (18 : Fin 27) (fun _ => false)
              (goto (fun _ => (56 : Fin 168)))))
    | 57 =>
        -- E9: lenPref terminator t
        push (18 : Fin 27) (fun _ => true)
          (goto (fun _ => (58 : Fin 168)))
    | 58 =>
        -- E10: head digits MSB-first → O; exhaustion → DRIVER (next cell / region end)
        pop (19 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (59 : Fin 168)))
            (push (18 : Fin 27)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (58 : Fin 168)))))
    | 59 =>
        -- DRIVER: pop TMARK; some → SKELETON; none → A-ENTRY(79), pass-3 frontier
        pop (5 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (161 : Fin 168)))
            (goto (fun _ => (60 : Fin 168))))
    | 60 =>
        -- SKELETON: foldr skeleton and-tag [f,t,f] → O; goto FUSED
        push (18 : Fin 27) (fun _ => false)
          (push (18 : Fin 27) (fun _ => true)
            (push (18 : Fin 27) (fun _ => false)
              (goto (fun _ => (41 : Fin 168)))))
    -- ===== A section (P3 regionATM 0-55 -> 61-116; CCReg-native verbatim) =====
    | 61 =>
        -- FUSED: pop Ctr→d?, const→y?, stride→s?; all none → FIN, else RETAIN
        pop (17 : Fin 27) (fun s h => (h, s.2))
          (pop (16 : Fin 27) (fun s h => (s.1, h, s.2.2))
            (pop (14 : Fin 27) (fun s h => (s.1, s.2.1, h, s.2.2.2.1, s.2.2.2.2))
              (branch allNone
                (goto (fun _ => (64 : Fin 168)))
                (goto (fun _ => (62 : Fin 168))))))
    | 62 =>
        -- RETAIN: H ← d, lenH marker (d? always some here); Rc/Rs only on some-pops
        push (19 : Fin 27) (fun s => match s.1 with | some b => b | none => false)
          (push (22 : Fin 27) (fun _ => false)
            (branch (fun s => match s.2.1 with | some _ => true | none => false)
              (push (24 : Fin 27) (fun s => match s.2.1 with | some b => b | none => false)
                (branch (fun s => match s.2.2.1 with | some _ => true | none => false)
                  (push (25 : Fin 27) (fun s => match s.2.2.1 with | some b => b | none => false)
                    (goto (fun _ => (63 : Fin 168))))
                  (goto (fun _ => (63 : Fin 168)))))
              (branch (fun s => match s.2.2.1 with | some _ => true | none => false)
                (push (25 : Fin 27) (fun s => match s.2.2.1 with | some b => b | none => false)
                  (goto (fun _ => (63 : Fin 168))))
                (goto (fun _ => (63 : Fin 168))))))
    | 63 =>
        -- COMPUTE: sym sum → SumS + lenS marker; advance sum → SumC; load carries
        push (20 : Fin 27) (fun s => faSumO s.1 s.2.1 s.2.2.2.1)
          (push (23 : Fin 27) (fun _ => false)
            (push (21 : Fin 27) (fun s => faSumO s.1 s.2.2.1 s.2.2.2.2)
              (load (fun s => (s.1, s.2.1, s.2.2.1,
                          faCarryO s.1 s.2.1 s.2.2.2.1,
                          faCarryO s.1 s.2.2.1 s.2.2.2.2))
                (goto (fun _ => (61 : Fin 168))))))
    | 64 =>
        -- FIN: sym carry-out digit → SumS + lenS when set; goto FIN_C
        branch (fun s => s.2.2.2.1)
          (push (20 : Fin 27) (fun _ => true)
            (push (23 : Fin 27) (fun _ => false)
              (goto (fun _ => (65 : Fin 168)))))
          (goto (fun _ => (65 : Fin 168)))
    | 65 =>
        -- FIN_C: advance carry-out digit → SumC when set; goto RESTORE_C
        branch (fun s => s.2.2.2.2)
          (push (21 : Fin 27) (fun _ => true)
            (goto (fun _ => (66 : Fin 168))))
          (goto (fun _ => (66 : Fin 168)))
    | 66 =>
        -- RESTORE_C (region-A variant): drain Rc → DISCARD; exhaustion →
        -- RESTORE_S. Region A re-materializes CONST per cell via MAT_SEL, so
        -- the retired pattern must NOT persist: P2's uniform walk kept CONST
        -- self-maintaining (materialize once, restore every cell), but region
        -- A's PF/PT alternation makes RESTORE_C's push a second writer — MT_B
        -- would dual-push onto the restored pattern and double CONST width
        -- (pass-1 round-3 defect: visit-2 CONST = PT++PT, corrupting every
        -- downstream sym sum). Here MAT_SEL is CONST's sole writer: FUSED
        -- always exhausts CONST before cell end, so it is empty at every MAT.
        pop (24 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (67 : Fin 168)))
            (goto (fun _ => (66 : Fin 168))))
    | 67 =>
        -- RESTORE_S: drain Rs → stride; exhaustion → NEWCTR
        pop (25 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (68 : Fin 168)))
            (push (14 : Fin 27)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (67 : Fin 168)))))
    | 68 =>
        -- NEWCTR: drain SumC (MSB-head) → Ctr (LSB-first); exhaustion → reset
        -- carries → E1. The carry reset is the cell-entry discipline: COMPUTE
        -- loads, FIN/FIN_C consume, and between cells the register carries are
        -- dead — without this reset the next cell's first COMPUTE iteration
        -- starts from stale carries (P2 round-1 defect: cell 0 of CC1 shape
        -- ends with carryS=carryC=true, poisoning cell 1's sums while leaving
        -- step counts unchanged — termination is carry-independent). Mirrors
        -- buildTM's LOOP per-increment reset; placed here so every cycle
        -- variant (region-B reduced, special cell) inherits it.
        pop (21 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (load (fun s => (s.1, s.2.1, s.2.2.1, false, false))
              (goto (fun _ => (69 : Fin 168))))
            (push (17 : Fin 27)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (68 : Fin 168)))))
    | 69 =>
        -- E1: cell-and tag [f,t,f]
        push (18 : Fin 27) (fun _ => false)
          (push (18 : Fin 27) (fun _ => true)
            (push (18 : Fin 27) (fun _ => false)
              (goto (fun _ => (70 : Fin 168)))))
    | 70 =>
        -- E2: sym var tag [f,f,f]
        push (18 : Fin 27) (fun _ => false)
          (push (18 : Fin 27) (fun _ => false)
            (push (18 : Fin 27) (fun _ => false)
              (goto (fun _ => (71 : Fin 168)))))
    | 71 =>
        -- E3: lenS falses → O; exhaustion → E4
        pop (23 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (72 : Fin 168)))
            (push (18 : Fin 27) (fun _ => false)
              (goto (fun _ => (71 : Fin 168)))))
    | 72 =>
        -- E4: lenPref terminator t
        push (18 : Fin 27) (fun _ => true)
          (goto (fun _ => (73 : Fin 168)))
    | 73 =>
        -- E5: sym digits MSB-first → O; exhaustion → E6
        pop (20 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (74 : Fin 168)))
            (push (18 : Fin 27)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (73 : Fin 168)))))
    | 74 =>
        -- E6: not tag [f,f,t]
        push (18 : Fin 27) (fun _ => false)
          (push (18 : Fin 27) (fun _ => false)
            (push (18 : Fin 27) (fun _ => true)
              (goto (fun _ => (75 : Fin 168)))))
    | 75 =>
        -- E7: head var tag [f,f,f]
        push (18 : Fin 27) (fun _ => false)
          (push (18 : Fin 27) (fun _ => false)
            (push (18 : Fin 27) (fun _ => false)
              (goto (fun _ => (76 : Fin 168)))))
    | 76 =>
        -- E8: lenH falses → O; exhaustion → E9
        pop (22 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (77 : Fin 168)))
            (push (18 : Fin 27) (fun _ => false)
              (goto (fun _ => (76 : Fin 168)))))
    | 77 =>
        -- E9: lenPref terminator t
        push (18 : Fin 27) (fun _ => true)
          (goto (fun _ => (78 : Fin 168)))
    | 78 =>
        -- E10: head digits MSB-first → O; exhaustion → DRIVER (next cell / region end)
        pop (19 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (116 : Fin 168)))
            (push (18 : Fin 27)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (78 : Fin 168)))))
    | 79 =>
        -- ENTRY: pop one RUNW marker — some → mode=false (|w|≥1, special CONST=PF),
        -- none → mode=true (|w|=0, special CONST=PT; region A = special cell only).
        pop (1 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (push (10 : Fin 27) (fun _ => true)
              (goto (fun _ => (82 : Fin 168))))
            (push (10 : Fin 27) (fun _ => false)
              (goto (fun _ => (80 : Fin 168)))))
    | 80 =>
        -- MF_A: drain PF → SCR (pass 1 of CONST materialization); exhaustion → MF_B
        pop (12 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (81 : Fin 168)))
            (push (11 : Fin 27)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (80 : Fin 168)))))
    | 81 =>
        -- MF_B: drain SCR → CONST + PF (dual-push; PF frozen across the walk);
        -- exhaustion → SKEL_G
        pop (11 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (84 : Fin 168)))
            (push (16 : Fin 27)
                (fun s => match s.1 with | some b => b | none => false)
              (push (12 : Fin 27)
                  (fun s => match s.1 with | some b => b | none => false)
                (goto (fun _ => (81 : Fin 168))))))
    | 82 =>
        -- MT_A: drain PT → SCR; exhaustion → MT_B
        pop (13 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (83 : Fin 168)))
            (push (11 : Fin 27)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (82 : Fin 168)))))
    | 83 =>
        -- MT_B: drain SCR → CONST + PT; exhaustion → SKEL_G
        pop (11 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (84 : Fin 168)))
            (push (16 : Fin 27)
                (fun s => match s.1 with | some b => b | none => false)
              (push (13 : Fin 27)
                  (fun s => match s.1 with | some b => b | none => false)
                (goto (fun _ => (83 : Fin 168))))))
    | 84 =>
        -- SKEL_G: foldr skeleton and-tag [f,t,f] → O; dispatch on MODE by
        -- pop/push-back — the bit survives until POST_S consumes it. Alive →
        -- special cell (CC_A copies C₀, then FUSED_S); consumed → generic core.
        push (18 : Fin 27) (fun _ => false)
          (push (18 : Fin 27) (fun _ => true)
            (push (18 : Fin 27) (fun _ => false)
              (pop (10 : Fin 27) (fun s h => (h, s.2))
                (branch (fun s => match s.1 with | none => true | _ => false)
                  (goto (fun _ => (61 : Fin 168)))
                  (push (10 : Fin 27)
                      (fun s => match s.1 with | some b => b | none => false)
                    (goto (fun _ => (90 : Fin 168))))))))
    | 85 =>
        -- BF_A: drain remaining RUNW → push false → GENFUEL (A_f portion,
        -- |w|−1 cells); exhaustion → MAT_SEL (GENFUEL build complete)
        pop (1 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (116 : Fin 168)))
            (push (10 : Fin 27) (fun _ => false)
              (goto (fun _ => (85 : Fin 168)))))
    | 86 =>
        -- BF_B: machine-constant true → GENFUEL (A_true portion, x₀[|w|]=true);
        -- goto BF_A. Build order AW → BF_B → BF_A because pushes prepend: the
        -- last push lands at GENFUEL's head = first pop = first generic cell.
        push (10 : Fin 27) (fun _ => true)
          (goto (fun _ => (85 : Fin 168)))
    | 87 =>
        -- AW_A: drain RFWD → SCR (pass 1 of the orientation-restoring copy);
        -- exhaustion → AW_B
        pop (6 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (88 : Fin 168)))
            (push (11 : Fin 27)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (87 : Fin 168)))))
    | 88 =>
        -- AW_B: drain SCR → GENFUEL (pass 2 restores forward order: head=w₀);
        -- exhaustion → BF_B
        pop (11 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (86 : Fin 168)))
            (push (10 : Fin 27)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (88 : Fin 168)))))
    | 89 =>
        -- POST_S: consume the mode bit; true (|w|=0) → halt (region-B stub in
        -- this probe); false → build GENFUEL (AW first, then BF_B, then BF_A).
        pop (10 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | some b => b | none => true)
            (goto (fun _ => (130 : Fin 168)))
            (goto (fun _ => (87 : Fin 168))))
    | 90 =>
        -- CC_A: drain Ctr → SCR (pass 1 of the C₀ copy); exhaustion → CC_B
        pop (17 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (91 : Fin 168)))
            (push (11 : Fin 27)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (90 : Fin 168)))))
    | 91 =>
        -- CC_B: drain SCR → C0KEEP + Ctr (dual-push; Ctr restored, C0KEEP ends
        -- LSB-first — aligned with PSV for the SV pass); exhaustion → FUSED_S
        pop (11 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (92 : Fin 168)))
            (push (5 : Fin 27)
                (fun s => match s.1 with | some b => b | none => false)
              (push (17 : Fin 27)
                  (fun s => match s.1 with | some b => b | none => false)
                (goto (fun _ => (91 : Fin 168))))))
    | 92 =>
        -- FUSED: pop Ctr→d?, const→y?, stride→s?; all none → FIN, else RETAIN
        pop (17 : Fin 27) (fun s h => (h, s.2))
          (pop (16 : Fin 27) (fun s h => (s.1, h, s.2.2))
            (pop (14 : Fin 27) (fun s h => (s.1, s.2.1, h, s.2.2.2.1, s.2.2.2.2))
              (branch allNone
                (goto (fun _ => (95 : Fin 168)))
                (goto (fun _ => (93 : Fin 168))))))
    | 93 =>
        -- RETAIN_S: H ← d, lenH marker, Rs ← s? only. The Rc save is deliberately
        -- SKIPPED: the special cell skips RESTORE_C by design (CONST dies after
        -- it — every generic cell re-materializes via MAT_SEL), so saving CONST
        -- digits to Rc would leave residue that the FIRST generic cell's
        -- RESTORE_C pours into CONST on top of its own digits. Pass-1 round-2
        -- defect: visit-2 CONST = PF++PT residue (6 bits), corrupting every
        -- downstream cell's sym sum, lenS width, and counter handoff.
        push (19 : Fin 27) (fun s => match s.1 with | some b => b | none => false)
          (push (22 : Fin 27) (fun _ => false)
            (branch (fun s => match s.2.2.1 with | some _ => true | none => false)
              (push (25 : Fin 27) (fun s => match s.2.2.1 with | some b => b | none => false)
                (goto (fun _ => (94 : Fin 168))))
              (goto (fun _ => (94 : Fin 168)))))
    | 94 =>
        -- COMPUTE: sym sum → SumS + lenS marker; advance sum → SumC; load carries
        push (20 : Fin 27) (fun s => faSumO s.1 s.2.1 s.2.2.2.1)
          (push (23 : Fin 27) (fun _ => false)
            (push (21 : Fin 27) (fun s => faSumO s.1 s.2.2.1 s.2.2.2.2)
              (load (fun s => (s.1, s.2.1, s.2.2.1,
                          faCarryO s.1 s.2.1 s.2.2.2.1,
                          faCarryO s.1 s.2.2.1 s.2.2.2.2))
                (goto (fun _ => (92 : Fin 168))))))
    | 95 =>
        -- FIN: sym carry-out digit → SumS + lenS when set; goto FIN_C
        branch (fun s => s.2.2.2.1)
          (push (20 : Fin 27) (fun _ => true)
            (push (23 : Fin 27) (fun _ => false)
              (goto (fun _ => (96 : Fin 168)))))
          (goto (fun _ => (96 : Fin 168)))
    | 96 =>
        -- FIN_C: advance carry-out digit → SumC when set; goto RESTORE_C
        branch (fun s => s.2.2.2.2)
          (push (21 : Fin 27) (fun _ => true)
            (goto (fun _ => (97 : Fin 168))))
          (goto (fun _ => (97 : Fin 168)))
    | 97 =>
        -- RESTORE_S: drain Rs → stride; exhaustion → NEWCTR
        pop (25 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (98 : Fin 168)))
            (push (14 : Fin 27)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (97 : Fin 168)))))
    | 98 =>
        -- NEWCTR: drain SumC (MSB-head) → Ctr (LSB-first); exhaustion → reset
        -- carries → E1. The carry reset is the cell-entry discipline: COMPUTE
        -- loads, FIN/FIN_C consume, and between cells the register carries are
        -- dead — without this reset the next cell's first COMPUTE iteration
        -- starts from stale carries (P2 round-1 defect: cell 0 of CC1 shape
        -- ends with carryS=carryC=true, poisoning cell 1's sums while leaving
        -- step counts unchanged — termination is carry-independent). Mirrors
        -- buildTM's LOOP per-increment reset; placed here so every cycle
        -- variant (region-B reduced, special cell) inherits it.
        pop (21 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (load (fun s => (s.1, s.2.1, s.2.2.1, false, false))
              (goto (fun _ => (99 : Fin 168))))
            (push (17 : Fin 27)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (98 : Fin 168)))))
    | 99 =>
        -- FUSED_SV: SV-pass loop head — pop C0KEEP + PSV; both none → FIN_SV,
        -- else COMPUTE_SV. One sum (no advance): stateVar_start = C₀ + P_sv.
        pop (5 : Fin 27) (fun s h => (h, s.2))
          (pop (15 : Fin 27) (fun s h => (s.1, h, s.2.2))
            (branch (fun s => match s.1, s.2.1 with | none, none => true | _, _ => false)
              (goto (fun _ => (101 : Fin 168)))
              (goto (fun _ => (100 : Fin 168)))))
    | 100 =>
        -- COMPUTE_SV: SV sum digit → SumSV + lenSV marker; load the SV carry
        -- (carryC stays false — dead for this pass); goto FUSED_SV
        push (8 : Fin 27) (fun s => faSumO s.1 s.2.1 s.2.2.2.1)
          (push (9 : Fin 27) (fun _ => false)
            (load (fun s => (s.1, s.2.1, s.2.2.1,
                        faCarryO s.1 s.2.1 s.2.2.2.1,
                        false))
              (goto (fun _ => (99 : Fin 168)))))
    | 101 =>
        -- FIN_SV: SV carry-out digit → SumSV + lenSV when set; RESET carries
        -- before exiting — the cell-entry discipline for the first generic cell
        -- after the SV pass (P2's stale-carry lesson, generalized); goto SE1
        branch (fun s => s.2.2.2.1)
          (push (8 : Fin 27) (fun _ => true)
            (push (9 : Fin 27) (fun _ => false)
              (load (fun s => (s.1, s.2.1, s.2.2.1, false, false))
                (goto (fun _ => (102 : Fin 168))))))
          (load (fun s => (s.1, s.2.1, s.2.2.1, false, false))
            (goto (fun _ => (102 : Fin 168))))
    | 102 =>
        -- SE1: special head-clause and-tag₁ [f,t,f] (replaces E6's not-tag)
        push (18 : Fin 27) (fun _ => false)
          (push (18 : Fin 27) (fun _ => true)
            (push (18 : Fin 27) (fun _ => false)
              (goto (fun _ => (103 : Fin 168)))))
    | 103 =>
        -- SE2: sym var tag [f,f,f]
        push (18 : Fin 27) (fun _ => false)
          (push (18 : Fin 27) (fun _ => false)
            (push (18 : Fin 27) (fun _ => false)
              (goto (fun _ => (104 : Fin 168)))))
    | 104 =>
        -- SE3: lenS falses → O; exhaustion → SE4
        pop (23 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (105 : Fin 168)))
            (push (18 : Fin 27)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (104 : Fin 168)))))
    | 105 =>
        -- SE4: lenPref terminator t
        push (18 : Fin 27) (fun _ => true)
          (goto (fun _ => (106 : Fin 168)))
    | 106 =>
        -- SE5: sym digits MSB-first → O; exhaustion → SE6
        pop (20 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (107 : Fin 168)))
            (push (18 : Fin 27)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (106 : Fin 168)))))
    | 107 =>
        -- SE6: and-tag₂ [f,t,f] (head clause: and(headVar, stateVar))
        push (18 : Fin 27) (fun _ => false)
          (push (18 : Fin 27) (fun _ => true)
            (push (18 : Fin 27) (fun _ => false)
              (goto (fun _ => (108 : Fin 168)))))
    | 108 =>
        -- SE7: head var tag [f,f,f]
        push (18 : Fin 27) (fun _ => false)
          (push (18 : Fin 27) (fun _ => false)
            (push (18 : Fin 27) (fun _ => false)
              (goto (fun _ => (109 : Fin 168)))))
    | 109 =>
        -- SE8: lenH falses → O; exhaustion → SE9
        pop (22 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (110 : Fin 168)))
            (push (18 : Fin 27)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (109 : Fin 168)))))
    | 110 =>
        -- SE9: lenPref terminator t
        push (18 : Fin 27) (fun _ => true)
          (goto (fun _ => (111 : Fin 168)))
    | 111 =>
        -- SE10: head digits MSB-first → O; exhaustion → SE11
        pop (19 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (112 : Fin 168)))
            (push (18 : Fin 27)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (111 : Fin 168)))))
    | 112 =>
        -- SE11: stateVar var tag [f,f,f]
        push (18 : Fin 27) (fun _ => false)
          (push (18 : Fin 27) (fun _ => false)
            (push (18 : Fin 27) (fun _ => false)
              (goto (fun _ => (113 : Fin 168)))))
    | 113 =>
        -- SE12: lenSV falses → O; exhaustion → SE13
        pop (9 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (114 : Fin 168)))
            (push (18 : Fin 27)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (113 : Fin 168)))))
    | 114 =>
        -- SE13: lenPref terminator t
        push (18 : Fin 27) (fun _ => true)
          (goto (fun _ => (115 : Fin 168)))
    | 115 =>
        -- SE14: SV digits MSB-first → O; exhaustion → POST_S (mode branch)
        pop (8 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (89 : Fin 168)))
            (push (18 : Fin 27)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (115 : Fin 168)))))
    | 116 =>
        -- MAT_SEL: per-cell CONST selection — pop one GENFUEL bit (driver +
        -- source in one pop, §9.33.C); none → halt (region A end; region-B stub
        -- in this probe); some → branch on the bit: false → PF, true → PT.
        pop (10 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (130 : Fin 168)))
            (branch (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (164 : Fin 168)))
              (goto (fun _ => (162 : Fin 168)))))
    -- ===== CONST_DRAIN_A (new, 161; correction #7-class: L selection residue before A materialization) =====
    | 161 =>
            -- CONST_DRAIN_A (correction #7-class): discard the region-L selection
            -- residue CONST@16 before A-ENTRY. Region A's MF_B/MT_B materialization
            -- PUSHES onto CONST; a non-empty tail makes the cycle iterate past Ctr
            -- exhaustion (allNone requires Ctr+CONST+STRIDE all empty) -> garbage.
            -- ACC_DRAIN idiom verbatim. Exhaustion -> A-ENTRY(79). +4 steps |CONST|=3.
            pop (16 : Fin 27) (fun s h => (h, s.2))
              (branch (fun s => match s.1 with | none => true | some _ => false)
                (goto (fun _ => (79 : Fin 168)))
                (goto (fun _ => (161 : Fin 168))))
    -- ===== GEN chain (correction #8; 162-166: generic-context materialization bypassing SKEL_G dispatch) =====
    | 162 =>
            -- GEN_MF_A (correction #8): generic-context MF_A — drain PF@12 -> SCR@11;
            -- exhaustion -> GEN_MF_B(163). Identical body to MF_A(80); only exits differ.
            pop (12 : Fin 27) (fun s h => (h, s.2))
              (branch (fun s => match s.1 with | none => true | _ => false)
                (goto (fun _ => (163 : Fin 168)))
                (push (11 : Fin 27)
                    (fun s => match s.1 with | some b => b | none => false)
                  (goto (fun _ => (162 : Fin 168)))))
    | 163 =>
            -- GEN_MF_B (correction #8): generic-context MF_B — drain SCR@11 -> CONST@16 +
            -- PF@12 dual-push (PF frozen across the walk); exhaustion -> GEN_SKEL(166).
            pop (11 : Fin 27) (fun s h => (h, s.2))
              (branch (fun s => match s.1 with | none => true | _ => false)
                (goto (fun _ => (166 : Fin 168)))
                (push (16 : Fin 27)
                    (fun s => match s.1 with | some b => b | none => false)
                  (push (12 : Fin 27)
                      (fun s => match s.1 with | some b => b | none => false)
                    (goto (fun _ => (163 : Fin 168))))))
    | 164 =>
            -- GEN_MT_A (correction #8): generic-context MT_A — drain PT@13 -> SCR@11;
            -- exhaustion -> GEN_MT_B(165).
            pop (13 : Fin 27) (fun s h => (h, s.2))
              (branch (fun s => match s.1 with | none => true | _ => false)
                (goto (fun _ => (165 : Fin 168)))
                (push (11 : Fin 27)
                    (fun s => match s.1 with | some b => b | none => false)
                  (goto (fun _ => (164 : Fin 168)))))
    | 165 =>
            -- GEN_MT_B (correction #8): generic-context MT_B — drain SCR@11 -> CONST@16 +
            -- PT@13 dual-push; exhaustion -> GEN_SKEL(166).
            pop (11 : Fin 27) (fun s h => (h, s.2))
              (branch (fun s => match s.1 with | none => true | _ => false)
                (goto (fun _ => (166 : Fin 168)))
                (push (16 : Fin 27)
                    (fun s => match s.1 with | some b => b | none => false)
                  (push (13 : Fin 27)
                      (fun s => match s.1 with | some b => b | none => false)
                    (goto (fun _ => (165 : Fin 168))))))
    | 166 =>
            -- GEN_SKEL (correction #8): SKEL_G minus the dispatch — push the foldr
            -- skeleton and-tag [f,t,f] -> O@18, then enter the generic core FUSED(61)
            -- directly. @10 is GENFUEL territory here; the MODE presence check would
            -- misfire (the P3 probe keeps MODE@20 empty at this point by slot design).
            push (18 : Fin 27) (fun _ => false)
              (push (18 : Fin 27) (fun _ => true)
                (push (18 : Fin 27) (fun _ => false)
                  (goto (fun _ => (61 : Fin 168)))))
    -- ===== B section (P4 regionBTM 0-14 -> 117-131; reduced-B cluster verbatim; D-E boundary on DRIVER exhaustion) =====
    | 117 =>
        -- FUSED_B: pop Ctr→d?, stride→s?; all none → FIN_C (skip FIN: no sym
        -- carry-out), else RETAIN_B. y? ≡ none, so allNone is exact.
        pop (17 : Fin 27) (fun s h => (h, s.2))
          (pop (14 : Fin 27) (fun s h => (s.1, s.2.1, h, s.2.2.2.1, s.2.2.2.2))
            (branch allNone
              (goto (fun _ => (120 : Fin 168)))
              (goto (fun _ => (118 : Fin 168)))))
    | 118 =>
        -- RETAIN_B: H ← d, lenH marker (d? always some here); Rs ← s? on
        -- some-pops only. No Rc branch: const is never popped in region B.
        push (19 : Fin 27) (fun s => match s.1 with | some b => b | none => false)
          (push (22 : Fin 27) (fun _ => false)
            (branch (fun s => match s.2.2.1 with | some _ => true | none => false)
              (push (25 : Fin 27) (fun s => match s.2.2.1 with | some b => b | none => false)
                (goto (fun _ => (119 : Fin 168))))
              (goto (fun _ => (119 : Fin 168)))))
    | 119 =>
        -- COMPUTE_B: advance sum → SumC only; carryS dead (loaded false).
        -- No SumS push, no lenS marker (§9.33.C).
        push (21 : Fin 27) (fun s => faSumO s.1 s.2.2.1 s.2.2.2.2)
          (load (fun s => (s.1, s.2.1, s.2.2.1, false,
                      faCarryO s.1 s.2.2.1 s.2.2.2.2))
            (goto (fun _ => (117 : Fin 168))))
    | 120 =>
        -- FIN_C: advance carry-out digit → SumC when set; goto RESTORE_S
        -- (no RESTORE_C: Rc is never written in region B).
        branch (fun s => s.2.2.2.2)
          (push (21 : Fin 27) (fun _ => true)
            (goto (fun _ => (121 : Fin 168))))
          (goto (fun _ => (121 : Fin 168)))
    | 121 =>
        -- RESTORE_S: drain Rs → stride; exhaustion → NEWCTR (cellCycleTM 6)
        pop (25 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (122 : Fin 168)))
            (push (14 : Fin 27)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (121 : Fin 168)))))
    | 122 =>
        -- NEWCTR: drain SumC (MSB-head) → Ctr (LSB-first); exhaustion → reset
        -- carries → B1. The carry reset is the cell-entry discipline (P3's
        -- regionATM NEWCTR, generalizing P2's stale-carry lesson): COMPUTE
        -- loads, FIN_C consumes, and between cells the register carries are
        -- dead — without this reset the next cell's first COMPUTE iteration
        -- starts from a stale carryC (RB4 cell 3 fires FIN_C; without the
        -- reset cell 4's bit-0 sum is poisoned while step counts stay
        -- unchanged — termination is carry-independent). Mirrors buildTM's
        -- LOOP per-increment reset.
        pop (21 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (load (fun s => (s.1, s.2.1, s.2.2.1, false, false))
              (goto (fun _ => (123 : Fin 168))))
            (push (17 : Fin 27)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (122 : Fin 168)))))
    | 123 =>
        -- B1: cell-and tag [f,t,f] (= E1 verbatim)
        push (18 : Fin 27) (fun _ => false)
          (push (18 : Fin 27) (fun _ => true)
            (push (18 : Fin 27) (fun _ => false)
              (goto (fun _ => (124 : Fin 168)))))
    | 124 =>
        -- B2: tt literal [t,f,f] — replaces E2..E5 (symClause is constant;
        -- no sym var tag, no lenS drain, no terminator, no SumS digits)
        push (18 : Fin 27) (fun _ => true)
          (push (18 : Fin 27) (fun _ => false)
            (push (18 : Fin 27) (fun _ => false)
              (goto (fun _ => (125 : Fin 168)))))
    | 125 =>
        -- E6: not tag [f,f,t] (headClause = not var) — shared with full cycle
        push (18 : Fin 27) (fun _ => false)
          (push (18 : Fin 27) (fun _ => false)
            (push (18 : Fin 27) (fun _ => true)
              (goto (fun _ => (126 : Fin 168)))))
    | 126 =>
        -- E7: head var tag [f,f,f]
        push (18 : Fin 27) (fun _ => false)
          (push (18 : Fin 27) (fun _ => false)
            (push (18 : Fin 27) (fun _ => false)
              (goto (fun _ => (127 : Fin 168)))))
    | 127 =>
        -- E8: lenH falses → O; exhaustion → E9
        pop (22 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (128 : Fin 168)))
            (push (18 : Fin 27) (fun _ => false)
              (goto (fun _ => (127 : Fin 168)))))
    | 128 =>
        -- E9: lenPref terminator t
        push (18 : Fin 27) (fun _ => true)
          (goto (fun _ => (129 : Fin 168)))
    | 129 =>
        -- E10: head digits MSB-first → O; exhaustion → DRIVER (walk loop —
        -- the one routing change vs cellCycleTM's halt)
        pop (19 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (130 : Fin 168)))
            (push (18 : Fin 27)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (129 : Fin 168)))))
    | 130 =>
        -- DRIVER: pop BRUN; some → SKELETON_B; none → D-E boundary push
        -- @TMARK2(4) + goto R-BRANCH(132) (pass-5 frontier; catchall halts)
        pop (7 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (push (4 : Fin 27) (fun _ => true) (goto (fun _ => (132 : Fin 168))))
            (goto (fun _ => (131 : Fin 168))))
    | 131 =>
        -- SKELETON_B: foldr and-tag [f,t,f] → O before each cell unit
        push (18 : Fin 27) (fun _ => false)
          (push (18 : Fin 27) (fun _ => true)
            (push (18 : Fin 27) (fun _ => false)
              (goto (fun _ => (117 : Fin 168)))))
    -- ===== R-MAT (P6 peelMatTM 9-13 -> 132-136; census-native blank-selection materialization; exits retargeted to R_DRIVER(155)) =====
    | 132 =>
        -- MAT_R_BRANCH: twin of MAT_L_BRANCH; false → 10, true → 12.
        pop (26 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            halt
            (push (26 : Fin 27)
                (fun s => match s.1 with | some b => b | none => false)
              (branch (fun s => match s.1 with | some b => b | none => false)
                (goto (fun _ => (135 : Fin 168)))
                (goto (fun _ => (133 : Fin 168))))))
    | 133 =>
        -- MAT_PF2_A: drain PF@12 → SCR@11; exhaustion → MAT_PF2_B.
        pop (12 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (134 : Fin 168)))
            (push (11 : Fin 27)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (133 : Fin 168)))))
    | 134 =>
        -- MAT_PF2_B: dual-push SCR → CONST + PF; exhaustion → R_DRIVER(155)
        -- (§E retarget; P6 had halt here).
        pop (11 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (155 : Fin 168)))
            (push (16 : Fin 27)
                (fun s => match s.1 with | some b => b | none => false)
              (push (12 : Fin 27)
                  (fun s => match s.1 with | some b => b | none => false)
                (goto (fun _ => (134 : Fin 168))))))
    | 135 =>
        -- MAT_PT2_A: drain PT@13 → SCR@11; exhaustion → MAT_PT2_B.
        pop (13 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (136 : Fin 168)))
            (push (11 : Fin 27)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (135 : Fin 168)))))
    | 136 =>
        -- MAT_PT2_B: dual-push SCR → CONST + PT; exhaustion → R_DRIVER(155)
        -- (§E retarget; P6 had halt here).
        pop (11 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (155 : Fin 168)))
            (push (16 : Fin 27)
                (fun s => match s.1 with | some b => b | none => false)
              (push (13 : Fin 27)
                  (fun s => match s.1 with | some b => b | none => false)
                (goto (fun _ => (136 : Fin 168))))))
    -- ===== R section (P5 regionRTM 0-21 -> 137-158; full cycle + BASE_TT + DRAIN reversal; SCRATCH=GENFUEL@10 per §G item 1) =====
    | 137 =>
        -- FUSED: pop Ctr→d?, CONST→y?, STR→s?; all none → FIN, else RETAIN.
        pop (17 : Fin 27) (fun s h => (h, s.2))
          (pop (16 : Fin 27) (fun s h => (s.1, h, s.2.2))
            (pop (14 : Fin 27) (fun s h => (s.1, s.2.1, h, s.2.2.2.1, s.2.2.2.2))
              (branch allNone
                (goto (fun _ => (140 : Fin 168)))
                (goto (fun _ => (138 : Fin 168))))))
    | 138 =>
        -- RETAIN: H ← d, lenH marker; Rc ← y? and Rs ← s? on some-pops only.
        push (19 : Fin 27) (fun s => match s.1 with | some b => b | none => false)
          (push (22 : Fin 27) (fun _ => false)
            (branch (fun s => match s.2.1 with | some _ => true | none => false)
              (push (24 : Fin 27) (fun s => match s.2.1 with | some b => b | none => false)
                (branch (fun s => match s.2.2.1 with | some _ => true | none => false)
                  (push (25 : Fin 27) (fun s => match s.2.2.1 with | some b => b | none => false)
                    (goto (fun _ => (139 : Fin 168))))
                  (goto (fun _ => (139 : Fin 168)))))
              (branch (fun s => match s.2.2.1 with | some _ => true | none => false)
                (push (25 : Fin 27) (fun s => match s.2.2.1 with | some b => b | none => false)
                  (goto (fun _ => (139 : Fin 168))))
                (goto (fun _ => (139 : Fin 168))))))
    | 139 =>
        -- COMPUTE: SumS ← faSumO(d,y,cS), lenS marker, SumC ← faSumO(d,s,cC);
        -- update both carries; loop.
        push (20 : Fin 27) (fun s => faSumO s.1 s.2.1 s.2.2.2.1)
          (push (23 : Fin 27) (fun _ => false)
            (push (21 : Fin 27) (fun s => faSumO s.1 s.2.2.1 s.2.2.2.2)
              (load (fun s => (s.1, s.2.1, s.2.2.1,
                          faCarryO s.1 s.2.1 s.2.2.2.1,
                          faCarryO s.1 s.2.2.1 s.2.2.2.2))
                (goto (fun _ => (137 : Fin 168))))))
    | 140 =>
        -- FIN: sym carry-out → push SumS digit + lenS marker; then FIN_C.
        branch (fun s => s.2.2.2.1)
          (push (20 : Fin 27) (fun _ => true)
            (push (23 : Fin 27) (fun _ => false)
              (goto (fun _ => (141 : Fin 168)))))
          (goto (fun _ => (141 : Fin 168)))
    | 141 =>
        -- FIN_C: advance carry-out → push SumC digit; then RESTORE_C.
        branch (fun s => s.2.2.2.2)
          (push (21 : Fin 27) (fun _ => true)
            (goto (fun _ => (142 : Fin 168))))
          (goto (fun _ => (142 : Fin 168)))
    | 142 =>
        -- RESTORE_C: drain Rc → CONST (self-maintaining; region R's CONST is
        -- constant, unlike region A's PF/PT alternation). Exhaustion → RESTORE_S.
        pop (24 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (143 : Fin 168)))
            (push (16 : Fin 27)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (142 : Fin 168)))))
    | 143 =>
        -- RESTORE_S: drain Rs → STR. Exhaustion → NEWCTR.
        pop (25 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (144 : Fin 168)))
            (push (14 : Fin 27)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (143 : Fin 168)))))
    | 144 =>
        -- NEWCTR: drain SumC → Ctr. Exhaustion: **carry reset** (P3/P4
        -- stale-carry discipline — cell 1's FIN_C carry must not poison
        -- cell 2's bit-0 sums) → E1.
        pop (21 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (load (fun s => (s.1, s.2.1, s.2.2.1, false, false))
              (goto (fun _ => (145 : Fin 168))))
            (push (17 : Fin 27)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (144 : Fin 168)))))
    | 145 =>
        -- E1: cell-and tag [f,t,f] → O; then E2.
        push (18 : Fin 27) (fun _ => false)
          (push (18 : Fin 27) (fun _ => true)
            (push (18 : Fin 27) (fun _ => false)
              (goto (fun _ => (146 : Fin 168)))))
    | 146 =>
        -- E2: sym var tag [f,f,f] → O; then E3.
        push (18 : Fin 27) (fun _ => false)
          (push (18 : Fin 27) (fun _ => false)
            (push (18 : Fin 27) (fun _ => false)
              (goto (fun _ => (147 : Fin 168)))))
    | 147 =>
        -- E3: lenS falses → O; exhaustion → E4.
        pop (23 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (148 : Fin 168)))
            (push (18 : Fin 27) (fun _ => false)
              (goto (fun _ => (147 : Fin 168)))))
    | 148 =>
        -- E4: lenPref terminator t → O; then E5.
        push (18 : Fin 27) (fun _ => true)
          (goto (fun _ => (149 : Fin 168)))
    | 149 =>
        -- E5: sym digits MSB-first → O; exhaustion → E6.
        pop (20 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (150 : Fin 168)))
            (push (18 : Fin 27)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (149 : Fin 168)))))
    | 150 =>
        -- E6: not tag [f,f,t] → O; then E7.
        push (18 : Fin 27) (fun _ => false)
          (push (18 : Fin 27) (fun _ => false)
            (push (18 : Fin 27) (fun _ => true)
              (goto (fun _ => (151 : Fin 168)))))
    | 151 =>
        -- E7: head var tag [f,f,f] → O; then E8.
        push (18 : Fin 27) (fun _ => false)
          (push (18 : Fin 27) (fun _ => false)
            (push (18 : Fin 27) (fun _ => false)
              (goto (fun _ => (152 : Fin 168)))))
    | 152 =>
        -- E8: lenH falses → O; exhaustion → E9.
        pop (22 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (153 : Fin 168)))
            (push (18 : Fin 27) (fun _ => false)
              (goto (fun _ => (152 : Fin 168)))))
    | 153 =>
        -- E9: lenPref terminator t → O; then E10.
        push (18 : Fin 27) (fun _ => true)
          (goto (fun _ => (154 : Fin 168)))
    | 154 =>
        -- E10: head digits MSB-first → O; exhaustion → **R_DRIVER** (walk
        -- continuation — the P5 rewiring; cellCycleTM halts here).
        pop (19 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (155 : Fin 168)))
            (push (18 : Fin 27)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (154 : Fin 168)))))
    | 155 =>
        -- R_DRIVER: pop TMARK2 fuel; exhaustion → BASE_TT (region end);
        -- some → SKEL_R (next cell).
        pop (4 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (156 : Fin 168)))
            (goto (fun _ => (157 : Fin 168))))
    | 156 =>
        -- BASE_TT: the foldr base case [t,f,f], pushed in stream order
        -- (outermost first) — the last bits of the walk. Then DRAIN.
        push (18 : Fin 27) (fun _ => true)
          (push (18 : Fin 27) (fun _ => false)
            (push (18 : Fin 27) (fun _ => false)
              (goto (fun _ => (158 : Fin 168)))))
    | 157 =>
        -- SKEL_R: foldr skeleton and-tag [f,t,f] before each cell.
        push (18 : Fin 27) (fun _ => false)
          (push (18 : Fin 27) (fun _ => true)
            (push (18 : Fin 27) (fun _ => false)
              (goto (fun _ => (137 : Fin 168)))))
    | 158 =>
        -- DRAIN: global drain-reversal — pop O → push SCRATCH; exhaustion →
        -- halt. scratch ends as the forward stream (D2/UPDATE 25).
        pop (18 : Fin 27) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            halt
            (push (10 : Fin 27)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (158 : Fin 168)))))
    | _ => halt

-- ================= harness (P6 idioms verbatim) =================

/-- wpStk: entry config over WalkPhase census slots (§9.34.C). Entry-relevant
slots only: 0 TAPE, 1 RUNW, 2 START, 3 ACCEPT, 5 TMARK, 7 BRUN; @4 (TMARK2),
@6 (RFWD) and all working slots start empty — the machine fills them. -/
def wpStk (tape runw start accept wrev tmark brun : List Bool) : Fin 27 → List Bool :=
  fun k => if k = 0 then tape else if k = 1 then runw else if k = 2 then start
    else if k = 3 then accept else if k = 4 then wrev else if k = 5 then tmark
    else if k = 7 then brun else []

/-- Ascribed projections (probe-multiplication lesson). -/
def tapeAtWP   (c : walkPhaseTM.Cfg) : List Bool := c.stk (0 : Fin 27)
def runwAtWP   (c : walkPhaseTM.Cfg) : List Bool := c.stk (1 : Fin 27)
def startAtWP  (c : walkPhaseTM.Cfg) : List Bool := c.stk (2 : Fin 27)
def acceptAtWP (c : walkPhaseTM.Cfg) : List Bool := c.stk (3 : Fin 27)
def tmark2AtWP (c : walkPhaseTM.Cfg) : List Bool := c.stk (4 : Fin 27)
def tmarkAtWP  (c : walkPhaseTM.Cfg) : List Bool := c.stk (5 : Fin 27)
def rfwdAtWP   (c : walkPhaseTM.Cfg) : List Bool := c.stk (6 : Fin 27)
def brunAtWP   (c : walkPhaseTM.Cfg) : List Bool := c.stk (7 : Fin 27)
def qAtWP      (c : walkPhaseTM.Cfg) : List Bool := c.stk (8 : Fin 27)
def accAtWP    (c : walkPhaseTM.Cfg) : List Bool := c.stk (9 : Fin 27)
def scrAtWP    (c : walkPhaseTM.Cfg) : List Bool := c.stk (10 : Fin 27)
def sAtWP      (c : walkPhaseTM.Cfg) : List Bool := c.stk (11 : Fin 27)
def pfAtWP     (c : walkPhaseTM.Cfg) : List Bool := c.stk (12 : Fin 27)
def ptAtWP     (c : walkPhaseTM.Cfg) : List Bool := c.stk (13 : Fin 27)
def strAtWP    (c : walkPhaseTM.Cfg) : List Bool := c.stk (14 : Fin 27)
def psvAtWP    (c : walkPhaseTM.Cfg) : List Bool := c.stk (15 : Fin 27)
def constAtWP  (c : walkPhaseTM.Cfg) : List Bool := c.stk (16 : Fin 27)
def ctrAtWP    (c : walkPhaseTM.Cfg) : List Bool := c.stk (17 : Fin 27)
def oAtWP      (c : walkPhaseTM.Cfg) : List Bool := c.stk (18 : Fin 27)
def mfAtWP     (c : walkPhaseTM.Cfg) : List Bool := c.stk (10 : Fin 27)
def hAtWP      (c : walkPhaseTM.Cfg) : List Bool := c.stk (19 : Fin 27)
def sumcAtWP   (c : walkPhaseTM.Cfg) : List Bool := c.stk (21 : Fin 27)
def lenhAtWP   (c : walkPhaseTM.Cfg) : List Bool := c.stk (22 : Fin 27)
def rsAtWP     (c : walkPhaseTM.Cfg) : List Bool := c.stk (25 : Fin 27)
def sumsvAtWP  (c : walkPhaseTM.Cfg) : List Bool := c.stk (8 : Fin 27)
def sumsAtWP   (c : walkPhaseTM.Cfg) : List Bool := c.stk (20 : Fin 27)
def lensAtWP   (c : walkPhaseTM.Cfg) : List Bool := c.stk (23 : Fin 27)
def rcAtWP     (c : walkPhaseTM.Cfg) : List Bool := c.stk (24 : Fin 27)
def blankAtWP  (c : walkPhaseTM.Cfg) : List Bool := c.stk (26 : Fin 27)
def labelAtWP  (c : walkPhaseTM.Cfg) : Option (Fin 168) := c.l

/-- Step count until halt (None if maxN exhausted first) — P2/P5/P6 idiom. -/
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
partial def finalWP (cfg : walkPhaseTM.Cfg) (maxN : Nat := 1600) :
    Option walkPhaseTM.Cfg :=
  if maxN = 0 then none
  else match walkPhaseTM.step cfg with
    | none => some cfg
    | some c' => finalWP c' (maxN - 1)

-- ================= expected values (q=3, |w|=2, s=2, T=2, B=2) =================

/-- PF = bin(q+1) = bin(4) LSB-first — the exact P1/P2 literal. -/
def wpPF : List Bool := [false, false, true]
/-- PT = bin(q+2) = bin(5) LSB-first. -/
def wpPT : List Bool := [true, false, true]
/-- STR = bin(q+3) = bin(6) LSB-first. -/
def wpSTR : List Bool := [false, true, true]
/-- P_sv = bin(s+1) = bin(3) LSB-first (s=2): 3 = 11b -> [t,t]. -/
def wpPSV : List Bool := [true, true]
/-- RFWD = w forward = [t,f] (repair reverses WREV=[f,t]). -/
def wpRFWD : List Bool := [true, false]
/-- 2-marker lists (T=2 / B=2 / |w|=2 / s=2). -/
def wpM : List Bool := [false, false]
/-- TAPE residue below the peel point — untouched by the prelude. -/
def wpResidue : List Bool := [false, true, false]
/-- Entry tape head-first: encLenUnary(3) ++ blankBlock(b) ++ residue. -/
def wpTape (b : Bool) : List Bool :=
  [false, false, false, true] ++ [true, b] ++ wpResidue

-- ================= expected O stream (P2 literals verbatim) =================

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

-- ================= expected region-A values (P3 literals verbatim) =================

/-- |w|=2, w=[t,f] stream: skel ++ special(22,18,21) ++ skel ++ A_f(28,24) ++ skel ++ A_true(35,30) ++ skel ++ A_w(41,36) ++ skel ++ A_w(46,42). -/
def raStreamA2 : List Bool := [false, true, false, false, true, false, false, false, false, false, false, false, false, false, true, true, false, true, true, false, false, true, false, false, false, false, false, false, false, false, false, true, true, false, false, true, false, false, false, false, false, false, false, false, false, true, true, false, true, false, true, false, true, false, false, true, false, false, false, false, false, false, false, false, false, true, true, true, true, false, false, false, false, true, false, false, false, false, false, false, false, false, true, true, true, false, false, false, false, true, false, false, true, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, true, true, false, false, true, false, false, false, false, false, false, false, false, true, true, true, true, true, false, false, true, false, false, true, false, false, false, false, false, false, false, false, false, false, true, true, false, true, false, false, true, false, false, true, false, false, false, false, false, false, false, false, false, true, true, false, false, true, false, false, false, true, false, false, true, false, false, false, false, false, false, false, false, false, false, true, true, false, true, true, true, false, false, false, true, false, false, false, false, false, false, false, false, false, true, true, false, true, false, true, false]

/-- Final counter, |w|=2: headIdx(7) = bin(48) LSB-first — region B handoff. -/
def raCtrA2 : List Bool := [false, false, false, false, true, true]

-- ================= expected region-B values (P4 literals verbatim) =================

/-- B = 2: heads 48, 54 (entry Ctr bin(48), stride 6). 2 × 28 = 56 bits. -/
def rbStreamB2 : List Bool :=
  [false, true, false, false, true, false, true, false, false, false, false, true, false, false, false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, true, false, false, true, false, true, false, false, false, false, true, false, false, false, false, false, false, false, false, false, true, true, true, false, true, true, false]

/-- Final counter after B=2: 48 + 12 = bin(60) LSB-first. -/
def rbCtrB2 : List Bool := [false, false, true, true, true, true]

-- ================= criterion-A instance defs (P5 probe-regionr.lean verbatim) =================

/-- Concrete minimal SimpleTM for the criterion-A instance pin: only q, blank
and start are inspected by gadget_initial_partial (delta/accept are never
evaluated on the initial family). -/
def probeTM : SimpleTM where
  q := 3
  start := ⟨2, by decide⟩
  accept := ⟨0, by decide⟩
  blank := false
  delta := fun _ _ => (⟨0, by decide⟩, false, HeadDir.L)

/-- x₀ = replicate |w| false ++ [true] ++ w with w = [t,f], |w| = 2
(§9.33.A instantiation; n = 7, B = 2). -/
def x0Probe : BitString := [false, false, true, true, false]

/-- Final counter after region R: bin(78) LSB-first (60 + 3·6; P5's rrCtrFinal
verbatim). y-independent: the SumC/carryC chain never reads CONST. -/
def wpCtrR78 : List Bool := [false, true, true, true, false, false, true]

-- ================= configs =================

/-- WP(b): prelude entry mirroring setupTM-halt (§9.34.A), q=3 tape with blank
bit b; RUNW/START/TMARK/BRUN = 2 markers each; working slots empty. -/
def cfgWP (b : Bool) : walkPhaseTM.Cfg :=
  ⟨some (0 : Fin 168), (none, none, none, false, false),
    wpStk (wpTape b) wpM wpM [] [false, true] wpM wpM⟩

-- ================= pass-3 A-zone scan (gate-1: authoritative before pinning) =================

#eval haltStep walkPhaseTM 1600 (cfgWP false)   -- predicted 1498 = 250 + 1 + 4 drain + 424 A + 1 catchall
#eval haltStep walkPhaseTM 1600 (cfgWP true)    -- predicted 1498 (PROVISIONAL — PT instance may diverge; scan-authoritative)

/-- Compact per-step dump: label, carries, key slots, O length. -/
def wpDumpLine (n : Nat) (c : walkPhaseTM.Cfg) : String :=
  s!"^{n} lbl={labelAtWP c} sig=[{c.var.1},{c.var.2.1},{c.var.2.2.1},{c.var.2.2.2.1},{c.var.2.2.2.2}] Ctr={ctrAtWP c} CONST={constAtWP c} STR={strAtWP c} TMARK={tmarkAtWP c} TMARK2={tmark2AtWP c} RUNW={runwAtWP c} BRUN={brunAtWP c} MF={mfAtWP c} H={hAtWP c} SC={sumcAtWP c} LH={lenhAtWP c} RS={rsAtWP c} SCR={sAtWP c} SV={sumsvAtWP c} SS={sumsAtWP c} LS={lensAtWP c} RC={rcAtWP c} O.len={(oAtWP c).length}"

#eval do
  for b in [false, true] do
    let cfg := cfgWP b
    IO.println s!"=== WP({b}) pass-5 scan (cluster zone + drain terminus) ==="
    let mut cur : Option walkPhaseTM.Cfg := some cfg
    let mut n := 0
    while n < 1600 && cur.isSome do
      n := n + 1
      cur := walkPhaseTM.step cur.get!
      if (n >= 782 && n <= 800) || (n >= 1490 && n <= 1500) then
        IO.println (match cur with
          | none => s!"^{n} HALTED"
          | some c' => wpDumpLine n c')
    IO.println s!"WP({b}): haltStep={haltStep walkPhaseTM 1600 cfg}"
    match finalWP cfg with
    | none => IO.println s!"WP({b}): did not halt within budget"
    | some fin =>
        IO.println s!"WP({b}): FINAL Ctr={ctrAtWP fin} CONST={constAtWP fin} O.len={(oAtWP fin).length}"
        IO.println s!"WP({b}):   RUNW={runwAtWP fin} MF={mfAtWP fin} STR={strAtWP fin} PF={pfAtWP fin} PT={ptAtWP fin} PSV={psvAtWP fin}"
        IO.println s!"WP({b}):   TMARK={tmarkAtWP fin} TMARK2={tmark2AtWP fin} RFWD={rfwdAtWP fin} TAPE={tapeAtWP fin} BLANK={blankAtWP fin} label={labelAtWP fin}"

-- ================= pins (native_decide; N = scan-authoritative) =================

/-- Q = 3 peeled qBlock markers (terminator dropped). -/
def wpQ3 : List Bool := [false, false, false]

/-- **WP full-chain halt, blank=false.** Exactly 1498 steps — exact ledger:
prelude+L+A 679 + region B 105 + catchall hop 1 (D-E boundary, ^[784]) +
R-MAT cluster 9 (branch 1 + PF drain 4 + dual-push 4; P6 ledger verbatim) +
region R 705 (P5's scan-authoritative count; entry contract ^[793] ≡ cfgRR
slot-by-slot — fuel value-insensitive per R_DRIVER's presence-only branch). -/
theorem wp_halt_false : haltStep walkPhaseTM 1600 (cfgWP false) = some 1498 := by
  native_decide

/-- **WP full-chain halt, blank=true.** PROVISIONAL same count — region B is
blank-independent, but R's CONST=PT changes the y digits feeding FIN's carry
branches; scan-authoritative (reconcile after first scan). -/
theorem wp_halt_true : haltStep walkPhaseTM 1600 (cfgWP true) = some 1498 := by
  native_decide


/-- **WP peels + ACC seed, ^[6].** qBlock → Q markers, blankBlock → BLANK@26,
PEEL_BLANK's exit chain seeds ACC@9 := [false] (the P1 harness contract),
TAPE = residue only. -/
theorem wp_peels_false :
    Option.map qAtWP ((flip bind walkPhaseTM.step)^[6] (cfgWP false)) = some wpQ3 ∧
    Option.map accAtWP ((flip bind walkPhaseTM.step)^[6] (cfgWP false)) = some [false] ∧
    Option.map blankAtWP ((flip bind walkPhaseTM.step)^[6] (cfgWP false)) = some [false] ∧
    Option.map tapeAtWP ((flip bind walkPhaseTM.step)^[6] (cfgWP false)) = some wpResidue := by
  native_decide

/-- **WP conversion exit, ^[81].** PF/PT/STR parked at the P1 literals; ACC@9
still holds the bin(6) residue — PARK_STR_B's copy-park RESTORE idiom captured
(the correction-#6 landmine); ACC_DRAIN is next. -/
theorem wp_conv_exit_false :
    Option.map pfAtWP ((flip bind walkPhaseTM.step)^[81] (cfgWP false)) = some wpPF ∧
    Option.map ptAtWP ((flip bind walkPhaseTM.step)^[81] (cfgWP false)) = some wpPT ∧
    Option.map strAtWP ((flip bind walkPhaseTM.step)^[81] (cfgWP false)) = some wpSTR ∧
    Option.map accAtWP ((flip bind walkPhaseTM.step)^[81] (cfgWP false)) = some [false, true, true] := by
  native_decide

/-- **WP repair exit, ^[88].** Correction #5 end-to-end: WREV@4=[f,t] drained
into RFWD@6=[t,f] (w forward); slot @4 freed for TMARK2. -/
theorem wp_repair_false :
    Option.map rfwdAtWP ((flip bind walkPhaseTM.step)^[88] (cfgWP false)) = some wpRFWD ∧
    Option.map tmark2AtWP ((flip bind walkPhaseTM.step)^[88] (cfgWP false)) = some [] := by
  native_decide

/-- **WP dup exit + PSV seed, ^[94].** TMARK2@4 = TMARK@5 = [f,f] (copy for
region R + restore for region-L fuel); DUP_B's exhaustion arm seeds
P_acc@15 := [false] before PSV CP_A. -/
theorem wp_dup_false :
    Option.map tmark2AtWP ((flip bind walkPhaseTM.step)^[94] (cfgWP false)) = some wpM ∧
    Option.map tmarkAtWP ((flip bind walkPhaseTM.step)^[94] (cfgWP false)) = some wpM ∧
    Option.map psvAtWP ((flip bind walkPhaseTM.step)^[94] (cfgWP false)) = some [false] := by
  native_decide

/-- **WP prelude exit / L entry, ^[123].** PSV LOOP exhaustion now transitions
to L-BRANCH(36) instead of halting: label=36 with the pass-1 final state
(patterns + P_sv parked, markers intact, BLANK/TAPE as parked). -/
theorem wp_l_entry_false :
    Option.map labelAtWP ((flip bind walkPhaseTM.step)^[123] (cfgWP false)) = some (some 36) ∧
    Option.map pfAtWP ((flip bind walkPhaseTM.step)^[123] (cfgWP false)) = some wpPF ∧
    Option.map ptAtWP ((flip bind walkPhaseTM.step)^[123] (cfgWP false)) = some wpPT ∧
    Option.map strAtWP ((flip bind walkPhaseTM.step)^[123] (cfgWP false)) = some wpSTR ∧
    Option.map psvAtWP ((flip bind walkPhaseTM.step)^[123] (cfgWP false)) = some wpPSV ∧
    Option.map tmarkAtWP ((flip bind walkPhaseTM.step)^[123] (cfgWP false)) = some wpM ∧
    Option.map blankAtWP ((flip bind walkPhaseTM.step)^[123] (cfgWP false)) = some [false] ∧
    Option.map tapeAtWP ((flip bind walkPhaseTM.step)^[123] (cfgWP false)) = some wpResidue := by
  native_decide

/-- **WP prelude exit / L entry, blank=true.** Same transition; BLANK=[true]. -/
theorem wp_l_entry_true :
    Option.map labelAtWP ((flip bind walkPhaseTM.step)^[123] (cfgWP true)) = some (some 36) ∧
    Option.map blankAtWP ((flip bind walkPhaseTM.step)^[123] (cfgWP true)) = some [true] := by
  native_decide

-- ================= pass-2 L-zone pins (all N scan-authoritative) =================

/-- **Cluster exit, ^[132].** Selection materialized: CONST@16 = PF (blank=false);
PF/PT both preserved by the dual-push; SCR drained; STR untouched. -/
theorem wp_cluster_exit_false :
    Option.map labelAtWP ((flip bind walkPhaseTM.step)^[132] (cfgWP false)) = some (some 159) ∧
    Option.map constAtWP ((flip bind walkPhaseTM.step)^[132] (cfgWP false)) = some wpPF ∧
    Option.map pfAtWP ((flip bind walkPhaseTM.step)^[132] (cfgWP false)) = some wpPF ∧
    Option.map ptAtWP ((flip bind walkPhaseTM.step)^[132] (cfgWP false)) = some wpPT ∧
    Option.map scrAtWP ((flip bind walkPhaseTM.step)^[132] (cfgWP false)) = some [] ∧
    Option.map strAtWP ((flip bind walkPhaseTM.step)^[132] (cfgWP false)) = some wpSTR := by
  native_decide

/-- **Cluster exit, blank=true.** CONST@16 = PT — the selection dispatch works. -/
theorem wp_cluster_exit_true :
    Option.map labelAtWP ((flip bind walkPhaseTM.step)^[132] (cfgWP true)) = some (some 159) ∧
    Option.map constAtWP ((flip bind walkPhaseTM.step)^[132] (cfgWP true)) = some wpPT := by
  native_decide

/-- **CTR_SEED exit, ^[140].** Correction #7 end-to-end: Ctr@17 = bin(q+3) seeded
from STR via the two-pass dupTM idiom; STR@14 preserved for region A; carries
c4/c5 reset false (P2 entry σ contract — cell 0 inherits them); TMARK intact. -/
theorem wp_seed_exit :
    Option.map labelAtWP ((flip bind walkPhaseTM.step)^[140] (cfgWP false)) = some (some 59) ∧
    Option.map ctrAtWP ((flip bind walkPhaseTM.step)^[140] (cfgWP false)) = some wpSTR ∧
    Option.map strAtWP ((flip bind walkPhaseTM.step)^[140] (cfgWP false)) = some wpSTR ∧
    Option.map scrAtWP ((flip bind walkPhaseTM.step)^[140] (cfgWP false)) = some [] ∧
    Option.map tmarkAtWP ((flip bind walkPhaseTM.step)^[140] (cfgWP false)) = some wpM ∧
    Option.map (fun c => c.var.2.2.2.1) ((flip bind walkPhaseTM.step)^[140] (cfgWP false)) = some false ∧
    Option.map (fun c => c.var.2.2.2.2) ((flip bind walkPhaseTM.step)^[140] (cfgWP false)) = some false := by
  native_decide

/-- **Cell-0 done, ^[191].** Counter advanced bin(6) → bin(12) = 6+6 (stride add);
O.len = 31 = skel(3) ++ unit₁₀(28); one TMARK consumed. -/
theorem wp_cell0_done :
    Option.map labelAtWP ((flip bind walkPhaseTM.step)^[191] (cfgWP false)) = some (some 59) ∧
    Option.map ctrAtWP ((flip bind walkPhaseTM.step)^[191] (cfgWP false)) = some [false, false, true, true] ∧
    Option.map (fun c => (oAtWP c).length) ((flip bind walkPhaseTM.step)^[191] (cfgWP false)) = some 31 ∧
    Option.map tmarkAtWP ((flip bind walkPhaseTM.step)^[191] (cfgWP false)) = some [false] := by
  native_decide

/-- **L exit / CONST_DRAIN_A entry, ^[251].** The pass-2 frontier state, now
mid-walk: label=161 with L's full output parked — O@18 = reverse(P2 stream),
Ctr hands off bin(18), CONST still holds the selection residue (the drain is
next). Everything else as pinned at pass-2 halt. -/
theorem wp_l_exit_false :
    Option.map labelAtWP ((flip bind walkPhaseTM.step)^[251] (cfgWP false)) = some (some 161) ∧
    Option.map oAtWP ((flip bind walkPhaseTM.step)^[251] (cfgWP false)) = some (List.reverse rlStreamFalse) ∧
    Option.map ctrAtWP ((flip bind walkPhaseTM.step)^[251] (cfgWP false)) = some [false, true, false, false, true] ∧
    Option.map constAtWP ((flip bind walkPhaseTM.step)^[251] (cfgWP false)) = some wpPF ∧
    Option.map strAtWP ((flip bind walkPhaseTM.step)^[251] (cfgWP false)) = some wpSTR ∧
    Option.map pfAtWP ((flip bind walkPhaseTM.step)^[251] (cfgWP false)) = some wpPF ∧
    Option.map ptAtWP ((flip bind walkPhaseTM.step)^[251] (cfgWP false)) = some wpPT ∧
    Option.map psvAtWP ((flip bind walkPhaseTM.step)^[251] (cfgWP false)) = some wpPSV ∧
    Option.map tmarkAtWP ((flip bind walkPhaseTM.step)^[251] (cfgWP false)) = some [] ∧
    Option.map tmark2AtWP ((flip bind walkPhaseTM.step)^[251] (cfgWP false)) = some wpM ∧
    Option.map blankAtWP ((flip bind walkPhaseTM.step)^[251] (cfgWP false)) = some [false] ∧
    Option.map tapeAtWP ((flip bind walkPhaseTM.step)^[251] (cfgWP false)) = some wpResidue := by
  native_decide

/-- **L exit, blank=true.** Same boundary; O residue = reverse(P2 true stream). -/
theorem wp_l_exit_true :
    Option.map labelAtWP ((flip bind walkPhaseTM.step)^[251] (cfgWP true)) = some (some 161) ∧
    Option.map oAtWP ((flip bind walkPhaseTM.step)^[251] (cfgWP true)) = some (List.reverse rlStreamTrue) ∧
    Option.map constAtWP ((flip bind walkPhaseTM.step)^[251] (cfgWP true)) = some wpPT ∧
    Option.map blankAtWP ((flip bind walkPhaseTM.step)^[251] (cfgWP true)) = some [true] := by
  native_decide


-- ================= pass-3 A-zone pins (all N predicted; scan-authoritative) =================

/-- **CONST_DRAIN_A boundary.** ^[251]: drain entry with residue intact;
^[255]: A-ENTRY reached — CONST@16 empty (P3's entry contract), RUNW still
[f,f] (ENTRY hasn't popped), O.len = 66 (L residue; A appends above it). -/
theorem wp_const_drain :
    Option.map constAtWP ((flip bind walkPhaseTM.step)^[251] (cfgWP false)) = some wpPF ∧
    Option.map labelAtWP ((flip bind walkPhaseTM.step)^[255] (cfgWP false)) = some (some 79) ∧
    Option.map constAtWP ((flip bind walkPhaseTM.step)^[255] (cfgWP false)) = some [] ∧
    Option.map runwAtWP ((flip bind walkPhaseTM.step)^[255] (cfgWP false)) = some wpM ∧
    Option.map (fun c => (oAtWP c).length) ((flip bind walkPhaseTM.step)^[255] (cfgWP false)) = some 66 := by
  native_decide

/-- **A exit / B-DRIVER entry, ^[679].** The pass-3 frontier state, now
mid-walk: label=130 with A's full output parked — O@18 = reverse(raStreamA2) ++
L residue (275 bits), Ctr hands off bin(48) = raCtrA2 (the §9.34.E chain),
RUNW/GENFUEL slot consumed, TMARK2 intact for R. Slot cleanliness derived from
A's own drain discipline: E8 drains lenH@22, E10 drains H@19, NEWCTR drains
SumC@21, RESTORE_S drains Rs@25 — all [] at the last cell's exhaustion (scan-
confirmed; pinned as boundary facts). -/
theorem wp_a_exit_false :
    Option.map labelAtWP ((flip bind walkPhaseTM.step)^[679] (cfgWP false)) = some (some 130) ∧
    Option.map oAtWP ((flip bind walkPhaseTM.step)^[679] (cfgWP false)) =
      some (List.reverse raStreamA2 ++ List.reverse rlStreamFalse) ∧
    Option.map ctrAtWP ((flip bind walkPhaseTM.step)^[679] (cfgWP false)) = some raCtrA2 ∧
    Option.map runwAtWP ((flip bind walkPhaseTM.step)^[679] (cfgWP false)) = some [] ∧
    Option.map mfAtWP ((flip bind walkPhaseTM.step)^[679] (cfgWP false)) = some [] ∧
    Option.map tmark2AtWP ((flip bind walkPhaseTM.step)^[679] (cfgWP false)) = some wpM ∧
    Option.map hAtWP ((flip bind walkPhaseTM.step)^[679] (cfgWP false)) = some [] ∧
    Option.map sumcAtWP ((flip bind walkPhaseTM.step)^[679] (cfgWP false)) = some [] ∧
    Option.map lenhAtWP ((flip bind walkPhaseTM.step)^[679] (cfgWP false)) = some [] ∧
    Option.map rsAtWP ((flip bind walkPhaseTM.step)^[679] (cfgWP false)) = some [] := by
  native_decide

/-- **A exit, blank=true.** Same boundary; O residue differs. -/
theorem wp_a_exit_true :
    Option.map labelAtWP ((flip bind walkPhaseTM.step)^[679] (cfgWP true)) = some (some 130) ∧
    Option.map oAtWP ((flip bind walkPhaseTM.step)^[679] (cfgWP true)) =
      some (List.reverse raStreamA2 ++ List.reverse rlStreamTrue) ∧
    Option.map ctrAtWP ((flip bind walkPhaseTM.step)^[679] (cfgWP true)) = some raCtrA2 := by
  native_decide

/-- **R-MAT entry / D-E boundary, ^[784].** The pass-4 frontier state: label=
R-BRANCH(132) with the B→R handoff parked — TMARK2=[t,f,f] (boundary marker
true per §9.34.D-D; R_DRIVER branches on presence only, value-insensitive),
BRUN consumed, Ctr = bin(60) = rbCtrB2 (§9.34.E chain), O@18 = reverse(B) ++
reverse(A) ++ L residue (331 bits ≡ P5's rrPrior.reverse — the integration
test), STR/PF/PT parked, CONST/MODE-GENFUEL slot empty (**§G item 1: GENFUEL@10
is the DRAIN SCRATCH — provably [] here and untouched by B and the R-MAT
cluster**), working stacks drained (H/SumC/lenH/Rs pinned ^[679]; SumS/lenS/Rc
drained by A's E5/E3/RESTORE_C discipline). -/
theorem wp_rmat_entry_false :
    Option.map labelAtWP ((flip bind walkPhaseTM.step)^[784] (cfgWP false)) = some (some 132) ∧
    Option.map tmark2AtWP ((flip bind walkPhaseTM.step)^[784] (cfgWP false)) = some [true, false, false] ∧
    Option.map brunAtWP ((flip bind walkPhaseTM.step)^[784] (cfgWP false)) = some [] ∧
    Option.map ctrAtWP ((flip bind walkPhaseTM.step)^[784] (cfgWP false)) = some rbCtrB2 ∧
    Option.map oAtWP ((flip bind walkPhaseTM.step)^[784] (cfgWP false)) =
      some (List.reverse rbStreamB2 ++ List.reverse raStreamA2 ++ List.reverse rlStreamFalse) ∧
    Option.map strAtWP ((flip bind walkPhaseTM.step)^[784] (cfgWP false)) = some wpSTR ∧
    Option.map pfAtWP ((flip bind walkPhaseTM.step)^[784] (cfgWP false)) = some wpPF ∧
    Option.map ptAtWP ((flip bind walkPhaseTM.step)^[784] (cfgWP false)) = some wpPT ∧
    Option.map constAtWP ((flip bind walkPhaseTM.step)^[784] (cfgWP false)) = some [] ∧
    Option.map mfAtWP ((flip bind walkPhaseTM.step)^[784] (cfgWP false)) = some [] ∧
    Option.map sAtWP ((flip bind walkPhaseTM.step)^[784] (cfgWP false)) = some [] ∧
    Option.map sumsAtWP ((flip bind walkPhaseTM.step)^[784] (cfgWP false)) = some [] ∧
    Option.map lensAtWP ((flip bind walkPhaseTM.step)^[784] (cfgWP false)) = some [] ∧
    Option.map rcAtWP ((flip bind walkPhaseTM.step)^[784] (cfgWP false)) = some [] ∧
    Option.map startAtWP ((flip bind walkPhaseTM.step)^[784] (cfgWP false)) = some wpM ∧
    Option.map tapeAtWP ((flip bind walkPhaseTM.step)^[784] (cfgWP false)) = some wpResidue ∧
    Option.map blankAtWP ((flip bind walkPhaseTM.step)^[784] (cfgWP false)) = some [false] := by
  native_decide

/-- **R-MAT entry, blank=true.** Same boundary; CONST will materialize from PT. -/
theorem wp_rmat_entry_true :
    Option.map labelAtWP ((flip bind walkPhaseTM.step)^[784] (cfgWP true)) = some (some 132) ∧
    Option.map tmark2AtWP ((flip bind walkPhaseTM.step)^[784] (cfgWP true)) = some [true, false, false] ∧
    Option.map ctrAtWP ((flip bind walkPhaseTM.step)^[784] (cfgWP true)) = some rbCtrB2 ∧
    Option.map oAtWP ((flip bind walkPhaseTM.step)^[784] (cfgWP true)) =
      some (List.reverse rbStreamB2 ++ List.reverse raStreamA2 ++ List.reverse rlStreamTrue) ∧
    Option.map blankAtWP ((flip bind walkPhaseTM.step)^[784] (cfgWP true)) = some [true] := by
  native_decide

/-- **R-MAT exit / R-DRIVER entry, ^[793].** The cluster ran: CONST materialized
from PF (blank=false → symClause var(false); bin(4) LSB-first = P5's rrConstPF),
SCR drained, PF preserved by the dual-push, label = R_DRIVER(155). This state ≡
P5's cfgRR slot-by-slot (fuel value differs — presence-identical; σ untouched by
the cluster's `(fun _ h => h)` continuations) → region R transfers at exactly
P5's 705 steps. -/
theorem wp_rmat_exit_false :
    Option.map labelAtWP ((flip bind walkPhaseTM.step)^[793] (cfgWP false)) = some (some 155) ∧
    Option.map constAtWP ((flip bind walkPhaseTM.step)^[793] (cfgWP false)) = some wpPF ∧
    Option.map sAtWP ((flip bind walkPhaseTM.step)^[793] (cfgWP false)) = some [] ∧
    Option.map mfAtWP ((flip bind walkPhaseTM.step)^[793] (cfgWP false)) = some [] ∧
    Option.map pfAtWP ((flip bind walkPhaseTM.step)^[793] (cfgWP false)) = some wpPF ∧
    Option.map ctrAtWP ((flip bind walkPhaseTM.step)^[793] (cfgWP false)) = some rbCtrB2 ∧
    Option.map tmark2AtWP ((flip bind walkPhaseTM.step)^[793] (cfgWP false)) = some [true, false, false] := by
  native_decide

/-- **R-MAT exit, blank=true.** CONST materialized from PT (bin(5) LSB-first). -/
theorem wp_rmat_exit_true :
    Option.map labelAtWP ((flip bind walkPhaseTM.step)^[793] (cfgWP true)) = some (some 155) ∧
    Option.map constAtWP ((flip bind walkPhaseTM.step)^[793] (cfgWP true)) = some wpPT ∧
    Option.map sAtWP ((flip bind walkPhaseTM.step)^[793] (cfgWP true)) = some [] ∧
    Option.map pfAtWP ((flip bind walkPhaseTM.step)^[793] (cfgWP true)) = some wpPF ∧
    Option.map ptAtWP ((flip bind walkPhaseTM.step)^[793] (cfgWP true)) = some wpPT := by
  native_decide

/-- **Criterion A — the atomic lemma, blank=false.** After region R + BASE_TT +
global drain-reversal, the final SCRATCH (GENFUEL slot @10, §G item 1) equals
the real encoder's output on the concrete instance: `encodeFormula
(gadget_initial_partial probeTM 2 7 x0Probe)` (467 bits). Obligation 2's proof
home at instance level; integration test of the P2⊕P3⊕P4 pinned segments
carried in the O preload (≡ P5's rr_criterion_a, now on the assembled walk). -/
theorem wp5_oracle_false :
    Option.map mfAtWP ((flip bind walkPhaseTM.step)^[1498] (cfgWP false)) =
      some (encodeFormula (gadget_initial_partial probeTM 2 7 x0Probe)) := by
  native_decide

/-- **WP full-chain final, blank=false.** Halted at ^[1498]: O drained ([]),
TMARK2 fuel consumed ([]), Ctr = bin(78) (§9.34.E chain complete:
bin(18)→bin(48)→bin(60)→bin(78)), CONST self-maintained (RESTORE_C per cell),
STR/PF/PT parked, frozen slots + TAPE residue intact, SCRATCH = the formula
(criterion-A pin above). -/
theorem wp5_final_false :
    Option.map labelAtWP ((flip bind walkPhaseTM.step)^[1498] (cfgWP false)) = some none ∧
    Option.map oAtWP ((flip bind walkPhaseTM.step)^[1498] (cfgWP false)) = some [] ∧
    Option.map tmark2AtWP ((flip bind walkPhaseTM.step)^[1498] (cfgWP false)) = some [] ∧
    Option.map ctrAtWP ((flip bind walkPhaseTM.step)^[1498] (cfgWP false)) = some wpCtrR78 ∧
    Option.map constAtWP ((flip bind walkPhaseTM.step)^[1498] (cfgWP false)) = some wpPF ∧
    Option.map strAtWP ((flip bind walkPhaseTM.step)^[1498] (cfgWP false)) = some wpSTR ∧
    Option.map pfAtWP ((flip bind walkPhaseTM.step)^[1498] (cfgWP false)) = some wpPF ∧
    Option.map ptAtWP ((flip bind walkPhaseTM.step)^[1498] (cfgWP false)) = some wpPT ∧
    Option.map startAtWP ((flip bind walkPhaseTM.step)^[1498] (cfgWP false)) = some wpM ∧
    Option.map acceptAtWP ((flip bind walkPhaseTM.step)^[1498] (cfgWP false)) = some [] ∧
    Option.map tapeAtWP ((flip bind walkPhaseTM.step)^[1498] (cfgWP false)) = some wpResidue ∧
    Option.map blankAtWP ((flip bind walkPhaseTM.step)^[1498] (cfgWP false)) = some [false] ∧
    Option.map sAtWP ((flip bind walkPhaseTM.step)^[1498] (cfgWP false)) = some [] := by
  native_decide

/-- **WP full-chain final, blank=true.** Structural completion — the PT instance
has no encoder oracle pin (P5 verified the PF/criterion-A instance only). Ctr =
bin(78) is y-independent (the SumC/carryC chain never reads CONST); fuel
consumed; O drained. SCRATCH content differs (PT-based formula) — unpinned by
design, documented in §9.35.L. -/
theorem wp5_final_true :
    Option.map labelAtWP ((flip bind walkPhaseTM.step)^[1498] (cfgWP true)) = some none ∧
    Option.map oAtWP ((flip bind walkPhaseTM.step)^[1498] (cfgWP true)) = some [] ∧
    Option.map tmark2AtWP ((flip bind walkPhaseTM.step)^[1498] (cfgWP true)) = some [] ∧
    Option.map ctrAtWP ((flip bind walkPhaseTM.step)^[1498] (cfgWP true)) = some wpCtrR78 ∧
    Option.map constAtWP ((flip bind walkPhaseTM.step)^[1498] (cfgWP true)) = some wpPT ∧
    Option.map blankAtWP ((flip bind walkPhaseTM.step)^[1498] (cfgWP true)) = some [true] := by
  native_decide


-- ================= §Correspondence: machine ≡ StreamModel generators (§9.36.I step 4) =================
-- Three-way tie at instance level. The existing wp_* pins tie the machine to hand
-- literals (rlStreamFalse / raStreamA2 / rbStreamB2); StreamModel.lean's sm_* pins tie
-- the generators to encodeFormula(gadget_initial_partial). These pins close the loop —
-- machine O-stack / DRAIN residue ↔ generator outputs directly — so the chain
--   machine ≡ literal ≡ generator ≡ encoder
-- is fully pinned with no gaps, and the correspondence layer required by U-4's
-- dependency direction (PvsNP → StreamModel → WalkPhase correspondence) exists.
-- All regression data per §9.36.E — never theorem assumptions.

/-- x₀ bridge: the harness literal equals StreamModel's encodeLenPref form. -/
theorem corr_x0_tie : x0Probe = smX0 [true, false] := by native_decide

/-- **L exit ^[251], machine O ≡ generator (blank=false).** Direct machine↔model tie
    for region L; wp_l_exit_false ties the same residue to the hand literal. -/
theorem corr_l_exit_o :
    Option.map oAtWP ((flip bind walkPhaseTM.step)^[251] (cfgWP false)) =
      some (List.reverse (smGenL probeTM 2 7 false)) := by native_decide

/-- **L exit ^[251], machine O ≡ generator (blank=true).** CONST materialization on the
    tape side: the true-run L stream uses blank=true sym indices via {probeTM with
    blank := true} — the same structure-update convention as StreamModel's
    sm_full_blank_true_encoder. -/
theorem corr_l_exit_o_true :
    Option.map oAtWP ((flip bind walkPhaseTM.step)^[251] (cfgWP true)) =
      some (List.reverse (smGenL { probeTM with blank := true } 2 7 true)) := by
  native_decide

/-- **A exit ^[679], machine O ≡ generators.** Stack order: reverse(A) ++ reverse(L),
    matching wp_a_exit_false's literal shape. -/
theorem corr_a_exit_o :
    Option.map oAtWP ((flip bind walkPhaseTM.step)^[679] (cfgWP false)) =
      some (List.reverse (smGenA probeTM 2 7 [true, false]) ++
            List.reverse (smGenL probeTM 2 7 false)) := by native_decide

/-- **R-MAT entry ^[784], machine O ≡ generators.** reverse(B) ++ reverse(A) ++
    reverse(L) = reverse(genL ++ genA ++ genB) — the full prior-residue stack that
    wp_rmat_entry_false pins against the hand literals. -/
theorem corr_rmat_entry_o :
    Option.map oAtWP ((flip bind walkPhaseTM.step)^[784] (cfgWP false)) =
      some (List.reverse (smGenB probeTM 2 7 [true, false]) ++
            List.reverse (smGenA probeTM 2 7 [true, false]) ++
            List.reverse (smGenL probeTM 2 7 false)) := by native_decide

/-- **Prior-residue decomposition.** The harness literals concatenate to the model
    generators in forward order: 331 bits = L 66 + A 209 + B 56. Pure StreamModel↔literal
    tie (no machine run) — localizes any mismatch to literal-vs-generator arithmetic. -/
theorem corr_prior_decomp :
    rlStreamFalse ++ raStreamA2 ++ rbStreamB2 =
      smGenL probeTM 2 7 false ++ smGenA probeTM 2 7 [true, false] ++
        smGenB probeTM 2 7 [true, false] := by native_decide

/-- **Model anchor at the real fixture.** StreamModel's anchor was pinned against the
    in-file smTestTM; this re-pins it against probeTM + x0Probe so the probe-side chain
    terminates at the model layer. -/
theorem corr_full_anchor :
    smFullStream probeTM 2 7 [true, false] false =
      encodeFormula (gadget_initial_partial probeTM 2 7 x0Probe) := by native_decide

/-- **DRAIN inversion, blank=false.** The final MF@10 residue (§G item 1: GENFUEL@10 is
    the DRAIN SCRATCH) equals the model's full stream — machine SCRATCH ≡ smFullStream
    directly; transitively with wp5_oracle_false both equal
    encodeFormula(gadget_initial_partial probeTM 2 7 x0Probe). -/
theorem corr_drain_false :
    Option.map mfAtWP ((flip bind walkPhaseTM.step)^[1498] (cfgWP false)) =
      some (smFullStream probeTM 2 7 [true, false] false) := by native_decide

/-- **DRAIN inversion, blank=true — U-2 PF/PT duality probe.** wp5_final_true's docstring
    documents the true-run SCRATCH as "PT-based formula — unpinned by design (§9.35.L)".
    This pin tests the natural candidate: smFullStream with blank=true sym indices on
    {probeTM with blank := true}, mirroring StreamModel's sm_full_blank_true_encoder
    convention. If this fails, CONST materialization for blank=true diverges from the
    naive encoder instantiation — a §9.36.B U-2 finding that must be resolved before the
    general theorem quantifies over blank (ruling: "investigate PF/PT duality before
    fixing the quantification"). -/
theorem corr_drain_true :
    Option.map mfAtWP ((flip bind walkPhaseTM.step)^[1498] (cfgWP true)) =
      some (smFullStream { probeTM with blank := true } 2 7 [true, false] true) := by
  native_decide
