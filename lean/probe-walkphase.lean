import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Fintype.Prod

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
    -- ===== PSV derivation (P3 derivePSVTM 0-6 -> 28-34; P_sv=bin(s+1)@15) =====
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
            halt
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
partial def finalWP (cfg : walkPhaseTM.Cfg) (maxN : Nat := 400) :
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

-- ================= configs =================

/-- WP(b): prelude entry mirroring setupTM-halt (§9.34.A), q=3 tape with blank
bit b; RUNW/START/TMARK/BRUN = 2 markers each; working slots empty. -/
def cfgWP (b : Bool) : walkPhaseTM.Cfg :=
  ⟨some (0 : Fin 168), (none, none, none, false, false),
    wpStk (wpTape b) wpM wpM [] [false, true] wpM wpM⟩

-- ================= haltStep scan (gate-1: authoritative before pinning) =================

#eval haltStep walkPhaseTM 400 (cfgWP false)   -- ledger predicted ≈119
#eval haltStep walkPhaseTM 400 (cfgWP true)    -- ledger predicted ≈119

-- ================= output dumps (pass-1 verification) =================

#eval do
  for b in [false, true] do
    let cfg := cfgWP b
    IO.println s!"WP({b}): haltStep={haltStep walkPhaseTM 400 cfg}"
    -- peel→conversion boundary brackets (ledger: peels ≈ 6)
    for n in [5, 6, 7] do
      match (flip bind walkPhaseTM.step)^[n] cfg with
      | none => IO.println s!"WP({b}): ^[{n}] none"
      | some mid =>
          IO.println s!"WP({b}): ^[{n}] Q={qAtWP mid} ACC={accAtWP mid} BLANK={blankAtWP mid} TAPE={tapeAtWP mid} label={labelAtWP mid}"
    match finalWP cfg with
    | none => IO.println s!"WP({b}): did not halt within budget"
    | some cur =>
        IO.println s!"WP({b}): FINAL PF={pfAtWP cur} PT={ptAtWP cur} STR={strAtWP cur} PSV={psvAtWP cur}"
        IO.println s!"WP({b}):   RFWD={rfwdAtWP cur} TMARK2={tmark2AtWP cur} TMARK={tmarkAtWP cur} BLANK={blankAtWP cur}"
        IO.println s!"WP({b}):   TAPE={tapeAtWP cur} Q={qAtWP cur} ACC={accAtWP cur} SCR={scrAtWP cur} S={sAtWP cur}"
        IO.println s!"WP({b}):   START={startAtWP cur} ACCEPT={acceptAtWP cur} RUNW={runwAtWP cur} BRUN={brunAtWP cur} label={labelAtWP cur}"

-- ================= pins (native_decide; N = scan-authoritative) =================

/-- Q = 3 peeled qBlock markers (terminator dropped). -/
def wpQ3 : List Bool := [false, false, false]

/-- **WP halt, blank=false.** The full prelude halts at exactly 123 steps:
peels 6 + conversion 75 + ACC_DRAIN 4 + repair 3 + dup 6 + PSV 29 — the
conversion and PSV sections match their P1/P3 probe pins exactly. -/
theorem wp_halt_false : haltStep walkPhaseTM 400 (cfgWP false) = some 123 := by
  native_decide

/-- **WP halt, blank=true.** Same count; the prelude is blank-independent
except the BLANK@26 park. -/
theorem wp_halt_true : haltStep walkPhaseTM 400 (cfgWP true) = some 123 := by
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

/-- **WP final, blank=false.** Patterns + P_sv parked, RFWD forward, markers
copied/restored, BLANK parked, TAPE residue untouched, working slots drained,
halted. -/
theorem wp_final_false :
    Option.map pfAtWP ((flip bind walkPhaseTM.step)^[123] (cfgWP false)) = some wpPF ∧
    Option.map ptAtWP ((flip bind walkPhaseTM.step)^[123] (cfgWP false)) = some wpPT ∧
    Option.map strAtWP ((flip bind walkPhaseTM.step)^[123] (cfgWP false)) = some wpSTR ∧
    Option.map psvAtWP ((flip bind walkPhaseTM.step)^[123] (cfgWP false)) = some wpPSV ∧
    Option.map rfwdAtWP ((flip bind walkPhaseTM.step)^[123] (cfgWP false)) = some wpRFWD ∧
    Option.map tmark2AtWP ((flip bind walkPhaseTM.step)^[123] (cfgWP false)) = some wpM ∧
    Option.map tmarkAtWP ((flip bind walkPhaseTM.step)^[123] (cfgWP false)) = some wpM ∧
    Option.map blankAtWP ((flip bind walkPhaseTM.step)^[123] (cfgWP false)) = some [false] ∧
    Option.map tapeAtWP ((flip bind walkPhaseTM.step)^[123] (cfgWP false)) = some wpResidue ∧
    Option.map qAtWP ((flip bind walkPhaseTM.step)^[123] (cfgWP false)) = some [] ∧
    Option.map accAtWP ((flip bind walkPhaseTM.step)^[123] (cfgWP false)) = some [] ∧
    Option.map labelAtWP ((flip bind walkPhaseTM.step)^[123] (cfgWP false)) = some none := by
  native_decide

/-- **WP frozen-intactness, blank=false.** START restored exactly by CP_B's
preserving copy; ACCEPT/RUNW/BRUN untouched; SCR/S drained. -/
theorem wp_frozen_false :
    Option.map startAtWP ((flip bind walkPhaseTM.step)^[123] (cfgWP false)) = some wpM ∧
    Option.map acceptAtWP ((flip bind walkPhaseTM.step)^[123] (cfgWP false)) = some [] ∧
    Option.map runwAtWP ((flip bind walkPhaseTM.step)^[123] (cfgWP false)) = some wpM ∧
    Option.map brunAtWP ((flip bind walkPhaseTM.step)^[123] (cfgWP false)) = some wpM ∧
    Option.map scrAtWP ((flip bind walkPhaseTM.step)^[123] (cfgWP false)) = some [] ∧
    Option.map sAtWP ((flip bind walkPhaseTM.step)^[123] (cfgWP false)) = some [] := by
  native_decide

/-- **WP final, blank=true.** BLANK=[true]; patterns identical (the prelude is
blank-independent); halted. -/
theorem wp_final_true :
    Option.map blankAtWP ((flip bind walkPhaseTM.step)^[123] (cfgWP true)) = some [true] ∧
    Option.map pfAtWP ((flip bind walkPhaseTM.step)^[123] (cfgWP true)) = some wpPF ∧
    Option.map ptAtWP ((flip bind walkPhaseTM.step)^[123] (cfgWP true)) = some wpPT ∧
    Option.map strAtWP ((flip bind walkPhaseTM.step)^[123] (cfgWP true)) = some wpSTR ∧
    Option.map psvAtWP ((flip bind walkPhaseTM.step)^[123] (cfgWP true)) = some wpPSV ∧
    Option.map labelAtWP ((flip bind walkPhaseTM.step)^[123] (cfgWP true)) = some none := by
  native_decide
