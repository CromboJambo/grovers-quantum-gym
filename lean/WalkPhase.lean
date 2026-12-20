import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Fintype.Prod
import PvsNP

open Turing StateTransition TM2 Stmt

/-!
# WalkPhase — canonical WalkPhase machine definition (M3′c-1)

Extracted verbatim from probe-walkphase.lean lines 86–1583 per the U-7 ruling (2026-12-18,
§9.36.L): the general theorems of M3′c-1 quantify over `walkPhaseTM` as a definition, so
the machine must live in an importable module. Extraction is mechanical — no semantic
changes; instance literals, cfgWP, and all probe pins stay in probe-walkphase.lean, which
imports this file (pins byte-identical per ruling qualification 1).

Contents:
- CCReg + full-adder helpers (faSum/faCarry/faSumO/faCarryO/allNone) — P2 verbatim.
- walkPhaseTM : FinTM2 — the assembled region-walk machine (Λ = Fin 168 labels,
  K = Fin 27 census slots; §9.33/§9.34 architecture).
- wpStk — entry-config construction over census slots (§9.34.C).
- Ascribed projections (*AtWP) — slot accessors with explicit Fin 27 ascriptions
  (probe-multiplication lesson).

cfgWalkPhase (generalized entry config per the §9.36.I signature) lands in the follow-up
commit with instance regression ties against cfgWP. Dependency direction (U-4):
PvsNP → WalkPhase → WalkLedger/proofs; StreamModel stays machine-free, parallel branch.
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
        -- DRIVER: pop TMARK; some → SKELETON; none → CONST_DRAIN_A(161) (→ A-ENTRY(79) after the residue drain)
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
        -- source in one pop, §9.33.C); none → B DRIVER(130) (region A end);
        -- some → branch on the bit: false → PF, true → PT.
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


-- ================= §Generalized entry config (§9.36.I signature, U-7 commit B) =================

/-- **cfgWalkPhase — generalized WalkPhase entry configuration** (§9.36.I signature;
    U-7 ruling qualification 2). Mirrors the probe's `cfgWP` structure verbatim with
    every stack component derived from instance parameters instead of instance literals:

    - tape := encLenUnary M.q ++ [true, M.blank] ++ residue — qBlock (unary
      self-delimiting, PvsNP encLenUnary) + blankBlock ([true] delimiter + blank bit,
      §9.33.B step 2) + the below-peel-point residue. **residue is an explicit
      parameter**: its general form is deferred per §I's B.3′ note (definition against
      CookLevinBuilder's emissionCopiesAux at M3′c-2 signature finalization). It is
      irrelevant to B.2/B.4 — the walk never consumes below the peel point; preservation
      is a step-6 lemma (instance-pinned: wp5_final_false/true, TAPE = wpResidue).
    - runw := replicate |w| false — RUNW@1 = |w| false-prefix markers (U-3 audit §I.3).
    - start := replicate M.start.val false — the s-marker run consumed by PSV derivation
      ("stack-2 run, s markers" → P_sv = bin(1+s); instance: wpPSV = [t,t] ✓). Grounding
      status: instance value + preservation across the walk (CP_A/CP_B preserving copy,
      labels 29–31; startAtWP = wpM pinned at halt). Count-driven consumption is ASSUMED
      and must be confirmed in the prelude cluster lemma before general PSV reasoning —
      U-3 discipline: instance agreement is not the rule.
    - accept := [] — mirrors cfgWP; no consumer identified (flagged).
    - wrev := reverse w — WREV@4 = reversed w bits, repaired in-machine to RFWD@6
      (U-3 audit §I.5 slot-4 multiplexing timeline).
    - tmark := replicate T false — TMARK@5 = T markers (§9.33.A fuel map).
    - brun := replicate (n − (2|w|+1)) false — BRUN@7 = B markers, B = n − |x₀| (U-3
      audit §I.2: entry-config constant, independent of T; truncated subtraction — the
      validity side condition n ≥ 2|w|+1 lives in theorem hypotheses, not here).

    blank := M.blank single-source (§I): drives both the tape blankBlock and the
    machine's CONST PF/PT selection. The tie pins (corr_cfg_tie_false/true in
    probe-walkphase.lean) validate this definition against cfgWP at the WalkPhase
    instance — regression only per §E discipline, never a theorem assumption. -/
def cfgWalkPhase (M : SimpleTM) (T n : ℕ) (w : List Bool) (residue : List Bool) :
    walkPhaseTM.Cfg :=
  let tape := encLenUnary M.q ++ [true, M.blank] ++ residue
  let bCount := n - (2 * w.length + 1)
  ⟨some (0 : Fin 168), (none, none, none, false, false),
    wpStk tape (List.replicate w.length false) (List.replicate M.start.val false) []
      (List.reverse w) (List.replicate T false) (List.replicate bCount false)⟩
