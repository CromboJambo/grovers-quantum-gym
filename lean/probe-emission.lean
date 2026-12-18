import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Fintype.Prod
import PvsNP

open Turing StateTransition TM2 Stmt

/-!
# Probe: emission primitives (§9.31, Gate-1 style validation for M3′c-1)

Owner ruling 2026-12-18 (§9.31.F): Route R1 — machine-side regeneration. The
encoder supplies only the q block (`encLenUnary q`) and the blank-bit block;
every binary form (cellSize = q+3, offset patterns bin(1+q+b), stride
bin(q+3)) is derived in-machine by increment-loop conversion from preserved
unary fuel. This probe validates the three new composites before emitInitialTM
assembly:

1. **buildTM — unary→binary conversion (V3 core).** Consume a unary marker run
   one at a time; each marker = one validated +1 advancement of an accumulator
   initialized to [false] (= 0). After V markers, the accumulator holds
   exact-width bin(V), LSB-first at head. This is the primitive that derives
   cellSize and every offset pattern from the q reserve without encoder
   replication of derived forms (E3-strict).

2. **emitTM — the emitting preservation pass (V1 core).** Advance counter C by
   pattern P while pushing: each sum digit → O (emission), each ORIGINAL C
   digit → P-stack (preservation, only when C's pop yielded `some`), one false
   → lenFuel (digit count). Termination = BOTH pops return none in the same
   iteration — missing digits on either side default to false term-level
   (the unified both-pop loop replaces separate main/tail labels: a tail label
   that re-pops would lose the digit popped by the previous iteration). Then:
   carry-out digit → O + lenFuel; length prefix reversed-push (true, then
   lenFuel drain); restore C ← P-stack.

3. **The reversed-push convention, verified against encodeFormula.** A var
   node's encoding is `[f,f,f] ++ encodeLenPref (encNat n)` = tag ++ [f×L, t]
   ++ digits-MSB-first. Pushing that segment in reverse (LSB-first digits, then
   t, then L falses) lands the output stack holding EXACTLY
   `encodeLenPref (encNat v)` as a list — head = first stream bit. The pins
   below assert this equality for concrete values; it is criterion A's atomic
   lemma shape at the primitive level.

Design facts exercised:

- **Exact-width invariant (load-bearing).** Every operand stack holds
  exact-width binary (MSB = 1, no leading zeros): conversion builds bin(V)
  that way; C starts at [false] only for cell 0's stride advancement, where the
  pattern side is max-width. Then lenFuel = bl(v) exactly: the max-width side's
  MSB guarantees v ≥ 2^(max-1), and carry-out accounts for v ≥ 2^max. Without
  it, spurious leading zeros would corrupt both the emitted digits and the
  length prefix.
- **Branch-duplicated preservation.** The P-stack push happens only when C's
  pop yielded `some` — an unconditional push would append spurious falses to
  the preservation stack during C-exhausted iterations and corrupt the
  exact-width restore.
- **Carry staleness discipline.** σ.carry must be false at pass entry. Callers
  reset it (in emitInitialTM: one combined `load` setting ret and carry — zero
  extra steps, transparent chaining). buildTM resets in its LOOP body before
  each advancement; the probe's single-invocation configs start clean.
- **Step cost = iterations + visible exhaustion +1s** (criterion B): every
  loop's termination is an explicit pop-returns-none iteration — the n+2
  finding of probe-addition, carried into every count below.

Hand-traced counts (verified by the #eval harness `haltStep` before pinning):

| Pin | Instance | Steps | Target |
|-----|----------|-------|--------|
| B1 | build bin(1) from 1 marker | 7 | P_acc = [t] |
| B2 | build bin(2) from 2 markers | 14 | P_acc = [f,t] |
| E1 | emit C=bin(6), offset bin(2) → 8 | 15 | O = encodeLenPref (encNat 8); C restored |
| E2 | passthrough C=bin(6), offset [f] → 6 | 14 | O = encodeLenPref (encNat 6); C restored |
| E3 | cell-0 edge: C=[f], S=bin(3) → 3 | 10 | O = encodeLenPref (encNat 3); w_S > w_C path |

Parse-error lesson carried from probe-addition round 1: deeply nested Stmt
chains need explicit paren-depth accounting; the transparent-branch chaining
idiom makes depth easy to lose.
-/

/-- Full adder at the term level (probe-addition's validated definitions). -/
def faSum (a b c : Bool) : Bool := (a != b) != c

def faCarry (a b c : Bool) : Bool := (a && b) || ((a != b) && c)

/-- Register type: (a?, b?, carry) — probe-addition's wide register. -/
abbrev AddReg := Option Bool × Option Bool × Bool

/-- **Unary→binary conversion machine.** Stacks: 0 = fuel run (input, V markers),
1 = accumulator P_acc (input [false] = 0; output exact-width bin(V) LSB-first),
2 = stride slot S ([true] per increment), 3 = sums R (flip source).

Labels: 0 = LOOP (pop fuel; exhaustion → halt; some → push true→S, reset carry,
goto ADV); 1 = ADV (unified both-pop loop: pop P_acc→x?, pop S→y?; both none →
FIN; else push sum→R, load carry', goto ADV); 2 = FIN (carry-out digit → R when
set); 3 = FLIP (drain R → P_acc; exhaustion → LOOP).

The unified both-pop loop is the §9.31 correction: S (width 1) exhausts before
P_acc for V ≥ 2, and the remaining P_acc digits must pass through with b :=
false — a separate tail label that re-pops would lose the digit already popped.
Termination detects both exhaustions in one iteration (the visible +1). -/
def buildTM : FinTM2 where
  K := Fin 4
  k₀ := 0
  k₁ := 1
  Γ _ := Bool
  Λ := Fin 4
  main := 0
  σ := AddReg
  initialState := (none, none, false)
  m := fun ph =>
    match ph.val with
    | 0 =>
        -- LOOP: consume one fuel marker per increment; exhaustion → halt
        pop (0 : Fin 4) (fun s h => (h, s.2.1, s.2.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            halt
            (push (2 : Fin 4) (fun _ => true)
              (load (fun s => (s.1, s.2.1, false))
                (goto (fun _ => (1 : Fin 4))))))
    | 1 =>
        -- ADV: one digit per step; both exhausted → FIN
        pop (1 : Fin 4) (fun s h => (h, s.2.1, s.2.2))
          (pop (2 : Fin 4) (fun s h => (s.1, h, s.2.2))
            (branch (fun s => match s.1, s.2.1 with
                | none, none => true
                | _, _ => false)
              (goto (fun _ => (2 : Fin 4)))
              (push (3 : Fin 4)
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
                  (goto (fun _ => (1 : Fin 4)))))))
    | 2 =>
        -- FIN: carry-out digit → R when set; goto FLIP
        branch (fun s => s.2.2)
          (push (3 : Fin 4) (fun _ => true)
            (goto (fun _ => (3 : Fin 4))))
          (goto (fun _ => (3 : Fin 4)))
    | 3 =>
        -- FLIP: drain R → P_acc (double-reversal restores LSB-first); exhaustion → LOOP
        pop (3 : Fin 4) (fun s h => (h, s.2.1, s.2.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (0 : Fin 4)))
            (push (1 : Fin 4)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (3 : Fin 4)))))
    | _ => halt

/-- **Emitting preservation pass machine.** Stacks: 0 = C counter (input, exact-width
LSB-first), 1 = P pattern operand (input, exact-width or [false]), 2 = O output
accumulator (final list = encodeLenPref (encNat v) — the reversed-push convention),
3 = P preservation stack (original C digits, some-pops only), 4 = lenFuel (digit count).

Labels: 0 = E-loop (unified both-pop; branch-duplicated preservation push);
1 = FIN (carry-out digit → O + lenFuel when set → LP1); 2 = LP1 (push true → O,
goto drain); 3 = LP-drain (lenFuel falses → O; exhaustion → RESTORE);
4 = RESTORE (drain P-stack → C; exhaustion → halt).

The emitted segment equals `encodeLenPref (encNat v)` where v = value(C) +
value(P): digits LSB-first (reverse of the MSB-first stream), then the prefix
terminator true, then L = bl(v) falses. Tags ([f,f,f] var tags, [f,t,f]/[f,f,t]
and/not tags) are pushed separately by the region bodies in emitInitialTM —
this pass owns only the lenPref+digits segment. -/
def emitTM : FinTM2 where
  K := Fin 5
  k₀ := 0
  k₁ := 2
  Γ _ := Bool
  Λ := Fin 5
  main := 0
  σ := AddReg
  initialState := (none, none, false)
  m := fun ph =>
    match ph.val with
    | 0 =>
        -- E-loop: pop C→x?, pop P→y?; both none → FIN; else emit sum, preserve x?
        -- (some-pops only), count digit in lenFuel, advance carry.
        pop (0 : Fin 5) (fun s h => (h, s.2.1, s.2.2))
          (pop (1 : Fin 5) (fun s h => (s.1, h, s.2.2))
            (branch (fun s => match s.1, s.2.1 with
                | none, none => true
                | _, _ => false)
              (goto (fun _ => (1 : Fin 5)))
              (branch (fun s => match s.1 with | some _ => true | none => false)
                (push (2 : Fin 5)
                    (fun s => match s.1, s.2.1 with
                      | some a, some b => faSum a b s.2.2
                      | some a, none => faSum a false s.2.2
                      | _, _ => false)
                  (push (3 : Fin 5)
                      (fun s => match s.1 with | some b => b | none => false)
                    (push (4 : Fin 5) (fun _ => false)
                      (load (fun s => match s.1, s.2.1 with
                          | some a, some b => (s.1, s.2.1, faCarry a b s.2.2)
                          | some a, none => (s.1, s.2.1, faCarry a false s.2.2)
                          | _, _ => s)
                        (goto (fun _ => (0 : Fin 5)))))))
                (push (2 : Fin 5)
                    (fun s => match s.1, s.2.1 with
                      | none, some b => faSum false b s.2.2
                      | _, _ => false)
                  (push (4 : Fin 5) (fun _ => false)
                    (load (fun s => match s.1, s.2.1 with
                        | none, some b => (s.1, s.2.1, faCarry false b s.2.2)
                        | _, _ => s)
                      (goto (fun _ => (0 : Fin 5)))))))))
    | 1 =>
        -- FIN: carry-out digit → O + lenFuel when set; goto LP1
        branch (fun s => s.2.2)
          (push (2 : Fin 5) (fun _ => true)
            (push (4 : Fin 5) (fun _ => false)
              (goto (fun _ => (2 : Fin 5)))))
          (goto (fun _ => (2 : Fin 5)))
    | 2 =>
        -- LP1: length-prefix terminator (reverse-push of [f×L, t] = digits, t, f×L)
        push (2 : Fin 5) (fun _ => true)
          (goto (fun _ => (3 : Fin 5)))
    | 3 =>
        -- LP-drain: lenFuel falses → O; exhaustion → RESTORE
        pop (4 : Fin 5) (fun s h => (h, s.2.1, s.2.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (4 : Fin 5)))
            (push (2 : Fin 5) (fun _ => false)
              (goto (fun _ => (3 : Fin 5)))))
    | 4 =>
        -- RESTORE: drain preservation stack → C (exact-width restore); exhaustion → halt
        pop (3 : Fin 5) (fun s h => (h, s.2.1, s.2.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            halt
            (push (0 : Fin 5)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (4 : Fin 5)))))
    | _ => halt

-- ================= stack-layout helpers and pin projections =================

/-- buildTM stack layout: 0 = fuel, 1 = accumulator, 2 = stride slot, 3 = sums. -/
def bStk (fuel acc stride sums : List Bool) : Fin 4 → List Bool :=
  fun k => if k = 0 then fuel else if k = 1 then acc else if k = 2 then stride else sums

/-- emitTM stack layout: 0 = C, 1 = P pattern, 2 = O output, 3 = preservation, 4 = lenFuel. -/
def eStk (c pat out pres lf : List Bool) : Fin 5 → List Bool :=
  fun k => if k = 0 then c else if k = 1 then pat else if k = 2 then out
    else if k = 3 then pres else lf

/-- Ascribed projections (probe-multiplication lesson: structure-field projections
do not unfold during TC synthesis). -/
def accAtBuild (c : buildTM.Cfg) : List Bool := c.stk (1 : Fin 4)
def labelAtBuild (c : buildTM.Cfg) : Option (Fin 4) := c.l

def outAtEmit (c : emitTM.Cfg) : List Bool := c.stk (2 : Fin 5)
def cAtEmit (c : emitTM.Cfg) : List Bool := c.stk (0 : Fin 5)
def labelAtEmit (c : emitTM.Cfg) : Option (Fin 5) := c.l

/-- Exploration harness: exact step count to halt, as `Option Nat` (`none` =
budget exhausted without halting). Pure iteration — no typeclass constraints;
the 0-sentinel ambiguity of a Nat return is avoided by the Option wrapper. -/
partial def haltStep (M : FinTM2) (maxN : Nat) (cfg : M.Cfg) : Option Nat :=
  if maxN = 0 then none
  else
    match M.step cfg with
    | none => some 0
    | some c =>
        match haltStep M (maxN - 1) c with
        | none => none
        | some r => some (r + 1)

#eval haltStep buildTM 100 ⟨some (0 : Fin 4), (none, none, false), bStk [false] [false] [] []⟩
#eval haltStep buildTM 200 ⟨some (0 : Fin 4), (none, none, false), bStk [false, false] [false] [] []⟩
#eval haltStep emitTM 100 ⟨some (0 : Fin 5), (none, none, false),
  eStk [false, true, true] [false, true] [] [] []⟩
#eval haltStep emitTM 100 ⟨some (0 : Fin 5), (none, none, false),
  eStk [false, true, true] [false] [] [] []⟩
#eval haltStep emitTM 100 ⟨some (0 : Fin 5), (none, none, false),
  eStk [false] [true, true] [] [] []⟩

-- ================= native_decide pins =================

/-- **B1: build bin(1).** One marker → one increment: 0+1 = 1. Accumulator
[t] = exact-width LSB-first 1. Steps: LOOP(1) + ADV digit(1) + ADV exhaustion(1)
+ FIN(1) + FLIP push(1) + FLIP exhaustion(1) + LOOP exhaustion(1) = 7. -/
def cfgB1 : buildTM.Cfg :=
  ⟨some (0 : Fin 4), (none, none, false), bStk [false] [false] [] []⟩

theorem b1_build_acc :
    Option.map accAtBuild ((flip bind buildTM.step)^[7] cfgB1) = some [true] := by
  native_decide

theorem b1_build_halted :
    Option.map labelAtBuild ((flip bind buildTM.step)^[7] cfgB1) = some none := by
  native_decide

/-- **B2: build bin(2).** Two markers → two increments: 0→1→2. Accumulator
[f,t] = exact-width LSB-first 10₂. Steps (hand-traced): increment 1 = 6 steps
(LOOP, ADV digit, ADV exhaustion, FIN, FLIP push, FLIP exhaustion), increment 2
= 7 (LOOP, ADV×2 digits — carry chain t+t→f with carry-out, ADV exhaustion,
FIN push, FLIP×2, FLIP exhaustion... counted exactly by the harness) + final
LOOP exhaustion = 14. -/
def cfgB2 : buildTM.Cfg :=
  ⟨some (0 : Fin 4), (none, none, false), bStk [false, false] [false] [] []⟩

theorem b2_build_acc :
    Option.map accAtBuild ((flip bind buildTM.step)^[14] cfgB2) = some [false, true] := by
  native_decide

theorem b2_build_halted :
    Option.map labelAtBuild ((flip bind buildTM.step)^[14] cfgB2) = some none := by
  native_decide

/-- **E1: emit C = bin(6) + offset bin(2) = 8.** C = [f,t,t] (LSB-first 110₂),
P = [f,t] (LSB-first 10₂). Sum 1000₂ needs width extension: carry-out digit at
FIN. O must equal `encodeLenPref (encNat 8)` = [f,f,f,f] ++ [t] ++ [t,f,f,f]
= [f,f,f,f,t,t,f,f,f] — the reversed-push convention verified against the
encoder's own big-endian form. C restored to [f,t,t]. Steps: E-loop digits×3 +
exhaustion(1) = 4, FIN(1), LP1(1), drain 4+1 = 5, restore 3+1 = 4 → 15. -/
def cfgE1 : emitTM.Cfg :=
  ⟨some (0 : Fin 5), (none, none, false), eStk [false, true, true] [false, true] [] [] []⟩

theorem e1_emit_out :
    Option.map outAtEmit ((flip bind emitTM.step)^[15] cfgE1) =
      some [false, false, false, false, true, true, false, false, false] := by
  native_decide

theorem e1_emit_restored :
    Option.map cAtEmit ((flip bind emitTM.step)^[15] cfgE1) =
      some [false, true, true] := by
  native_decide

theorem e1_emit_halted :
    Option.map labelAtEmit ((flip bind emitTM.step)^[15] cfgE1) = some none := by
  native_decide

/-- **E2: passthrough — offset [false], C = bin(6).** Offset 0 emits C's own
digits unchanged; O = `encodeLenPref (encNat 6)` = [f,f,f,t] ++ [t,t,f] =
[f,f,f,t,t,t,f]. C restored. Steps: E-loop digits×3 + exhaustion(1) = 4, FIN(1),
LP1(1), drain 3+1 = 4, restore 3+1 = 4 → 14. -/
def cfgE2 : emitTM.Cfg :=
  ⟨some (0 : Fin 5), (none, none, false), eStk [false, true, true] [false] [] [] []⟩

theorem e2_emit_out :
    Option.map outAtEmit ((flip bind emitTM.step)^[14] cfgE2) =
      some [false, false, false, true, true, true, false] := by
  native_decide

theorem e2_emit_restored :
    Option.map cAtEmit ((flip bind emitTM.step)^[14] cfgE2) =
      some [false, true, true] := by
  native_decide

theorem e2_emit_halted :
    Option.map labelAtEmit ((flip bind emitTM.step)^[14] cfgE2) = some none := by
  native_decide

/-- **E3: cell-0 edge — C = [false] (value 0), S = bin(3).** The stride-first
cell-0 configuration: the pattern outlives the counter (w_S > w_C). Emitted
value = 3; O = `encodeLenPref (encNat 3)` = [f,f,t] ++ [t,t] = [f,f,t,t,t].
Exercises the no-preservation branch (C-exhausted iterations push sum+lenFuel
only) and the exact-width invariant from the pattern side. C restored to [f].
Steps: E-loop digit(1) + pass-through digit(1) + exhaustion(1) = 3, FIN(1),
LP1(1), drain 2+1 = 3, restore 1+1 = 2 → 10. -/
def cfgE3 : emitTM.Cfg :=
  ⟨some (0 : Fin 5), (none, none, false), eStk [false] [true, true] [] [] []⟩

theorem e3_emit_out :
    Option.map outAtEmit ((flip bind emitTM.step)^[10] cfgE3) =
      some [false, false, true, true, true] := by
  native_decide

theorem e3_emit_restored :
    Option.map cAtEmit ((flip bind emitTM.step)^[10] cfgE3) = some [false] := by
  native_decide

theorem e3_emit_halted :
    Option.map labelAtEmit ((flip bind emitTM.step)^[10] cfgE3) = some none := by
  native_decide

-- ================= encoder cross-checks (criterion A, atomic shape) =================

/-- **Criterion A at the primitive level**: the pinned output lists are not just
hand-computed — they are definitionally `encodeLenPref ∘ encNat` of the emitted
values, using PvsNP's own encoder definitions. Combined with e1/e2/e3_emit_out,
this gives machine-emitted segment = encoder-produced segment for every pin:
trace correspondence per bit, not merely final-list size. -/
theorem e1_target_is_encoder_output :
    encodeLenPref (encNat 8) = [false, false, false, false, true, true, false, false, false] := by
  native_decide

theorem e2_target_is_encoder_output :
    encodeLenPref (encNat 6) = [false, false, false, true, true, true, false] := by
  native_decide

theorem e3_target_is_encoder_output :
    encodeLenPref (encNat 3) = [false, false, true, true, true] := by
  native_decide

/-- encNat's zero case is `[false]` — the exact-width representation cell 0's C
stack holds before its stride advancement. Pinned so the invariant argument in
the docblock rests on the encoder's actual definition, not a comment. -/
theorem encNat_zero_is_single_false : encNat 0 = [false] := by
  native_decide

/-!
## Probe verdict (GREEN round 1 — all pins pass, harness-confirmed counts)

The `haltStep` #eval scan returned exactly the hand-traced counts on the first
run: buildTM V=1 → 7, V=2 → 14; emitTM E1 → 15, E2 → 14, E3 → 10. All eleven
native_decide pins and all four encoder cross-checks pass with zero errors.

Findings carried into emitInitialTM:

1. **The unified both-pop loop is validated in both directions.** E1 exercises
   w_C > w_S (offset exhausts first; remaining C digits pass through with
   b := false), E3 exercises w_S > w_C (cell-0 stride: counter exhausts first;
   pattern digits pass through with a := false, no preservation push). A
   separate tail label that re-pops would have lost the digit popped by the
   previous iteration in both cases — the correction is load-bearing.
2. **Branch-duplicated preservation restores exact width.** E1/E2 restore C to
   its original [f,t,t]; E3 restores [f]. The some-pops-only push discipline
   keeps spurious falses out of the preservation stack during exhausted-C
   iterations.
3. **The reversed-push convention matches encodeFormula's var-node segment.**
   O = encodeLenPref (encNat v) as a list, head = first stream bit — verified
   against PvsNP's own encoder definitions (e1/e2/e3_target_is_encoder_output),
   not just hand computation. Tags are the region bodies' business; this pass
   owns lenPref+digits only.
4. **lenFuel = bl(v) exactly**, confirmed by the drain counts: E1 → 4 bits for
   8 (width-extended via carry-out), E2 → 3 for 6, E3 → 2 for 3. The
   exact-width invariant holds on both operand sides.
5. **Step-cost discipline (criterion B)**: every loop's termination is a visible
   pop-returns-none iteration; the pin counts above carry those +1s explicitly
   (E1: 3 digits + 1 exhaustion + 1 FIN + 1 LP1 + 4 drain + 1 drain-exhaustion
   + 3 restore + 1 restore-exhaustion = 15). M4′ absorbs them as ledger terms,
   not informal constants.
-/