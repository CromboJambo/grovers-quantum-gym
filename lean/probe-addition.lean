import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Fintype.Prod

open Turing StateTransition TM2 Stmt

/-!
# Probe: ripple-carry binary addition (§9.30, Gate-1 style validation)

Owner ruling 2026-12-18 (E1 = B): emission maintains a binary index counter
advanced by ripple-carry addition of encoder-provided stride patterns. This
probe validates the primitive before M3′c commitment: can a closed FinTM2 add
two stack-resident bit lists with carry propagation, emitting big-endian
digits?

Design facts this probe exercises:

- **Wide register.** σ := Option Bool × Option Bool × Bool holds (a?, b?,
  carry) simultaneously. The full adder becomes a TERM-LEVEL function applied
  inside the `push`/`load` state functions (§9.23 fact 3's mechanism): no
  scratch stacks, no case-analysis branching for arithmetic. FinTM2 requires
  `Fintype σ` (Computable.lean:63) — the Prod/Option instances resolve.
- **Bit order.** Inputs LSB-first (head = next bit to process). Result bits
  are pushed as computed → the stack ends MSB-first at head, exactly the
  big-endian `encNat` List order (PvsNP :4277-4285). No reversal pass needed
  for per-index digit order.
- **Carry-out.** The FIN phase pushes the final carry as the new head (MSB)
  when set — overflow width extends by one bit, mirroring cellIndex's
  boundary-neighbor width rationale (PvsNP :939-942).
- **Per-bit cost: ONE step.** pop/branch/pop/branch/push/load chain terminated
  by goto; branch is transparent within a step (StackTuringMachine.lean:162).
  Total: n bit steps + 1 exhaustion-detection step (pop returns none → goto
  FIN) + 1 FIN step = **n + 2**.

Instances (owner's Gate-1 list):

| # | Claim | Value | Steps |
|---|-------|-------|-------|
| P1 | single-bit carry | 1 + 1 = 10 | 3 |
| P2 | multi-bit propagation | 7 + 1 = 1000 (carry chain bits 0–2) | 6 |
| P3 | max-width carry | 7 + 7 = 1110 (resolves at top bit, carry-out extends) | 5 |
| P4a | borrow preliminary | 4 − 1 = 3 (clean borrow resolves at bit 2) | 6 |
| P4b | borrow chain | 0 − 1 (borrow propagates all bits; flag pushed as head) | 6 |

E2 boundary check (owner ruling): the encoder supplies only operand bit lists
(classifiable: replicated availability of input data / fixed verifier scalars).
Every arithmetic result — sum bits, carry bits, difference bits, borrow bits —
is computed by the machine's own term-level full-adder/subtractor functions on
concrete popped bits. No position sequences, reference indices, or completed
offsets are supplied. "Representation assistance must not become computational
assistance" holds structurally in this probe.

## Probe verdict — GREEN, round 2 (2026-12-18)

All 11 pins pass via `native_decide`:

| # | Instance | Result | Steps | Theorems |
|---|----------|--------|-------|----------|
| P1 | 1 + 1 | [true,false] = "10" (carry-out path) | 3 | sum ✓ halted ✓ not-early ✓ |
| P2 | 7 + 1 | [true,false,false,false] = "1000" (carry chain bits 0–2) | 6 | sum ✓ halted ✓ |
| P3 | 7 + 7 | [true,true,true,false] = "1110" (max-width carry + out) | 5 | sum ✓ halted ✓ |
| P4a | 4 − 1 | [false,false,true,true] = "0011" = 3 (clean borrow) | 6 | sum ✓ halted ✓ |
| P4b | 0 − 1 | [true×5] (borrow propagates all bits; flag pushed as head) | 6 | sum ✓ halted ✓ |

Findings for M3′c:

1. **The primitive works.** Ripple-carry addition over stack-resident bit
   lists with the full adder as a term-level function inside push/load state
   functions: one step per bit, wide register σ = (a?, b?, carry) — no
   scratch stacks, no case-analysis branching for arithmetic. Fintype
   synthesis for the product σ resolves via Data.Fintype.Prod + Option
   instances (FinTM2's `[σFin : Fintype σ]` constraint, Computable.lean:63).
2. **Step count is n + 2**, not n + 1: after the last bit there is an
   exhaustion-detection step (pop → none → goto FIN) before FIN runs.
   Round-1 failure mode: the hand-trace forgot the exhaustion iteration;
   native_decide caught it immediately (sums true mid-FIN, halted false).
   Absorbed into M4′ affine bounds.
3. **Bit order confirmed:** pushing computed bits LSB-first lands the stack
   MSB-first at head = exactly the big-endian `encNat` List order. No
   reversal pass needed for per-index digit order; carry-out / borrow-flag
   extends width by one bit as a head push, mirroring cellIndex's
   boundary-neighbor rationale (PvsNP :939-942).
4. **Borrow mechanics exist and propagate** (P4a/P4b) — E4's deferred choice
   (borrow vs re-anchoring) has both options validated at the primitive level.
5. **E2 boundary holds structurally:** the encoder supplies operand bit lists
   only; every sum/carry/diff/borrow bit is computed by the machine's own
   term-level functions on concrete popped bits. "Representation assistance
   must not become computational assistance" — satisfied by construction.

Parse-error lesson (round 1): one extra `)` in the goto terminator closed the
match early → "Missing cases (Nat.succ _)" + dangling-token cascade at both
machines. Deeply nested Stmt chains need explicit paren-depth accounting per
line; the transparent-branch chaining idiom makes depth easy to lose track of.
-/

/-- Full adder at the term level: sum bit and carry-out as pure functions of
the three register components. -/
def faSum (a b c : Bool) : Bool := (a != b) != c

def faCarry (a b c : Bool) : Bool := (a && b) || ((a != b) && c)

/-- Full subtractor: difference bit and borrow-out. -/
def fsDiff (a b bin : Bool) : Bool := (a != b) != bin

def fsBorrow (a b bin : Bool) : Bool := (!a && b) || (!(a != b) && bin)

/-- Register type: (a?, b?, carry). Abbrev so Fintype synthesis unfolds to the
Prod/Option instances. -/
abbrev AddReg := Option Bool × Option Bool × Bool

/-- Stack layout glue: 0 = operand A (LSB-first), 1 = operand B (LSB-first),
2 = result accumulator (pushed → MSB-first at head). Shared by addTM/subTM. -/
def abStk (aBits bBits res : List Bool) : Fin 3 → List Bool :=
  fun k => if k = 0 then aBits else if k = 1 then bBits else res

/-- **Ripple-carry addition machine.** Per-bit step: pop A's head into .1,
pop B's head into .2, push the term-level full-adder sum onto the result,
load the updated carry into .3, goto ADD. Either operand exhausted → FIN;
FIN pushes the final carry as MSB when set, then halts. -/
def addTM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 2
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := AddReg
  initialState := (none, none, false)
  m := fun ph =>
    match ph.val with
    | 0 =>
        -- ADD: one full-adder bit per step (transparent chain → goto)
        pop (0 : Fin 3) (fun s h => (h, s.2.1, s.2.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (1 : Fin 2)))
            (pop (1 : Fin 3) (fun s h => (s.1, h, s.2.2))
              (branch (fun s => match s.2.1 with | none => true | _ => false)
                (goto (fun _ => (1 : Fin 2)))
                (push (2 : Fin 3)
                    (fun s => match s.1, s.2.1 with
                      | some a, some b => faSum a b s.2.2
                      | _, _ => false)
                  (load (fun s => match s.1, s.2.1 with
                      | some a, some b => (s.1, s.2.1, faCarry a b s.2.2)
                      | _, _ => s)
                    (goto (fun _ => (0 : Fin 2))))))))
    | 1 =>
        -- FIN: carry-out → head of result; halt
        branch (fun s => s.2.2)
          (push (2 : Fin 3) (fun _ => true) halt)
          halt
    | _ => halt

/-- **Ripple-borrow subtraction machine** — identical skeleton, full-subtractor
arithmetic; FIN pushes the final borrow flag as head when set (preliminary
experiment per owner ruling E4: borrow mechanics exist and propagate). -/
def subTM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 2
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := AddReg
  initialState := (none, none, false)
  m := fun ph =>
    match ph.val with
    | 0 =>
        pop (0 : Fin 3) (fun s h => (h, s.2.1, s.2.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (1 : Fin 2)))
            (pop (1 : Fin 3) (fun s h => (s.1, h, s.2.2))
              (branch (fun s => match s.2.1 with | none => true | _ => false)
                (goto (fun _ => (1 : Fin 2)))
                (push (2 : Fin 3)
                    (fun s => match s.1, s.2.1 with
                      | some a, some b => fsDiff a b s.2.2
                      | _, _ => false)
                  (load (fun s => match s.1, s.2.1 with
                      | some a, some b => (s.1, s.2.1, fsBorrow a b s.2.2)
                      | _, _ => s)
                    (goto (fun _ => (0 : Fin 2))))))))
    | 1 =>
        branch (fun s => s.2.2)
          (push (2 : Fin 3) (fun _ => true) halt)
          halt
    | _ => halt

-- ================= Part A: concrete traces — native_decide pins =================

/-- Result-stack projection (stack 2) for addTM. Ascribed defs: structure-field
projections do not unfold during TC synthesis (probe-multiplication lesson). -/
def sumAtAdd (c : addTM.Cfg) : List Bool := c.stk (2 : Fin 3)

def labelAtAdd (c : addTM.Cfg) : Option (Fin 2) := c.l

def sumAtSub (c : subTM.Cfg) : List Bool := c.stk (2 : Fin 3)

def labelAtSub (c : subTM.Cfg) : Option (Fin 2) := c.l

/-- **P1: 1 + 1 = 10.** Bit 0: sum false, carry true; FIN pushes the carry-out
as head. Result [true, false] = big-endian "10". -/
def cfgP1 : addTM.Cfg :=
  ⟨some (0 : Fin 2), (none, none, false), abStk [true] [true] []⟩

theorem p1_add_sum :
    Option.map sumAtAdd ((flip bind addTM.step)^[3] cfgP1) = some [true, false] := by
  native_decide

theorem p1_add_halted :
    Option.map labelAtAdd ((flip bind addTM.step)^[3] cfgP1) = some none := by
  native_decide

/-- Discriminator: after 1 step the machine is still running (label = ADD) —
not halted; the carry-out phase genuinely runs as separate steps. -/
theorem p1_add_not_early :
    Option.map labelAtAdd ((flip bind addTM.step)^[1] cfgP1) ≠ some none := by
  native_decide

/-- **P2: 7 + 1 = 1000.** Carry propagates through bits 0–2 (each 1+0+1 →
sum 0, carry 1), resolves at bit 3 (0+0+1 → sum 1, carry 0). Result
[true, false, false, false] = big-endian "1000". -/
def cfgP2 : addTM.Cfg :=
  ⟨some (0 : Fin 2), (none, none, false),
    abStk [true, true, true, false] [true, false, false, false] []⟩

theorem p2_add_sum :
    Option.map sumAtAdd ((flip bind addTM.step)^[6] cfgP2) =
      some [true, false, false, false] := by
  native_decide

theorem p2_add_halted :
    Option.map labelAtAdd ((flip bind addTM.step)^[6] cfgP2) = some none := by
  native_decide

/-- **P3: 7 + 7 = 1110.** Max-width carry: bits 1–2 compute 1+1+1 → sum 1,
carry 1; the final carry-out extends the width. Result [true, true, true,
false] = big-endian "1110" = 14. -/
def cfgP3 : addTM.Cfg :=
  ⟨some (0 : Fin 2), (none, none, false), abStk [true, true, true] [true, true, true] []⟩

theorem p3_add_sum :
    Option.map sumAtAdd ((flip bind addTM.step)^[5] cfgP3) =
      some [true, true, true, false] := by
  native_decide

theorem p3_add_halted :
    Option.map labelAtAdd ((flip bind addTM.step)^[5] cfgP3) = some none := by
  native_decide

/-- **P4a: 4 − 1 = 3.** Clean borrow: bit 0 borrows (0−1 → d=1, bout=1), bit 1
propagates (0−0−1 → d=1, bout=1), bit 2 resolves (1−0−1 → d=0, bout=0).
Result [false, false, true, true] = big-endian "0011" = 3. -/
def cfgP4a : subTM.Cfg :=
  ⟨some (0 : Fin 2), (none, none, false),
    abStk [false, false, true, false] [true, false, false, false] []⟩

theorem p4a_sub_sum :
    Option.map sumAtSub ((flip bind subTM.step)^[6] cfgP4a) =
      some [false, false, true, true] := by
  native_decide

theorem p4a_sub_halted :
    Option.map labelAtSub ((flip bind subTM.step)^[6] cfgP4a) = some none := by
  native_decide

/-- **P4b: 0 − 1.** Borrow propagates through every bit (0−0−1 → d=1, bout=1
at bits 1–3); the final borrow flag is pushed as head. Result = five trues. -/
def cfgP4b : subTM.Cfg :=
  ⟨some (0 : Fin 2), (none, none, false),
    abStk [false, false, false, false] [true, false, false, false] []⟩

theorem p4b_sub_sum :
    Option.map sumAtSub ((flip bind subTM.step)^[6] cfgP4b) =
      some [true, true, true, true, true] := by
  native_decide

theorem p4b_sub_halted :
    Option.map labelAtSub ((flip bind subTM.step)^[6] cfgP4b) = some none := by
  native_decide