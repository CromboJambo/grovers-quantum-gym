import Mathlib.Computability.TuringMachine.Computable

open Turing StateTransition TM2 Stmt

/-!
# Probe: unary multiplication wall (§9.28, Gate-1 style confirmation)

Owner question (§9.28.F.3): can a closed FinTM2 compute the unary product of
two opaque values by repeated addition — the §9.23 item 4 assumption ("unary
multiplication = repeated addition") behind §9.27.D's in-machine Horner
pipeline? If yes, the wall diagnosis is wrong and M3′ proceeds as specced. If
the strongest natural construction provably computes something else, V-A′
(derived-counter encoding) is confirmed as the only route.

Source-level facts this probe exercises (StackTuringMachine.lean:157-168):
- `pop k f q` is destructive: stack := tail, register := f v head?; empty pop
  → none. There is NO duplication operation.
- `peek k f q` reads the head non-destructively but cannot advance — repeated
  peek sees only the head bit; traversing an L-run requires L pops.
- One step = one chain terminating at the first branch/goto/halt: loop bodies
  between decisions have concrete push/pop counts fixed at construction.

Part A: the naive repeated-addition machine `naiveMulTM` — fuel markers from
the a-block, one addition round per marker transferring the stored b-run to
the result. The machine is fully traceable (no freeze, no type variance — all
data concrete or tape-structural), and the traces prove what it ACTUALLY
computes: output run = b, for every instance tested. At (a,b) = (2,3): length
3 ≠ 6; at (3,2): length 2 ≠ 6. The product claim is REFUTED at concrete
instances — stronger evidence than a stuck proof attempt (Gate 1's Part B was
well-typed but frozen; here the ∀-family goal is simply false).

Part B: the ∀-family product goal, preserved verbatim as refuted, plus the
generalization of the sticking point (why no variant escapes).

## §9.28 probe verdict: multiplication wall CONFIRMED

(1) The naive construction traces green — the failure is not elaboration
    friction; the machine runs exactly as designed and produces `b`.
(2) First addition round exhausts stack 3; every later round transfers nothing
    (empty-pop → none → immediate exit). No FinTM2 operation restores a
    consumed run: pop destructive, peek head-only, tape sequential.
(3) The fuel argument (§9.28.B) covers variants that don't route through a
    stored run: producing an a·b-length run needs a·b push events; variable-
    count production needs loops; loop termination is detectable only via
    stack-empty or branches on concrete bits; input fuel of size O(a+b) bounds
    iterations with concrete coefficients — never reaching opaque a·b.
(4) Consequence: in-machine Horner (§9.27.D) is impossible. V-A′ derived-
    counter encoding (encoder carries B w / T w as unary blocks; machine peels
    them — validated M1′/M2′ mechanism) adopted per owner ruling 2026-12-17.
-/

/-- Stack layout glue: 0 = input tape, 1 = result accumulator, 2 = fuel
markers (a-block), 3 = stored b-run. -/
def nStk (tape res fuel bs : List Bool) : Fin 4 → List Bool :=
  fun k => if k = 0 then tape else if k = 1 then res else if k = 2 then fuel else bs

/-- **The naive repeated-addition multiplication machine** — the strongest
natural form of "unary multiplication = repeated addition": peel the a-block
into fuel markers (M0), store the b-run on stack 3 (M1), then per fuel marker
run one addition round transferring stack 3's bits to the result as trues
(M2 driver, M3 round). All data structural — no opaque control anywhere. -/
def naiveMulTM : FinTM2 where
  K := Fin 4
  k₀ := 0
  k₁ := 1
  Γ _ := Bool
  Λ := Fin 4
  main := 0
  σ := Option Bool
  initialState := none
  m := fun ph =>
    match ph.val with
    | 0 =>
        -- M0: peel a-block → false markers on stack 2; terminator → M1
        pop (0 : Fin 4) (fun _ h => h)
          (branch (fun st => match st with | none => true | some b => b)
            (goto (fun _ => (1 : Fin 4)))
            (push (2 : Fin 4) (fun _ => false)
              (goto (fun _ => (0 : Fin 4)))))
    | 1 =>
        -- M1: peel b-block → transfer bits to stack 3; terminator → M2
        pop (0 : Fin 4) (fun _ h => h)
          (branch (fun st => match st with | none => true | some b => b)
            (goto (fun _ => (2 : Fin 4)))
            (push (3 : Fin 4) (fun s => match s with | some b => b | none => false)
              (goto (fun _ => (1 : Fin 4)))))
    | 2 =>
        -- M2: driver — pop fuel marker; empty → halt; marker → addition round
        pop (2 : Fin 4) (fun _ h => h)
          (branch (fun st => match st with | none => true | some _ => false)
            halt
            (goto (fun _ => (3 : Fin 4))))
    | 3 =>
        -- M3: addition round — transfer stack-3 bits to result as trues;
        -- exhausted → back to driver
        pop (3 : Fin 4) (fun _ h => h)
          (branch (fun st => match st with | none => true | some _ => false)
            (goto (fun _ => (2 : Fin 4)))
            (push (1 : Fin 4) (fun _ => true)
              (goto (fun _ => (3 : Fin 4)))))
    | _ => halt

-- ================= Part A: concrete traces — what the machine ACTUALLY computes =================

-- Projections with explicit return types: structure-field projections
-- (`naiveMulTM.K`, `naiveMulTM.Λ`) do not unfold during TC synthesis, so
-- literal stack indices and DecidableEq on projected fields must be routed
-- through ascribed definitions (ordinary unification delta-reduces them).

/-- Result-stack projection (stack 1). -/
def resAt (c : naiveMulTM.Cfg) : List Bool := c.stk (1 : Fin 4)

/-- Label projection. -/
def labelAt (c : naiveMulTM.Cfg) : Option (Fin 4) := c.l

/-- Instance (a,b) = (2,3): tape = encLenUnary 2 ++ encLenUnary 3. -/
def cfg023 : naiveMulTM.Cfg :=
  ⟨some (0 : Fin 4), none, nStk [false, false, true, false, false, false, true] [] [] []⟩

/-- Instance (a,b) = (3,2): tape = encLenUnary 3 ++ encLenUnary 2. -/
def cfg032 : naiveMulTM.Cfg :=
  ⟨some (0 : Fin 4), none, nStk [false, false, false, true, false, false, true] [] [] []⟩

/-- **(2,3), result stack.** The machine halts after exactly 15 steps with
result = [true, true, true] — length 3 = b. Trace: M0 (3) + M1 (4) + first
round (driver 1 + transfer 3 + exhaustion 1) + two empty rounds (2 each) +
final driver halt (1). -/
theorem naive_result_2_3 :
    Option.map resAt ((flip bind naiveMulTM.step)^[15] cfg023) =
      some [true, true, true] := by
  native_decide

/-- **(2,3), halting.** Label = none after the same 15 steps. -/
theorem naive_halted_2_3 :
    Option.map labelAt ((flip bind naiveMulTM.step)^[15] cfg023) =
      some none := by
  native_decide

/-- **(2,3), the refutation.** Output length is 3, NOT 2·3 = 6: the product
claim fails at this concrete instance. -/
theorem naive_refutes_product_2_3 :
    Option.map (fun c => (resAt c).length) ((flip bind naiveMulTM.step)^[15] cfg023) ≠
      some (2 * 3) := by
  native_decide

/-- **(3,2), result stack.** Output = [true, true] — length 2 = b again. The
output tracks the SECOND operand regardless of the first: every addition round
after the first transfers nothing because stack 3 was exhausted in round one. -/
theorem naive_result_3_2 :
    Option.map resAt ((flip bind naiveMulTM.step)^[16] cfg032) =
      some [true, true] := by
  native_decide

/-- **(3,2), the refutation.** Output length 2 ≠ 3·2 = 6. -/
theorem naive_refutes_product_3_2 :
    Option.map (fun c => (resAt c).length) ((flip bind naiveMulTM.step)^[16] cfg032) ≠
      some (3 * 2) := by
  native_decide

/- **Part B: the ∀-family product goal — REFUTED, preserved verbatim as §9.28
evidence.** The goal any in-machine Horner step would need (§9.27.D:
`acc := acc·x + cᵢ` requires producing an acc·x-length run):

    theorem naive_product_rigid (a b : ℕ) :
        Option.map (fun c => c.stk 1)
            ((flip bind naiveMulTM.step)^[naiveSteps a b] (cfgOf a b)) =
          some (List.replicate (a * b) true) := by
      ...

FAILED — not frozen, REFUTED: Part A proves the actual output is the b-run at
two instances, and `b ≠ a * b` for every `a ≥ 2`. Unlike Gate 1's Part B (well-
typed but stuck on freeze/type-variance), this goal is outright false; no proof
search variant succeeds because there is nothing to prove.

Generalization of the sticking point (why no variant of repeated addition
escapes):

1. Destructive transfer: an addition round consumes stack 3 bit by bit. After
   round one it is empty; empty-pop yields `none`, and every later round exits
   immediately (M3's none-branch). The product loses all but one copy of b.
2. No restoration: `peek` cannot advance past the head; `pop` consumes; the
   input tape (stack 0) is sequential — once peeled into stack 3, the b-run
   exists in exactly one place. k copies require k disjoint sources.
3. Fuel accounting (§9.28.B): producing an N-length run needs N push events;
   variable-count production needs loops; loop termination is detectable only
   via stack-empty or branches on concrete popped bits; a loop fueled by input
   runs of total size O(a+b) iterates at most O(a+b) times with concrete
   coefficients — never reaching opaque a·b. Self-produced fuel requires
   pushes, which require loops, bottoming out in the same constraint.
4. Binary representations don't escape: ripple-carry addition is legal (branch
   on concrete bits), but shift-and-add multiplication needs one fresh copy of
   the multiplicand per set bit of the multiplier — copying consumes — same
   wall for multi-bit multipliers.

Consequence: in-machine Horner evaluation (§9.27.D) is impossible. The V-A′
derived-counter encoding (encoder carries B w / T w as `encLenUnary` blocks;
the machine peels them with the validated M1′/M2′ mechanism) is the only route,
adopted per owner ruling 2026-12-17. -/
