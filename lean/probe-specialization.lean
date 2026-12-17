import Mathlib.Computability.TuringMachine.Computable

open Turing StateTransition TM2 Stmt

/-!
# Probe: construction-time parameter encoding (Gate 1, §9.25 pushback)

Owner question (Gate 1): can a parameterized FinTM2 construction encode a fixed
opaque coefficient into its finite control — "a finite-control counter whose
number of states depends on an opaque natural parameter" — with the execution
trace proved by induction, without `decide` or runtime branching on that
parameter? If yes, V-A (extended input) is unnecessary and §9.25's wall claim
is retracted for fixed parameters. If no *for structural reasons*, V-A becomes
compelling.

Source-level facts this probe exercises (StackTuringMachine.lean):
- `stepAux` (:157-164) reduces structurally through `push/peek/pop/load`, but
  terminates only at `goto`/`halt`. A `Nat.rec`/`match`/`decide` applied to an
  opaque Nat never iota-reduces: the traversal freezes mid-program.
- `load a q, v, S => stepAux q (a v) S` — register writes reduce structurally;
  the new value flows as an unreduced term when its arithmetic is stuck ✓.
- `goto f, v, S => ⟨some (f v), v, S⟩` — the next label is computed from σ
  only; the current phase Λ value is NOT visible to `goto`. Phase-index
  decrement therefore requires mirroring the phase into a register sized by
  the parameter.
- `FinTM2` (Computable.lean:43): σ and Λ are arbitrary types with `Fintype`
  instances — `σ := Fin (c+1)` for opaque `c` is valid at construction time
  (`Fin.fintype` resolves unconditionally).

Part A: the mechanism works when the parameter is concrete. `countTM 3`
unrolls its Nat.rec program and traces in one stepAux traversal (no goto —
the whole program executes within a single `step`). Green baseline: this is
what "construction knows the parameter" buys when the data is iota-reducible.

Part B: the rigid-opaque attempt. Base case green; inductive step FAILED and
is preserved verbatim below as the Gate 1 evidence.

## Gate 1 verdict: specialization FAILS for structural reasons (three mechanisms)

(1) FREEZE (empirically confirmed, see recorded failure). `stepAux` reduces
    structurally through push/peek/pop/load but terminates only at goto/halt.
    A program built by `Nat.rec` on an opaque parameter unfolds one iota layer
    per syntactic successor; the innermost continuation is a frozen `Nat.rec`
    that never produces a configuration. The succ-case dump shows exactly
    this: program = `load dec (push f (Nat.rec halt ... c'))`, and the LHS is
    not definitionally equal to any explicit halt configuration.

(2) TYPE VARIANCE (empirically confirmed, see recorded failure). Any
    construction that sizes σ or Λ by the opaque parameter (`Fin (c+1)`) makes
    `countTM c` and `countTM (c'+1)` live at different types. The induction
    hypothesis then concerns configurations of type `Cfg (Fin (c'+1))` while
    the goal needs `Cfg (Fin (c'+2))` — EvalsToInTime instances cannot compose.
    Visible in the succ-case dump: ih at σ = Fin (c'+1), goal machine at
    σ = Fin (c'+2).

(3) goto READS ONLY σ (StackTuringMachine.lean:157-164). The phase-mirror
    design (Λ = Fin (c+1), decrement via goto) requires mirroring the phase
    into a register sized by c — reintroducing (1) and (2). And `m`'s dispatch
    on opaque Λ values freezes at the match for the same reason as (1).

Positive boundary (what DOES work, probe-stuck-terms green): opaque parameters
may flow as DATA — pushed values, stuck terms carried through load/push — with
traces proved by induction on TAPE structure (emit_steps). The parameter never
drives control flow; it rides along.

Consequence for leg 4a: even a green Gate 1 would not unblock it alone. The
output length must equal formulaSize φ(w), which varies with w through
T w = vt.eval(|w| + B w) — an opaque polynomial evaluation. tm is fixed before
∀ w; construction-time unrolling cannot adapt per-w, and generating a tape
counter of that length requires evaluating the opaque polynomial (frozen by
(1)). W-dependent bounds are tractable only when w-derivable (|w|-driven tape
fuel, count_steps pattern); opaque-evaluation-derived bounds are not.

Gate 2 (V-A) is therefore compelling: verifier data + coefficient counts must
arrive on the input tape to be control-relevant. Note this does NOT collapse
the owner's specialized/uniform distinction at the theorem level: f_{M_v} still
depends on the fixed M_v (ea = verifierEncoding v w mentions v); V-A only
relocates where M_v's data must be available to the machine — tape, not finite
control. That relocation is forced by this machine model, not chosen.
-/

-- ================= Part A: concrete-parameter baseline =================

/-- Stack layout glue (probe-stuck-terms pattern): stack 0 = input region
(unused here), stack 1 = output markers. -/
def bStk2 (markers out : List Bool) : Fin 2 → List Bool :=
  fun j => if j = 0 then markers else out

/-- The unrolled counter program at register type `Fin (c+1)`: `Nat.rec` on
`c`, base = `halt`, layer = decrement register + push one marker. Constant
motive — every layer lives at the same σ. No `goto`: the entire program
executes within a single `stepAux` traversal, terminating syntactically at the
base-case `halt`. -/
def cntProg (c : ℕ) : TM2.Stmt (fun _ : Fin 2 => Bool) Unit (Fin (c + 1)) :=
  Nat.rec (motive := fun _ => TM2.Stmt (fun _ : Fin 2 => Bool) Unit (Fin (c + 1)))
    halt
    (fun _ rest =>
      load (fun st : Fin (c + 1) => ⟨st.val - 1, by omega⟩)
        (push (1 : Fin 2) (fun _ => false) rest))
    c

/-- Finite-control counter sized by the parameter at construction: σ register
= `Fin (c+1)` (c+1 states), initial register = ⟨c, _⟩ (top of counter),
program = `cntProg c`. -/
def countTM (c : ℕ) : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 1
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Fin (c + 1)
  initialState := ⟨c, Nat.lt_succ_self c⟩
  m := fun _ => cntProg c

/-- Config equality glue (probe-stuck-terms `bcfg2_eq` pattern), parameterized
by the counter size. -/
theorem count_cfg_eq {c : ℕ} {l₁ l₂ : Option Unit} {v₁ v₂ : Fin (c + 1)}
    {S₁ S₂ : Fin 2 → List Bool}
    (hl : l₁ = l₂) (hv : v₁ = v₂) (hs : ∀ j, S₁ j = S₂ j) :
    (⟨l₁, v₁, S₁⟩ : (countTM c).Cfg) = ⟨l₂, v₂, S₂⟩ := by
  rw [hl, hv]
  congr 1
  funext j
  exact hs j

/-- **Part A (baseline):** for the concrete parameter `c = 3`, the unrolled
program executes fully in one `stepAux` traversal: three decrements (register
reaches ⟨0, _⟩ by literal computation) and three markers pushed onto stack 1.
No branching occurred — termination was syntactic. -/
theorem count_step_literal :
    (countTM 3).step ⟨some (), ⟨3, by omega⟩, bStk2 [] []⟩ =
      some ⟨none, ⟨0, by omega⟩, bStk2 [] [false, false, false]⟩ := by
  show (countTM 3).step ⟨some (), ⟨3, by omega⟩, bStk2 [] []⟩ = _
  simp [countTM, cntProg, TM2.step, stepAux]
  congr 1
  refine count_cfg_eq rfl ?_ ?_
  · apply Fin.ext
    simp
  · intro j
    have hcase : j = 0 ∨ j = 1 := by omega
    rcases hcase with rfl | rfl <;> simp [Function.update, bStk2]

-- ================= Part B: rigid-opaque attempt =================

/-- **Part B, base case (green):** at `c = 0` the program is the Nat.rec base
= `halt`; one step reaches the halt configuration with zero markers. -/
theorem count_trace_zero :
    (countTM 0).step ⟨some (), ⟨0, by omega⟩, bStk2 [] []⟩ =
      some ⟨none, ⟨0, by omega⟩, bStk2 [] []⟩ := by
  simp [countTM, cntProg, TM2.step, stepAux]
  -- both sides are the same config up to hidden Fin proof terms; congr closes
  congr 1

/- **Part B, inductive step — FAILED ATTEMPT, preserved verbatim as Gate 1
evidence.** The owner's question in its strongest form: trace for opaque rigid
`c` by induction on `c`, no `decide` against `c` anywhere.

Two independent structural failures (both visible in the recorded dump):

(1) FREEZE — `simp only [countTM, cntProg]` unfolds exactly one iota layer;
    the program becomes `load dec (push f (Nat.rec halt ... c'))` and the
    inner `Nat.rec` at opaque `c'` never reduces. `stepAux` terminates only at
    goto/halt, so no configuration is ever produced and the LHS cannot equal
    an explicit halt configuration.

(2) TYPE VARIANCE — the ih concerns `countTM c'` with σ = Fin (c'+1); the goal
    machine `countTM (c'+1)` has σ = Fin (c'+2). Configurations have different
    types; EvalsToInTime instances cannot compose across the induction.

Verbatim rfl failure (succ case):

    Tactic `rfl` failed: The left-hand side
      { K := Fin 2, ..., σ := Fin (c' + 1 + 1), ...,
        m := fun x => load (fun st => ⟨↑st - 1, ⋯⟩)
            (push 1 (fun x => false)
              (Nat.rec halt (fun x rest => load ... (push 1 ... rest)) c')) }.step
          { l := some (), var := ⟨c' + 1, ⋯⟩, stk := bStk2 [] [] }
    is not definitionally equal to the right-hand side
      some { l := none, var := ⟨0, ⋯⟩, stk := bStk2 (List.replicate (c' + 1) false) [] }
    case succ
    ih : (countTM c').step {... var := ⟨c', ⋯⟩ ...} = some {...}  -- σ = Fin (c'+1)
    goal machine has σ := Fin (c' + 1 + 1)                         -- type mismatch

The attempt itself (kept for reproduction):

theorem count_trace_rigid (c : ℕ) :
    (countTM c).step ⟨some (), ⟨c, Nat.lt_succ_self c⟩, bStk2 [] []⟩ =
      some ⟨none, ⟨0, by omega⟩, bStk2 [] (List.replicate c false)⟩ := by
  induction c with
  | zero => exact count_trace_zero
  | succ c' ih =>
      show (countTM (c' + 1)).step
          ⟨some (), ⟨c' + 1, by omega⟩, bStk2 [] []⟩ = _
      simp only [countTM, cntProg, TM2.step, stepAux]
      rfl
-/
