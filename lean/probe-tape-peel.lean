import Mathlib.Computability.TuringMachine.Computable

open Turing StateTransition TM2 Stmt

/-!
# Probe: tape-peel of opaque-origin unary blocks (M1′ mechanism, Gate 2)

Owner acceptance criterion for M1′: "The parser-and-builder machine must obtain
verifier transition data from the encoded input, not from verifier-specific
finite-control construction." The parse phase will consume unary blocks like
`List.replicate q false ++ [true]` where `q = M.q` is OPAQUE (a projection of a
Classical.choose-extracted SimpleTM). This probe validates that consumption is
possible at all — the mechanism the whole V-A encoding rests on.

**Why this does NOT hit Gate 1's freeze (§9.26).** There, the opacity was in
the PROGRAM: `Nat.rec`/`match`/`decide` applied to an opaque Nat inside the
Stmt tree never iota-reduces, and `stepAux` terminates only at goto/halt, so
the traversal froze mid-program. Here the program is a concrete Stmt tree (the
machine `peelTM` is CLOSED — no parameters at all); the opacity lives in the
TAPE DATA. `head?` on an unexposed stuck term (`replicate q false ++ [true]`)
is indeed stuck — but iota exposure fires one layer per syntactic successor:
`replicate (q'+1) false = false :: replicate q' false`, and
`(false :: xs) ++ ys = false :: (xs ++ ys)`. The trace lemma is proved by
INDUCTION ON THE GENERATING PARAMETER `q`: the proof supplies each layer's
constructor shape, and the fixed machine peels it. No type variance (the
machine never changes — contrast Gate 1 mechanism 2), no program freeze (the
program has no opaque recursion).

**Uniform-family discipline (§9.24) applies to tape peeling.** The trace lemma
is `∀ q`; instantiation at the opaque `M.q` in leg 4a is free. Opaque
parameters enter as induction variables of general lemmas, not as opaque terms
in machine construction.

Machine: single phase; pop head of stack 0 into register; if the bit is the
terminator (`true`) or the stack is empty → halt; else push one `false` marker
onto stack 1 and loop. Each peel = one `step` application (goto terminates the
traversal); terminator+halt = one more. Total: q + 1 steps for a block of
q false bits.

Results expected (all green):
- `peel_step_marker` / `peel_step_terminator`: single-step reductions on
  exposed cons layers (flip-bind form, matching the iterate chain).
- `peel_steps`: ∀ q trace by induction — the mechanism validation.
-/

-- ================= glue =================

/-- Stack layout: stack 0 = input tape, stack 1 = output markers. -/
def bStk2 (tape out : List Bool) : Fin 2 → List Bool :=
  fun j => if j = 0 then tape else out

-- ================= the closed machine =================

/-- **The peel machine — CLOSED: no parameters.** All verifier-dependent data
enters through the input tape (stack 0), never through the program. This is
the structural enforcement of the owner's M1′ acceptance criterion at the
machine-schema level: a builder built on this pattern cannot hardcode
verifier-specific transition data into finite control, because its definition
has no verifier parameter to hardcode from. -/
def peelTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 1
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  m := fun _ =>
    pop (0 : Fin 2) (fun _ h => h)
      (branch (fun v => match v with | none => true | some b => b)
        halt
        (push (1 : Fin 2) (fun _ => false)
          (goto (fun _ => ()))))

/-- Config equality glue (probe-stuck-terms `bcfg2_eq` pattern; `FinTM2.Cfg`
ascription per Computable.lean:91). -/
theorem cfg_eq {l₁ l₂ : Option Unit} {v₁ v₂ : Option Bool}
    {S₁ S₂ : Fin 2 → List Bool}
    (hl : l₁ = l₂) (hv : v₁ = v₂) (hs : ∀ j, S₁ j = S₂ j) :
    (⟨l₁, v₁, S₁⟩ : peelTM.Cfg) = ⟨l₂, v₂, S₂⟩ := by
  rw [hl, hv, funext hs]

-- ================= single-step lemmas =================

/-- One step on an exposed `false` head: consume it, push one marker, loop. -/
theorem peel_step_marker (t out : List Bool) (v : Option Bool) :
    (flip bind peelTM.step) (some ⟨some (), v, bStk2 (false :: t) out⟩) =
      some ⟨some (), some false, bStk2 t (false :: out)⟩ := by
  show peelTM.step ⟨some (), v, bStk2 (false :: t) out⟩ = _
  simp [peelTM, TM2.step, TM2.stepAux, bStk2]
  congr 1
  refine cfg_eq rfl rfl ?_
  intro j
  have hcase : j = 0 ∨ j = 1 := by omega
  rcases hcase with rfl | rfl <;> simp [Function.update, bStk2]

/-- One step on the `true` terminator: consume it, halt. -/
theorem peel_step_terminator (t out : List Bool) (v : Option Bool) :
    (flip bind peelTM.step) (some ⟨some (), v, bStk2 (true :: t) out⟩) =
      some ⟨none, some true, bStk2 t out⟩ := by
  show peelTM.step ⟨some (), v, bStk2 (true :: t) out⟩ = _
  simp [peelTM, TM2.step, TM2.stepAux, bStk2]
  congr 1
  refine cfg_eq rfl rfl ?_
  intro j
  have hcase : j = 0 ∨ j = 1 := by omega
  rcases hcase with rfl | rfl <;> simp [Function.update, bStk2]

-- ================= the trace lemma =================

theorem rep_succ_append (n : ℕ) (l : List Bool) :
    List.replicate n false ++ (false :: l) = List.replicate (n + 1) false ++ l := by
  induction n with
  | zero => simp
  | succ m ih => simp [List.replicate_succ, List.cons_append, ih]

/-- **The mechanism validation:** for every `q` — including opaque instances —
the closed peel machine consumes a unary block of `q` false bits plus
terminator from the input tape in exactly `q + 1` steps, leaving the tail and
`q` markers on stack 1. Proved by induction on the generating parameter; the
machine is fixed throughout (no type variance), and each iota layer's
constructor shape is supplied by the proof (no freeze). -/
theorem peel_steps : ∀ (q : ℕ) (rest out : List Bool) (v : Option Bool),
    (flip bind peelTM.step)^[q + 1]
        (some ⟨some (), v, bStk2 (List.replicate q false ++ [true] ++ rest) out⟩) =
      some ⟨none, some true, bStk2 rest (List.replicate q false ++ out)⟩ := by
  intro q
  induction q with
  | zero =>
      intros rest out v
      -- tape: replicate 0 false ++ [true] ++ rest = true :: rest
      have htape : List.replicate 0 false ++ [true] ++ rest = true :: rest := by
        simp
      rw [htape, Nat.zero_add, Function.iterate_one, peel_step_terminator]
      simp
  | succ q' ih =>
      intros rest out v
      -- (induction already normalized q'.succ → q'+1 in index and replicate)
      -- tape at q'+1 exposes one false layer over the tape shape at q'
      have htape : List.replicate (q' + 1) false ++ [true] ++ rest
          = false :: (List.replicate q' false ++ [true] ++ rest) := by
        simp [List.replicate_succ, List.cons_append]
      rw [htape, Function.iterate_add_apply, Function.iterate_one,
        peel_step_marker, ih rest (false :: out) (some false), rep_succ_append]
