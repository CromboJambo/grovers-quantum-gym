import PvsNP
import Mathlib.Computability.TuringMachine.Computable

open Turing StateTransition TM2 Stmt

/-!
# G5b leg 4a — the Cook–Levin formula builder machine (M0 skeleton)

Architecture: `docs/state/g3-evaluator-design.md` §9.23. Proof mechanics and
pitfalls: `lean/probe-tm2-arch.lean` (commit 251bd0b, non-production checkpoint).
Check with `lake env lean CookLevinBuilder.lean` from `lean/` (`import PvsNP`
resolves against the cached olean — verified 2026-12-17).

**M0 status (2026-12-17):** machine skeleton + P0 count phase implemented;
P1–P9 are `halt` stubs. The P0 loop lemma (`count_steps`) consumes the input,
preserves w reversed on stack 3, and leaves |w| false-markers on stack 2.

Milestone map (§9.23): M0 skeleton → M1 counter primitives (unary add, Horner
poly eval) → M2 index emission (encNat binary + lenpref, #eval-pinned) →
M3 gadget emission loops (five families, δ unrolled via σ registers) →
M4 assembly (`outputsFun`) → M5 discharge PvsNP.lean:6239.

Type-level roles (mathlib FinTM2): K = stack index type (here `Fin 4`:
0 = input w, destructively consumed; 1 = output accumulator; 2 = count markers /
work scratch; 3 = preserved w, reversed), Λ = function labels (`BuilderPhase`),
σ = finite registers (here `Option Bool`, the buffered tape bit — extended by
later milestones for carry flags and δ `(q, s)` registers).
-/

/-- Function labels: P0 count |w|; P1 evaluate certBound → B; P2 evaluate
verifyTime → T; P3 build x₀ + n/width setup; P4–P8 emit the five conjunct
subtrees of `cookLevinFormulaPartial` in encodeFormula order; P9 drain to the
output stack and halt. -/
abbrev BuilderPhase := Fin 10

/-- Concrete four-stack configuration: input remaining, output accumulator,
count markers / work scratch, preserved w (reversed). Mirrors the probe's
`stk3` helper. -/
def bStk (inp out cnt pres : List Bool) : Fin 4 → List Bool :=
  fun k => if k = 0 then inp else if k = 1 then out else if k = 2 then cnt else pres

-- M0: parameters unused until the δ-unrolled phases land; names kept for
-- signature stability across milestones.
set_option linter.unusedVariables false in
/-- The builder machine, parameterized by the simulating machine and the two
time-bound polynomials — all concrete in context after `obtain ⟨M_v, h_sim⟩ :=
v.simulates` (design doc §9.23 fact 1). M0: only P0 is implemented; every other
label halts immediately (stub). Later milestones replace stubs phase by phase. -/
def builderTM (M : SimpleTM) (cb vt : Polynomial ℕ) : FinTM2 where
  K := Fin 4
  k₀ := 0
  k₁ := 1
  Γ _ := Bool
  Λ := BuilderPhase
  main := 0
  σ := Option Bool
  initialState := none
  m := fun ph =>
    match ph.val with
    | 0 =>
        -- P0: peek input top; if empty goto P1, else pop, preserve the bit on
        -- stack 3, push a count marker on stack 2, loop. One step per bit
        -- (goto-delimited block).
        peek (0 : Fin 4) (fun _ o => o)
          (branch (fun st => st.isNone)
            (goto (fun _ => (1 : BuilderPhase)))
            (pop (0 : Fin 4) (fun st _ => st)
              (push (3 : Fin 4) (fun st => st.getD false)
                (push (2 : Fin 4) (fun _ => false)
                  (goto (fun _ => (0 : BuilderPhase)))))))
    | _ => halt

/-- Config equality glue (probe pattern: structure eta via field rewrites). -/
theorem bcfg_eq (M : SimpleTM) (cb vt : Polynomial ℕ)
    {l₁ l₂ : Option BuilderPhase} {v₁ v₂ : Option Bool} {S₁ S₂ : Fin 4 → List Bool}
    (hl : l₁ = l₂) (hv : v₁ = v₂) (hs : ∀ k, S₁ k = S₂ k) :
    (⟨l₁, v₁, S₁⟩ : (builderTM M cb vt).Cfg) = ⟨l₂, v₂, S₂⟩ := by
  rw [hl, hv, funext hs]

-- ---- P0 one-step lemmas (flip-bind form so `rw` matches inside iterates) ----

theorem count_step_nonempty (M : SimpleTM) (cb vt : Polynomial ℕ)
    (b : Bool) (rest cnt pres : List Bool) (v : Option Bool) :
    (flip bind (builderTM M cb vt).step)
        (some ⟨some (0 : BuilderPhase), v, bStk (b :: rest) [] cnt pres⟩) =
      some ⟨some (0 : BuilderPhase), some b, bStk rest [] (false :: cnt) (b :: pres)⟩ := by
  show (builderTM M cb vt).step ⟨some (0 : BuilderPhase), v, bStk (b :: rest) [] cnt pres⟩ = _
  simp [builderTM, TM2.step, TM2.stepAux, bStk]
  congr 1
  refine bcfg_eq M cb vt rfl rfl ?_
  intro k
  have hcase : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hcase with rfl | rfl | rfl | rfl <;> simp [Function.update, bStk]

theorem count_step_empty (M : SimpleTM) (cb vt : Polynomial ℕ)
    (cnt pres : List Bool) (v : Option Bool) :
    (flip bind (builderTM M cb vt).step)
        (some ⟨some (0 : BuilderPhase), v, bStk [] [] cnt pres⟩) =
      some ⟨some (1 : BuilderPhase), none, bStk [] [] cnt pres⟩ := by
  show (builderTM M cb vt).step ⟨some (0 : BuilderPhase), v, bStk [] [] cnt pres⟩ = _
  simp [builderTM, TM2.step, TM2.stepAux, bStk]
  rfl

/-- Stub-phase behavior at a concrete label: an unimplemented phase halts
immediately. (Symbolic labels can't reduce the `match` under simp; specialize
per label as milestones land.) -/
theorem stub_halt_step_1 (M : SimpleTM) (cb vt : Polynomial ℕ)
    (v : Option Bool) (S : Fin 4 → List Bool) :
    (flip bind (builderTM M cb vt).step) (some ⟨some (1 : BuilderPhase), v, S⟩) =
      some ⟨none, v, S⟩ := by
  show (builderTM M cb vt).step ⟨some (1 : BuilderPhase), v, S⟩ = _
  simp [builderTM, TM2.step, TM2.stepAux]
  rfl

-- ---- P0 loop lemma ----

/-- Marker-ordering algebra: pushing |w| false-markers (each push prepends)
commutes with a pre-existing marker tail. Used to match the machine's natural
accumulator output against the canonical `replicate` form. -/
theorem rep_false_succ_append (n : ℕ) (cnt : List Bool) :
    List.replicate n false ++ (false :: cnt) = List.replicate (n + 1) false ++ cnt := by
  induction n with
  | zero => simp
  | succ m ih => simp [List.replicate_succ, List.cons_append, ih]

theorem count_steps : ∀ (w : List Bool) (cnt pres : List Bool) (v : Option Bool)
    (M : SimpleTM) (cb vt : Polynomial ℕ),
    (flip bind (builderTM M cb vt).step)^[w.length + 1]
        (some ⟨some (0 : BuilderPhase), v, bStk w [] cnt pres⟩) =
      some ⟨some (1 : BuilderPhase), none,
        bStk [] [] (List.replicate w.length false ++ cnt) (w.reverse ++ pres)⟩ := by
  intro w
  induction w with
  | nil =>
      intros cnt pres v M cb vt
      rw [List.length_nil, Nat.zero_add, Function.iterate_one, count_step_empty]
      simp
  | cons b w ih =>
      intros cnt pres v M cb vt
      have hX : List.replicate w.length false ++ (false :: cnt)
          = List.replicate (b :: w).length false ++ cnt := by
        rw [List.length_cons]
        exact rep_false_succ_append w.length cnt
      have hY : w.reverse ++ (b :: pres) = (b :: w).reverse ++ pres := by
        rw [List.reverse_cons, List.append_assoc]
        rfl
      rw [show (b :: w).length + 1 = w.length + 1 + 1 from by simp,
        Function.iterate_add_apply, Function.iterate_one,
        count_step_nonempty M cb vt b w cnt pres v,
        ih (false :: cnt) (b :: pres) (some b) M cb vt, hX, hY]

/-- Empty-input trace: P0 exits to P1 after one step; the stub halts on the next. -/
example (M : SimpleTM) (cb vt : Polynomial ℕ) :
    (flip bind (builderTM M cb vt).step)^[2]
        (some ⟨some (0 : BuilderPhase), none, bStk [] [] [] []⟩) =
      some ⟨none, none, bStk [] [] [] []⟩ := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_add_apply, Function.iterate_one,
    count_step_empty M cb vt [] [] none]
  exact stub_halt_step_1 M cb vt none (bStk [] [] [] [])