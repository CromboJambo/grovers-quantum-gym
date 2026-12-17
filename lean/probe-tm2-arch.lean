import Mathlib.Computability.TuringMachine.Computable

open Turing StateTransition TM2 Stmt

/-!
# G5b leg 4a — TM2 control-machine architecture probe

**Status: GREEN (zero errors, zero sorries) as of 2026-12-17. PRESERVED AS AN
ARCHITECTURE CHECKPOINT — non-production; do not build on this file directly.**
This is the validated blueprint for the leg-4a `TM2ComputableInPolyTime`
construction: the real builder machine (in `PvsNP.lean`) reuses these patterns,
and this probe stays as the reference for what was proven and how. The patterns
below were each forced through six elaboration rounds; port them verbatim when
the real builder exposes a genuine limitation in one of them.

Validated mechanics:
1. `FinTM2` requires `[Fintype σ]` (finite states) and `[Fintype Λ]`,
   `[DecidableEq K]`, `[Fintype K]`, `[Fintype (Γ k₀)]` — provide the state
   instance via `inferInstanceAs (Fintype (Bool × Bool))` for product states
   (bare `inferInstance` does not delta-unfold a `def` synonym).
2. `TM2.step`/`TM2.stepAux` equations are `@[simp]` but do NOT fire from the
   default set on structure-literal configs — always pass them explicitly:
   `simp [tm, TM2.step, TM2.stepAux, ...]`. Follow with explicit `rfl`:
   simp's post-rfl runs at reducible transparency and misses semireducible
   def unfoldings (leaves "identical" terms unsolved).
3. One-step lemmas must be stated in **flip-bind form** — `(flip bind tm.step)
   (some cfg) = ...` — so `rw` matches syntactically inside iterate chains;
   prove via `show tm.step cfg = _` (defeq iota) then simp.
4. Iterate assembly: `Function.iterate_add_apply` + `iterate_one` peel one step
   at a time; NEVER rewrite bare numerals (`show (2:ℕ) = Nat.succ 1`) — the
   motive breaks on `Fin` label occurrences elsewhere in the term (NeZero
   instance mismatch). Use `iterate_succ_apply'` directly (unifies with literals).
5. Stack-field equalities are function equalities: `simp` will not funext.
   Glue pattern: `congr 1; refine cfg3_eq rfl rfl ?_; intro k; omega case split
   (k = 0 ∨ k = 1 ∨ k = 2); rcases with rfl; simp [Function.update, stk3]`.
   `fin_cases` fails here ("Or.casesOn can only eliminate into Prop" cascade);
   use omega + rcases. When both sides compute to the same literal lists,
   plain `congr 1` closes by kernel defeq — no glue needed.
6. Loop lemmas: induct on the list with accumulator AND state generalized
   (`∀ l acc s`), peel with iterate_add_apply, apply IH to the *new* acc/state.
   List arithmetic residual (`[b] ++ acc` vs `b :: acc`) needs explicit `rfl`.
7. Endpoint shape confirmed: `TM2OutputsInTime tm l l' m` unfolds to
   `EvalsToInTime tm.step (initList tm l) (some (haltList tm l')) m`;
   `initList`/`haltList` stk fields convert to concrete stack-helper form via
   pointwise lemmas + `cfg3_eq` (structure eta: `rw [hl, hv, funext hs]`).

The 12-step end-to-end example below is the template for the real
`outputsFun` proof: consume input → build output on work stack → drain →
halt with haltList-exact config.
-/

-- ============ Probe A: iterate mechanics ============

example (f : Nat → Option Nat) (n : Nat) : (flip bind f)^[1] n = f n := rfl

def tinyTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Unit
  initialState := ()
  m _ := halt

def tinyCfg : tinyTM.Cfg := ⟨some (), (), fun _ => []⟩

example : (flip bind tinyTM.step) tinyCfg = some ⟨none, (), fun _ => []⟩ := by
  show tinyTM.step tinyCfg = _
  simp [tinyTM, tinyCfg, TM2.step, TM2.stepAux]
  rfl

example : EvalsToInTime tinyTM.step tinyCfg (some ⟨none, (), fun _ => []⟩) 1 :=
  ⟨⟨1, by show tinyTM.step tinyCfg = _; simp [tinyTM, tinyCfg, TM2.step, TM2.stepAux]; rfl⟩,
    Nat.le_refl 1⟩

-- ============ Probe B: the control machine ============

/-- Stacks: 0 = input, 1 = output, 2 = work. State: (bit buffer, empty flag). -/
def ctrlSigma := Bool × Bool

instance : Fintype ctrlSigma := inferInstanceAs (Fintype (Bool × Bool))

def ctrlInit : ctrlSigma := (false, false)

/-- The fixed output: `encodeFormula (and tt ff)` = [F,T,F] ++ [T,F,F] ++ [T,F,T]. -/
def ctrlBits : List Bool := [false, true, false, true, false, false, true, false, true]

def ctrlTM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 1
  Γ _ := Bool
  Λ := Fin 3
  main := 0
  σ := ctrlSigma
  initialState := ctrlInit
  m := fun l =>
    match l.val with
    | 0 => -- consume input: peek 0 → flag; if empty goto build, else pop and repeat
      peek 0 (fun s o => (s.1, o.isNone))
        (branch (fun s => s.2) (goto (fun _ => (1 : Fin 3)))
          (pop 0 (fun s _ => s) (goto (fun _ => (0 : Fin 3)))))
    | 1 => -- build: push ctrlBits in forward order onto the work stack, goto drain
      push 2 (fun _ => false)
      (push 2 (fun _ => true)
      (push 2 (fun _ => false)
      (push 2 (fun _ => true)
      (push 2 (fun _ => false)
      (push 2 (fun _ => false)
      (push 2 (fun _ => true)
      (push 2 (fun _ => false)
      (push 2 (fun _ => true)
        (goto (fun _ => (2 : Fin 3)))))))))))
    | _ => -- drain: peek 2 → flag; if empty reset state and halt, else move top to output
      peek 2 (fun s o => (s.1, o.isNone))
        (branch (fun s => s.2)
          (load (fun _ => ctrlInit) halt)
          (pop 2 (fun s o => (o.getD false, s.2))
            (push 1 (fun s => s.1)
              (goto (fun _ => (2 : Fin 3))))))

/-- Stack helper: concrete three-stack configuration. -/
def stk3 (s0 s1 s2 : List Bool) : Fin 3 → List Bool :=
  fun k => if k = 0 then s0 else if k = 1 then s1 else s2

-- ---- structure glue ----

/-- Config equality from field equalities (stacks pointwise). -/
theorem cfg3_eq {l₁ l₂ : Option (Fin 3)} {v₁ v₂ : ctrlSigma} {S₁ S₂ : Fin 3 → List Bool}
    (hl : l₁ = l₂) (hv : v₁ = v₂) (hs : ∀ k, S₁ k = S₂ k) :
    (⟨l₁, v₁, S₁⟩ : ctrlTM.Cfg) = ⟨l₂, v₂, S₂⟩ := by
  rw [hl, hv, funext hs]

theorem initList_stk (w : List Bool) (k : Fin 3) :
    (initList ctrlTM w).stk k = stk3 w [] [] k := by
  have hcase : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hcase with rfl | rfl | rfl <;> simp [initList, stk3, ctrlTM] <;> try rfl

theorem haltList_stk (bits : List Bool) (k : Fin 3) :
    (haltList ctrlTM bits).stk k = stk3 [] bits [] k := by
  have hcase : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hcase with rfl | rfl | rfl <;> simp [haltList, stk3, ctrlTM] <;> try rfl

-- ---- one-step lemmas (flip-bind form so `rw` matches inside iterates) ----

theorem consume_step_nonempty (s : ctrlSigma) (b : Bool) (w : List Bool) :
    (flip bind ctrlTM.step) (some ⟨some (0 : Fin 3), s, stk3 (b :: w) [] []⟩) =
      some ⟨some (0 : Fin 3), (s.1, false), stk3 w [] []⟩ := by
  show ctrlTM.step ⟨some (0 : Fin 3), s, stk3 (b :: w) [] []⟩ = _
  simp [ctrlTM, TM2.step, TM2.stepAux, stk3]
  congr 1
  refine cfg3_eq rfl rfl ?_
  intro k
  have hcase : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hcase with rfl | rfl | rfl <;> simp [Function.update, stk3]

theorem consume_step_empty (s : ctrlSigma) :
    (flip bind ctrlTM.step) (some ⟨some (0 : Fin 3), s, stk3 [] [] []⟩) =
      some ⟨some (1 : Fin 3), (s.1, true), stk3 [] [] []⟩ := by
  show ctrlTM.step ⟨some (0 : Fin 3), s, stk3 [] [] []⟩ = _
  simp [ctrlTM, TM2.step, TM2.stepAux, stk3]
  rfl

theorem build_step (s : ctrlSigma) :
    (flip bind ctrlTM.step) (some ⟨some (1 : Fin 3), s, stk3 [] [] []⟩) =
      some ⟨some (2 : Fin 3), s, stk3 [] [] ctrlBits.reverse⟩ := by
  show ctrlTM.step ⟨some (1 : Fin 3), s, stk3 [] [] []⟩ = _
  simp [ctrlTM, TM2.step, TM2.stepAux, stk3]
  congr 1
  refine cfg3_eq rfl rfl ?_
  intro k
  have hcase : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hcase with rfl | rfl | rfl <;> simp [Function.update, stk3, ctrlBits]

theorem drain_step (s0 acc : List Bool) (s : ctrlSigma) (b : Bool) (l : List Bool) :
    (flip bind ctrlTM.step) (some ⟨some (2 : Fin 3), s, stk3 s0 acc (b :: l)⟩) =
      some ⟨some (2 : Fin 3), (b, false), stk3 s0 (b :: acc) l⟩ := by
  show ctrlTM.step ⟨some (2 : Fin 3), s, stk3 s0 acc (b :: l)⟩ = _
  simp [ctrlTM, TM2.step, TM2.stepAux, stk3]
  congr 1
  refine cfg3_eq rfl rfl ?_
  intro k
  have hcase : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hcase with rfl | rfl | rfl <;> simp [Function.update, stk3]

theorem drain_exit_step (s0 acc : List Bool) (s : ctrlSigma) :
    (flip bind ctrlTM.step) (some ⟨some (2 : Fin 3), s, stk3 s0 acc []⟩) =
      some ⟨none, ctrlInit, stk3 s0 acc []⟩ := by
  show ctrlTM.step ⟨some (2 : Fin 3), s, stk3 s0 acc []⟩ = _
  simp [ctrlTM, TM2.step, TM2.stepAux, stk3]
  rfl

-- ---- loop lemmas ----

theorem consume_steps : ∀ (w : List Bool) (s : ctrlSigma),
    (flip bind ctrlTM.step)^[w.length + 1]
        (some ⟨some (0 : Fin 3), s, stk3 w [] []⟩) =
      some ⟨some (1 : Fin 3), (s.1, true), stk3 [] [] []⟩ := by
  intro w
  induction w with
  | nil =>
      intro s
      rw [List.length_nil, Nat.zero_add, Function.iterate_one, consume_step_empty]
  | cons b w ih =>
      intro s
      rw [show (b :: w).length + 1 = w.length + 1 + 1 from by simp,
        Function.iterate_add_apply, Function.iterate_one,
        consume_step_nonempty s b w, ih (s.1, false)]

theorem drain_steps (s0 : List Bool) : ∀ (l : List Bool) (acc : List Bool) (s : ctrlSigma),
    (flip bind ctrlTM.step)^[l.length + 1]
        (some ⟨some (2 : Fin 3), s, stk3 s0 acc l⟩) =
      some ⟨none, ctrlInit, stk3 s0 (l.reverse ++ acc) []⟩ := by
  intro l
  induction l with
  | nil =>
      intro acc s
      rw [List.length_nil, Nat.zero_add, Function.iterate_one, drain_exit_step,
        List.reverse_nil, List.nil_append]
  | cons b l ih =>
      intro acc s
      have hrev : (b :: l).reverse ++ acc = l.reverse ++ (b :: acc) := by
        rw [List.reverse_cons, List.append_assoc]
        rfl
      rw [show (b :: l).length + 1 = l.length + 1 + 1 from by simp,
        Function.iterate_add_apply, Function.iterate_one, drain_step s0 acc s b l,
        ih (b :: acc) (b, false), hrev]

-- Concrete end-to-end run: empty input, 12 steps total.
example :
    (flip bind ctrlTM.step)^[12] (some (initList ctrlTM [])) =
      some (haltList ctrlTM ctrlBits) := by
  have hinit : initList ctrlTM [] = ⟨some (0 : Fin 3), ctrlInit, stk3 [] [] []⟩ :=
    cfg3_eq rfl rfl (fun k => initList_stk [] k)
  have hhalt : haltList ctrlTM ctrlBits = ⟨none, ctrlInit, stk3 [] ctrlBits []⟩ :=
    cfg3_eq rfl rfl (fun k => haltList_stk ctrlBits k)
  rw [hinit, hhalt]
  have h12 : (flip bind ctrlTM.step)^[2]
      (some ⟨some (0 : Fin 3), ctrlInit, stk3 [] [] []⟩) =
      some ⟨some (2 : Fin 3), (false, true), stk3 [] [] ctrlBits.reverse⟩ := by
    rw [Function.iterate_succ_apply', Function.iterate_one, consume_step_empty]
    exact build_step (ctrlInit.1, true)
  rw [show (12 : ℕ) = 10 + 2 from rfl, Function.iterate_add_apply, h12]
  have h10 := drain_steps [] ctrlBits.reverse [] (false, true)
  rw [show (10 : ℕ) = (ctrlBits.reverse).length + 1 from by simp [ctrlBits]]
  rw [h10]
  congr 1