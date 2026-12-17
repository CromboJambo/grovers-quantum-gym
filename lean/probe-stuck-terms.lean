import PvsNP
import Mathlib.Computability.TuringMachine.Computable

open Turing StateTransition TM2 Stmt

/-!
# Probe: stuck-term matching under induction (§9.24 constraint 3)

Validates the one unvalidated mechanic behind leg 4a's uniform-family plan:
the builder emits bits that are *stuck arithmetic terms* (index expressions over
symbolic parameters), and output equality must be established by induction and
term matching — not reduction to literals. Non-production checkpoint, like
`probe-tm2-arch.lean`. Check with `lake env lean probe-stuck-terms.lean`.

Source-level confirmations (StackTuringMachine.lean:157-164):
- `push k f q, v, S => stepAux q v (update S k (f v :: S k))` — push does NOT
  case-split on the value: stuck Bools flow through by consing. ✓
- `peek`/`pop` pass `(S k).head?` / `.tail` to state functions — Option
  structure reduces even when elements are stuck; only branching on an element's
  truth value would stick. ✓ (not exercised here; structurally identical)
- FATAL when stuck: `branch` (`cond (f v)` needs a literal Bool) and `goto`
  (the next step runs `M (f v)` — the label must reduce). Hence §9.24
  constraints 1–2: tape-driven loops, branches only against structure-reducible
  values, constant/state-computed goto targets.

Part A: toy emitter machine pushes a stuck bit `decide (k = 0)` (k rigid under
the induction) per marker popped; `emit_steps` accumulates them into the output
stack — the count_steps pattern with stuck pushed values.

Part B: term-level matching against the real encoding functions at symbolic
indices — unfolding normalization, arithmetic equivalence under `decide`, and
successor-shape unfolding of `encNat`/`encodeNatAux` (the induction-step
mechanic M1/M2 lemmas will ride on).
-/

-- ================= Part A: stuck pushes through stepAux =================

/-- Two-stack emitter: stack 0 = loop markers (tape-driven termination),
stack 1 = output accumulator. σ buffers the peeked marker bit. -/
def bStk2 (markers out : List Bool) : Fin 2 → List Bool :=
  fun j => if j = 0 then markers else out

/-- Emitter parameterized by a rigid Nat `k`: every iteration pushes the stuck
bit `decide (k = 0)` onto the output stack. Under induction on the marker list,
`k` is untouched — the uniform-family pattern (§9.24). -/
def emitTM (k : ℕ) : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 1
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool
  initialState := none
  m := fun ph =>
    match ph.val with
    | 0 =>
        peek (0 : Fin 2) (fun _ o => o)
          (branch (fun st => st.isNone)
            (goto (fun _ => (1 : Fin 2)))
            (pop (0 : Fin 2) (fun st _ => st)
              (push (1 : Fin 2) (fun _ => decide (k = 0))
                (goto (fun _ => (0 : Fin 2))))))
    | _ => halt

/-- Config equality glue (M0 pattern). -/
theorem bcfg2_eq (k : ℕ)
    {l₁ l₂ : Option (Fin 2)} {v₁ v₂ : Option Bool} {S₁ S₂ : Fin 2 → List Bool}
    (hl : l₁ = l₂) (hv : v₁ = v₂) (hs : ∀ j, S₁ j = S₂ j) :
    (⟨l₁, v₁, S₁⟩ : (emitTM k).Cfg) = ⟨l₂, v₂, S₂⟩ := by
  rw [hl, hv, funext hs]

theorem emit_step_nonempty (k : ℕ) (b : Bool) (rest out : List Bool) (v : Option Bool) :
    (flip bind (emitTM k).step)
        (some ⟨some (0 : Fin 2), v, bStk2 (b :: rest) out⟩) =
      some ⟨some (0 : Fin 2), some b, bStk2 rest (decide (k = 0) :: out)⟩ := by
  show (emitTM k).step ⟨some (0 : Fin 2), v, bStk2 (b :: rest) out⟩ = _
  simp [emitTM, TM2.step, TM2.stepAux, bStk2]
  congr 1
  refine bcfg2_eq k rfl rfl ?_
  intro j
  have hcase : j = 0 ∨ j = 1 := by omega
  rcases hcase with rfl | rfl <;> simp [Function.update, bStk2]

theorem emit_step_empty (k : ℕ) (out : List Bool) (v : Option Bool) :
    (flip bind (emitTM k).step)
        (some ⟨some (0 : Fin 2), v, bStk2 [] out⟩) =
      some ⟨some (1 : Fin 2), none, bStk2 [] out⟩ := by
  show (emitTM k).step ⟨some (0 : Fin 2), v, bStk2 [] out⟩ = _
  simp [emitTM, TM2.step, TM2.stepAux, bStk2]
  rfl

/-- Marker-ordering algebra, generalized from M0's `rep_false_succ_append`
(CookLevinBuilder is standalone — no olean to import). -/
theorem rep_succ_append (n : ℕ) (s : Bool) (l : List Bool) :
    List.replicate n s ++ (s :: l) = List.replicate (n + 1) s ++ l := by
  induction n with
  | zero => simp
  | succ m ih => simp [List.replicate_succ, List.cons_append, ih]

/-- The loop lemma: `k` stays rigid while the marker list is consumed; the
accumulated output carries the stuck bit `decide (k = 0)` — term matching, not
literal reduction. -/
theorem emit_steps : ∀ (mlist : List Bool) (out0 : List Bool) (v : Option Bool) (k : ℕ),
    (flip bind (emitTM k).step)^[mlist.length + 1]
        (some ⟨some (0 : Fin 2), v, bStk2 mlist out0⟩) =
      some ⟨some (1 : Fin 2), none,
        bStk2 [] (List.replicate mlist.length (decide (k = 0)) ++ out0)⟩ := by
  intro mlist
  induction mlist with
  | nil =>
      intros out0 v k
      rw [List.length_nil, Nat.zero_add, Function.iterate_one, emit_step_empty]
      simp
  | cons b w ih =>
      intros out0 v k
      have hY : List.replicate w.length (decide (k = 0)) ++ (decide (k = 0) :: out0)
          = List.replicate (b :: w).length (decide (k = 0)) ++ out0 := by
        rw [List.length_cons, rep_succ_append]
      rw [show (b :: w).length + 1 = w.length + 1 + 1 from by simp,
        Function.iterate_add_apply, Function.iterate_one,
        emit_step_nonempty k b w out0 v,
        ih (decide (k = 0) :: out0) (some b) k, hY]

-- ============ Part B: term-level matching against real encodings ============

-- B1: the var-node encoding unfolds to its expected stuck shape at symbolic k.
example (k : ℕ) : encodeFormula (BoolFormula.var k)
    = [false, false, false] ++ (List.replicate (encNat k).length false ++ [true]) ++ encNat k := by
  simp [encodeFormula, encodeLenPref, encLenUnary]

-- B2: arithmetic equivalence under `decide` — machine-side bits and target-side
-- bits are different expressions that normalize equal (the constraint-3 microcosm).
example (j : ℕ) : decide ((j + 2) % 2 = 1) = decide (j % 2 = 1) := by
  have h : (j + 2) % 2 = j % 2 := by omega
  rw [h]

-- B3: `encNat`/`encodeNatAux` unfold under successor shape — the induction-step
-- mechanic for M1/M2 emission lemmas (case-split supplies the structure).
example (j : ℕ) : encNat (j + 2) = encodeNatAux ((j + 2) / 2) [decide ((j + 2) % 2 = 1)] := by
  simp [encNat, encodeNatAux]

-- B4: the two derivations of a var-node encoding agree as stuck terms — one via
-- `encodeFormula` unfolding, one hand-written in emitter shape; both sides carry
-- identical symbolic subterms and close by normalization.
example (j : ℕ) :
    [false, false, false] ++ (List.replicate (encNat (j + 2)).length false ++ [true])
      ++ encodeNatAux ((j + 2) / 2) [decide ((j + 2) % 2 = 1)]
    = encodeFormula (BoolFormula.var (j + 2)) := by
  simp [encodeFormula, encodeLenPref, encLenUnary, encNat, encodeNatAux]