import WalkPhase

open Turing StateTransition TM2 Stmt

/-!
# Probe: structural slot-4 preservation lift (B.4 window-invariance gate)

Lifts `m_touches_4_false`'s structural arm predicate to step-level stack
preservation, by induction on the Stmt tree. Machine-agnostic except for the
walkPhaseTM specialization (Γ = fun _ => Bool, Λ = Fin 168, σ = CCReg).
-/

def touches4P : Stmt (fun _ : Fin 27 => Bool) (Fin 168) CCReg → Bool
  | .push k _ q => decide (k = (4 : Fin 27)) || touches4P q
  | .peek k _ q => decide (k = (4 : Fin 27)) || touches4P q
  | .pop k _ q => decide (k = (4 : Fin 27)) || touches4P q
  | .load _ q => touches4P q
  | .branch _ q₁ q₂ => touches4P q₁ || touches4P q₂
  | .goto _ => false
  | .halt => false

theorem stepAux_stk4_preserved : ∀ (s : Stmt (fun _ : Fin 27 => Bool) (Fin 168) CCReg)
    (v : CCReg) (S : Fin 27 → List Bool),
    touches4P s = false → (stepAux s v S).stk (4 : Fin 27) = S (4 : Fin 27) := by
  intro s
  induction s with
  | push k f q ih =>
    intro v S ht
    simp only [touches4P, Bool.or_eq_false_iff] at ht
    have hd : decide (k = (4 : Fin 27)) = false := ht.1
    rw [decide_eq_false_iff_not] at hd
    have hstep : stepAux (Stmt.push k f q) v S =
        stepAux q v (Function.update S k (f v :: S k)) := rfl
    rw [hstep, ih v (Function.update S k (f v :: S k)) ht.2]
    have h4k : ¬((4 : Fin 27) = k) := fun h => hd h.symm
    simp [Function.update, h4k]
  | peek k f q ih =>
    intro v S ht
    simp only [touches4P, Bool.or_eq_false_iff] at ht
    have hstep : stepAux (Stmt.peek k f q) v S = stepAux q (f v (S k).head?) S := rfl
    rw [hstep]
    exact ih (f v (S k).head?) S ht.2
  | pop k f q ih =>
    intro v S ht
    simp only [touches4P, Bool.or_eq_false_iff] at ht
    have hd : decide (k = (4 : Fin 27)) = false := ht.1
    rw [decide_eq_false_iff_not] at hd
    have hstep : stepAux (Stmt.pop k f q) v S =
        stepAux q (f v (S k).head?) (Function.update S k (S k).tail) := rfl
    rw [hstep, ih (f v (S k).head?) (Function.update S k (S k).tail) ht.2]
    have h4k : ¬((4 : Fin 27) = k) := fun h => hd h.symm
    simp [Function.update, h4k]
  | load a q ih =>
    intro v S ht
    simp only [touches4P] at ht
    have hstep : stepAux (Stmt.load a q) v S = stepAux q (a v) S := rfl
    rw [hstep]
    exact ih (a v) S ht
  | branch f q₁ q₂ ih1 ih2 =>
    intro v S ht
    simp only [touches4P, Bool.or_eq_false_iff] at ht
    have hstep : stepAux (Stmt.branch f q₁ q₂) v S =
        cond (f v) (stepAux q₁ v S) (stepAux q₂ v S) := rfl
    rw [hstep]
    cases hfv : f v
    · exact ih2 v S ht.2
    · exact ih1 v S ht.1
  | goto f =>
    intro v S _
    rfl
  | halt =>
    intro v S _
    rfl

theorem wl_step_preserves_tmark2 {cfg cfg' : walkPhaseTM.Cfg} {l' : Fin 168}
    (hL : cfg.l = some l') (hstep : walkPhaseTM.step cfg = some cfg')
    (ht : touches4P (walkPhaseTM.m l') = false) :
    cfg'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some l' := by simpa using hL
  subst hl0
  have hunfold : walkPhaseTM.step (⟨some l', v, S⟩ : walkPhaseTM.Cfg) =
      some (stepAux (walkPhaseTM.m l') v S) := rfl
  -- term-level transport (rw hits the implicit-transparency trap on this region)
  have hsa : stepAux (walkPhaseTM.m l') v S = cfg' :=
    Option.some.inj (Eq.trans hunfold.symm hstep)
  exact Eq.trans (congrArg (fun c => c.stk (4 : Fin 27)) hsa.symm)
    (stepAux_stk4_preserved _ _ _ ht)

#print axioms stepAux_stk4_preserved
#print axioms wl_step_preserves_tmark2