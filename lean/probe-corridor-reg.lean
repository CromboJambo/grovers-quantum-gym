import WalkLedger

open Turing StateTransition TM2 Stmt

/-!
# Probe: reg.B = none along the A-span route — inc 16a

Gap characterization (from scoping): the corridor endpoint config needs `reg.B = none`
(var.2.1) to feed inc-13's dual-fuel cycle iteration and inc-15's end-to-end seeding fact.
The span leg returns the LEAST-REACH config and discards the reg conjunct that its internal
witness (wl_A_cluster_span_reaches_89_reg) concludes.

Resolution structure (all verified against δ code + landed lemma conclusions):
- FUSED_SV(99) pops C0KEEP@5 → c1 and PSV@15 → c2; the both-nil branch requires both none,
  so wl_a_fused_sv_both_none's conclusion `(none, none, v.2.2.1, …)` establishes var.2.1 = none
  AT THE STEP LEVEL for 99→101 (δ fact A).
- Every SE-chain step [102,115] preserves c2: the only pop continuation in that range is
  `(h, s.2)` (writes c1); se-step lemma conclusions show component 2 = v.2.1 verbatim
  (δ fact B). E.g. wl_a_se3_none_gen concludes `(none, v.2.1, …)`.
- FIN_SV(101)'s load preserves c2; the SE chain is entered only from 101; 89 only from 115.

So: along any orbit starting at a label in [92,100], reg.B = none holds from the first
arrival at 101 onward. Formulated as a disjunctive closure invariant:
  "c.var.2.1 = none ∨ c.l ∈ [92,100]"
maintained by a mirror of wl_a_span_succ (audit) and consumed by a strengthened span closure.

This probe lands (inc 16a):
1. `wlSpanEarlyLabel` — interval predicate for [92,100] + not-early helper.
2. `wl_a_span_succ_regdisj` — audit mirror with reg disjunct conclusion.
3. `wl_a_span_upto_89_regdisj` — strengthened closure (start hypothesis: label 92).
4. `wl_A_span_leg_tmark2_reg` — span leg + reg.B conjunct (@4 via const_nonwriters as the
   landed span leg; reg at first-reach config via the disjunct forced left at 89).

Next (inc 16b): corridor variant with reg endpoint + final assembly
(CP_A(29) ∧ cons-shaped @26 ⇒ R_DRIVER(155) with @4 = true :: cfg.stk 4).
-/

-- ---------------------------------------------------------------------------
-- Part 0: early-span interval predicate
-- ---------------------------------------------------------------------------

/-- Labels [92,100]: the A-span region BEFORE FIN_SV(101), where reg.B is not yet
established. Configs at these labels carry no reg.B guarantee; configs from 101 onward
carry reg.B = none (established by the FUSED_SV exhaustion step, preserved by SE chain). -/
def wlSpanEarlyLabel (c : walkPhaseTM.Cfg) : Prop :=
  ∃ l : Fin 168, c.l = some l ∧ (92 : ℕ) ≤ l.val ∧ l.val ≤ 100

theorem wl_not_spanEarly_of_label_out {c : walkPhaseTM.Cfg} {L : Fin 168}
    (hl : c.l = some L) (h : L.val < 92 ∨ (100 : ℕ) < L.val) : ¬wlSpanEarlyLabel c := by
  rintro ⟨l, hlc, hge, hle⟩
  have hll : l = L := Option.some.inj (hlc.symm.trans hl)
  subst hll
  cases h with
  | inl hlt => omega
  | inr hgt => omega

/-- **wl_a_span_succ_regdisj** — span successor audit carrying the reg.B disjunct.
Mirror of wl_a_span_succ (same δ facts, same shape rewrites); each arm additionally
concludes `c'.var.2.1 = none ∨ wlSpanEarlyLabel c'` from `hreg : c.var.2.1 = none ∨
wlSpanEarlyLabel c`. Arm classes:
- [92,98] ∪ {100}: successors stay in [92,100] → right disjunct (no reg info needed).
- 99 both-nil → 101: δ fact A — wl_a_fused_sv_both_none's register conclusion is
  `(none, none, …)`, so `Or.inl rfl`; cons arms → 100 → right.
- 101 and [102,115] steps (incl. the 89 exit): hypothesis forces c2 = none (label not
  early); δ fact B preservation (only pop continuation in range is `(h, s.2)`, writing c1)
  gives the left disjunct at the successor. -/
theorem wl_a_span_succ_regdisj {c : walkPhaseTM.Cfg} (hspan : wlASpanLabel c)
    (hreg : c.var.2.1 = none ∨ wlSpanEarlyLabel c) :
    ∃ c', walkPhaseTM.step c = some c' ∧
      (wlASpanLabel c' ∨ c'.l = some (89 : Fin 168)) ∧
      (c'.var.2.1 = none ∨ wlSpanEarlyLabel c') := by
  rcases c with ⟨l, v, S⟩
  simp only [wlASpanLabel] at hspan
  rcases hspan with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- 92 FUSED: rewrite stack into wlFusedStk form, 8-way shape split

    have hshape : S = wlFusedStk (S (17 : Fin 27)) (S (16 : Fin 27)) (S (14 : Fin 27)) S :=
      (show ∀ (T : Fin 27 → List Bool),
          T = wlFusedStk (T (17 : Fin 27)) (T (16 : Fin 27)) (T (14 : Fin 27)) T from by
        intro T
        funext k
        by_cases h17 : k = (17 : Fin 27)
        · subst h17; simp [wlFusedStk]
        · by_cases h16 : k = (16 : Fin 27)
          · subst h16; simp [wlFusedStk, h17]
          · by_cases h14 : k = (14 : Fin 27)
            · subst h14; simp [wlFusedStk, h17, h16]
            · simp [wlFusedStk, h17, h16, h14]) S
    rw [hshape]
    generalize ha17 : S (17 : Fin 27) = A17
    generalize ha16 : S (16 : Fin 27) = A16
    generalize ha14 : S (14 : Fin 27) = A14
    rcases A17 with _ | ⟨x, a⟩ <;> rcases A16 with _ | ⟨y, b⟩ <;> rcases A14 with _ | ⟨z, c⟩
    · exact ⟨_, wl_a_fused_allnone_sc v S, Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), Or.inr ⟨(95 : Fin 168), rfl, by decide⟩⟩
    · exact ⟨_, wl_a_fused_str_only_sc v z c S, Or.inl (Or.inr (Or.inl rfl)), Or.inr ⟨(93 : Fin 168), rfl, by decide⟩⟩
    · exact ⟨_, wl_a_fused_const_only_sc v y b S, Or.inl (Or.inr (Or.inl rfl)), Or.inr ⟨(93 : Fin 168), rfl, by decide⟩⟩
    · exact ⟨_, wl_a_fused_const_str_sc v y z b c S, Or.inl (Or.inr (Or.inl rfl)), Or.inr ⟨(93 : Fin 168), rfl, by decide⟩⟩
    · exact ⟨_, wl_a_fused_passthrough_ctr_sc v x a S, Or.inl (Or.inr (Or.inl rfl)), Or.inr ⟨(93 : Fin 168), rfl, by decide⟩⟩
    · exact ⟨_, wl_a_fused_ctr_str_sc v x z a c S, Or.inl (Or.inr (Or.inl rfl)), Or.inr ⟨(93 : Fin 168), rfl, by decide⟩⟩
    · exact ⟨_, wl_a_fused_ctr_const_sc v x y a b S, Or.inl (Or.inr (Or.inl rfl)), Or.inr ⟨(93 : Fin 168), rfl, by decide⟩⟩
    · exact ⟨_, wl_a_fused_some_sc v x y z a b c S, Or.inl (Or.inr (Or.inl rfl)), Or.inr ⟨(93 : Fin 168), rfl, by decide⟩⟩
  · -- 93 RETAIN: routes to COMPUTE(94) unconditionally

    obtain ⟨reg', stk', hseq, _⟩ := wl_a_retain_s_routes_compute v S
    exact ⟨⟨some (94 : Fin 168), reg', stk'⟩, hseq, Or.inl (Or.inr (Or.inr (Or.inl rfl))), Or.inr ⟨(94 : Fin 168), rfl, by decide⟩⟩
  · -- 94 COMPUTE: loops back to FUSED(92)

    exact ⟨_, wl_a_compute_step_sc v S, Or.inl (Or.inl rfl), Or.inr ⟨(92 : Fin 168), rfl, by decide⟩⟩
  · -- 95 FIN: p4 register branch → 96

    rcases v with ⟨A, B, C, p4, p5⟩
    cases p4 with
    | false => exact ⟨_, wl_a_fin_false_sc A B C p5 S, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), Or.inr ⟨(96 : Fin 168), rfl, by decide⟩⟩
    | true => exact ⟨_, wl_a_fin_true_sc A B C p5 S, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), Or.inr ⟨(96 : Fin 168), rfl, by decide⟩⟩
  · -- 96 FIN-c: p5 register branch → 97

    rcases v with ⟨A, B, C, p4, p5⟩
    cases p5 with
    | false => exact ⟨_, wl_a_fin_c_false_sc A B C p4 S, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), Or.inr ⟨(97 : Fin 168), rfl, by decide⟩⟩
    | true => exact ⟨_, wl_a_fin_c_true_sc A B C p4 S, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), Or.inr ⟨(97 : Fin 168), rfl, by decide⟩⟩
  · -- 97 RS drain: wlRSStk rewrite (@25 = rs), split on S 25; @14 passes through as `o`

    have hshape : S = wlRSStk (S (25 : Fin 27)) (S (14 : Fin 27)) S :=
      (show ∀ (T : Fin 27 → List Bool),
          T = wlRSStk (T (25 : Fin 27)) (T (14 : Fin 27)) T from by
        intro T
        funext k
        by_cases h25 : k = (25 : Fin 27)
        · subst h25; simp [wlRSStk]
        · by_cases h14 : k = (14 : Fin 27)
          · subst h14; simp [wlRSStk, h25]
          · simp [wlRSStk, h25, h14]) S
    rw [hshape]
    generalize ha25 : S (25 : Fin 27) = A25
    rcases A25 with _ | ⟨b, rest⟩
    · exact ⟨_, wl_a_restore_s_none_sc v (S (14 : Fin 27)) S, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))), Or.inr ⟨(98 : Fin 168), rfl, by decide⟩⟩
    · exact ⟨_, wl_a_restore_s_some_sc v b rest (S (14 : Fin 27)) S, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), Or.inr ⟨(97 : Fin 168), rfl, by decide⟩⟩
  · -- 98 NC drain: wlNCStk rewrite (@21 = sumc), split on S 21; @17 passes through as `o`

    have hshape : S = wlNCStk (S (21 : Fin 27)) (S (17 : Fin 27)) S :=
      (show ∀ (T : Fin 27 → List Bool),
          T = wlNCStk (T (21 : Fin 27)) (T (17 : Fin 27)) T from by
        intro T
        funext k
        by_cases h21 : k = (21 : Fin 27)
        · subst h21; simp [wlNCStk]
        · by_cases h17 : k = (17 : Fin 27)
          · subst h17; simp [wlNCStk, h21]
          · simp [wlNCStk, h21, h17]) S
    rw [hshape]
    generalize ha21 : S (21 : Fin 27) = A21
    rcases A21 with _ | ⟨b, rest⟩
    · exact ⟨_, wl_a_newctr_none_sc v (S (17 : Fin 27)) S, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))), Or.inr ⟨(99 : Fin 168), rfl, by decide⟩⟩
    · exact ⟨_, wl_a_newctr_some_sc v b rest (S (17 : Fin 27)) S, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))), Or.inr ⟨(98 : Fin 168), rfl, by decide⟩⟩
  · -- 99 SV: split on S 5 × S 15 (4 combos); any cons → 100, both nil → 101

    cases h5 : S (5 : Fin 27) with
    | nil =>
      cases h15 : S (15 : Fin 27) with
      | nil => exact ⟨_, wl_a_fused_sv_both_none v S h5 h15, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))), Or.inl rfl⟩
      | cons b15 rest15 =>
        exact ⟨_, wl_a_fused_sv_ncons_gen v b15 rest15 S h5 h15, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))), Or.inr ⟨(100 : Fin 168), rfl, by decide⟩⟩
    | cons b5 rest5 =>
      cases h15 : S (15 : Fin 27) with
      | nil => exact ⟨_, wl_a_fused_sv_cnil_gen v b5 rest5 S h5 h15, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))), Or.inr ⟨(100 : Fin 168), rfl, by decide⟩⟩
      | cons b15 rest15 =>
        exact ⟨_, wl_a_fused_sv_some_gen v b5 b15 rest5 rest15 S h5 h15, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))), Or.inr ⟨(100 : Fin 168), rfl, by decide⟩⟩
  · -- 100 SV compute: loops back to 99

    exact ⟨_, wl_a_compute_sv_step v S, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))), Or.inr ⟨(99 : Fin 168), rfl, by decide⟩⟩
  · -- 101 FIN-SV: p4 register branch → 102

    rcases v with ⟨A, B, C, p4, p5⟩
    cases p4 with
    | false => exact ⟨_, wl_a_fin_sv_false A B C p5 S, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))), Or.inl (Or.resolve_right hreg (wl_not_spanEarly_of_label_out rfl (Or.inr (by decide))))⟩
    | true => exact ⟨_, wl_a_fin_sv_true A B C p5 S, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))), Or.inl (Or.resolve_right hreg (wl_not_spanEarly_of_label_out rfl (Or.inr (by decide))))⟩
  · -- 102 SE step → 103

    exact ⟨_, wl_a_se1_step v S, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))), Or.inl (Or.resolve_right hreg (wl_not_spanEarly_of_label_out rfl (Or.inr (by decide))))⟩
  · -- 103 SE step → 104

    exact ⟨_, wl_a_se2_step v S, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))), Or.inl (Or.resolve_right hreg (wl_not_spanEarly_of_label_out rfl (Or.inr (by decide))))⟩
  · -- 104 SE split: cons self-loops at 104, nil → 105

    cases h23 : S (23 : Fin 27) with
    | nil => exact ⟨_, wl_a_se3_none_gen v S h23, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))), Or.inl (Or.resolve_right hreg (wl_not_spanEarly_of_label_out rfl (Or.inr (by decide))))⟩
    | cons b rest => exact ⟨_, wl_a_se3_some_gen v b rest S h23, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))), Or.inl (Or.resolve_right hreg (wl_not_spanEarly_of_label_out rfl (Or.inr (by decide))))⟩
  · -- 105 SE step → 106

    exact ⟨_, wl_a_se4_step v S, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))), Or.inl (Or.resolve_right hreg (wl_not_spanEarly_of_label_out rfl (Or.inr (by decide))))⟩
  · -- 106 SE split: cons self-loops at 106, nil → 107

    cases h20 : S (20 : Fin 27) with
    | nil => exact ⟨_, wl_a_se5_none_gen v S h20, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))), Or.inl (Or.resolve_right hreg (wl_not_spanEarly_of_label_out rfl (Or.inr (by decide))))⟩
    | cons b rest => exact ⟨_, wl_a_se5_some_gen v b rest S h20, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))), Or.inl (Or.resolve_right hreg (wl_not_spanEarly_of_label_out rfl (Or.inr (by decide))))⟩
  · -- 107 SE step → 108

    exact ⟨_, wl_a_se6_step v S, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))), Or.inl (Or.resolve_right hreg (wl_not_spanEarly_of_label_out rfl (Or.inr (by decide))))⟩
  · -- 108 SE step → 109

    exact ⟨_, wl_a_se7_step v S, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))), Or.inl (Or.resolve_right hreg (wl_not_spanEarly_of_label_out rfl (Or.inr (by decide))))⟩
  · -- 109 SE split: cons self-loops at 109, nil → 110

    cases h22 : S (22 : Fin 27) with
    | nil => exact ⟨_, wl_a_se8_none_gen v S h22, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))), Or.inl (Or.resolve_right hreg (wl_not_spanEarly_of_label_out rfl (Or.inr (by decide))))⟩
    | cons b rest => exact ⟨_, wl_a_se8_some_gen v b rest S h22, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))), Or.inl (Or.resolve_right hreg (wl_not_spanEarly_of_label_out rfl (Or.inr (by decide))))⟩
  · -- 110 SE step → 111

    exact ⟨_, wl_a_se9_step v S, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))), Or.inl (Or.resolve_right hreg (wl_not_spanEarly_of_label_out rfl (Or.inr (by decide))))⟩
  · -- 111 SE split: cons self-loops at 111, nil → 112

    cases h19 : S (19 : Fin 27) with
    | nil => exact ⟨_, wl_a_se10_none_gen v S h19, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))), Or.inl (Or.resolve_right hreg (wl_not_spanEarly_of_label_out rfl (Or.inr (by decide))))⟩
    | cons b rest => exact ⟨_, wl_a_se10_some_gen v b rest S h19, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))), Or.inl (Or.resolve_right hreg (wl_not_spanEarly_of_label_out rfl (Or.inr (by decide))))⟩
  · -- 112 SE step → 113

    exact ⟨_, wl_a_se11_step v S, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))), Or.inl (Or.resolve_right hreg (wl_not_spanEarly_of_label_out rfl (Or.inr (by decide))))⟩
  · -- 113 SE split: cons self-loops at 113, nil → 114

    cases h9 : S (9 : Fin 27) with
    | nil => exact ⟨_, wl_a_se12_none_gen v S h9, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))), Or.inl (Or.resolve_right hreg (wl_not_spanEarly_of_label_out rfl (Or.inr (by decide))))⟩
    | cons b rest => exact ⟨_, wl_a_se12_some_gen v b rest S h9, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))), Or.inl (Or.resolve_right hreg (wl_not_spanEarly_of_label_out rfl (Or.inr (by decide))))⟩
  · -- 114 SE step → 115

    exact ⟨_, wl_a_se13_step v S, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))))))))), Or.inl (Or.resolve_right hreg (wl_not_spanEarly_of_label_out rfl (Or.inr (by decide))))⟩
  · -- 115 SE14: split on S 8; cons self-loops, nil → EXIT at 89

    cases h8 : S (8 : Fin 27) with
    | nil => exact ⟨_, wl_a_se14_none_gen v S h8, Or.inr rfl, Or.inl (Or.resolve_right hreg (wl_not_spanEarly_of_label_out rfl (Or.inr (by decide))))⟩
    | cons b rest => exact ⟨_, wl_a_se14_some_gen v b rest S h8, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))))))))), Or.inl (Or.resolve_right hreg (wl_not_spanEarly_of_label_out rfl (Or.inr (by decide))))⟩

-- ---------------------------------------------------------------------------
-- Part 2: strengthened span closure (start at label 92)
-- ---------------------------------------------------------------------------

/-- **wl_a_span_upto_89_regdisj** — span closure carrying the reg.B disjunct. Start
hypothesis: cfg at label 92 (∈ [92,100], right disjunct at step 0). The induction maintains
`c.var.2.1 = none ∨ wlSpanEarlyLabel c` via wl_a_span_succ_regdisj; at the first reach of 89
the disjunct is forced left (89 < 92), giving reg.B = none at the endpoint. -/
theorem wl_a_span_upto_89_regdisj {cfg : walkPhaseTM.Cfg} (h92 : cfg.l = some (92 : Fin 168))
    {N : ℕ} (hmin : ∀ m < N, wlOrbitLabel m cfg ≠ some (89 : Fin 168)) :
    ∀ j ≤ N, ∃ c, wlOrbit j cfg = some c ∧
      (wlASpanLabel c ∨ c.l = some (89 : Fin 168)) ∧
      (c.var.2.1 = none ∨ wlSpanEarlyLabel c) := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨cfg, rfl,
      (by simp only [wlASpanLabel]; exact Or.inl (Or.inl h92)),
      (by simp only [wlSpanEarlyLabel]; exact Or.inr ⟨(92 : Fin 168), h92, by decide, by decide⟩)⟩
  | succ k ih =>
    intro hk1
    obtain ⟨c, horbit_k, hrange_k, hregdisj_k⟩ := ih (by omega)
    rcases hrange_k with hspan_k | h89_k
    · -- span config: successor exists via the regdisj audit
      obtain ⟨c', hseq, hrange', hregdisj'⟩ := wl_a_span_succ_regdisj hspan_k hregdisj_k
      have horbit_k1 : wlOrbit k.succ cfg = some c' := by
        have h1 := wl_orbit_succ_bind k cfg
        rw [horbit_k] at h1
        have h2 : (some c) >>= walkPhaseTM.step = walkPhaseTM.step c := rfl
        rw [h2, hseq] at h1
        exact h1
      exact ⟨c', horbit_k1, hrange', hregdisj'⟩
    · -- 89-reach before N contradicts first-reach minimality
      exfalso
      have hlabel : wlOrbitLabel k cfg = some (89 : Fin 168) := by
        show (wlOrbit k cfg).bind (fun x => x.l) = some (89 : Fin 168)
        rw [horbit_k]
        exact h89_k
      exact hmin k (by omega) hlabel

-- ---------------------------------------------------------------------------
-- Part 3: span leg with reg.B conjunct
-- ---------------------------------------------------------------------------

/-- **wl_A_span_leg_tmark2_reg** — FUSED_S(92) → POST_S(89) carrying TMARK2@4 AND reg.B = none.
Same structure as wl_A_span_leg_tmark2 (least-reach + const_nonwriters lift), with the endpoint
reg conjunct from wl_a_span_upto_89_regdisj: at the first reach of 89 the disjunct
`c.var.2.1 = none ∨ wlSpanEarlyLabel c` is forced left (89 < 92). -/
theorem wl_A_span_leg_tmark2_reg {cfg : walkPhaseTM.Cfg} (h92 : cfg.l = some (92 : Fin 168)) :
    ∃ (N : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit N cfg = some c' ∧
      c'.l = some (89 : Fin 168) ∧ c'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) ∧
      c'.var.2.1 = none := by
  obtain ⟨N₀, c₈₉, horbit₀, hc₈₉l, _, _⟩ :=
    wl_A_cluster_span_reaches_89_reg (cfg := cfg) h92
  have hreach : wlReachesLabel (89 : Fin 168) cfg := by
    refine ⟨N₀, ?_⟩
    show (wlOrbit N₀ cfg).bind (fun x => x.l) = some (89 : Fin 168)
    rw [horbit₀]
    exact hc₈₉l
  obtain ⟨N₁, hN1reach, hN1min⟩ := wl_orbit_least_label hreach
  obtain ⟨c', hc'orbit, hrangec', hregdisj⟩ :=
    wl_a_span_upto_89_regdisj h92 hN1min N₁ (Nat.le_refl N₁)
  have h89N : c'.l = some (89 : Fin 168) := by
    have h2 : (wlOrbit N₁ cfg).bind (fun x => x.l) = some (89 : Fin 168) := hN1reach
    rw [hc'orbit] at h2
    simpa using h2
  have hreg : c'.var.2.1 = none :=
    Or.resolve_right hregdisj (wl_not_spanEarly_of_label_out h89N (Or.inl (by decide)))
  have hlift := wl_orbit_tmark2_const_nonwriters N₁ (by
    intro j hj
    obtain ⟨c, horbit_j, hrangaj, _⟩ :=
      wl_a_span_upto_89_regdisj h92 hN1min j (by omega)
    rcases hrangaj with hregj | h89j
    · exact ⟨c, horbit_j, wlNonWriter4_of_span_label hregj⟩
    · exfalso
      have hlabel : wlOrbitLabel j cfg = some (89 : Fin 168) := by
        show (wlOrbit j cfg).bind (fun x => x.l) = some (89 : Fin 168)
        rw [horbit_j]
        exact h89j
      exact hN1min j hj hlabel) c' hc'orbit
  exact ⟨N₁, c', hc'orbit, h89N, hlift, hreg⟩

#print axioms wlSpanEarlyLabel
#print axioms wl_not_spanEarly_of_label_out
#print axioms wl_a_span_succ_regdisj
#print axioms wl_a_span_upto_89_regdisj
#print axioms wl_A_span_leg_tmark2_reg
