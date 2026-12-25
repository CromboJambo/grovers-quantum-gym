import WalkLedger

/-!
# J3b probe — span segment closure 92 → 89 carrying TMARK2@4

The A-region span: FUSED(92)/RETAIN(93)/COMPUTE(94) depletion loop (nested
`wlDepletionL` descent), FIN(95)→RS(97)→NC(98)→SV(99/100/101) chain, then the
SE chain 102 → … → 115 exiting at 89. Every successor stays in [92, 115] ∪ {89}:
no halt-edge, so the closure needs NO conditional invariant (unlike J3a's @10
threading). Range is the explicit 24-label Or-chain; non-writer follows per-label.

Audit dispatch: rcases-with-rfl on the Or-chain (J3a pattern), then per-label δ
facts with explicit Or-chain membership terms. Shaped labels (92: wlFusedStk
@17/@16/@14; 97: wlRSStk @25/@14; 98: wlNCStk @21/@17) rewrite the stack into
shape form via a concrete-typed funext lemma (the rcases'd `S : (k : K) → List
(Γ k)` needs the defeq bridge — simp on ite conditions stalls at implicit
transparency otherwise), then generalize/rcases the slot shapes.

Pitfalls logged: fin_cases wraps substituted Fin literals in beta-redexes that
block omega filtering; Bool `cases` orders [false, true]; SV/SE some_gen facts
take cons variables BEFORE the stack argument; cluster_span's cfg is implicit.
-/

open walkPhaseTM

/-- Span range predicate: labels [92, 115] (FUSED/RETAIN/COMPUTE depletion loop +
FIN/RS/NC/SV chain + SE chain). Exit target 89 is outside. -/
def wlASpanLabel (c : walkPhaseTM.Cfg) : Prop :=
    c.l = some (92 : Fin 168)
    ∨ c.l = some (93 : Fin 168)
    ∨ c.l = some (94 : Fin 168)
    ∨ c.l = some (95 : Fin 168)
    ∨ c.l = some (96 : Fin 168)
    ∨ c.l = some (97 : Fin 168)
    ∨ c.l = some (98 : Fin 168)
    ∨ c.l = some (99 : Fin 168)
    ∨ c.l = some (100 : Fin 168)
    ∨ c.l = some (101 : Fin 168)
    ∨ c.l = some (102 : Fin 168)
    ∨ c.l = some (103 : Fin 168)
    ∨ c.l = some (104 : Fin 168)
    ∨ c.l = some (105 : Fin 168)
    ∨ c.l = some (106 : Fin 168)
    ∨ c.l = some (107 : Fin 168)
    ∨ c.l = some (108 : Fin 168)
    ∨ c.l = some (109 : Fin 168)
    ∨ c.l = some (110 : Fin 168)
    ∨ c.l = some (111 : Fin 168)
    ∨ c.l = some (112 : Fin 168)
    ∨ c.l = some (113 : Fin 168)
    ∨ c.l = some (114 : Fin 168)
    ∨ c.l = some (115 : Fin 168)

/-- Non-writer: every span label avoids {26, 28, 130, 155}. -/
theorem wlNonWriter4_of_span_label {c : walkPhaseTM.Cfg} (hL : wlASpanLabel c) :
    wlNonWriter4 c := by
  rcases c with ⟨l, v, S⟩
  simp only [wlASpanLabel] at hL
  rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩ <;> intro h <;> have hv := congrArg Fin.val h <;> omega

/-- **Span successor audit**: every config with a span label steps to a config
whose label is again in [92, 115], or exits at 89 (SE14 none-case only). -/
theorem wl_a_span_succ {c : walkPhaseTM.Cfg} (hL : wlASpanLabel c) :
    ∃ c', walkPhaseTM.step c = some c' ∧ (wlASpanLabel c' ∨ c'.l = some (89 : Fin 168)) := by
  rcases c with ⟨l, v, S⟩
  simp only [wlASpanLabel] at hL
  rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · exact ⟨_, wl_a_fused_allnone_sc v S, Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
    · exact ⟨_, wl_a_fused_str_only_sc v z c S, Or.inl (Or.inr (Or.inl rfl))⟩
    · exact ⟨_, wl_a_fused_const_only_sc v y b S, Or.inl (Or.inr (Or.inl rfl))⟩
    · exact ⟨_, wl_a_fused_const_str_sc v y z b c S, Or.inl (Or.inr (Or.inl rfl))⟩
    · exact ⟨_, wl_a_fused_passthrough_ctr_sc v x a S, Or.inl (Or.inr (Or.inl rfl))⟩
    · exact ⟨_, wl_a_fused_ctr_str_sc v x z a c S, Or.inl (Or.inr (Or.inl rfl))⟩
    · exact ⟨_, wl_a_fused_ctr_const_sc v x y a b S, Or.inl (Or.inr (Or.inl rfl))⟩
    · exact ⟨_, wl_a_fused_some_sc v x y z a b c S, Or.inl (Or.inr (Or.inl rfl))⟩
  · -- 93 RETAIN: routes to COMPUTE(94) unconditionally
    obtain ⟨reg', stk', hseq, _⟩ := wl_a_retain_s_routes_compute v S
    exact ⟨⟨some (94 : Fin 168), reg', stk'⟩, hseq, Or.inl (Or.inr (Or.inr (Or.inl rfl)))⟩
  · -- 94 COMPUTE: loops back to FUSED(92)
    exact ⟨_, wl_a_compute_step_sc v S, Or.inl (Or.inl rfl)⟩
  · -- 95 FIN: p4 register branch → 96
    rcases v with ⟨A, B, C, p4, p5⟩
    cases p4 with
    | false => exact ⟨_, wl_a_fin_false_sc A B C p5 S, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩
    | true => exact ⟨_, wl_a_fin_true_sc A B C p5 S, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩
  · -- 96 FIN-c: p5 register branch → 97
    rcases v with ⟨A, B, C, p4, p5⟩
    cases p5 with
    | false => exact ⟨_, wl_a_fin_c_false_sc A B C p4 S, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))⟩
    | true => exact ⟨_, wl_a_fin_c_true_sc A B C p4 S, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))⟩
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
    · exact ⟨_, wl_a_restore_s_none_sc v (S (14 : Fin 27)) S, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))⟩
    · exact ⟨_, wl_a_restore_s_some_sc v b rest (S (14 : Fin 27)) S, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))⟩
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
    · exact ⟨_, wl_a_newctr_none_sc v (S (17 : Fin 27)) S, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))⟩
    · exact ⟨_, wl_a_newctr_some_sc v b rest (S (17 : Fin 27)) S, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))⟩
  · -- 99 SV: split on S 5 × S 15 (4 combos); any cons → 100, both nil → 101
    cases h5 : S (5 : Fin 27) with
    | nil =>
      cases h15 : S (15 : Fin 27) with
      | nil => exact ⟨_, wl_a_fused_sv_both_none v S h5 h15, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))⟩
      | cons b15 rest15 =>
        exact ⟨_, wl_a_fused_sv_ncons_gen v b15 rest15 S h5 h15, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))⟩
    | cons b5 rest5 =>
      cases h15 : S (15 : Fin 27) with
      | nil => exact ⟨_, wl_a_fused_sv_cnil_gen v b5 rest5 S h5 h15, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))⟩
      | cons b15 rest15 =>
        exact ⟨_, wl_a_fused_sv_some_gen v b5 b15 rest5 rest15 S h5 h15, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))⟩
  · -- 100 SV compute: loops back to 99
    exact ⟨_, wl_a_compute_sv_step v S, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))⟩
  · -- 101 FIN-SV: p4 register branch → 102
    rcases v with ⟨A, B, C, p4, p5⟩
    cases p4 with
    | false => exact ⟨_, wl_a_fin_sv_false A B C p5 S, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))⟩
    | true => exact ⟨_, wl_a_fin_sv_true A B C p5 S, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))⟩
  · -- 102 SE step → 103
    exact ⟨_, wl_a_se1_step v S, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))⟩
  · -- 103 SE step → 104
    exact ⟨_, wl_a_se2_step v S, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))⟩
  · -- 104 SE split: cons self-loops at 104, nil → 105
    cases h23 : S (23 : Fin 27) with
    | nil => exact ⟨_, wl_a_se3_none_gen v S h23, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))⟩
    | cons b rest => exact ⟨_, wl_a_se3_some_gen v b rest S h23, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))⟩
  · -- 105 SE step → 106
    exact ⟨_, wl_a_se4_step v S, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))⟩
  · -- 106 SE split: cons self-loops at 106, nil → 107
    cases h20 : S (20 : Fin 27) with
    | nil => exact ⟨_, wl_a_se5_none_gen v S h20, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))⟩
    | cons b rest => exact ⟨_, wl_a_se5_some_gen v b rest S h20, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))⟩
  · -- 107 SE step → 108
    exact ⟨_, wl_a_se6_step v S, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))⟩
  · -- 108 SE step → 109
    exact ⟨_, wl_a_se7_step v S, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))⟩
  · -- 109 SE split: cons self-loops at 109, nil → 110
    cases h22 : S (22 : Fin 27) with
    | nil => exact ⟨_, wl_a_se8_none_gen v S h22, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))⟩
    | cons b rest => exact ⟨_, wl_a_se8_some_gen v b rest S h22, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))⟩
  · -- 110 SE step → 111
    exact ⟨_, wl_a_se9_step v S, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))⟩
  · -- 111 SE split: cons self-loops at 111, nil → 112
    cases h19 : S (19 : Fin 27) with
    | nil => exact ⟨_, wl_a_se10_none_gen v S h19, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))⟩
    | cons b rest => exact ⟨_, wl_a_se10_some_gen v b rest S h19, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))⟩
  · -- 112 SE step → 113
    exact ⟨_, wl_a_se11_step v S, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))⟩
  · -- 113 SE split: cons self-loops at 113, nil → 114
    cases h9 : S (9 : Fin 27) with
    | nil => exact ⟨_, wl_a_se12_none_gen v S h9, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))⟩
    | cons b rest => exact ⟨_, wl_a_se12_some_gen v b rest S h9, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))⟩
  · -- 114 SE step → 115
    exact ⟨_, wl_a_se13_step v S, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))))))⟩
  · -- 115 SE14: split on S 8; cons self-loops, nil → EXIT at 89
    cases h8 : S (8 : Fin 27) with
    | nil => exact ⟨_, wl_a_se14_none_gen v S h8, Or.inr rfl⟩
    | cons b rest => exact ⟨_, wl_a_se14_some_gen v b rest S h8, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))))))⟩

/-- **Span closure mirror**: from any config with a span label, every orbit prefix
up to the first reach of 89 stays in span range or exits at 89. Plain range
closure — no conditional invariant needed (no halt-edge in the span). -/
theorem wl_a_span_upto_89 {cfg : walkPhaseTM.Cfg} (hL0 : wlASpanLabel cfg)
    {N : ℕ} (hmin : ∀ m < N, wlOrbitLabel m cfg ≠ some (89 : Fin 168)) :
    ∀ j ≤ N, ∃ c, wlOrbit j cfg = some c ∧ (wlASpanLabel c ∨ c.l = some (89 : Fin 168)) := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨cfg, rfl, Or.inl hL0⟩
  | succ k ih =>
    intro hk1
    obtain ⟨c, horbit_k, hrange_k⟩ := ih (by omega)
    rcases hrange_k with hreg_k | h89_k
    · -- span config: successor exists and stays in range or exits at 89
      obtain ⟨c', hseq, hrange'⟩ := wl_a_span_succ hreg_k
      have horbit_k1 : wlOrbit k.succ cfg = some c' := by
        have h1 := wl_orbit_succ_bind k cfg
        rw [horbit_k] at h1
        have h2 : (some c) >>= walkPhaseTM.step = walkPhaseTM.step c := rfl
        rw [h2, hseq] at h1
        exact h1
      exact ⟨c', horbit_k1, hrange'⟩
    · -- 89-reach before N contradicts first-reach minimality
      exfalso
      have hlabel : wlOrbitLabel k cfg = some (89 : Fin 168) := by
        show (wlOrbit k cfg).bind (fun x => x.l) = some (89 : Fin 168)
        rw [horbit_k]
        exact h89_k
      exact hmin k (by omega) hlabel

/-- **J3b leg stitch: FUSED_S(92) → SE-EXIT(89) carrying TMARK2@4.** From any config
at label 92, some orbit reaches label 89 with slot 4 unchanged. Witness:
`wl_A_cluster_span_reaches_89_reg` (depletion loop + FIN/RS/NC/SV + SE chain);
least-label + span closure + `wl_orbit_tmark2_const_nonwriters` give the invariance.
Fifth leg of the cells(R)=T+1 skeleton stitch. -/
theorem wl_A_span_leg_tmark2 {cfg : walkPhaseTM.Cfg} (h92 : cfg.l = some (92 : Fin 168)) :
    ∃ (N : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit N cfg = some c' ∧
      c'.l = some (89 : Fin 168) ∧ c'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) := by
  obtain ⟨N₀, c₈₉, horbit₀, hc₈₉l, _, _⟩ :=
    wl_A_cluster_span_reaches_89_reg (cfg := cfg) h92
  have hreach : wlReachesLabel (89 : Fin 168) cfg := by
    refine ⟨N₀, ?_⟩
    show (wlOrbit N₀ cfg).bind (fun x => x.l) = some (89 : Fin 168)
    rw [horbit₀]
    exact hc₈₉l
  obtain ⟨N₁, hN1reach, hN1min⟩ := wl_orbit_least_label hreach
  have hspan0 : wlASpanLabel cfg := Or.inl h92
  obtain ⟨c', hc'orbit, _⟩ := wl_a_span_upto_89 hspan0 hN1min N₁ (Nat.le_refl N₁)
  have h89N : c'.l = some (89 : Fin 168) := by
    -- delta-bridge: wlOrbitLabel N₁ cfg is defeq to the bind form, so rw can match
    have h2 : (wlOrbit N₁ cfg).bind (fun x => x.l) = some (89 : Fin 168) := hN1reach
    rw [hc'orbit] at h2
    simpa using h2
  have hlift := wl_orbit_tmark2_const_nonwriters N₁ (by
    intro j hj
    obtain ⟨c, horbit_j, hrangaj⟩ := wl_a_span_upto_89 hspan0 hN1min j (by omega)
    rcases hrangaj with hregj | h89j
    · exact ⟨c, horbit_j, wlNonWriter4_of_span_label hregj⟩
    · exfalso
      have hlabel : wlOrbitLabel j cfg = some (89 : Fin 168) := by
        show (wlOrbit j cfg).bind (fun x => x.l) = some (89 : Fin 168)
        rw [horbit_j]
        exact h89j
      exact hN1min j hj hlabel) c' hc'orbit
  exact ⟨N₁, c', hc'orbit, h89N, hlift⟩

#print axioms wlASpanLabel
#print axioms wlNonWriter4_of_span_label
#print axioms wl_a_span_succ
#print axioms wl_a_span_upto_89
#print axioms wl_A_span_leg_tmark2
