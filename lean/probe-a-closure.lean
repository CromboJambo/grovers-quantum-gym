import WalkLedger

-- ================= A-entry segment closure (skeleton-stitch arc, inc 4 / J3a) =================
--
-- Range: ENTRY(79) → MT/MF drain pair → SKEL_G(84) → CC-chain(90, 91), exit at FUSED_S(92).
-- The span segment (92 → … → 89) is J3b's territory — multi-stack shaped δ with measure descent.
--
-- Design note (halt-edge analogue): SKEL_G(84) with @10 = [] diverts to the FUSED-cluster variant
-- at label 61, outside this range. On any orbit from 79 that branch is unreachable: the ENTRY step
-- pushes true/false onto @10 and every drain fact in the segment preserves @10 (SKEL_G's some-step
-- writes @10 but nets to identity on it). The audit therefore threads a conditional invariant
-- `c.l ≠ some 79 → c.stk 10 ≠ []`: vacuous at ENTRY(79) itself, established by the step's RHS
-- read-off for every successor, and maintained through the segment by Function.update read-offs.
-- The 84-nil case is then excluded by the invariant (exfalso), keeping the audit total.

/-- A-entry segment label range: {79, 80, 81, 82, 83, 84, 90, 91}. Exit target: FUSED_S(92). -/
def wlAEntrySegLabel (c : walkPhaseTM.Cfg) : Prop :=
  c.l = some (79 : Fin 168) ∨ c.l = some (80 : Fin 168) ∨ c.l = some (81 : Fin 168) ∨
    c.l = some (82 : Fin 168) ∨ c.l = some (83 : Fin 168) ∨ c.l = some (84 : Fin 168) ∨
    c.l = some (90 : Fin 168) ∨ c.l = some (91 : Fin 168)

/-- Non-writer helper for labels in the [79, 91] interval: writer slots {26, 28} lie below and
{130, 155} above, so all four ≠ goals ride omega between the bounds — no per-label decide battery. -/
theorem wlNonWriter4_of_label_in_79_91 {c : walkPhaseTM.Cfg} {l : Fin 168}
    (hl : c.l = some l) (hlo : (79 : ℕ) ≤ l.val) (hhi : l.val ≤ (91 : ℕ)) :
    wlNonWriter4 c :=
  ⟨l, hl,
    by intro h; have hv := congrArg Fin.val h; omega,
    by intro h; have hv := congrArg Fin.val h; omega,
    by intro h; have hv := congrArg Fin.val h; omega,
    by intro h; have hv := congrArg Fin.val h; omega⟩

theorem wlNonWriter4_of_a_entry_seg {c : walkPhaseTM.Cfg} (hL : wlAEntrySegLabel c) :
    wlNonWriter4 c := by
  rcases hL with h79 | h80 | h81 | h82 | h83 | h84 | h90 | h91
  · exact wlNonWriter4_of_label_in_79_91 h79 (by decide) (by decide)
  · exact wlNonWriter4_of_label_in_79_91 h80 (by decide) (by decide)
  · exact wlNonWriter4_of_label_in_79_91 h81 (by decide) (by decide)
  · exact wlNonWriter4_of_label_in_79_91 h82 (by decide) (by decide)
  · exact wlNonWriter4_of_label_in_79_91 h83 (by decide) (by decide)
  · exact wlNonWriter4_of_label_in_79_91 h84 (by decide) (by decide)
  · exact wlNonWriter4_of_label_in_79_91 h90 (by decide) (by decide)
  · exact wlNonWriter4_of_label_in_79_91 h91 (by decide) (by decide)

/-- No A-entry segment label is the exit target 92. -/
theorem wl_a_entry_seg_ne_92 {c : walkPhaseTM.Cfg} (hL : wlAEntrySegLabel c) :
    c.l ≠ some (92 : Fin 168) := by
  rcases hL with h79 | h80 | h81 | h82 | h83 | h84 | h90 | h91 <;> intro h92
  · exact absurd (Option.some.inj (h79.symm.trans h92)) (by decide)
  · exact absurd (Option.some.inj (h80.symm.trans h92)) (by decide)
  · exact absurd (Option.some.inj (h81.symm.trans h92)) (by decide)
  · exact absurd (Option.some.inj (h82.symm.trans h92)) (by decide)
  · exact absurd (Option.some.inj (h83.symm.trans h92)) (by decide)
  · exact absurd (Option.some.inj (h84.symm.trans h92)) (by decide)
  · exact absurd (Option.some.inj (h90.symm.trans h92)) (by decide)
  · exact absurd (Option.some.inj (h91.symm.trans h92)) (by decide)

/-- **A-entry segment successor audit.** Every config in the entry-segment range has a δ-successor
that stays in range or exits at FUSED_S(92), and the conditional @10-nonempty invariant is
maintained. Case map:
- 79 (ENTRY): split on S 1 — nil → 82 (@10 := true :: …), cons → 80 (@10 := false :: …);
- 80 (MF_A): @12 cons self-loop / nil → 81;
- 81 (MF_B): @11 cons self-loop / nil → 84;
- 82 (MT_A): @13 cons self-loop / nil → 83;
- 83 (MT_B): @11 cons self-loop / nil → 84;
- 84 (SKEL_G): @10 = b :: t → 90 (net identity on @10); the nil branch contradicts the invariant;
- 90 (CC_A): @17 cons self-loop / nil → 91;
- 91 (CC_B): @11 cons self-loop / nil → 92 (exit).
All drains write only slots ≠ 10, so @10 rides Function.update read-offs. -/
theorem wl_a_entry_seg_succ {cfg : walkPhaseTM.Cfg} (hL : wlAEntrySegLabel cfg)
    (hinv : cfg.l ≠ some (79 : Fin 168) → cfg.stk (10 : Fin 27) ≠ []) :
    ∃ cfg', walkPhaseTM.step cfg = some cfg' ∧
      (wlAEntrySegLabel cfg' ∨ cfg'.l = some (92 : Fin 168)) ∧
      (cfg'.l ≠ some (79 : Fin 168) → cfg'.stk (10 : Fin 27) ≠ []) := by
  rcases hL with h79 | h80 | h81 | h82 | h83 | h84 | h90 | h91
  · -- ENTRY(79): split on S 1
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (79 : Fin 168) := h79
    subst hl0
    cases hS1 : S (1 : Fin 27) with
    | nil =>
      refine ⟨_, wl_entry_none_gen v S hS1, Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), ?_⟩
      intro _
      exact List.cons_ne_nil _ _
    | cons b rest =>
      refine ⟨_, wl_entry_some_gen b rest v S hS1, Or.inl (Or.inr (Or.inl rfl)), ?_⟩
      intro _
      exact List.cons_ne_nil _ _
  · -- MF_A(80): @12 split
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (80 : Fin 168) := h80
    subst hl0
    have h10 := hinv (fun heq => absurd (Option.some.inj heq) (by decide))
    cases hS12 : S (12 : Fin 27) with
    | cons b rest =>
      refine ⟨_, wl_a_mf_a_some_gen v b rest S hS12, Or.inl (Or.inr (Or.inl rfl)), ?_⟩
      intro _
      exact h10
    | nil =>
      refine ⟨_, wl_a_mf_a_none_gen v S hS12,
        Or.inl (Or.inr (Or.inr (Or.inl rfl))), ?_⟩
      intro _
      exact h10
  · -- MF_B(81): @11 split
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (81 : Fin 168) := h81
    subst hl0
    have h10 := hinv (fun heq => absurd (Option.some.inj heq) (by decide))
    cases hS11 : S (11 : Fin 27) with
    | cons b rest =>
      refine ⟨_, wl_a_mf_b_some_gen v b rest S hS11,
        Or.inl (Or.inr (Or.inr (Or.inl rfl))), ?_⟩
      intro _
      exact h10
    | nil =>
      refine ⟨_, wl_a_mf_b_none_gen v S hS11,
        Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), ?_⟩
      intro _
      exact h10
  · -- MT_A(82): @13 split
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (82 : Fin 168) := h82
    subst hl0
    have h10 := hinv (fun heq => absurd (Option.some.inj heq) (by decide))
    cases hS13 : S (13 : Fin 27) with
    | cons b rest =>
      refine ⟨_, wl_a_mt_a_some_gen v b rest S hS13,
        Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), ?_⟩
      intro _
      exact h10
    | nil =>
      refine ⟨_, wl_a_mt_a_none_gen v S hS13,
        Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), ?_⟩
      intro _
      exact h10
  · -- MT_B(83): @11 split
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (83 : Fin 168) := h83
    subst hl0
    have h10 := hinv (fun heq => absurd (Option.some.inj heq) (by decide))
    cases hS11 : S (11 : Fin 27) with
    | cons b rest =>
      refine ⟨_, wl_a_mt_b_some_gen v b rest S hS11,
        Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), ?_⟩
      intro _
      exact h10
    | nil =>
      refine ⟨_, wl_a_mt_b_none_gen v S hS11,
        Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), ?_⟩
      intro _
      exact h10
  · -- SKEL_G(84): @10 split; nil branch contradicts the invariant
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (84 : Fin 168) := h84
    subst hl0
    have h10 := hinv (fun heq => absurd (Option.some.inj heq) (by decide))
    cases hS10 : S (10 : Fin 27) with
    | cons b t =>
      refine ⟨_, wl_a_skel_g_some_gen v b t S hS10,
        Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))), ?_⟩
      intro _
      exact List.cons_ne_nil _ _
    | nil =>
      exfalso
      exact h10 hS10
  · -- CC_A(90): @17 split
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (90 : Fin 168) := h90
    subst hl0
    have h10 := hinv (fun heq => absurd (Option.some.inj heq) (by decide))
    cases hS17 : S (17 : Fin 27) with
    | cons b rest =>
      refine ⟨_, wl_cc_a_some_gen v b rest S hS17,
        Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))), ?_⟩
      intro _
      exact h10
    | nil =>
      refine ⟨_, wl_cc_a_none_gen v S hS17,
        Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))), ?_⟩
      intro _
      exact h10
  · -- CC_B(91): @11 split; nil exits at FUSED_S(92)
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (91 : Fin 168) := h91
    subst hl0
    have h10 := hinv (fun heq => absurd (Option.some.inj heq) (by decide))
    cases hS11 : S (11 : Fin 27) with
    | cons b rest =>
      refine ⟨_, wl_cc_b_some_gen v b rest S hS11,
        Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))), ?_⟩
      intro _
      exact h10
    | nil =>
      refine ⟨_, wl_cc_b_none_gen v S hS11, Or.inr rfl, ?_⟩
      intro _
      exact h10

/-- **A-entry segment closure.** From any config in the entry-segment range with the conditional
@10 invariant, every orbit index up to the first FUSED_S(92)-reach stays in range or exits at 92,
and the invariant is maintained along the way. Mirror of `wl_l_orbit_upto_aentry` plus the
invariant conjunct. -/
theorem wl_a_entry_seg_upto_92 {cfg : walkPhaseTM.Cfg} (hL0 : wlAEntrySegLabel cfg)
    (hinv0 : cfg.l ≠ some (79 : Fin 168) → cfg.stk (10 : Fin 27) ≠ [])
    {N : ℕ} (hmin : ∀ m < N, wlOrbitLabel m cfg ≠ some (92 : Fin 168)) :
    ∀ j ≤ N, ∃ c, wlOrbit j cfg = some c ∧
      (wlAEntrySegLabel c ∨ c.l = some (92 : Fin 168)) ∧
      (c.l ≠ some (79 : Fin 168) → c.stk (10 : Fin 27) ≠ []) := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨cfg, rfl, Or.inl hL0, hinv0⟩
  | succ k ih =>
    intro hk1
    obtain ⟨c, horbit_k, hrange_k, hinv_k⟩ := ih (by omega)
    rcases hrange_k with hreg_k | h92_k
    · -- segment config: successor exists and stays in range or exits at 92
      obtain ⟨c', hseq, hrange', hinv'⟩ := wl_a_entry_seg_succ hreg_k hinv_k
      have horbit_k1 : wlOrbit k.succ cfg = some c' := by
        have h1 := wl_orbit_succ_bind k cfg
        rw [horbit_k] at h1
        have h2 : (some c) >>= walkPhaseTM.step = walkPhaseTM.step c := rfl
        rw [h2, hseq] at h1
        exact h1
      exact ⟨c', horbit_k1, hrange', hinv'⟩
    · -- 92-reach before N contradicts first-reach minimality
      exfalso
      have hlabel : wlOrbitLabel k cfg = some (92 : Fin 168) := by
        show (wlOrbit k cfg).bind (fun x => x.l) = some (92 : Fin 168)
        rw [horbit_k]
        exact h92_k
      exact hmin k (by omega) hlabel

/-- **J3a leg stitch: A-ENTRY(79) → FUSED_S(92) carrying TMARK2@4.** From any config at ENTRY(79),
some orbit reaches label 92 with slot 4 unchanged. Witness: `wl_A_entry_path_reaches_cluster_gen`
(zero-width branch 79 → 82 → 83 → 84 → CC-chain → 92, or dual-fuel branch 79 → 80 → 81 → 84 → …);
least-label + A-entry segment closure + `wl_orbit_tmark2_const_nonwriters` give the invariance.
The segment's halt-edge (SKEL_G(84) with @10 = [] diverting to label 61) is unreachable on this
orbit — the ENTRY step pushes onto @10 and every drain preserves it — so the closure's conditional
invariant discharges it. Fourth leg of the cells(R)=T+1 skeleton stitch. -/
theorem wl_A_entry_leg_tmark2 {cfg : walkPhaseTM.Cfg} (h79 : cfg.l = some (79 : Fin 168)) :
    ∃ (N : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit N cfg = some c' ∧
      c'.l = some (92 : Fin 168) ∧ c'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (79 : Fin 168) := h79
  subst hl0
  -- reachability witness: the entry path reaches FUSED_S(92)
  obtain ⟨k, c₉₂, horbit_k, hc₉₂l, _⟩ := wl_A_entry_path_reaches_cluster_gen v S
  have hreach : wlReachesLabel (92 : Fin 168) ⟨some (79 : Fin 168), v, S⟩ := by
    refine ⟨k, ?_⟩
    show (wlOrbit k ⟨some (79 : Fin 168), v, S⟩).bind (fun x => x.l) = some (92 : Fin 168)
    rw [horbit_k]
    exact hc₉₂l
  obtain ⟨N₁, hN1reach, hN1min⟩ := wl_orbit_least_label hreach
  have hseg0 : wlAEntrySegLabel ⟨some (79 : Fin 168), v, S⟩ := Or.inl rfl
  obtain ⟨c', hc'orbit, hrangeN⟩ :=
    wl_a_entry_seg_upto_92 hseg0 (fun h => absurd rfl h) hN1min N₁ (Nat.le_refl N₁)
  rcases hrangeN with hsegN | h92N
  · -- segment config at N₁ contradicts first-reach of 92 at N₁
    exfalso
    have h1 : wlOrbitLabel N₁ ⟨some (79 : Fin 168), v, S⟩ = c'.l := by
      show (wlOrbit N₁ ⟨some (79 : Fin 168), v, S⟩).bind (fun x => x.l) = c'.l
      rw [hc'orbit]
      rfl
    rw [hN1reach] at h1
    have h2 : c'.l = some (92 : Fin 168) := h1.symm
    exact wl_a_entry_seg_ne_92 hsegN h2
  · -- lift @4 along the orbit: every intermediate label is an A-entry non-writer
    have hlift := wl_orbit_tmark2_const_nonwriters N₁ (by
      intro j hj
      obtain ⟨c, horbit_j, hrangaj, _⟩ :=
        wl_a_entry_seg_upto_92 hseg0 (fun h => absurd rfl h) hN1min j (by omega)
      rcases hrangaj with hregj | h92j
      · exact ⟨c, horbit_j, wlNonWriter4_of_a_entry_seg hregj⟩
      · exfalso
        have hlabel : wlOrbitLabel j ⟨some (79 : Fin 168), v, S⟩ = some (92 : Fin 168) := by
          show (wlOrbit j ⟨some (79 : Fin 168), v, S⟩).bind (fun x => x.l) =
            some (92 : Fin 168)
          rw [horbit_j]
          exact h92j
        exact hN1min j hj hlabel) c' hc'orbit
    exact ⟨N₁, c', hc'orbit, h92N, hlift⟩

#print axioms wlAEntrySegLabel
#print axioms wlNonWriter4_of_a_entry_seg
#print axioms wl_a_entry_seg_ne_92
#print axioms wl_a_entry_seg_succ
#print axioms wl_a_entry_seg_upto_92
#print axioms wl_A_entry_leg_tmark2