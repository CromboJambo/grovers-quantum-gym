import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Fintype.Prod
import PvsNP
import StreamModel
import WalkPhase

open Turing StateTransition TM2 Stmt

/-!
# WalkLedger — M3′c-1 step 5: bounded termination + step ledger (B.2 / B.4)

Shared substrate and the prelude cluster for the uniform trace correspondence (§9.36.L).
Dependency direction (U-4): PvsNP → StreamModel / WalkPhase → **WalkLedger** → assembly;
this file imports WalkPhase + StreamModel and never the reverse, and StreamModel stays
machine-free as a parallel branch.

## Scope (this increment)

Step 5 per the §9.36.I ruling sequence lands four *separate* claims — termination (B.2),
output equality (B.3), residue preservation (B.3′), ledger bound (B.4) — never conflated
(line-4640 discipline). This module currently carries the **shared substrate + prelude
cluster**:

- `WalkInstanceValid` — the minimal validity side condition `n ≥ 2|w|+1` (§I, U-1: no extra
  properties encoded for proof convenience; M.q ≥ 1 is automatic via Fin q fields, there is
  no |w| = 0 precondition, and x₀ = encodeLenPref w stays definitional, never a hypothesis).
- The prelude peel law `wl_peel_q_run`: exactly `j` PEEL_Q steps consume `j` leading falses
  from TAPE@0 and push them onto the Q/PSV accumulator at slot 8. This is the qBlock half of
  the handoff's "prelude cluster lemma confirmation" — it grounds count-driven consumption
  of the entry tape at the machine level (the start@2 marker-run confirmation rides the full
  prelude, a later increment).
- One-step lemmas for the prelude labels (`wl_step0_false` / `wl_step0_true` / `wl_step1` /
  `wl_step2`), the reusable iterate-peel helper (`wl_iterate_succ_of_step`), and the acc
  bookkeeping identity (`wl_replicate_acc`).

## Standing constraint (U-7 ruling, §9.36.M)

The Ctr ledger is **evidence of progress, not the termination argument**. Well-founded
descent must be established independently; the stride law and region-fuel consumption are
proved as invariants, never assumed because the regression instance works. 1498 is an
anchor, not the theorem. Instance pins are regression forever, never theorem assumptions,
and no instance numerics belong in general statements (ruling qualification 6).

## Cluster substrate (landed this increment)

Per the 2026-12-18 ruling — build the structural contracts before expanding conversion
proofs; all parameterized by (M,T,n,w), no instance numerics:

- `WalkRegion` + `.phase` — the six regions in execution order plus halt; the region-phase
  index is B.2 measure's first component.
- `wlStride` / `wlHeadIdx` + `wl_headIdx_succ` / `wl_headIdx_lt` — the Ctr advance law
  (stride q+3 per cell; headIdx(k) = (k+1)(q+3)), proved as a progress witness. Evidence of
  progress, NOT the termination argument (U-7 standing constraint).
- `wl_entry_*` — grounded entry-resource accessors (runw@1, start@2, accept@3, wrev@4 via
  tmark2AtWP, tmark@5, brun@7) restating cfgWalkPhase's census slots.

## Remaining (future increments)

- Boundary-contract FUNCTIONS at the pin-fixed boundaries (^[123] L / ^[255] A / ^[679] B /
  ^[784] R-MAT / ^[793] R / ^[1498] halt) as config functions of (T,n,w,blank). Grounding pass
  done — see docs/state/walkledger-boundary-grounding.md: contracts are DOWNSTREAM of the
  cluster lemmas' cell-count/step formulas. Boundary step counts and Ctr cell counts (k=2/7/9/12)
  are instance regression data, so contract functions must wait for those formulas or be defined
  at invariant granularity (label + fuel-empty status + stride witness).
- Fuel-pop law + W = 2T+n+1 decomposition: grounding confirms RUNW consumed in A (^255→^679),
  BRUN in B (^784), TMARK one-per-L-cell (^123→^191→^251); but slot-4 multiplexing (TMARK2
  loaded mid-walk: WREV[f,t]→[f,f]→[t,f,f]→[]) and the RFWD-emptying gap must be pinned before
  any formula. Entry-slot sum is 2T+n at the instance vs blueprint W = 2T+n+1 — not papered over.
- start@2 / accept@3 consumption audit — EXPLICIT obligation, points (2)–(4). Grounding shows
  START@2 is PRESERVED to halt (pinned intact at ^784 and ^1498), so "PSV consumes slot 2" is a
  hypothesis to test with a theorem or counterexample, not assume. `wl_entry_start` settles only
  point (1) (entry content). Not to be buried in the substrate.
- B.2 `walk_terminates` via the lexicographic measure (region phase, fuel remaining in the
  current region, cycle-label descent) — AC-5b.
- B.4 `ledger T n w blank` upper bound with coefficients derived during proof — AC-5c.
-/

-- ================= Validity (§9.36.I signature, U-1 minimal) =================

/-- Walk-instance validity: the BRUN fuel count B = n − |x₀| = n − (2|w|+1) is a genuine
    natural number, i.e. `n ≥ 2|w|+1`. This is the ONLY validity side condition (§I / U-1):
    M.q ≥ 1 is automatic via Fin q fields, there is no |w| = 0 precondition (D-w0 resolved),
    and x₀ = encodeLenPref w is definitional — never a hypothesis. The truncated subtraction
    in `cfgWalkPhase`'s brun count is harmless exactly under this condition; the condition
    lives in theorem hypotheses, not in the entry config. -/
def WalkInstanceValid (n : ℕ) (w : List Bool) : Prop :=
  2 * w.length + 1 ≤ n

-- ================= Cluster substrate: region phase · Ctr stride · entry resources =================
-- (§9.36.L.2/L.4 shared substrate; ruling 2026-12-18: build the structural contracts before
-- expanding conversion proofs. All parameterized by (M,T,n,w) — no instance numerics.)

/-- The six walk regions in execution order (§9.36.L.4), plus the terminal halt. The region
    phase index is the first component of B.2's lexicographic termination measure (region
    phase, fuel remaining in the current region, cycle-label descent). -/
inductive WalkRegion where
  | prelude : WalkRegion
  | L : WalkRegion
  | A : WalkRegion
  | B : WalkRegion
  | rMat : WalkRegion
  | rDrain : WalkRegion
  | halt : WalkRegion
  deriving DecidableEq

/-- Region phase index — execution order 0..6. -/
def WalkRegion.phase : WalkRegion → ℕ
  | .prelude => 0
  | .L => 1
  | .A => 2
  | .B => 3
  | .rMat => 4
  | .rDrain => 5
  | .halt => 6

/-- **Label → region map** — B.2 measure component-1 input (design §5.1 typing note; the
    "machine-level connection" deferred from inc 4a). Maps each *active* machine label to its walk
    region so `wlPhasesRemaining` / `wlFuelRemaining` can be evaluated config-indexed.

    Grounding: WalkPhase's δ-table case patterns (`| N =>`) + `-- ===== <section> =====` headers +
    goto trace — NOT the `Fin 168` bound and not comment provenance (which disagrees with cased
    labels). Label numbering tracks file/provenance order, NOT execution order: the correction
    cluster 159–166 executes mid-flow. Halt is `l = none` (`haltList`), never a Fin index, so this
    map returns active regions only and NEVER `.halt`; label 167 is the δ catch-all default
    (`| _ => halt`), dead/unreachable, given `.rDrain` arbitrarily (never evaluated in execution).

    Owner-steered boundary calls (2026-12-19): CONST_DRAIN_A (161) → A ("before A-ENTRY", part of
    entering A); L-selection MAT (36–40) + CTR_SEED (159–160) → L. The A section embeds an L-cycle
    copy at 61–78 — region A (classify by flow, not shape). Correctness criterion is monotonicity
    along execution (`wlPhasesRemaining` non-increasing), so these calls shift *where* a phase drop
    lands, not whether μ is well-founded. -/
def regionOf (l : Fin 168) : WalkRegion :=
  if l.val ≤ 35 then .prelude          -- peels, conversion/parking, ACC_DRAIN, repair, dup, PSV
  else if l.val ≤ 60 then .L           -- L-selection MAT (36-40) + L core+driver+skel (41-60)
  else if l.val ≤ 116 then .A          -- A section (61-116; includes the L-cycle copy 61-78)
  else if l.val ≤ 131 then .B          -- B section
  else if l.val ≤ 136 then .rMat       -- R-MAT boundary handoff (^784–^793)
  else if l.val ≤ 158 then .rDrain     -- R section (R cells + DRAIN, ^793→halt)
  else if l.val ≤ 160 then .L          -- CTR_SEED (159-160): seeds Ctr, jumps to DRIVER(59)
  else if l.val ≤ 166 then .A          -- CONST_DRAIN_A (161) + GEN chain (162-166) → FUSED(61)
  else .rDrain                          -- label 167: dead δ-default, unreachable; halt is l = none

/-- Ctr advance stride: exactly `q + 3` per processed cell (§9.36.L.2; §I/U-3 audit). -/
def wlStride (q : ℕ) : ℕ := q + 3

/-- Ctr head index after `k` processed cells: `headIdx(k) = (k+1)(q+3)` (§I/U-3 audit — the
    probe counter's C_{k+1} = C_k + stride progression exactly). -/
def wlHeadIdx (q : ℕ) (k : ℕ) : ℕ := (k + 1) * wlStride q

/-- **Ctr advance law (stride form).** Each processed cell advances Ctr by exactly the stride:
    `headIdx(k+1) = headIdx(k) + stride`. Progress witness for B.2's measure and B.4's ledger —
    evidence of progress, NOT the termination argument (U-7 standing constraint). -/
theorem wl_headIdx_succ (q k : ℕ) :
    wlHeadIdx q (k + 1) = wlHeadIdx q k + wlStride q := by
  simp [wlHeadIdx, wlStride, Nat.add_mul]

/-- headIdx is strictly increasing in the cell index (stride > 0). -/
theorem wl_headIdx_lt (q a b : ℕ) (hab : a < b) : wlHeadIdx q a < wlHeadIdx q b := by
  show (a + 1) * (q + 3) < (b + 1) * (q + 3)
  exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)

-- B.2 termination measure — component 1: region phases remaining (design §4, R1). Reverse rank of
-- `WalkRegion.phase` (halt = 0, prelude = 6), so advancing regions strictly decrease it. This is the
-- execution-progress spine of μ; it counts region phases left, NOT fuel consumed (R1 separation —
-- fuel is component 2). "Region-transition drop": any forward move r → s with s.phase > r.phase
-- strictly decreases wlPhasesRemaining (wlPhasesRemaining_lt_of_phase_lt). The machine-level
-- connection (regionOf : Fin 168 → WalkRegion + step transitions) rides a later increment.

/-- B.2 measure component 1: regions remaining until halt — reverse rank of `WalkRegion.phase`. -/
def wlPhasesRemaining : WalkRegion → ℕ := fun r => 6 - r.phase

theorem wl_phase_le (r : WalkRegion) : r.phase ≤ 6 := by
  cases r <;> simp [WalkRegion.phase]

theorem wlPhasesRemaining_halt : wlPhasesRemaining .halt = 0 := by
  simp [wlPhasesRemaining, WalkRegion.phase]

theorem wlPhasesRemaining_prelude : wlPhasesRemaining .prelude = 6 := by
  simp [wlPhasesRemaining, WalkRegion.phase]

/-- **Region-transition drop.** A region later in execution order has strictly fewer phases
    remaining — the mathematical content of "advancing regions decrease measure component 1." -/
theorem wlPhasesRemaining_lt_of_phase_lt (r s : WalkRegion) (h : r.phase < s.phase) :
    wlPhasesRemaining s < wlPhasesRemaining r := by
  have hr : r.phase ≤ 6 := wl_phase_le r
  have hs : s.phase ≤ 6 := wl_phase_le s
  simp [wlPhasesRemaining]
  omega

#print axioms wl_phase_le
#print axioms wlPhasesRemaining_halt
#print axioms wlPhasesRemaining_prelude
#print axioms wlPhasesRemaining_lt_of_phase_lt

-- B.2 termination measure — component 2: phase-indexed remaining marker-fuel (design §4, R2).
-- R2 (temporal slots): fuel is read per-phase via `wlFuelSlot`, NEVER summed globally across slots,
-- so multiplexed slots are not double-counted — slot 5 is TMARK only while in L (it becomes C0KEEP
-- in the A special cell), slot 4 is TMARK2 only in R (WREV at entry). `none` = the phase has no
-- single-slot marker-fuel: prelude/rMat are setup/handoff, halt is terminal. A's dual source
-- (RUNW@1 + RFWD@6) rides the A sub-region workstream and is deliberately NOT a single slot here —
-- keeping it out avoids contaminating the general map with A's complexity (zero-width guardrail).
-- Region attachment for R: WalkRegion splits R into rMat (phase 4, the ^784–^793 boundary handoff,
-- no cell cycles) and rDrain (phase 5, the ^793→halt R section = R cell cycles + DRAIN). By
-- elimination the TMARK2-consuming R cells live in rDrain, so wlFuelSlot .rDrain = @4; TMARK2
-- depletes during rDrain's R-cell phase and is 0 through its DRAIN tail (O consumption there is
-- component-3 work, not marker fuel). regionOf confirmation rides a later increment.

/-- R2 temporal fuel-slot map: which slot carries each region's marker-fuel. Phase-dependent by
    construction — a slot is that region's fuel ONLY in that phase, never globally. -/
def wlFuelSlot : WalkRegion → Option (Fin 27)
  | .prelude => none
  | .L => some (5 : Fin 27)   -- TMARK
  | .A => none                -- dual source RUNW@1 + RFWD@6; A sub-region workstream (not "no fuel")
  | .B => some (7 : Fin 27)   -- BRUN
  | .rMat => none             -- boundary handoff (^784–^793), no cell cycles, no marker fuel
  | .rDrain => some (4 : Fin 27)  -- TMARK2 — R-cell fuel within rDrain (= R+DRAIN); 0 in DRAIN tail
  | .halt => none

/-- Phase-indexed remaining marker-fuel (measure component 2). Reads ONLY the current phase's fuel
    slot via `wlFuelSlot` — R2: never a global sum, so multiplexed slots are not conflated. Regions
    with `none` contribute 0 here; A's dual source is accounted in its own workstream. -/
def wlFuelRemaining (r : WalkRegion) (stk : Fin 27 → List Bool) : ℕ :=
  match wlFuelSlot r with
  | none => 0
  | some s => (stk s).length

theorem wlFuelRemaining_halt (stk : Fin 27 → List Bool) : wlFuelRemaining .halt stk = 0 := by
  simp [wlFuelRemaining, wlFuelSlot]

-- Per-phase reads (R2 made concrete): each region reads its OWN fuel slot — L→@5, B→@7, rDrain→@4.
-- The three are distinct slots, so there is no cross-phase conflation; a multiplexed slot is read
-- only in the phase where it is that phase's fuel. (rDrain = R+DRAIN; @4 is its R-cell TMARK2.)
theorem wlFuelRemaining_L (stk : Fin 27 → List Bool) :
    wlFuelRemaining .L stk = (stk (5 : Fin 27)).length := by
  simp [wlFuelRemaining, wlFuelSlot]

theorem wlFuelRemaining_B (stk : Fin 27 → List Bool) :
    wlFuelRemaining .B stk = (stk (7 : Fin 27)).length := by
  simp [wlFuelRemaining, wlFuelSlot]

theorem wlFuelRemaining_rDrain (stk : Fin 27 → List Bool) :
    wlFuelRemaining .rDrain stk = (stk (4 : Fin 27)).length := by
  simp [wlFuelRemaining, wlFuelSlot]

#print axioms wlFuelRemaining_halt
#print axioms wlFuelRemaining_L
#print axioms wlFuelRemaining_B
#print axioms wlFuelRemaining_rDrain

-- Entry resource contents: grounded restatements of cfgWalkPhase's census slots. These fix the
-- fuel/resource accessors AT the entry boundary. The fuel-POP law (one marker per cell) and
-- TMARK2@4's mid-walk loading are NOT here — slot 4 holds WREV = reverse w at entry and is
-- repaired/repurposed in-machine (slot-4 multiplexing, §I.5), so its R-region fuel provenance
-- rides the deferred audit. The W = 2T+n+1 total likewise needs that audit before any formula.

theorem wl_entry_runw (M : SimpleTM) (T n : ℕ) (w residue : List Bool) :
    runwAtWP (cfgWalkPhase M T n w residue) = List.replicate w.length false := by
  simp [cfgWalkPhase, runwAtWP, wpStk]

theorem wl_entry_start (M : SimpleTM) (T n : ℕ) (w residue : List Bool) :
    startAtWP (cfgWalkPhase M T n w residue) = List.replicate M.start.val false := by
  simp [cfgWalkPhase, startAtWP, wpStk]

theorem wl_entry_accept (M : SimpleTM) (T n : ℕ) (w residue : List Bool) :
    acceptAtWP (cfgWalkPhase M T n w residue) = [] := by
  simp [cfgWalkPhase, acceptAtWP, wpStk]

/-- Slot 4 at entry holds WREV = reverse w (its accessor is named `tmark2AtWP` because slot 4
    is repurposed as TMARK2 in the R region — multiplexing, §I.5). -/
theorem wl_entry_wrev (M : SimpleTM) (T n : ℕ) (w residue : List Bool) :
    tmark2AtWP (cfgWalkPhase M T n w residue) = List.reverse w := by
  simp [cfgWalkPhase, tmark2AtWP, wpStk]

theorem wl_entry_tmark (M : SimpleTM) (T n : ℕ) (w residue : List Bool) :
    tmarkAtWP (cfgWalkPhase M T n w residue) = List.replicate T false := by
  simp [cfgWalkPhase, tmarkAtWP, wpStk]

theorem wl_entry_brun (M : SimpleTM) (T n : ℕ) (w residue : List Bool) :
    brunAtWP (cfgWalkPhase M T n w residue) =
      List.replicate (n - (2 * w.length + 1)) false := by
  simp [cfgWalkPhase, brunAtWP, wpStk]

-- ================= start@2 / accept@3 consumption audit — EXPLICIT OBLIGATION =================
-- Ruling 2026-12-18: this is NOT to be buried inside the general substrate. It requires an
-- explicit theorem (or counterexample) establishing all four points:
--   (1) slot 2 contains the expected resource at entry        → grounded by wl_entry_start.
--   (2) PSV consumes that resource                            → needs PSV-region grounding.
--   (3) consumption count agrees with the boundary contract   → needs the prelude cluster lemma.
--   (4) accept@3 genuinely has no consumer                    → needs a no-consumer argument.
-- Points (2)–(4) are deferred to a dedicated audit increment; wl_entry_start settles only (1).

-- ================= Prelude run-stack shapes =================

/-- Run-stack shape for the PEEL_Q loop: slot 0 (TAPE) and slot 8 (Q/PSV accumulator) are
    overridden; every other census slot is inherited from S. Stated as an if-then-else on
    concrete Fin 27 indices so slot applications reduce by `rfl` — symbolic
    `Function.update` chains do not reduce when the index is not syntactically the updated
    one (probe-multiplication lesson). -/
def wlRunStk (tape : List Bool) (acc : List Bool) (S : Fin 27 → List Bool) :
    Fin 27 → List Bool :=
  fun k => if k = (0 : Fin 27) then tape else if k = (8 : Fin 27) then acc else S k

/-- Post-PEEL_BLANK stack shape: slot 0 = tape, slot 8 preserved, slots 26 (BLANK) and 9
    (ACC) receive the blank-bit and seed pushes on top of S's values. -/
def wlBlankStk (tape acc : List Bool) (b : Bool) (S : Fin 27 → List Bool) :
    Fin 27 → List Bool :=
  fun k => if k = (0 : Fin 27) then tape
           else if k = (8 : Fin 27) then acc
           else if k = (26 : Fin 27) then b :: S (26 : Fin 27)
           else if k = (9 : Fin 27) then false :: S (9 : Fin 27)
           else S k

-- ================= Prelude one-step lemmas =================
-- Each is a term-mode `Eq.trans` + `congrArg` assembly: the first component is `rfl` (the
-- machine's step unfolds by defeq at a concrete label), the second rewrites only the stack
-- argument via pointwise `Function.update` equalities. Rewriting inside the `Option` term
-- directly fails on label transparency, so the config equality is built with `congrArg`.

/-- PEEL_Q, tape head false: consume the head, push `false` to slot 8, stay at label 0. -/
theorem wl_step0_false (v : CCReg) (t acc : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (0 : Fin 168), v, wlRunStk (false :: t) acc S⟩ =
    some ⟨some (0 : Fin 168), (some false, v.2), wlRunStk t (false :: acc) S⟩ := by
  have hpt : ∀ k, Function.update (Function.update (wlRunStk (false :: t) acc S) (0 : Fin 27) t)
      (8 : Fin 27) (false :: acc) k = wlRunStk t (false :: acc) S k := by
    intro k
    have hcase : k = (0 : Fin 27) ∨ k = (8 : Fin 27) ∨
        (k ≠ (0 : Fin 27) ∧ k ≠ (8 : Fin 27)) := by omega
    rcases hcase with rfl | rfl | ⟨h0, h8⟩
    · simp [wlRunStk, Function.update]
    · simp [wlRunStk, Function.update]
    · simp [wlRunStk, Function.update, h0, h8]
  have hfg : Function.update (Function.update (wlRunStk (false :: t) acc S) (0 : Fin 27) t)
      (8 : Fin 27) (false :: acc) = wlRunStk t (false :: acc) S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (0 : Fin 168), v, wlRunStk (false :: t) acc S⟩ =
      some ⟨some (0 : Fin 168), (some false, v.2),
        Function.update (Function.update (wlRunStk (false :: t) acc S) (0 : Fin 27) t)
          (8 : Fin 27) (false :: acc)⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (0 : Fin 168), (some false, v.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

/-- PEEL_Q, tape head true: the qBlock terminator — pop the head, advance to label 1. -/
theorem wl_step0_true (v : CCReg) (t acc : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (0 : Fin 168), v, wlRunStk (true :: t) acc S⟩ =
    some ⟨some (1 : Fin 168), (some true, v.2), wlRunStk t acc S⟩ := by
  have hpt : ∀ k, Function.update (wlRunStk (true :: t) acc S) (0 : Fin 27) t k =
      wlRunStk t acc S k := by
    intro k
    have hcase : k = (0 : Fin 27) ∨ k ≠ (0 : Fin 27) := by omega
    rcases hcase with rfl | h0
    · simp [wlRunStk, Function.update]
    · simp [wlRunStk, Function.update, h0]
  have hfg : Function.update (wlRunStk (true :: t) acc S) (0 : Fin 27) t =
      wlRunStk t acc S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (0 : Fin 168), v, wlRunStk (true :: t) acc S⟩ =
      some ⟨some (1 : Fin 168), (some true, v.2),
        Function.update (wlRunStk (true :: t) acc S) (0 : Fin 27) t⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (1 : Fin 168), (some true, v.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

/-- PEEL_DELIM, label 1: pop the delimiter head, advance to label 2. -/
theorem wl_step1 (v : CCReg) (t acc : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (1 : Fin 168), v, wlRunStk (true :: t) acc S⟩ =
    some ⟨some (2 : Fin 168), (some true, v.2), wlRunStk t acc S⟩ := by
  have hpt : ∀ k, Function.update (wlRunStk (true :: t) acc S) (0 : Fin 27) t k =
      wlRunStk t acc S k := by
    intro k
    have hcase : k = (0 : Fin 27) ∨ k ≠ (0 : Fin 27) := by omega
    rcases hcase with rfl | h0
    · simp [wlRunStk, Function.update]
    · simp [wlRunStk, Function.update, h0]
  have hfg : Function.update (wlRunStk (true :: t) acc S) (0 : Fin 27) t =
      wlRunStk t acc S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (1 : Fin 168), v, wlRunStk (true :: t) acc S⟩ =
      some ⟨some (2 : Fin 168), (some true, v.2),
        Function.update (wlRunStk (true :: t) acc S) (0 : Fin 27) t⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (2 : Fin 168), (some true, v.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

/-- PEEL_BLANK, label 2: pop the blank bit `b`, push it to slot 26, seed slot 9 with
    `false`, advance to label 3 — the prelude hands off to the conversion region. -/
theorem wl_step2 (v : CCReg) (b : Bool) (t acc : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (2 : Fin 168), v, wlRunStk (b :: t) acc S⟩ =
    some ⟨some (3 : Fin 168), (some b, v.2), wlBlankStk t acc b S⟩ := by
  have hpt : ∀ k, Function.update
      (Function.update
        (Function.update (wlRunStk (b :: t) acc S) (0 : Fin 27) t)
        (26 : Fin 27) (b :: S (26 : Fin 27)))
      (9 : Fin 27) (false :: S (9 : Fin 27)) k = wlBlankStk t acc b S k := by
    intro k
    have hcase : k = (0 : Fin 27) ∨ k = (8 : Fin 27) ∨ k = (26 : Fin 27) ∨
        k = (9 : Fin 27) ∨ (k ≠ (0 : Fin 27) ∧ k ≠ (8 : Fin 27) ∧ k ≠ (26 : Fin 27) ∧ k ≠ (9 : Fin 27)) := by
      omega
    rcases hcase with rfl | rfl | rfl | rfl | ⟨h0, h8, h26, h9⟩
    · simp [wlBlankStk, Function.update]
    · simp [wlRunStk, wlBlankStk, Function.update]
    · simp [wlBlankStk, Function.update]
    · simp [wlBlankStk, Function.update]
    · simp [wlRunStk, wlBlankStk, Function.update, h0, h8, h26, h9]
  have hfg : Function.update
      (Function.update
        (Function.update (wlRunStk (b :: t) acc S) (0 : Fin 27) t)
        (26 : Fin 27) (b :: S (26 : Fin 27)))
      (9 : Fin 27) (false :: S (9 : Fin 27)) = wlBlankStk t acc b S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (2 : Fin 168), v, wlRunStk (b :: t) acc S⟩ =
      some ⟨some (3 : Fin 168), (some b, v.2),
        Function.update
          (Function.update
            (Function.update (wlRunStk (b :: t) acc S) (0 : Fin 27) t)
            (26 : Fin 27) (b :: S (26 : Fin 27)))
          (9 : Fin 27) (false :: S (9 : Fin 27))⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (3 : Fin 168), (some b, v.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

-- ================= Iterate peel helper + acc bookkeeping =================

/-- Reusable peel helper: one known step extends the iterate by one. `Function.iterate_succ_apply`
    decomposes inside-first (`f^[j.succ] x = f^[j] (f x)`), matching `j.succ` without Nat
    normalization; the step equality then transports through the remaining iterate. -/
theorem wl_iterate_succ_of_step {cfg cfg' : walkPhaseTM.Cfg}
    (h : walkPhaseTM.step cfg = some cfg') (j : ℕ) :
    (flip bind walkPhaseTM.step)^[j.succ] cfg =
    (flip bind walkPhaseTM.step)^[j] cfg' := by
  rw [Function.iterate_succ_apply]
  exact congrArg (fun o => (flip bind walkPhaseTM.step)^[j] o) h

/-- Acc bookkeeping: pushing one more false onto the accumulator is the same as extending the
    replicate run by one. -/
theorem wl_replicate_acc (j : ℕ) (acc0 : List Bool) :
    List.replicate j false ++ (false :: acc0) = List.replicate (j + 1) false ++ acc0 := by
  have h1 : List.replicate (j + 1) false = List.replicate j false ++ [false] := by
    rw [List.replicate_add]
    rfl
  rw [h1, List.append_assoc]
  rfl

-- ================= The qBlock peel law (prelude cluster core) =================

/-- **qBlock peel law.** Exactly `j` PEEL_Q steps consume `j` leading falses from TAPE@0 and
    push them onto the Q/PSV accumulator at slot 8, leaving the register's `.1` at `some false`
    (and the tape tail `rest` untouched below the peel point). This is the machine-level
    grounding of count-driven consumption of the entry qBlock: in `cfgWalkPhase` the tape is
    `encLenUnary M.q ++ [true, M.blank] ++ residue = replicate M.q false ++ …`, so instantiating
    `j := M.q`, `acc0 := []` consumes precisely the qBlock and yields `replicate M.q false` in
    slot 8. Proved by induction on `j`: the successor case peels one step with
    `wl_iterate_succ_of_step ∘ wl_step0_false`, applies the induction hypothesis, and
    reconciles the var if-form and acc list identity by a case split on `j = 0`. -/
theorem wl_peel_q_run : ∀ (j : ℕ) (rest : List Bool) (v : CCReg) (acc0 : List Bool)
    (S : Fin 27 → List Bool),
    (flip bind walkPhaseTM.step)^[j] (some ⟨some (0 : Fin 168), v,
        wlRunStk (List.replicate j false ++ rest) acc0 S⟩) =
    some ⟨some (0 : Fin 168), if j = 0 then v else (some false, v.2),
      wlRunStk rest (List.replicate j false ++ acc0) S⟩ := by
  intro j
  induction j with
  | zero =>
    intros rest v acc0 S
    rfl
  | succ j ih =>
    intros rest v acc0 S
    -- one PEEL_Q step consumes the leading false (configs inferred from hstep)
    have hstep : walkPhaseTM.step ⟨some (0 : Fin 168), v,
        wlRunStk (List.replicate j.succ false ++ rest) acc0 S⟩ =
        some ⟨some (0 : Fin 168), (some false, v.2),
          wlRunStk (List.replicate j false ++ rest) (false :: acc0) S⟩ :=
      wl_step0_false v (List.replicate j false ++ rest) acc0 S
    -- peel one step off the front of the iterate (helper infers cfg/cfg')
    have hpeel := wl_iterate_succ_of_step hstep j
    -- apply IH to the peeled config
    have hih := ih rest (some false, v.2) (false :: acc0) S
    -- chain: f^[j.succ] cfg₀ = some ⟨…ih form…⟩
    have hchain := Eq.trans hpeel hih
    -- reconcile with goal RHS: var ites resolve by case split on j, stk by list identity
    have hrec : (⟨some (0 : Fin 168),
        if j = 0 then (some false, v.2) else (some false, (some false, v.2).2),
        wlRunStk rest (List.replicate j false ++ false :: acc0) S⟩ : walkPhaseTM.Cfg) =
        ⟨some (0 : Fin 168),
          if j + 1 = 0 then v else (some false, v.2),
          wlRunStk rest (List.replicate (j + 1) false ++ acc0) S⟩ := by
      by_cases hj : j = 0
      · subst hj
        simp
      · simp [hj, wl_replicate_acc]
    exact Eq.trans hchain (congrArg some hrec)

-- ================= entry peel composition (qBlock + terminator + delim + blank) =================

/-- **Entry peel: `j` PEEL_Q steps + terminator + delimiter + blank = `j+3` steps to label 3.**
    Composes `wl_peel_q_run` (the qBlock run) with the three residual step lemmas
    (`wl_step0_true`, `wl_step1`, `wl_step2`). After `j+3` steps the machine reaches label 3
    with TAPE@0 = `t` (the residue below the peeled prefix), the Q/PSV accumulator holding
    `replicate j false`, and slot 26 seeded with the blank bit `b`. This is the entry-peel
    portion of the prelude cluster — it reaches label 3 (mid-prelude), not a region boundary.
    Induction on `j`: base case chains the three step lemmas through `wl_iterate_succ_of_step`;
    successor case peels one PEEL_Q step and applies the IH at the shifted register/accumulator,
    reconciling the accumulator via `wl_replicate_acc`. -/
theorem wl_entry_peel : ∀ (j : ℕ) (b : Bool) (t acc0 : List Bool) (v : CCReg)
    (S : Fin 27 → List Bool),
    (flip bind walkPhaseTM.step)^[j + 3]
      (some ⟨some (0 : Fin 168), v,
        wlRunStk (List.replicate j false ++ [true, true, b] ++ t) acc0 S⟩) =
    some ⟨some (3 : Fin 168), (some b, v.2),
      wlBlankStk t (List.replicate j false ++ acc0) b S⟩ := by
  intro j
  induction j with
  | zero =>
    intros b t acc0 v S
    have hA := wl_step0_true v ([true, b] ++ t) acc0 S
    have hB := wl_step1 (some true, v.2) ([b] ++ t) acc0 S
    have hC := wl_step2 (some true, v.2) b t acc0 S
    calc (flip bind walkPhaseTM.step)^[3]
          (some ⟨some (0 : Fin 168), v, wlRunStk ([true, true, b] ++ t) acc0 S⟩)
      _ = (flip bind walkPhaseTM.step)^[2]
          (some ⟨some (1 : Fin 168), (some true, v.2), wlRunStk ([true, b] ++ t) acc0 S⟩) := by
          rw [show (⟨some (0 : Fin 168), v, wlRunStk ([true, true, b] ++ t) acc0 S⟩ : walkPhaseTM.Cfg)
              = ⟨some (0 : Fin 168), v, wlRunStk (true :: ([true, b] ++ t)) acc0 S⟩ from rfl]
          exact wl_iterate_succ_of_step hA 2
      _ = (flip bind walkPhaseTM.step)^[1]
          (some ⟨some (2 : Fin 168), (some true, v.2), wlRunStk ([b] ++ t) acc0 S⟩) := by
          exact wl_iterate_succ_of_step hB 1
      _ = (flip bind walkPhaseTM.step)^[0]
          (some ⟨some (3 : Fin 168), (some b, v.2), wlBlankStk t acc0 b S⟩) := by
          exact wl_iterate_succ_of_step hC 0
      _ = some ⟨some (3 : Fin 168), (some b, v.2), wlBlankStk t acc0 b S⟩ := rfl
  | succ j ih =>
    intros b t acc0 v S
    have hstep : walkPhaseTM.step ⟨some (0 : Fin 168), v,
        wlRunStk (List.replicate j.succ false ++ [true, true, b] ++ t) acc0 S⟩ =
        some ⟨some (0 : Fin 168), (some false, v.2),
          wlRunStk (List.replicate j false ++ [true, true, b] ++ t) (false :: acc0) S⟩ :=
      wl_step0_false v (List.replicate j false ++ [true, true, b] ++ t) acc0 S
    have hpeel := wl_iterate_succ_of_step hstep (j + 3)
    have hih := ih b t (false :: acc0) (some false, v.2) S
    calc (flip bind walkPhaseTM.step)^[j.succ + 3]
          (some ⟨some (0 : Fin 168), v,
            wlRunStk (List.replicate j.succ false ++ [true, true, b] ++ t) acc0 S⟩)
      _ = (flip bind walkPhaseTM.step)^[j + 3]
          (some ⟨some (0 : Fin 168), (some false, v.2),
            wlRunStk (List.replicate j false ++ [true, true, b] ++ t) (false :: acc0) S⟩) := by
          exact hpeel
      _ = some ⟨some (3 : Fin 168), (some b, (some false, v.2).2),
            wlBlankStk t (List.replicate j false ++ (false :: acc0)) b S⟩ := by
          exact hih
      _ = some ⟨some (3 : Fin 168), (some b, v.2),
            wlBlankStk t (List.replicate j.succ false ++ acc0) b S⟩ := by
          simp [wl_replicate_acc]

#print axioms wl_entry_peel

-- ================= conversion region (label 3 QLOOP, first step) =================

/-- Conversion-region stack shape for label 3 (QLOOP): overrides TAPE@0 (untouched here),
    the Q-accumulator@8 (the false markers deposited by PEEL_Q), and the S-marker@11 that
    QLOOP pushes. All other slots stay abstract (`S`). Each conversion label has its own slot
    profile, so conversion step lemmas carry per-label stack shapes rather than reusing
    `wlRunStk`/`wlBlankStk`. -/
def wlConvStk (tape qAcc sStack : List Bool) (S : Fin 27 → List Bool) :
    Fin 27 → List Bool :=
  fun k => if k = (0 : Fin 27) then tape
           else if k = (8 : Fin 27) then qAcc
           else if k = (11 : Fin 27) then sStack
           else S k

/-- **QLOOP non-exhaustion (label 3, slot 8 has a head).** Pop one Q marker into register.1,
    push `true` onto the S-marker stack@11, reset the carry field (`.2.2.2.1`) to false, goto 4
    (ADV_c). The first step of the conversion cycle QLOOP → ADV_c → FIN_c → FLIP_c that consumes
    one q marker per cycle. Proved by the peel-lemma pattern: defeq `rfl` for the step's action,
    then a `Function.update` chain reconciled pointwise over Fin 27 (slots 0/8/11 special, rest
    abstract). -/
theorem wl_step3_cons (v : CCReg) (tape qRest sStack : List Bool) (marker : Bool)
    (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (3 : Fin 168), v,
        wlConvStk tape (marker :: qRest) sStack S⟩ =
    some ⟨some (4 : Fin 168),
      (some marker, v.2.1, v.2.2.1, false, v.2.2.2.2),
      wlConvStk tape qRest (true :: sStack) S⟩ := by
  have hpt : ∀ k, Function.update
      (Function.update (wlConvStk tape (marker :: qRest) sStack S) (8 : Fin 27) qRest)
      (11 : Fin 27) (true :: sStack) k = wlConvStk tape qRest (true :: sStack) S k := by
    intro k
    have hcase : k = (0 : Fin 27) ∨ k = (8 : Fin 27) ∨ k = (11 : Fin 27) ∨
        (k ≠ (0 : Fin 27) ∧ k ≠ (8 : Fin 27) ∧ k ≠ (11 : Fin 27)) := by omega
    rcases hcase with rfl | rfl | rfl | ⟨h0, h8, h11⟩
    · simp [wlConvStk, Function.update]
    · simp [wlConvStk, Function.update]
    · simp [wlConvStk, Function.update]
    · simp [wlConvStk, Function.update, h0, h8, h11]
  have hfg : Function.update
      (Function.update (wlConvStk tape (marker :: qRest) sStack S) (8 : Fin 27) qRest)
      (11 : Fin 27) (true :: sStack) = wlConvStk tape qRest (true :: sStack) S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (3 : Fin 168), v,
        wlConvStk tape (marker :: qRest) sStack S⟩ =
      some ⟨some (4 : Fin 168),
        (some marker, v.2.1, v.2.2.1, false, v.2.2.2.2),
        Function.update
          (Function.update (wlConvStk tape (marker :: qRest) sStack S) (8 : Fin 27) qRest)
          (11 : Fin 27) (true :: sStack)⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (4 : Fin 168),
          (some marker, v.2.1, v.2.2.1, false, v.2.2.2.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

#print axioms wl_step3_cons

-- ================= cfgWalkPhase bridge (entry tape ↔ peel law) =================

/-- The TAPE@0 component of the generalized entry config is exactly the encoded stream:
    qBlock + blankBlock + residue. Slot-0 projection of `cfgWalkPhase` reduces by
    `wpStk`'s if-then-else at index 0. -/
theorem wl_cfgWalkPhase_tape (M : SimpleTM) (T n : ℕ) (w residue : List Bool) :
    tapeAtWP (cfgWalkPhase M T n w residue) =
      encLenUnary M.q ++ [true, M.blank] ++ residue := by
  simp [tapeAtWP, cfgWalkPhase, wpStk]

/-- **qBlock decomposition of the entry tape.** Unfolding `encLenUnary M.q = replicate M.q
    false ++ [true]` exhibits the entry tape as `replicate M.q false ++ rest` — precisely the
    premise shape of `wl_peel_q_run`. Instantiating the peel law at `j := M.q`, `acc0 := []`
    therefore consumes exactly the qBlock's `M.q` leading falses and deposits `replicate M.q
    false` in the Q/PSV accumulator (slot 8): count-driven consumption of the entry tape is
    grounded at the machine level. The below-peel-point residue (`rest`) is never touched by
    PEEL_Q, which is why residue preservation (B.3′) is independent of this cluster. -/
theorem wl_cfgWalkPhase_tape_qBlock (M : SimpleTM) (T n : ℕ) (w residue : List Bool) :
    tapeAtWP (cfgWalkPhase M T n w residue) =
      List.replicate M.q false ++ ([true, true, M.blank] ++ residue) := by
  simp [tapeAtWP, cfgWalkPhase, wpStk, encLenUnary]

#print axioms wl_peel_q_run

-- ================= Region drivers — cluster-lemma building block: L TMARK fuel-pop =================

/-!
## Region-driver cluster lemma (first building block) — L-region TMARK consumption

The first machine-level cluster-lemma component. The L-region driver (label 59, WalkPhase.lean:623
"DRIVER: pop TMARK; some → SKELETON; none → A-ENTRY") consumes exactly one TMARK@5 marker per
visit and branches on exhaustion — the "one fuel marker per L cell" mechanism underlying
cells(L) = T (walkledger-cell-count-derivation.md §1).

**Evidence level: Proven invariant (level 3)** for the driver-step operation, on fully symbolic
parameters (v, tRest, marker, S) — not derived, not instance-regression. The cycle-return leg is
landed: `wl_skeleton_reaches_driver` (inc 4q-C: SKELETON(60) → DRIVER(59)) and
`wl_ldriver_visit_return` (inc 4r: one full cell visit from a marker-present driver config returns
to DRIVER(59)). What remains for composing T visits into cells(L) = T: (a) slot-5 invariance along
the cell path — the reached config's stack is opaque to the reachability results, so TMARK@5 = tRest
at each returned-to DRIVER config must be proved first (per-label battery over the landed explicit
step facts; no δ case for labels 41–58/60 writes slot 5); (b) WF induction over the marker count.
The exit half (`wl_ldriver_none`) plus `wl_entry_tmark` (TMARK@5 = replicate T false at entry)
already fix the fuel side of the count: after T some-visits TMARK is empty and the driver exits to 161.
-/

/-- L-region driver stack shape: only TMARK@5 is pinned, all other slots abstract (the driver
    touches no other slot — sentinel-probed). -/
def wlLDrvStk (tmark : List Bool) (S : Fin 27 → List Bool) : Fin 27 → List Bool :=
  fun k => if k = (5 : Fin 27) then tmark else S k

/-- **L-driver fuel consumption (some case).** From label 59 with a TMARK@5 marker present, one
    step pops exactly that marker into register.1 (`σ.1 := some marker`), leaves every other slot
    and σ component untouched, and advances to SKELETON(60) — the next L cell. Machine-level
    "consume one TMARK per L cell" (WalkPhase.lean:623). -/
theorem wl_ldriver_some (v : CCReg) (tRest : List Bool) (marker : Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (59 : Fin 168), v, wlLDrvStk (marker :: tRest) S⟩ =
    some ⟨some (60 : Fin 168), (some marker, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      wlLDrvStk tRest S⟩ := by
  have hpt : ∀ k, Function.update (wlLDrvStk (marker :: tRest) S) (5 : Fin 27) tRest k
      = wlLDrvStk tRest S k := by
    intro k
    by_cases hk : k = (5 : Fin 27)
    · subst hk; simp [wlLDrvStk, Function.update]
    · simp [wlLDrvStk, Function.update, hk]
  have hfg : Function.update (wlLDrvStk (marker :: tRest) S) (5 : Fin 27) tRest
      = wlLDrvStk tRest S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (59 : Fin 168), v, wlLDrvStk (marker :: tRest) S⟩ =
      some ⟨some (60 : Fin 168), (some marker, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update (wlLDrvStk (marker :: tRest) S) (5 : Fin 27) tRest⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (60 : Fin 168),
          (some marker, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

/-- **L-driver exhaustion (none case).** From label 59 with TMARK@5 empty, one step exits the L
    region: register.1 := none, stack unchanged, advance to CONST_DRAIN_A(161) → eventually
    A-ENTRY(79). With `wl_entry_tmark` (TMARK@5 = replicate T false at entry) this is the exit
    half of cells(L) = T. -/
theorem wl_ldriver_none (v : CCReg) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (59 : Fin 168), v, wlLDrvStk [] S⟩ =
    some ⟨some (161 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      wlLDrvStk [] S⟩ := by
  have hpt : ∀ k, Function.update (wlLDrvStk [] S) (5 : Fin 27) [] k = wlLDrvStk [] S k := by
    intro k
    by_cases hk : k = (5 : Fin 27)
    · subst hk; simp [wlLDrvStk, Function.update]
    · simp [wlLDrvStk, Function.update, hk]
  have hfg : Function.update (wlLDrvStk [] S) (5 : Fin 27) [] = wlLDrvStk [] S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (59 : Fin 168), v, wlLDrvStk [] S⟩ =
      some ⟨some (161 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update (wlLDrvStk [] S) (5 : Fin 27) []⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (161 : Fin 168),
          (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

#print axioms wl_ldriver_some
#print axioms wl_ldriver_none

-- ================= Region drivers — B/R analogues (independent proofs) =================

/-!
## B/R driver analogues — three proven resource-transfer mechanisms

Completes the driver-cluster pattern across all three fuel-driven regions, each proved
INDEPENDENTLY from its own source. Guardrail honored: identical-looking pop operations were NOT
assumed to share semantics — they carry different provenance and destinations (below).

| driver | label | fuel slot | some→ | none→ | none-case extra |
|--------|-------|-----------|-------|-------|-----------------|
| L (`wl_ldriver_*`)  | 59  | TMARK@5  | 60 SKELETON    | 161 CONST_DRAIN_A | — |
| B (`wl_bdriver_*`)  | 130 | BRUN@7   | 131 SKELETON_B | 132 R-BRANCH      | **push true @4** |
| R (`wl_rdriver_*`)  | 155 | TMARK2@4 | 157 SKEL_R     | 156 BASE_TT       | — |

**Shared (mechanical).** Pop one fuel marker; some → σ.1 := `some marker`, advance to the region's
skeleton label, fuel slot = tail, every other slot and σ component preserved; none → σ.1 := `none`,
advance to the region's exit destination. Same `(fun s h => (h, s.2))` pop combinator throughout.

**Region-specific (provenance/destinations differ).**
- Fuel slot: L=5, B=7, R=4. TMARK2 is slot **4** in the machine (`tmark2AtWP = stk 4`) — NOT the
  §9.33.D design numbering (which had RFWD@4/TMARK2@6); the code is authoritative.
- some-targets 60 / 131 / 157; none-destinations 161→A / 132→R / 156→BASE_TT→DRAIN→halt.
- **B's none-case uniquely pushes a machine marker onto TMARK2@4** — the B→R handoff, and the "+1"
  that makes cells(R) = T+1 rather than T (derivation §1). L/R none-cases push nothing.

**TMARK2 loading provenance (R).** Entry slot 4 = WREV = `reverse w` (`wl_entry_wrev`, proven) →
prelude repair drains WREV@4 → RFWD@6, freeing slot 4 (WalkPhase.lean:314) → DUP copies TMARK@5's
T markers into TMARK2@4, TMARK preserved (WalkPhase.lean:322–336, "correction #5"; **not yet a
lemma here**) → B none-case pushes +1 (`wl_bdriver_none`, proven) → R consumes TMARK2@4 = T+1
markers (`wl_rdriver_some/none`, proven). The DUP-loading step is the remaining provenance gap for
cells(R)=T+1; slot 4's WREV→TMARK2 reuse is the O-1 multiplexing, now grounded.

**Evidence level: Proven invariant (level 3)** for all six driver-step operations, on symbolic
parameters. Not claimed: cell-count composition (cycle-return induction) — deferred per ruling.
-/

/-- B-driver stack shape: BRUN@7 + TMARK2@4 pinned (the none-case pushes @4), rest abstract. -/
def wlBDrvStk (brun tmark2 : List Bool) (S : Fin 27 → List Bool) : Fin 27 → List Bool :=
  fun k => if k = (7 : Fin 27) then brun else if k = (4 : Fin 27) then tmark2 else S k

/-- R-driver stack shape: TMARK2@4 pinned, rest abstract. -/
def wlRDrvStk (tmark2 : List Bool) (S : Fin 27 → List Bool) : Fin 27 → List Bool :=
  fun k => if k = (4 : Fin 27) then tmark2 else S k

/-- **B-driver fuel consumption (some case).** From label 130 with a BRUN@7 marker present, one step
    pops exactly that marker into register.1, leaves TMARK2@4 and all other slots/σ components
    untouched, and advances to SKELETON_B(131). Machine-level "consume one BRUN per B cell"
    (WalkPhase.lean:1258). -/
theorem wl_bdriver_some (v : CCReg) (bRest tmark2 : List Bool) (marker : Bool)
    (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (130 : Fin 168), v, wlBDrvStk (marker :: bRest) tmark2 S⟩ =
    some ⟨some (131 : Fin 168), (some marker, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      wlBDrvStk bRest tmark2 S⟩ := by
  have hpt : ∀ k, Function.update (wlBDrvStk (marker :: bRest) tmark2 S) (7 : Fin 27) bRest k
      = wlBDrvStk bRest tmark2 S k := by
    intro k
    by_cases hk : k = (7 : Fin 27)
    · subst hk; simp [wlBDrvStk, Function.update]
    · simp [wlBDrvStk, Function.update, hk]
  have hfg : Function.update (wlBDrvStk (marker :: bRest) tmark2 S) (7 : Fin 27) bRest
      = wlBDrvStk bRest tmark2 S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (130 : Fin 168), v, wlBDrvStk (marker :: bRest) tmark2 S⟩ =
      some ⟨some (131 : Fin 168), (some marker, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update (wlBDrvStk (marker :: bRest) tmark2 S) (7 : Fin 27) bRest⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (131 : Fin 168),
          (some marker, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

/-- **B-driver exhaustion (none case) — the B→R handoff.** From label 130 with BRUN@7 empty, one
    step pushes a machine `true` marker onto TMARK2@4 and advances to R-BRANCH(132): register.1 :=
    none, BRUN@7 unchanged, TMARK2@4 = `true :: tmark2`. This pushed marker is the "+1" of
    cells(R) = T+1 — region-specific, absent from the L/R drivers. -/
theorem wl_bdriver_none (v : CCReg) (tmark2 : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (130 : Fin 168), v, wlBDrvStk [] tmark2 S⟩ =
    some ⟨some (132 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      wlBDrvStk [] (true :: tmark2) S⟩ := by
  have hpt : ∀ k, Function.update (Function.update (wlBDrvStk [] tmark2 S) (7 : Fin 27) [])
        (4 : Fin 27) (true :: tmark2) k = wlBDrvStk [] (true :: tmark2) S k := by
    intro k
    by_cases hk7 : k = (7 : Fin 27)
    · subst hk7; simp [wlBDrvStk, Function.update]
    · by_cases hk4 : k = (4 : Fin 27)
      · subst hk4; simp [wlBDrvStk, Function.update]
      · simp [wlBDrvStk, Function.update, hk7, hk4]
  have hfg : Function.update (Function.update (wlBDrvStk [] tmark2 S) (7 : Fin 27) [])
        (4 : Fin 27) (true :: tmark2) = wlBDrvStk [] (true :: tmark2) S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (130 : Fin 168), v, wlBDrvStk [] tmark2 S⟩ =
      some ⟨some (132 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update (Function.update (wlBDrvStk [] tmark2 S) (7 : Fin 27) [])
          (4 : Fin 27) (true :: tmark2)⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (132 : Fin 168),
          (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

/-- **R-driver fuel consumption (some case).** From label 155 with a TMARK2@4 marker present, one
    step pops exactly that marker into register.1, leaves all other slots/σ components untouched,
    and advances to SKEL_R(157). Machine-level "consume one TMARK2 per R cell" (WalkPhase.lean:1456). -/
theorem wl_rdriver_some (v : CCReg) (tRest : List Bool) (marker : Bool)
    (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (155 : Fin 168), v, wlRDrvStk (marker :: tRest) S⟩ =
    some ⟨some (157 : Fin 168), (some marker, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      wlRDrvStk tRest S⟩ := by
  have hpt : ∀ k, Function.update (wlRDrvStk (marker :: tRest) S) (4 : Fin 27) tRest k
      = wlRDrvStk tRest S k := by
    intro k
    by_cases hk : k = (4 : Fin 27)
    · subst hk; simp [wlRDrvStk, Function.update]
    · simp [wlRDrvStk, Function.update, hk]
  have hfg : Function.update (wlRDrvStk (marker :: tRest) S) (4 : Fin 27) tRest
      = wlRDrvStk tRest S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (155 : Fin 168), v, wlRDrvStk (marker :: tRest) S⟩ =
      some ⟨some (157 : Fin 168), (some marker, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update (wlRDrvStk (marker :: tRest) S) (4 : Fin 27) tRest⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (157 : Fin 168),
          (some marker, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

/-- **R-driver exhaustion (none case).** From label 155 with TMARK2@4 empty, one step ends the R
    region: register.1 := none, stack unchanged, advance to BASE_TT(156) → DRAIN → halt. With
    `wl_entry_tmark` + DUP loading + `wl_bdriver_none`'s pushed marker, this is the exit half of
    cells(R) = T+1. -/
theorem wl_rdriver_none (v : CCReg) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (155 : Fin 168), v, wlRDrvStk [] S⟩ =
    some ⟨some (156 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      wlRDrvStk [] S⟩ := by
  have hpt : ∀ k, Function.update (wlRDrvStk [] S) (4 : Fin 27) [] k = wlRDrvStk [] S k := by
    intro k
    by_cases hk : k = (4 : Fin 27)
    · subst hk; simp [wlRDrvStk, Function.update]
    · simp [wlRDrvStk, Function.update, hk]
  have hfg : Function.update (wlRDrvStk [] S) (4 : Fin 27) [] = wlRDrvStk [] S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (155 : Fin 168), v, wlRDrvStk [] S⟩ =
      some ⟨some (156 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update (wlRDrvStk [] S) (4 : Fin 27) []⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (156 : Fin 168),
          (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

#print axioms wl_bdriver_some
#print axioms wl_bdriver_none
#print axioms wl_rdriver_some
#print axioms wl_rdriver_none

-- B.2 termination measure — component 2, driver tie: fuel-decrease at driver some-steps. Each
-- driver's input→output stack shape pops exactly one marker from that region's fuel slot, so
-- fuelRemaining drops by 1 per some-visit. Stated on the driver stack shapes wlLDrvStk /
-- wlBDrvStk / wlRDrvStk — the exact pre/post stacks of wl_ldriver_some / wl_bdriver_some /
-- wl_rdriver_some. Form `post + 1 = pre` avoids nat-subtraction edge cases. (Placed after the
-- driver stack-shape definitions, which these reference; rDrain = R+DRAIN, @4 is its R-cell TMARK2.)

theorem wlFuelRemaining_L_some_decrease (tRest : List Bool) (marker : Bool)
    (S : Fin 27 → List Bool) :
    wlFuelRemaining .L (wlLDrvStk tRest S) + 1
      = wlFuelRemaining .L (wlLDrvStk (marker :: tRest) S) := by
  simp [wlFuelRemaining, wlFuelSlot, wlLDrvStk]

theorem wlFuelRemaining_B_some_decrease (brunRest : List Bool) (marker : Bool)
    (tmark2 : List Bool) (S : Fin 27 → List Bool) :
    wlFuelRemaining .B (wlBDrvStk brunRest tmark2 S) + 1
      = wlFuelRemaining .B (wlBDrvStk (marker :: brunRest) tmark2 S) := by
  simp [wlFuelRemaining, wlFuelSlot, wlBDrvStk]

theorem wlFuelRemaining_rDrain_some_decrease (tmark2Rest : List Bool) (marker : Bool)
    (S : Fin 27 → List Bool) :
    wlFuelRemaining .rDrain (wlRDrvStk tmark2Rest S) + 1
      = wlFuelRemaining .rDrain (wlRDrvStk (marker :: tmark2Rest) S) := by
  simp [wlFuelRemaining, wlFuelSlot, wlRDrvStk]

#print axioms wlFuelRemaining_L_some_decrease
#print axioms wlFuelRemaining_B_some_decrease
#print axioms wlFuelRemaining_rDrain_some_decrease
-- ================= B.2 termination measure — component 3 (cellWork), first increment (§5.1) =====
-- Foundational components for cellWork, grounded by the stack-length dump of one full L cell
-- (walkPhaseTM from cfgWP false, ^140–^192). This increment lands the L-region stage map and the
-- compute-loop depletion component; per-label descent lemmas (step facts on walkPhaseTM.step, in
-- the wl_ldriver_some style) and the B/R stage maps ride the next increment. Mirrors inc 1/inc 2:
-- mathematical-core definitions first, machine-level step ties deferred to the descent increment.

/-- L-region cell-cycle stage rank as an auxiliary on the raw label value (§5.1). The compute loop
    (FUSED 41 / RETAIN 42 / COMPUTE 43) is a SINGLE stage (0): its descent rides nested depletion
    (`wlDepletionL`), not the flat stage⊕drain chain — RETAIN/COMPUTE deplete nothing (§5.1 caveat).
    FIN(44)..E10(58) are the flat-descent stages in emission order. Anything else → `none`. -/
def wlCellStageLAux : ℕ → Option ℕ
  | 41 => some 0   -- FUSED    (compute loop — drain)
  | 42 => some 0   -- RETAIN   (compute loop — build-only)
  | 43 => some 0   -- COMPUTE  (compute loop — build-only)
  | 44 => some 1   -- FIN
  | 45 => some 2   -- FIN_C
  | 46 => some 3   -- RESTORE_C
  | 47 => some 4   -- RESTORE_S
  | 48 => some 5   -- NEWCTR
  | 49 => some 6   -- E1
  | 50 => some 7   -- E2
  | 51 => some 8   -- E3
  | 52 => some 9   -- E4
  | 53 => some 10  -- E5
  | 54 => some 11  -- E6
  | 55 => some 12  -- E7
  | 56 => some 13  -- E8
  | 57 => some 14  -- E9
  | 58 => some 15  -- E10
  | _  => none

/-- **L-region cell-cycle stage map** (§5.1). `wlCellStageL l` = forward stage index of label `l`
    within the L cell cycle (compute loop = 0 … E10 = 15); `none` off-cycle. Grounded by dump
    ^140–^192. DRIVER(59)/SKELETON(60) are boundary steps (fuel-pop / skeleton push) and stay
    `none` here; their measure role is settled at μ assembly (inc 4). -/
def wlCellStageL (l : Fin 168) : Option ℕ := wlCellStageLAux l.val

/-- **Compute-loop depletion component** (§5.1 caveat). Remaining full-adder work in the L compute
    phase = |STR@14| + |CONST@16| + |Ctr@17|. FUSED pops one from each non-empty stack per iteration,
    so this strictly decreases at each FUSED while the loop continues and is bounded below by 0 — the
    nested well-founded witness for the compute loop (RETAIN/COMPUTE are μ-neutral but always route
    back to FUSED). Width enters only as initial stack lengths (R3), never a fixed cycle count. -/
def wlDepletionL (S : Fin 27 → List Bool) : ℕ :=
  (S (14 : Fin 27)).length + (S (16 : Fin 27)).length + (S (17 : Fin 27)).length

/-- Grounded stage facts (rfl; encode the dump-observed assignment). -/
theorem wlCellStageLAux_compute_loop : wlCellStageLAux 41 = some 0 := rfl
theorem wlCellStageLAux_retain_build : wlCellStageLAux 42 = some 0 := rfl
theorem wlCellStageLAux_compute_build : wlCellStageLAux 43 = some 0 := rfl
theorem wlCellStageLAux_fin : wlCellStageLAux 44 = some 1 := rfl
theorem wlCellStageLAux_e10 : wlCellStageLAux 58 = some 15 := rfl
theorem wlCellStageLAux_offcycle : wlCellStageLAux 100 = none := rfl

/-- Fin-wrapper reduction on a compute-loop label (rfl through `.val`). -/
theorem wlCellStageL_fused : wlCellStageL ⟨41, by decide⟩ = some 0 := rfl

/-- Depletion is 0 on empty working stacks (base of the nested well-founded argument). -/
theorem wlDepletionL_empty : wlDepletionL (fun _ => []) = 0 := rfl

#print axioms wlCellStageLAux_compute_loop
#print axioms wlCellStageLAux_fin
#print axioms wlCellStageLAux_e10
#print axioms wlCellStageLAux_offcycle
#print axioms wlCellStageL_fused
#print axioms wlDepletionL_empty


-- ================= B.2 cellWork — drain-slot map + activeDrainRemainder (inc 3, §5.1:109) =====
-- The per-stage drain-slot map design §5.1:109 calls for alongside wlCellStage. Each single-slot
-- drain stage of the L cell cycle pops exactly one Fin 27 stack (δ-code grounded, WalkPhase.lean
-- :529/:537/:553/:574/:585/:605/:616); activeDrainRemainder is that stack's length — the secondary
-- of the flat stage⊕drain hybrid, decreasing by exactly 1 per drain-loop iteration. FUSED(41)'s
-- three-stack pop is wlDepletionL's nested territory and stays `none` here; push-only tags and
-- off-cycle labels are `none`. Machine-verified against walkPhaseTM.step in probe-drain.lean
-- (native_decide: each drain label pops its mapped slot and self-loops).

/-- L-region drain-slot map (§5.1:109). `wlDrainSlotL l` = the Fin 27 stack the single-slot drain
    stage at label `l` pops; `none` where no single stack is drained (compute loop, push-only tags,
    off-cycle). -/
def wlDrainSlotLAux : ℕ → Option (Fin 27)
  | 46 => some 24  -- RESTORE_C drains Rc    (WalkPhase.lean:529)
  | 47 => some 25  -- RESTORE_S drains Rs    (:537)
  | 48 => some 21  -- NEWCTR drains SumC     (:553)
  | 51 => some 23  -- E3 drains lenS         (:574)
  | 53 => some 20  -- E5 drains SumS         (:585)
  | 56 => some 22  -- E8 drains lenH         (:605)
  | 58 => some 19  -- E10 drains H           (:616)
  | _  => none

def wlDrainSlotL (l : Fin 168) : Option (Fin 27) := wlDrainSlotLAux l.val

/-- **activeDrainRemainder** (§5.1:103): length of the stack being drained at the current label; `0`
    where no single stack is drained. Total ℕ keeps cellWork's lex components in ℕ×ℕ×ℕ. Decreases by
    exactly 1 per drain-loop iteration while stagesRemaining is constant (flat hybrid secondary). -/
def wlActiveDrainRemainderL (l : Fin 168) (S : Fin 27 → List Bool) : ℕ :=
  match wlDrainSlotL l with
  | some s => (S s).length
  | none   => 0

/-- Drain-slot pins (rfl; encode the δ-code reading). -/
theorem wlDrainSlotLAux_restore_c : wlDrainSlotLAux 46 = some 24 := rfl
theorem wlDrainSlotLAux_restore_s : wlDrainSlotLAux 47 = some 25 := rfl
theorem wlDrainSlotLAux_newctr    : wlDrainSlotLAux 48 = some 21 := rfl
theorem wlDrainSlotLAux_e3        : wlDrainSlotLAux 51 = some 23 := rfl
theorem wlDrainSlotLAux_e5        : wlDrainSlotLAux 53 = some 20 := rfl
theorem wlDrainSlotLAux_e8        : wlDrainSlotLAux 56 = some 22 := rfl
theorem wlDrainSlotLAux_e10       : wlDrainSlotLAux 58 = some 19 := rfl
theorem wlDrainSlotLAux_compute_off : wlDrainSlotLAux 41 = none := rfl
theorem wlDrainSlotLAux_pushtag_off : wlDrainSlotLAux 49 = none := rfl
theorem wlDrainSlotLAux_offcycle    : wlDrainSlotLAux 100 = none := rfl

#print axioms wlDrainSlotLAux_restore_c
#print axioms wlDrainSlotLAux_e10
#print axioms wlDrainSlotLAux_compute_off
#print axioms wlActiveDrainRemainderL

-- ================= B.2 cellWork — unified stage + drain-slot maps (B/R coverage) =============
-- Design §5.1:109: "the stage map covers their [B and R] label sets too." This extends the L-only
-- wlCellStageL / wlDrainSlotL to the full walk: B cluster (117–129), rMat boundary handoff
-- (132–136), rDrain full cycle (137–154) and its DRAIN terminus (158). The L range is unchanged and
-- agrees with the landed L-suffixed originals (bridge pins below). Drivers/skeletons (59,60,130,
-- 131,155,157), BASE_TT(156), prelude, A section, corrections: `none` (off-cell; A is a separate
-- workstream — dual fuel source, wlFuelSlot .A = none). Machine-verified against walkPhaseTM.step in
-- probe-stagemaps.lean (native_decide: new drain structures 133–136/158 + mirrored reps 121/142).

/-- Unified cell-stage rank over the whole walk (§5.1:97 `wlCellStage`). Per-region ranks mirror
    wlCellStageL's compute-0/FIN-1/…/E10-15 layout; B skips FIN (no sym carry) so FIN_C is rank 1;
    rMat's PF/PT chains are mutually exclusive and share depths (branch 0, drains 1→2); DRAIN(158)
    is rank 16 (the terminal cellWork component — §8: rDrain→halt is driven by cellWork, not fuel).
    `none` off-cell. -/
def wlCellStageAux : ℕ → Option ℕ
  -- L region (matches wlCellStageLAux): compute 0, FIN 1, …, E10 15
  | 41 => some 0 | 42 => some 0 | 43 => some 0
  | 44 => some 1 | 45 => some 2 | 46 => some 3 | 47 => some 4 | 48 => some 5
  | 49 => some 6 | 50 => some 7 | 51 => some 8 | 52 => some 9 | 53 => some 10
  | 54 => some 11 | 55 => some 12 | 56 => some 13 | 57 => some 14 | 58 => some 15
  -- B region: compute 0, FIN_C 1 (skips FIN), RESTORE_S 2, NEWCTR 3, B1 4, B2 5, E6 6, E7 7,
  --           E8 8, E9 9, E10 10
  | 117 => some 0 | 118 => some 0 | 119 => some 0
  | 120 => some 1 | 121 => some 2 | 122 => some 3
  | 123 => some 4 | 124 => some 5 | 125 => some 6 | 126 => some 7
  | 127 => some 8 | 128 => some 9 | 129 => some 10
  -- rMat region: branch 0, PF chain 1→2, PT chain 1→2 (parallel, mutually exclusive)
  | 132 => some 0 | 133 => some 1 | 134 => some 2 | 135 => some 1 | 136 => some 2
  -- rDrain region (mirrors L): compute 0, FIN 1, …, E10 15
  | 137 => some 0 | 138 => some 0 | 139 => some 0
  | 140 => some 1 | 141 => some 2 | 142 => some 3 | 143 => some 4 | 144 => some 5
  | 145 => some 6 | 146 => some 7 | 147 => some 8 | 148 => some 9 | 149 => some 10
  | 150 => some 11 | 151 => some 12 | 152 => some 13 | 153 => some 14 | 154 => some 15
  -- rDrain terminus
  | 158 => some 16
  | _   => none

def wlCellStage (l : Fin 168) : Option ℕ := wlCellStageAux l.val

/-- Unified drain-slot map over the whole walk (§5.1:109). `wlDrainSlot l` = the Fin 27 stack the
    single-slot drain stage at label `l` pops; `none` where no single stack is drained. L range
    agrees with wlDrainSlotL (bridge pins); B/rMat/rDrain/DRAIN entries are δ-code grounded
    (WalkPhase.lean:1189/1205/1239/1251, :1283/1292/1302/1311, :1368/1376/1386/1407/1418/1438/
    :1450, :1479). -/
def wlDrainSlotAux : ℕ → Option (Fin 27)
  -- L region (matches wlDrainSlotLAux)
  | 46 => some 24  | 47 => some 25  | 48 => some 21
  | 51 => some 23  | 53 => some 20  | 56 => some 22  | 58 => some 19
  -- B region (reduced cluster)
  | 121 => some 25  -- RESTORE_S drains Rs       (:1189)
  | 122 => some 21  -- NEWCTR drains SumC        (:1205)
  | 127 => some 22  -- E8 drains lenH            (:1239)
  | 129 => some 19  -- E10 drains H              (:1251)
  -- rMat region (boundary handoff; PF/PT chains)
  | 133 => some 12  -- MAT_PF2_A drains PF       (:1283)
  | 134 => some 11  -- MAT_PF2_B drains SCR      (:1292)
  | 135 => some 13  -- MAT_PT2_A drains PT       (:1302)
  | 136 => some 11  -- MAT_PT2_B drains SCR      (:1311)
  -- rDrain region (full cycle)
  | 142 => some 24  -- RESTORE_C drains Rc       (:1368)
  | 143 => some 25  -- RESTORE_S drains Rs       (:1376)
  | 144 => some 21  -- NEWCTR drains SumC        (:1386)
  | 147 => some 23  -- E3 drains lenS            (:1407)
  | 149 => some 20  -- E5 drains SumS            (:1418)
  | 152 => some 22  -- E8 drains lenH            (:1438)
  | 154 => some 19  -- E10 drains H              (:1450)
  -- rDrain terminus
  | 158 => some 18  -- DRAIN drains O → SCRATCH  (:1479)
  | _    => none

def wlDrainSlot (l : Fin 168) : Option (Fin 27) := wlDrainSlotAux l.val

/-- Unified active-drain remainder: length of the stack being drained at the current label; `0`
    where no single stack is drained. -/
def wlActiveDrainRemainder (l : Fin 168) (S : Fin 27 → List Bool) : ℕ :=
  match wlDrainSlot l with
  | some s => (S s).length
  | none   => 0

/-- Bridge pins: the unified maps agree with the landed L-suffixed originals on the L range. -/
example : wlDrainSlot ⟨46, by decide⟩ = wlDrainSlotL ⟨46, by decide⟩ := rfl
example : wlDrainSlot ⟨58, by decide⟩ = wlDrainSlotL ⟨58, by decide⟩ := rfl
example : wlCellStage ⟨41, by decide⟩ = wlCellStageL ⟨41, by decide⟩ := rfl
example : wlCellStage ⟨58, by decide⟩ = wlCellStageL ⟨58, by decide⟩ := rfl

/-- Drain-slot pins (rfl; encode the δ-code reading for B/rMat/rDrain/DRAIN). -/
theorem wlDrainSlotAux_B_restore_s : wlDrainSlotAux 121 = some 25 := rfl
theorem wlDrainSlotAux_B_newctr    : wlDrainSlotAux 122 = some 21 := rfl
theorem wlDrainSlotAux_B_e8        : wlDrainSlotAux 127 = some 22 := rfl
theorem wlDrainSlotAux_B_e10       : wlDrainSlotAux 129 = some 19 := rfl
theorem wlDrainSlotAux_rmat_pf_a   : wlDrainSlotAux 133 = some 12 := rfl
theorem wlDrainSlotAux_rmat_pf_b   : wlDrainSlotAux 134 = some 11 := rfl
theorem wlDrainSlotAux_rmat_pt_a   : wlDrainSlotAux 135 = some 13 := rfl
theorem wlDrainSlotAux_rmat_pt_b   : wlDrainSlotAux 136 = some 11 := rfl
theorem wlDrainSlotAux_r_restore_c : wlDrainSlotAux 142 = some 24 := rfl
theorem wlDrainSlotAux_r_restore_s : wlDrainSlotAux 143 = some 25 := rfl
theorem wlDrainSlotAux_r_newctr    : wlDrainSlotAux 144 = some 21 := rfl
theorem wlDrainSlotAux_r_e3        : wlDrainSlotAux 147 = some 23 := rfl
theorem wlDrainSlotAux_r_e5        : wlDrainSlotAux 149 = some 20 := rfl
theorem wlDrainSlotAux_r_e8        : wlDrainSlotAux 152 = some 22 := rfl
theorem wlDrainSlotAux_r_e10       : wlDrainSlotAux 154 = some 19 := rfl
theorem wlDrainSlotAux_drain       : wlDrainSlotAux 158 = some 18 := rfl

/-- Stage-rank pins (rfl; region boundaries + representative interior). -/
theorem wlCellStageAux_B_compute   : wlCellStageAux 117 = some 0 := rfl
theorem wlCellStageAux_B_fin_c     : wlCellStageAux 120 = some 1 := rfl
theorem wlCellStageAux_B_e10       : wlCellStageAux 129 = some 10 := rfl
theorem wlCellStageAux_rmat_branch : wlCellStageAux 132 = some 0 := rfl
theorem wlCellStageAux_rmat_pf_a   : wlCellStageAux 133 = some 1 := rfl
theorem wlCellStageAux_rmat_pt_b   : wlCellStageAux 136 = some 2 := rfl
theorem wlCellStageAux_r_compute   : wlCellStageAux 137 = some 0 := rfl
theorem wlCellStageAux_r_fin       : wlCellStageAux 140 = some 1 := rfl
theorem wlCellStageAux_r_e10       : wlCellStageAux 154 = some 15 := rfl
theorem wlCellStageAux_drain       : wlCellStageAux 158 = some 16 := rfl
theorem wlCellStageAux_base_tt_off : wlCellStageAux 156 = none := rfl
theorem wlCellStageAux_rdriver_off : wlCellStageAux 155 = none := rfl

#print axioms wlCellStageAux
#print axioms wlDrainSlotAux
#print axioms wlActiveDrainRemainder

-- ================= Cell-cycle step-facts — descent building blocks (inc 3) =================
-- Per-label transition facts on walkPhaseTM.step for the L cell cycle, mirroring the driver
-- lemmas' rfl style (§5.1: "cellWork descent lemmas are per-label transition facts on
-- walkPhaseTM.step"). First pattern-setter: E4(52)->E5(53), a single push + goto (no pop, no
-- branch) — the simplest within-cell transition. Grounded by delta code WalkPhase.lean:579-582.

/-- **E4 -> E5** (label 52): push the lenPref terminator `true` onto O@18, advance to E5(53).
    Registers untouched (no pop); post-stack = O@18 consed with `true`. -/
theorem wl_e4_step (v : CCReg) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (52 : Fin 168), v, S⟩ =
    some ⟨some (53 : Fin 168), v, Function.update S (18 : Fin 27) (true :: S (18 : Fin 27))⟩ := by
  rfl

#print axioms wl_e4_step


/-- **E9 -> E10** (label 57): push the head lenPref terminator `true` onto O@18, advance to
    E10(58). Identical single-push shape to E4; second label confirming the cell-cycle step-fact
    pattern. Grounded by delta code WalkPhase.lean:610-613. -/
theorem wl_e9_step (v : CCReg) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (57 : Fin 168), v, S⟩ =
    some ⟨some (58 : Fin 168), v, Function.update S (18 : Fin 27) (true :: S (18 : Fin 27))⟩ := by
  rfl

#print axioms wl_e9_step


-- ============ Cell-cycle step-facts — multi-push tag emissions (inc 3, cont.) ============
-- E1/E2/E6/E7 push THREE constants onto the same slot O@18 before advancing. Unlike the single-push
-- E4/E9 (bare rfl), these reduce via stepAux to a NESTED Function.update chain (Mathlib
-- StackTuringMachine.lean:157-169: `push k f q, v, S => stepAux q v (update S k (f v :: S k))`),
-- which collapses to one update only propositionally. wl_update3_same_slot performs the collapse
-- once; each emission rides it via Eq.trans (rfl) (congrArg … helper), mirroring wl_step2's idiom.
-- Tag order: the innermost push lands at the head, so outer→inner values v0,v1,v2 give
-- O@18 = v2 :: v1 :: v0 :: S 18. Grounded by delta code WalkPhase.lean:560-565 (E1), 566-571 (E2),
-- 591-596 (E6), 597-602 (E7); reduction semantics verified in a scratch probe before promotion.

/-- Collapse three same-slot `Function.update`s to the last write: the two intermediate values are
    overwritten. General slot `k`, so it serves every E-chain tag emission (all push to O@18). -/
theorem wl_update3_same_slot {k : Fin 27} (S : Fin 27 → List Bool) (a b c : List Bool) :
    Function.update (Function.update (Function.update S k a) k b) k c =
      Function.update S k c := by
  funext i
  by_cases h : i = k
  · rw [h]; simp [Function.update]
  · simp [Function.update, h]

/-- **E1 -> E2** (label 49): cell-and tag `[f,t,f]` onto O@18 (outer=false, mid=true, inner=false),
    advance to E2(50). Post-stack O@18 = `false :: true :: false :: S 18`. -/
theorem wl_e1_step (v : CCReg) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (49 : Fin 168), v, S⟩ =
    some ⟨some (50 : Fin 168), v,
      Function.update S (18 : Fin 27) (false :: true :: false :: S (18 : Fin 27))⟩ := by
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (49 : Fin 168), v, S⟩ =
      some ⟨some (50 : Fin 168), v,
        Function.update
          (Function.update
            (Function.update S (18 : Fin 27) (false :: S (18 : Fin 27)))
            (18 : Fin 27) (true :: false :: S (18 : Fin 27)))
          (18 : Fin 27) (false :: true :: false :: S (18 : Fin 27))⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (50 : Fin 168), v, stk⟩ : walkPhaseTM.Cfg))
      (wl_update3_same_slot S (false :: S (18 : Fin 27))
        (true :: false :: S (18 : Fin 27)) (false :: true :: false :: S (18 : Fin 27))))

/-- **E2 -> E3** (label 50): sym var tag `[f,f,f]` onto O@18, advance to E3(51). Post-stack
    O@18 = `false :: false :: false :: S 18`. -/
theorem wl_e2_step (v : CCReg) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (50 : Fin 168), v, S⟩ =
    some ⟨some (51 : Fin 168), v,
      Function.update S (18 : Fin 27) (false :: false :: false :: S (18 : Fin 27))⟩ := by
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (50 : Fin 168), v, S⟩ =
      some ⟨some (51 : Fin 168), v,
        Function.update
          (Function.update
            (Function.update S (18 : Fin 27) (false :: S (18 : Fin 27)))
            (18 : Fin 27) (false :: false :: S (18 : Fin 27)))
          (18 : Fin 27) (false :: false :: false :: S (18 : Fin 27))⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (51 : Fin 168), v, stk⟩ : walkPhaseTM.Cfg))
      (wl_update3_same_slot S (false :: S (18 : Fin 27))
        (false :: false :: S (18 : Fin 27)) (false :: false :: false :: S (18 : Fin 27))))

/-- **E6 -> E7** (label 54): not tag `[f,f,t]` onto O@18 (outer=false, mid=false, inner=true),
    advance to E7(55). Post-stack O@18 = `true :: false :: false :: S 18`. -/
theorem wl_e6_step (v : CCReg) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (54 : Fin 168), v, S⟩ =
    some ⟨some (55 : Fin 168), v,
      Function.update S (18 : Fin 27) (true :: false :: false :: S (18 : Fin 27))⟩ := by
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (54 : Fin 168), v, S⟩ =
      some ⟨some (55 : Fin 168), v,
        Function.update
          (Function.update
            (Function.update S (18 : Fin 27) (false :: S (18 : Fin 27)))
            (18 : Fin 27) (false :: false :: S (18 : Fin 27)))
          (18 : Fin 27) (true :: false :: false :: S (18 : Fin 27))⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (55 : Fin 168), v, stk⟩ : walkPhaseTM.Cfg))
      (wl_update3_same_slot S (false :: S (18 : Fin 27))
        (false :: false :: S (18 : Fin 27)) (true :: false :: false :: S (18 : Fin 27))))

/-- **E7 -> E8** (label 55): head var tag `[f,f,f]` onto O@18, advance to E8(56). Post-stack
    O@18 = `false :: false :: false :: S 18`. -/
theorem wl_e7_step (v : CCReg) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (55 : Fin 168), v, S⟩ =
    some ⟨some (56 : Fin 168), v,
      Function.update S (18 : Fin 27) (false :: false :: false :: S (18 : Fin 27))⟩ := by
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (55 : Fin 168), v, S⟩ =
      some ⟨some (56 : Fin 168), v,
        Function.update
          (Function.update
            (Function.update S (18 : Fin 27) (false :: S (18 : Fin 27)))
            (18 : Fin 27) (false :: false :: S (18 : Fin 27)))
          (18 : Fin 27) (false :: false :: false :: S (18 : Fin 27))⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (56 : Fin 168), v, stk⟩ : walkPhaseTM.Cfg))
      (wl_update3_same_slot S (false :: S (18 : Fin 27))
        (false :: false :: S (18 : Fin 27)) (false :: false :: false :: S (18 : Fin 27))))

#print axioms wl_update3_same_slot
#print axioms wl_e1_step
#print axioms wl_e2_step
#print axioms wl_e6_step
#print axioms wl_e7_step

-- ============ Cell-cycle step-facts — E-chain drain loops (inc 3, cont.) ============
-- E3/E5/E8/E10 drain a computed stack into the output O@18 until exhausted, then advance.
-- Two sub-idioms, both riding the driver-lemma pattern (pop + branch on reg.1 some/none):
--   * constant-false push: E3 (lenS@23), E8 (lenH@22) — push `false` each iteration.
--   * popped-value push:   E5 (SumS@20), E10 (head@19) — push the popped head `b` each iter.
-- Each drain is pinned by a two-slot stack-shape helper (source slot + O@18), mirroring wlBDrvStk;
-- the some-case collapses the pop+push update chain via funext, the none-case (exhaustion) leaves
-- the stack unchanged and advances the label. Exhaustion targets: E3→E4(52), E5→E6(54),
-- E8→E9(57), E10→DRIVER(59). Reduction semantics per Mathlib StackTuringMachine.lean:157-169.
-- Idiom validated in a scratch probe before promotion.

def wlE3Stk (lenS o : List Bool) (S : Fin 27 → List Bool) : Fin 27 → List Bool :=
  fun k => if k = (23 : Fin 27) then lenS else if k = (18 : Fin 27) then o else S k
def wlE5Stk (sumS o : List Bool) (S : Fin 27 → List Bool) : Fin 27 → List Bool :=
  fun k => if k = (20 : Fin 27) then sumS else if k = (18 : Fin 27) then o else S k
def wlE8Stk (lenH o : List Bool) (S : Fin 27 → List Bool) : Fin 27 → List Bool :=
  fun k => if k = (22 : Fin 27) then lenH else if k = (18 : Fin 27) then o else S k
def wlE10Stk (head o : List Bool) (S : Fin 27 → List Bool) : Fin 27 → List Bool :=
  fun k => if k = (19 : Fin 27) then head else if k = (18 : Fin 27) then o else S k

-- ============ E3 (label 51): lenS falses → O; exhaustion → E4(52) ============
/-- **E3 drain (some).** label 51, lenS@23 = `b :: rest`: pop `b` → reg.1, push constant `false` → O@18, self-loop 51. δ WalkPhase.lean:572-578. -/
theorem wl_e3_some (v : CCReg) (b : Bool) (rest o : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (51 : Fin 168), v, wlE3Stk (b :: rest) o S⟩ =
    some ⟨some (51 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      wlE3Stk rest (false :: o) S⟩ := by
  have hpt : ∀ k, Function.update
      (Function.update (wlE3Stk (b :: rest) o S) (23 : Fin 27) rest)
      (18 : Fin 27) (false :: o) k = wlE3Stk rest (false :: o) S k := by
    intro k
    by_cases h23 : k = (23 : Fin 27)
    · subst h23; simp [wlE3Stk, Function.update]
    · by_cases h18 : k = (18 : Fin 27)
      · subst h18; simp [wlE3Stk, Function.update]
      · simp [wlE3Stk, Function.update, h23, h18]
  have hfg : Function.update
      (Function.update (wlE3Stk (b :: rest) o S) (23 : Fin 27) rest)
      (18 : Fin 27) (false :: o) = wlE3Stk rest (false :: o) S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (51 : Fin 168), v, wlE3Stk (b :: rest) o S⟩ =
      some ⟨some (51 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (wlE3Stk (b :: rest) o S) (23 : Fin 27) rest)
          (18 : Fin 27) (false :: o)⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (51 : Fin 168),
          (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

/-- **E3 drain (none).** label 51, lenS@23 empty: exhaust → E4(52), reg.1 := none, stack unchanged. δ WalkPhase.lean:572-578. -/
theorem wl_e3_none (v : CCReg) (o : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (51 : Fin 168), v, wlE3Stk [] o S⟩ =
    some ⟨some (52 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      wlE3Stk [] o S⟩ := by
  have hpt : ∀ k, Function.update (wlE3Stk [] o S) (23 : Fin 27) [] k = wlE3Stk [] o S k := by
    intro k
    by_cases hk : k = (23 : Fin 27)
    · subst hk; simp [wlE3Stk, Function.update]
    · simp [wlE3Stk, Function.update, hk]
  have hfg : Function.update (wlE3Stk [] o S) (23 : Fin 27) [] = wlE3Stk [] o S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (51 : Fin 168), v, wlE3Stk [] o S⟩ =
      some ⟨some (52 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update (wlE3Stk [] o S) (23 : Fin 27) []⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (52 : Fin 168),
          (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

-- ============ E5 (label 53): sym digits → O (popped value); exhaustion → E6(54) ============
/-- **E5 drain (some).** label 53, SumS@20 = `b :: rest`: pop `b` → reg.1, push popped value `b` → O@18, self-loop 53. δ WalkPhase.lean:583-590. -/
theorem wl_e5_some (v : CCReg) (b : Bool) (rest o : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (53 : Fin 168), v, wlE5Stk (b :: rest) o S⟩ =
    some ⟨some (53 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      wlE5Stk rest (b :: o) S⟩ := by
  have hpt : ∀ k, Function.update
      (Function.update (wlE5Stk (b :: rest) o S) (20 : Fin 27) rest)
      (18 : Fin 27) (b :: o) k = wlE5Stk rest (b :: o) S k := by
    intro k
    by_cases h20 : k = (20 : Fin 27)
    · subst h20; simp [wlE5Stk, Function.update]
    · by_cases h18 : k = (18 : Fin 27)
      · subst h18; simp [wlE5Stk, Function.update]
      · simp [wlE5Stk, Function.update, h20, h18]
  have hfg : Function.update
      (Function.update (wlE5Stk (b :: rest) o S) (20 : Fin 27) rest)
      (18 : Fin 27) (b :: o) = wlE5Stk rest (b :: o) S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (53 : Fin 168), v, wlE5Stk (b :: rest) o S⟩ =
      some ⟨some (53 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (wlE5Stk (b :: rest) o S) (20 : Fin 27) rest)
          (18 : Fin 27) (b :: o)⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (53 : Fin 168),
          (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

/-- **E5 drain (none).** label 53, SumS@20 empty: exhaust → E6(54), reg.1 := none, stack unchanged. δ WalkPhase.lean:583-590. -/
theorem wl_e5_none (v : CCReg) (o : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (53 : Fin 168), v, wlE5Stk [] o S⟩ =
    some ⟨some (54 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      wlE5Stk [] o S⟩ := by
  have hpt : ∀ k, Function.update (wlE5Stk [] o S) (20 : Fin 27) [] k = wlE5Stk [] o S k := by
    intro k
    by_cases hk : k = (20 : Fin 27)
    · subst hk; simp [wlE5Stk, Function.update]
    · simp [wlE5Stk, Function.update, hk]
  have hfg : Function.update (wlE5Stk [] o S) (20 : Fin 27) [] = wlE5Stk [] o S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (53 : Fin 168), v, wlE5Stk [] o S⟩ =
      some ⟨some (54 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update (wlE5Stk [] o S) (20 : Fin 27) []⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (54 : Fin 168),
          (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

-- ============ E8 (label 56): lenH falses → O; exhaustion → E9(57) ============
/-- **E8 drain (some).** label 56, lenH@22 = `b :: rest`: pop `b` → reg.1, push constant `false` → O@18, self-loop 56. δ WalkPhase.lean:603-609. -/
theorem wl_e8_some (v : CCReg) (b : Bool) (rest o : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (56 : Fin 168), v, wlE8Stk (b :: rest) o S⟩ =
    some ⟨some (56 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      wlE8Stk rest (false :: o) S⟩ := by
  have hpt : ∀ k, Function.update
      (Function.update (wlE8Stk (b :: rest) o S) (22 : Fin 27) rest)
      (18 : Fin 27) (false :: o) k = wlE8Stk rest (false :: o) S k := by
    intro k
    by_cases h22 : k = (22 : Fin 27)
    · subst h22; simp [wlE8Stk, Function.update]
    · by_cases h18 : k = (18 : Fin 27)
      · subst h18; simp [wlE8Stk, Function.update]
      · simp [wlE8Stk, Function.update, h22, h18]
  have hfg : Function.update
      (Function.update (wlE8Stk (b :: rest) o S) (22 : Fin 27) rest)
      (18 : Fin 27) (false :: o) = wlE8Stk rest (false :: o) S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (56 : Fin 168), v, wlE8Stk (b :: rest) o S⟩ =
      some ⟨some (56 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (wlE8Stk (b :: rest) o S) (22 : Fin 27) rest)
          (18 : Fin 27) (false :: o)⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (56 : Fin 168),
          (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

/-- **E8 drain (none).** label 56, lenH@22 empty: exhaust → E9(57), reg.1 := none, stack unchanged. δ WalkPhase.lean:603-609. -/
theorem wl_e8_none (v : CCReg) (o : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (56 : Fin 168), v, wlE8Stk [] o S⟩ =
    some ⟨some (57 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      wlE8Stk [] o S⟩ := by
  have hpt : ∀ k, Function.update (wlE8Stk [] o S) (22 : Fin 27) [] k = wlE8Stk [] o S k := by
    intro k
    by_cases hk : k = (22 : Fin 27)
    · subst hk; simp [wlE8Stk, Function.update]
    · simp [wlE8Stk, Function.update, hk]
  have hfg : Function.update (wlE8Stk [] o S) (22 : Fin 27) [] = wlE8Stk [] o S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (56 : Fin 168), v, wlE8Stk [] o S⟩ =
      some ⟨some (57 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update (wlE8Stk [] o S) (22 : Fin 27) []⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (57 : Fin 168),
          (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

-- ============ E10 (label 58): head digits → O (popped value); exhaustion → DRIVER(59) ============
/-- **E10 drain (some).** label 58, head@19 = `b :: rest`: pop `b` → reg.1, push popped value `b` → O@18, self-loop 58. δ WalkPhase.lean:614-621. -/
theorem wl_e10_some (v : CCReg) (b : Bool) (rest o : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (58 : Fin 168), v, wlE10Stk (b :: rest) o S⟩ =
    some ⟨some (58 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      wlE10Stk rest (b :: o) S⟩ := by
  have hpt : ∀ k, Function.update
      (Function.update (wlE10Stk (b :: rest) o S) (19 : Fin 27) rest)
      (18 : Fin 27) (b :: o) k = wlE10Stk rest (b :: o) S k := by
    intro k
    by_cases h19 : k = (19 : Fin 27)
    · subst h19; simp [wlE10Stk, Function.update]
    · by_cases h18 : k = (18 : Fin 27)
      · subst h18; simp [wlE10Stk, Function.update]
      · simp [wlE10Stk, Function.update, h19, h18]
  have hfg : Function.update
      (Function.update (wlE10Stk (b :: rest) o S) (19 : Fin 27) rest)
      (18 : Fin 27) (b :: o) = wlE10Stk rest (b :: o) S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (58 : Fin 168), v, wlE10Stk (b :: rest) o S⟩ =
      some ⟨some (58 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (wlE10Stk (b :: rest) o S) (19 : Fin 27) rest)
          (18 : Fin 27) (b :: o)⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (58 : Fin 168),
          (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

/-- **E10 drain (none).** label 58, head@19 empty: exhaust → DRIVER(59), reg.1 := none, stack unchanged. δ WalkPhase.lean:614-621. -/
theorem wl_e10_none (v : CCReg) (o : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (58 : Fin 168), v, wlE10Stk [] o S⟩ =
    some ⟨some (59 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      wlE10Stk [] o S⟩ := by
  have hpt : ∀ k, Function.update (wlE10Stk [] o S) (19 : Fin 27) [] k = wlE10Stk [] o S k := by
    intro k
    by_cases hk : k = (19 : Fin 27)
    · subst hk; simp [wlE10Stk, Function.update]
    · simp [wlE10Stk, Function.update, hk]
  have hfg : Function.update (wlE10Stk [] o S) (19 : Fin 27) [] = wlE10Stk [] o S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (58 : Fin 168), v, wlE10Stk [] o S⟩ =
      some ⟨some (59 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update (wlE10Stk [] o S) (19 : Fin 27) []⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (59 : Fin 168),
          (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

#print axioms wl_e3_some
#print axioms wl_e3_none
#print axioms wl_e5_some
#print axioms wl_e5_none
#print axioms wl_e8_some
#print axioms wl_e8_none
#print axioms wl_e10_some
#print axioms wl_e10_none

-- ============ Cell-cycle step-facts — between-cell restore/newctr drains (inc 3, cont.) ============
-- RESTORE_C/RESTORE_S/NEWCTR refill the wlDepletionL stacks (CONST@16 / STR@14 / Ctr@17) from
-- the per-cell save stacks (Rc@24 / Rs@25 / SumC@21) between cells. Same popped-value drain idiom
-- as E5/E10 (pop source, branch some/none on reg.1, push popped value to destination, self-loop);
-- exhaustion advances: RESTORE_C→RESTORE_S(47), RESTORE_S→NEWCTR(48). NEWCTR's exhaustion also runs
-- a register-only `load` resetting the carry bits (the cell-entry discipline preventing stale carries
-- from poisoning the next cell's sums — δ WalkPhase.lean:544-552), then advances to E1(49).
-- Two-slot stack-shape helpers (wlRCStk/wlRSStk/wlNCStk) pin source + destination, mirroring wlE5Stk.
-- `load a q, v, S => stepAux q (a v) S` per Mathlib StackTuringMachine.lean:161. Validated in scratch.

def wlRCStk (rc o : List Bool) (S : Fin 27 → List Bool) : Fin 27 → List Bool :=
  fun k => if k = (24 : Fin 27) then rc else if k = (16 : Fin 27) then o else S k
def wlRSStk (rs o : List Bool) (S : Fin 27 → List Bool) : Fin 27 → List Bool :=
  fun k => if k = (25 : Fin 27) then rs else if k = (14 : Fin 27) then o else S k
def wlNCStk (sumc o : List Bool) (S : Fin 27 → List Bool) : Fin 27 → List Bool :=
  fun k => if k = (21 : Fin 27) then sumc else if k = (17 : Fin 27) then o else S k

-- ============ RESTORE_C (label 46): drain Rc@24 → CONST@16; exhaustion → RESTORE_S(47) ============
/-- **RESTORE_C (some).** label 46, Rc@24 = `b :: rest`: pop `b` → reg.1, push `b` → CONST@16, self-loop 46. δ WalkPhase.lean:527-534. -/
theorem wl_restore_c_some (v : CCReg) (b : Bool) (rest o : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (46 : Fin 168), v, wlRCStk (b :: rest) o S⟩ =
    some ⟨some (46 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      wlRCStk rest (b :: o) S⟩ := by
  have hpt : ∀ k, Function.update
      (Function.update (wlRCStk (b :: rest) o S) (24 : Fin 27) rest)
      (16 : Fin 27) (b :: o) k = wlRCStk rest (b :: o) S k := by
    intro k
    by_cases h24 : k = (24 : Fin 27)
    · subst h24; simp [wlRCStk, Function.update]
    · by_cases h16 : k = (16 : Fin 27)
      · subst h16; simp [wlRCStk, Function.update]
      · simp [wlRCStk, Function.update, h24, h16]
  have hfg : Function.update
      (Function.update (wlRCStk (b :: rest) o S) (24 : Fin 27) rest)
      (16 : Fin 27) (b :: o) = wlRCStk rest (b :: o) S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (46 : Fin 168), v, wlRCStk (b :: rest) o S⟩ =
      some ⟨some (46 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (wlRCStk (b :: rest) o S) (24 : Fin 27) rest)
          (16 : Fin 27) (b :: o)⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (46 : Fin 168),
          (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

/-- **RESTORE_C (none).** label 46, Rc@24 empty: exhaust → RESTORE_S(47), reg.1 := none, stack unchanged. δ WalkPhase.lean:527-534. -/
theorem wl_restore_c_none (v : CCReg) (o : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (46 : Fin 168), v, wlRCStk [] o S⟩ =
    some ⟨some (47 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      wlRCStk [] o S⟩ := by
  have hpt : ∀ k, Function.update (wlRCStk [] o S) (24 : Fin 27) [] k = wlRCStk [] o S k := by
    intro k
    by_cases hk : k = (24 : Fin 27)
    · subst hk; simp [wlRCStk, Function.update]
    · simp [wlRCStk, Function.update, hk]
  have hfg : Function.update (wlRCStk [] o S) (24 : Fin 27) [] = wlRCStk [] o S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (46 : Fin 168), v, wlRCStk [] o S⟩ =
      some ⟨some (47 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update (wlRCStk [] o S) (24 : Fin 27) []⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (47 : Fin 168),
          (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

-- ============ RESTORE_S (label 47): drain Rs@25 → STR@14; exhaustion → NEWCTR(48) ============
/-- **RESTORE_S (some).** label 47, Rs@25 = `b :: rest`: pop `b` → reg.1, push `b` → STR@14, self-loop 47. δ WalkPhase.lean:535-542. -/
theorem wl_restore_s_some (v : CCReg) (b : Bool) (rest o : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (47 : Fin 168), v, wlRSStk (b :: rest) o S⟩ =
    some ⟨some (47 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      wlRSStk rest (b :: o) S⟩ := by
  have hpt : ∀ k, Function.update
      (Function.update (wlRSStk (b :: rest) o S) (25 : Fin 27) rest)
      (14 : Fin 27) (b :: o) k = wlRSStk rest (b :: o) S k := by
    intro k
    by_cases h25 : k = (25 : Fin 27)
    · subst h25; simp [wlRSStk, Function.update]
    · by_cases h14 : k = (14 : Fin 27)
      · subst h14; simp [wlRSStk, Function.update]
      · simp [wlRSStk, Function.update, h25, h14]
  have hfg : Function.update
      (Function.update (wlRSStk (b :: rest) o S) (25 : Fin 27) rest)
      (14 : Fin 27) (b :: o) = wlRSStk rest (b :: o) S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (47 : Fin 168), v, wlRSStk (b :: rest) o S⟩ =
      some ⟨some (47 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (wlRSStk (b :: rest) o S) (25 : Fin 27) rest)
          (14 : Fin 27) (b :: o)⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (47 : Fin 168),
          (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

/-- **RESTORE_S (none).** label 47, Rs@25 empty: exhaust → NEWCTR(48), reg.1 := none, stack unchanged. δ WalkPhase.lean:535-542. -/
theorem wl_restore_s_none (v : CCReg) (o : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (47 : Fin 168), v, wlRSStk [] o S⟩ =
    some ⟨some (48 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      wlRSStk [] o S⟩ := by
  have hpt : ∀ k, Function.update (wlRSStk [] o S) (25 : Fin 27) [] k = wlRSStk [] o S k := by
    intro k
    by_cases hk : k = (25 : Fin 27)
    · subst hk; simp [wlRSStk, Function.update]
    · simp [wlRSStk, Function.update, hk]
  have hfg : Function.update (wlRSStk [] o S) (25 : Fin 27) [] = wlRSStk [] o S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (47 : Fin 168), v, wlRSStk [] o S⟩ =
      some ⟨some (48 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update (wlRSStk [] o S) (25 : Fin 27) []⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (48 : Fin 168),
          (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

-- ============ NEWCTR (label 48): drain SumC@21 → Ctr@17; exhaustion → reset carries → E1(49) ============
/-- **NEWCTR (some).** label 48, SumC@21 = `b :: rest`: pop `b` → reg.1, push `b` → Ctr@17, self-loop 48. δ WalkPhase.lean:543-559. -/
theorem wl_newctr_some (v : CCReg) (b : Bool) (rest o : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (48 : Fin 168), v, wlNCStk (b :: rest) o S⟩ =
    some ⟨some (48 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      wlNCStk rest (b :: o) S⟩ := by
  have hpt : ∀ k, Function.update
      (Function.update (wlNCStk (b :: rest) o S) (21 : Fin 27) rest)
      (17 : Fin 27) (b :: o) k = wlNCStk rest (b :: o) S k := by
    intro k
    by_cases h21 : k = (21 : Fin 27)
    · subst h21; simp [wlNCStk, Function.update]
    · by_cases h17 : k = (17 : Fin 27)
      · subst h17; simp [wlNCStk, Function.update]
      · simp [wlNCStk, Function.update, h21, h17]
  have hfg : Function.update
      (Function.update (wlNCStk (b :: rest) o S) (21 : Fin 27) rest)
      (17 : Fin 27) (b :: o) = wlNCStk rest (b :: o) S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (48 : Fin 168), v, wlNCStk (b :: rest) o S⟩ =
      some ⟨some (48 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (wlNCStk (b :: rest) o S) (21 : Fin 27) rest)
          (17 : Fin 27) (b :: o)⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (48 : Fin 168),
          (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

/-- **NEWCTR (none).** label 48, SumC@21 empty: reset carries (`load`) → E1(49), reg = (none,·,·,false,false), stack unchanged. δ WalkPhase.lean:543-559. -/
theorem wl_newctr_none (v : CCReg) (o : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (48 : Fin 168), v, wlNCStk [] o S⟩ =
    some ⟨some (49 : Fin 168), (none, v.2.1, v.2.2.1, false, false),
      wlNCStk [] o S⟩ := by
  have hpt : ∀ k, Function.update (wlNCStk [] o S) (21 : Fin 27) [] k = wlNCStk [] o S k := by
    intro k
    by_cases hk : k = (21 : Fin 27)
    · subst hk; simp [wlNCStk, Function.update]
    · simp [wlNCStk, Function.update, hk]
  have hfg : Function.update (wlNCStk [] o S) (21 : Fin 27) [] = wlNCStk [] o S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (48 : Fin 168), v, wlNCStk [] o S⟩ =
      some ⟨some (49 : Fin 168), (none, v.2.1, v.2.2.1, false, false),
        Function.update (wlNCStk [] o S) (21 : Fin 27) []⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (49 : Fin 168),
          (none, v.2.1, v.2.2.1, false, false), stk⟩ : walkPhaseTM.Cfg)) hfg)

#print axioms wl_restore_c_some
#print axioms wl_restore_c_none
#print axioms wl_restore_s_some
#print axioms wl_restore_s_none
#print axioms wl_newctr_some
#print axioms wl_newctr_none

-- ============ Cell-cycle step-facts — compute loop (inc 3, cont.) ============
-- FUSED(41) is the wlDepletionL depletion step: three nested pops thread Ctr@17 / CONST@16 /
-- STR@14 into reg slots A/B/C of CCReg (Option×Option×Option×Bool×Bool), then branch on allNone.
-- This first fact grounds the termination base case (all three operand stacks empty → FIN(44));
-- the some-case descent step (→ RETAIN(42), depletion decreases) follows next. δ WalkPhase.lean:483-490.
/-- FUSED stack shape: pins the three wlDepletionL operand stacks Ctr@17 / CONST@16 / STR@14,
    rest abstract. Reusable for the RETAIN case later. -/
def wlFusedStk (a b c : List Bool) (S : Fin 27 → List Bool) : Fin 27 → List Bool :=
  fun k => if k = (17 : Fin 27) then a else if k = (16 : Fin 27) then b else if k = (14 : Fin 27) then c else S k

/-- **FUSED all-none (termination base case).** From label 41 with all three operand stacks
    Ctr@17 / CONST@16 / STR@14 empty, the three pops return none, `allNone` holds, and the step
    advances to FIN(44). Register slots A/B/C := none; carries (D/E) and the stack are unchanged. -/
theorem wl_fused_allnone (v : CCReg) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (41 : Fin 168), v, wlFusedStk [] [] [] S⟩ =
    some ⟨some (44 : Fin 168), (none, none, none, v.2.2.2.1, v.2.2.2.2),
      wlFusedStk [] [] [] S⟩ := by
  have hpt : ∀ k, Function.update
      (Function.update (Function.update (wlFusedStk [] [] [] S) (17 : Fin 27) [])
        (16 : Fin 27) [])
      (14 : Fin 27) [] k = wlFusedStk [] [] [] S k := by
    intro k
    by_cases h17 : k = (17 : Fin 27)
    · subst h17; simp [wlFusedStk, Function.update]
    · by_cases h16 : k = (16 : Fin 27)
      · subst h16; simp [wlFusedStk, Function.update]
      · by_cases h14 : k = (14 : Fin 27)
        · subst h14; simp [wlFusedStk, Function.update]
        · simp [wlFusedStk, Function.update, h17, h16, h14]
  have hfg : Function.update
      (Function.update (Function.update (wlFusedStk [] [] [] S) (17 : Fin 27) [])
        (16 : Fin 27) [])
      (14 : Fin 27) [] = wlFusedStk [] [] [] S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (41 : Fin 168), v, wlFusedStk [] [] [] S⟩ =
      some ⟨some (44 : Fin 168), (none, none, none, v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (Function.update (wlFusedStk [] [] [] S) (17 : Fin 27) [])
            (16 : Fin 27) [])
          (14 : Fin 27) []⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (44 : Fin 168), (none, none, none, v.2.2.2.1, v.2.2.2.2), stk⟩ :
          walkPhaseTM.Cfg)) hfg)

#print axioms wl_fused_allnone

/-- **FUSED all-nonempty (main depletion step).** From label 41 with all three operand stacks
    Ctr@17 = x::a, CONST@16 = y::b, STR@14 = z::c non-empty, the three pops return some x / some y /
    some z into reg slots A/B/C, `allNone` is false, and the step advances to RETAIN(42). Each operand
    stack shrinks by one head (a / b / c); carries (D/E) and the rest of the stack are unchanged. -/
theorem wl_fused_some (v : CCReg) (x y z : Bool) (a b c : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (41 : Fin 168), v, wlFusedStk (x::a) (y::b) (z::c) S⟩ =
    some ⟨some (42 : Fin 168), (some x, some y, some z, v.2.2.2.1, v.2.2.2.2),
      wlFusedStk a b c S⟩ := by
  have hpt : ∀ k, Function.update
      (Function.update (Function.update (wlFusedStk (x::a) (y::b) (z::c) S) (17 : Fin 27) a)
        (16 : Fin 27) b)
      (14 : Fin 27) c k = wlFusedStk a b c S k := by
    intro k
    by_cases h17 : k = (17 : Fin 27)
    · subst h17; simp [wlFusedStk, Function.update]
    · by_cases h16 : k = (16 : Fin 27)
      · subst h16; simp [wlFusedStk, Function.update]
      · by_cases h14 : k = (14 : Fin 27)
        · subst h14; simp [wlFusedStk, Function.update]
        · simp [wlFusedStk, Function.update, h17, h16, h14]
  have hfg : Function.update
      (Function.update (Function.update (wlFusedStk (x::a) (y::b) (z::c) S) (17 : Fin 27) a)
        (16 : Fin 27) b)
      (14 : Fin 27) c = wlFusedStk a b c S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (41 : Fin 168), v, wlFusedStk (x::a) (y::b) (z::c) S⟩ =
      some ⟨some (42 : Fin 168), (some x, some y, some z, v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (Function.update (wlFusedStk (x::a) (y::b) (z::c) S) (17 : Fin 27) a)
            (16 : Fin 27) b)
          (14 : Fin 27) c⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (42 : Fin 168), (some x, some y, some z, v.2.2.2.1, v.2.2.2.2), stk⟩ :
          walkPhaseTM.Cfg)) hfg)

#print axioms wl_fused_some

-- ============ B.2 inc 4p — FUSED mirror-shape operand patterns (compute-loop crux, sub-inc A) ====
-- Completes the eight-pattern coverage of FUSED(41)'s operand emptiness across Ctr@17 /
-- CONST@16 / STR@14. Already landed: wl_fused_allnone (all-empty → FIN 44), wl_fused_some
-- (all-nonempty), and wl_fused_passthrough_ctr (Ctr-only passthrough). These five cover the
-- remaining operand patterns; each advances to RETAIN(42) with all three operand stacks tailed,
-- so wlDepletionL strictly drops — the U-7 witness (the reg components A/B/C are disposition,
-- never witnesses). Owner ruling 12-19: assumption-free ∀-coverage of every pattern (no
-- width-invariant hypothesis invoked), pure δ-code assembly mirroring wl_fused_some. Grounds the
-- compute-loop nested-depletion well-founded induction (inc 4p sub-inc C).

/-- **FUSED CONST-only** (CONST@16 nonempty, Ctr@17 / STR@14 empty): pop 16 returns `some y` into reg
    B, pops 17/14 return none, `allNone` false via its catch-all arm, step advances to RETAIN(42). -/
theorem wl_fused_const_only (v : CCReg) (y : Bool) (b : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (41 : Fin 168), v, wlFusedStk [] (y::b) [] S⟩ =
    some ⟨some (42 : Fin 168), (none, some y, none, v.2.2.2.1, v.2.2.2.2),
      wlFusedStk [] b [] S⟩ := by
  have hpt : ∀ k, Function.update
      (Function.update (Function.update (wlFusedStk [] (y::b) [] S) (17 : Fin 27) [])
        (16 : Fin 27) b)
      (14 : Fin 27) [] k = wlFusedStk [] b [] S k := by
    intro k
    by_cases h17 : k = (17 : Fin 27)
    · subst h17; simp [wlFusedStk, Function.update]
    · by_cases h16 : k = (16 : Fin 27)
      · subst h16; simp [wlFusedStk, Function.update]
      · by_cases h14 : k = (14 : Fin 27)
        · subst h14; simp [wlFusedStk, Function.update]
        · simp [wlFusedStk, Function.update, h17, h16, h14]
  have hfg : Function.update
      (Function.update (Function.update (wlFusedStk [] (y::b) [] S) (17 : Fin 27) [])
        (16 : Fin 27) b)
      (14 : Fin 27) [] = wlFusedStk [] b [] S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (41 : Fin 168), v, wlFusedStk [] (y::b) [] S⟩ =
      some ⟨some (42 : Fin 168), (none, some y, none, v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (Function.update (wlFusedStk [] (y::b) [] S) (17 : Fin 27) [])
            (16 : Fin 27) b)
          (14 : Fin 27) []⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (42 : Fin 168), (none, some y, none, v.2.2.2.1, v.2.2.2.2), stk⟩ :
          walkPhaseTM.Cfg)) hfg)

/-- **FUSED STR-only** (STR@14 nonempty, Ctr@17 / CONST@16 empty): pop 14 returns `some z` into reg
    C, pops 17/16 return none, step advances to RETAIN(42). -/
theorem wl_fused_str_only (v : CCReg) (z : Bool) (b : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (41 : Fin 168), v, wlFusedStk [] [] (z::b) S⟩ =
    some ⟨some (42 : Fin 168), (none, none, some z, v.2.2.2.1, v.2.2.2.2),
      wlFusedStk [] [] b S⟩ := by
  have hpt : ∀ k, Function.update
      (Function.update (Function.update (wlFusedStk [] [] (z::b) S) (17 : Fin 27) [])
        (16 : Fin 27) [])
      (14 : Fin 27) b k = wlFusedStk [] [] b S k := by
    intro k
    by_cases h17 : k = (17 : Fin 27)
    · subst h17; simp [wlFusedStk, Function.update]
    · by_cases h16 : k = (16 : Fin 27)
      · subst h16; simp [wlFusedStk, Function.update]
      · by_cases h14 : k = (14 : Fin 27)
        · subst h14; simp [wlFusedStk, Function.update]
        · simp [wlFusedStk, Function.update, h17, h16, h14]
  have hfg : Function.update
      (Function.update (Function.update (wlFusedStk [] [] (z::b) S) (17 : Fin 27) [])
        (16 : Fin 27) [])
      (14 : Fin 27) b = wlFusedStk [] [] b S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (41 : Fin 168), v, wlFusedStk [] [] (z::b) S⟩ =
      some ⟨some (42 : Fin 168), (none, none, some z, v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (Function.update (wlFusedStk [] [] (z::b) S) (17 : Fin 27) [])
            (16 : Fin 27) [])
          (14 : Fin 27) b⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (42 : Fin 168), (none, none, some z, v.2.2.2.1, v.2.2.2.2), stk⟩ :
          walkPhaseTM.Cfg)) hfg)

/-- **FUSED Ctr+CONST** (Ctr@17 / CONST@16 nonempty, STR@14 empty): pops 17/16 return some into reg
    A/B, pop 14 none, step advances to RETAIN(42). -/
theorem wl_fused_ctr_const (v : CCReg) (x y : Bool) (a b : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (41 : Fin 168), v, wlFusedStk (x::a) (y::b) [] S⟩ =
    some ⟨some (42 : Fin 168), (some x, some y, none, v.2.2.2.1, v.2.2.2.2),
      wlFusedStk a b [] S⟩ := by
  have hpt : ∀ k, Function.update
      (Function.update (Function.update (wlFusedStk (x::a) (y::b) [] S) (17 : Fin 27) a)
        (16 : Fin 27) b)
      (14 : Fin 27) [] k = wlFusedStk a b [] S k := by
    intro k
    by_cases h17 : k = (17 : Fin 27)
    · subst h17; simp [wlFusedStk, Function.update]
    · by_cases h16 : k = (16 : Fin 27)
      · subst h16; simp [wlFusedStk, Function.update]
      · by_cases h14 : k = (14 : Fin 27)
        · subst h14; simp [wlFusedStk, Function.update]
        · simp [wlFusedStk, Function.update, h17, h16, h14]
  have hfg : Function.update
      (Function.update (Function.update (wlFusedStk (x::a) (y::b) [] S) (17 : Fin 27) a)
        (16 : Fin 27) b)
      (14 : Fin 27) [] = wlFusedStk a b [] S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (41 : Fin 168), v, wlFusedStk (x::a) (y::b) [] S⟩ =
      some ⟨some (42 : Fin 168), (some x, some y, none, v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (Function.update (wlFusedStk (x::a) (y::b) [] S) (17 : Fin 27) a)
            (16 : Fin 27) b)
          (14 : Fin 27) []⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (42 : Fin 168), (some x, some y, none, v.2.2.2.1, v.2.2.2.2), stk⟩ :
          walkPhaseTM.Cfg)) hfg)

/-- **FUSED Ctr+STR** (Ctr@17 / STR@14 nonempty, CONST@16 empty): pops 17/14 return some into reg
    A/C, pop 16 none, step advances to RETAIN(42). -/
theorem wl_fused_ctr_str (v : CCReg) (x z : Bool) (a c : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (41 : Fin 168), v, wlFusedStk (x::a) [] (z::c) S⟩ =
    some ⟨some (42 : Fin 168), (some x, none, some z, v.2.2.2.1, v.2.2.2.2),
      wlFusedStk a [] c S⟩ := by
  have hpt : ∀ k, Function.update
      (Function.update (Function.update (wlFusedStk (x::a) [] (z::c) S) (17 : Fin 27) a)
        (16 : Fin 27) [])
      (14 : Fin 27) c k = wlFusedStk a [] c S k := by
    intro k
    by_cases h17 : k = (17 : Fin 27)
    · subst h17; simp [wlFusedStk, Function.update]
    · by_cases h16 : k = (16 : Fin 27)
      · subst h16; simp [wlFusedStk, Function.update]
      · by_cases h14 : k = (14 : Fin 27)
        · subst h14; simp [wlFusedStk, Function.update]
        · simp [wlFusedStk, Function.update, h17, h16, h14]
  have hfg : Function.update
      (Function.update (Function.update (wlFusedStk (x::a) [] (z::c) S) (17 : Fin 27) a)
        (16 : Fin 27) [])
      (14 : Fin 27) c = wlFusedStk a [] c S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (41 : Fin 168), v, wlFusedStk (x::a) [] (z::c) S⟩ =
      some ⟨some (42 : Fin 168), (some x, none, some z, v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (Function.update (wlFusedStk (x::a) [] (z::c) S) (17 : Fin 27) a)
            (16 : Fin 27) [])
          (14 : Fin 27) c⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (42 : Fin 168), (some x, none, some z, v.2.2.2.1, v.2.2.2.2), stk⟩ :
          walkPhaseTM.Cfg)) hfg)

/-- **FUSED CONST+STR** (CONST@16 / STR@14 nonempty, Ctr@17 empty): pops 16/14 return some into reg
    B/C, pop 17 none, step advances to RETAIN(42). -/
theorem wl_fused_const_str (v : CCReg) (y z : Bool) (b c : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (41 : Fin 168), v, wlFusedStk [] (y::b) (z::c) S⟩ =
    some ⟨some (42 : Fin 168), (none, some y, some z, v.2.2.2.1, v.2.2.2.2),
      wlFusedStk [] b c S⟩ := by
  have hpt : ∀ k, Function.update
      (Function.update (Function.update (wlFusedStk [] (y::b) (z::c) S) (17 : Fin 27) [])
        (16 : Fin 27) b)
      (14 : Fin 27) c k = wlFusedStk [] b c S k := by
    intro k
    by_cases h17 : k = (17 : Fin 27)
    · subst h17; simp [wlFusedStk, Function.update]
    · by_cases h16 : k = (16 : Fin 27)
      · subst h16; simp [wlFusedStk, Function.update]
      · by_cases h14 : k = (14 : Fin 27)
        · subst h14; simp [wlFusedStk, Function.update]
        · simp [wlFusedStk, Function.update, h17, h16, h14]
  have hfg : Function.update
      (Function.update (Function.update (wlFusedStk [] (y::b) (z::c) S) (17 : Fin 27) [])
        (16 : Fin 27) b)
      (14 : Fin 27) c = wlFusedStk [] b c S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (41 : Fin 168), v, wlFusedStk [] (y::b) (z::c) S⟩ =
      some ⟨some (42 : Fin 168), (none, some y, some z, v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (Function.update (wlFusedStk [] (y::b) (z::c) S) (17 : Fin 27) [])
            (16 : Fin 27) b)
          (14 : Fin 27) c⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (42 : Fin 168), (none, some y, some z, v.2.2.2.1, v.2.2.2.2), stk⟩ :
          walkPhaseTM.Cfg)) hfg)

#print axioms wl_fused_const_only
#print axioms wl_fused_str_only
#print axioms wl_fused_ctr_const
#print axioms wl_fused_ctr_str
#print axioms wl_fused_const_str

/-- COMPUTE stack shape: the three pushes SumS@20 / lenS@23 / SumC@21 layered over S, with the
    full-adder sum digits read from the register v. -/
def wlComputeStk (v : CCReg) (S : Fin 27 → List Bool) : Fin 27 → List Bool :=
  fun k => if k = (20 : Fin 27) then faSumO v.1 v.2.1 v.2.2.2.1 :: S 20
           else if k = (23 : Fin 27) then false :: S 23
           else if k = (21 : Fin 27) then faSumO v.1 v.2.2.1 v.2.2.2.2 :: S 21
           else S k

/-- **COMPUTE (label 43).** The arithmetic body of the compute loop: push the symmetric sum digit
    `faSumO` into SumS@20, a length marker `false` into lenS@23, the advance sum digit `faSumO` into
    SumC@21, then `load` the two carry-out bits `faCarryO` back into reg slots D/E (A/B/C pass
    through), and self-loop to FUSED(41). No branching — a single deterministic transition. -/
theorem wl_compute_step (v : CCReg) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (43 : Fin 168), v, S⟩ =
    some ⟨some (41 : Fin 168),
      (v.1, v.2.1, v.2.2.1, faCarryO v.1 v.2.1 v.2.2.2.1, faCarryO v.1 v.2.2.1 v.2.2.2.2),
      wlComputeStk v S⟩ := by
  have hpt : ∀ k, Function.update
      (Function.update
        (Function.update S (20 : Fin 27) (faSumO v.1 v.2.1 v.2.2.2.1 :: S 20))
        (23 : Fin 27) (false :: S 23))
      (21 : Fin 27) (faSumO v.1 v.2.2.1 v.2.2.2.2 :: S 21) k = wlComputeStk v S k := by
    intro k
    by_cases h20 : k = (20 : Fin 27)
    · subst h20; simp [wlComputeStk, Function.update]
    · by_cases h23 : k = (23 : Fin 27)
      · subst h23; simp [wlComputeStk, Function.update]
      · by_cases h21 : k = (21 : Fin 27)
        · subst h21; simp [wlComputeStk, Function.update]
        · simp [wlComputeStk, Function.update, h20, h23, h21]
  have hfg : Function.update
      (Function.update
        (Function.update S (20 : Fin 27) (faSumO v.1 v.2.1 v.2.2.2.1 :: S 20))
        (23 : Fin 27) (false :: S 23))
      (21 : Fin 27) (faSumO v.1 v.2.2.1 v.2.2.2.2 :: S 21) = wlComputeStk v S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (43 : Fin 168), v, S⟩ =
      some ⟨some (41 : Fin 168),
        (v.1, v.2.1, v.2.2.1, faCarryO v.1 v.2.1 v.2.2.2.1, faCarryO v.1 v.2.2.1 v.2.2.2.2),
        Function.update
          (Function.update
            (Function.update S (20 : Fin 27) (faSumO v.1 v.2.1 v.2.2.2.1 :: S 20))
            (23 : Fin 27) (false :: S 23))
          (21 : Fin 27) (faSumO v.1 v.2.2.1 v.2.2.2.2 :: S 21)⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (41 : Fin 168),
          (v.1, v.2.1, v.2.2.1, faCarryO v.1 v.2.1 v.2.2.2.1, faCarryO v.1 v.2.2.1 v.2.2.2.2), stk⟩ :
          walkPhaseTM.Cfg)) hfg)

#print axioms wl_compute_step

/-- RETAIN stack shape (lockstep path): the four pushes H@19 / lenH@22 / Rc@24 / Rs@25 layered over
    S, carrying the three FUSED operand values x (Ctr), y (CONST), z (STR). -/
def wlRetainStk (x y z : Bool) (S : Fin 27 → List Bool) : Fin 27 → List Bool :=
  fun k => if k = (19 : Fin 27) then x :: S 19
           else if k = (22 : Fin 27) then false :: S 22
           else if k = (24 : Fin 27) then y :: S 24
           else if k = (25 : Fin 27) then z :: S 25
           else S k

/-- **RETAIN lockstep (label 42, all operands present).** From label 42 with reg A/B/C = some x /
    some y / some z (the FUSED all-nonempty outcome), RETAIN saves the Ctr operand into H@19, a length
    marker `false` into lenH@22, and — since both reg.B and reg.C are `some` — the CONST operand into
    Rc@24 and the STR operand into Rs@25, then advances to COMPUTE(43). The register is unchanged (no
    load); both branches resolve down the `some` path. -/
theorem wl_retain_step (x y z c4 c5 : Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (42 : Fin 168), (some x, some y, some z, c4, c5), S⟩ =
    some ⟨some (43 : Fin 168), (some x, some y, some z, c4, c5), wlRetainStk x y z S⟩ := by
  have hpt : ∀ k, Function.update
      (Function.update
        (Function.update
          (Function.update S (19 : Fin 27) (x :: S 19))
          (22 : Fin 27) (false :: S 22))
        (24 : Fin 27) (y :: S 24))
      (25 : Fin 27) (z :: S 25) k = wlRetainStk x y z S k := by
    intro k
    by_cases h19 : k = (19 : Fin 27)
    · subst h19; simp [wlRetainStk, Function.update]
    · by_cases h22 : k = (22 : Fin 27)
      · subst h22; simp [wlRetainStk, Function.update]
      · by_cases h24 : k = (24 : Fin 27)
        · subst h24; simp [wlRetainStk, Function.update]
        · by_cases h25 : k = (25 : Fin 27)
          · subst h25; simp [wlRetainStk, Function.update]
          · simp [wlRetainStk, Function.update, h19, h22, h24, h25]
  have hfg : Function.update
      (Function.update
        (Function.update
          (Function.update S (19 : Fin 27) (x :: S 19))
          (22 : Fin 27) (false :: S 22))
        (24 : Fin 27) (y :: S 24))
      (25 : Fin 27) (z :: S 25) = wlRetainStk x y z S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (42 : Fin 168), (some x, some y, some z, c4, c5), S⟩ =
      some ⟨some (43 : Fin 168), (some x, some y, some z, c4, c5),
        Function.update
          (Function.update
            (Function.update
              (Function.update S (19 : Fin 27) (x :: S 19))
              (22 : Fin 27) (false :: S 22))
            (24 : Fin 27) (y :: S 24))
          (25 : Fin 27) (z :: S 25)⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (43 : Fin 168), (some x, some y, some z, c4, c5), stk⟩ :
          walkPhaseTM.Cfg)) hfg)

#print axioms wl_retain_step

/-- FIN stack shape (carry-out set): push a true digit into SumS@20 + a false marker into lenS@23. -/
def wlFinStk (S : Fin 27 → List Bool) : Fin 27 → List Bool :=
  fun k => if k = (20 : Fin 27) then true :: S 20
           else if k = (23 : Fin 27) then false :: S 23
           else S k

/-- **FIN carry-out set (label 44, D = true).** From label 44 with reg slot D = s.2.2.2.1 = true,
    FIN pushes a true sum digit into SumS@20 and a false length marker into lenS@23, then advances to
    FIN_C(45). Register unchanged (no load). -/
theorem wl_fin_true (A B C : Option Bool) (E : Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (44 : Fin 168), (A, B, C, true, E), S⟩ =
    some ⟨some (45 : Fin 168), (A, B, C, true, E), wlFinStk S⟩ := by
  have hpt : ∀ k, Function.update (Function.update S (20 : Fin 27) (true :: S 20))
      (23 : Fin 27) (false :: S 23) k = wlFinStk S k := by
    intro k
    by_cases h20 : k = (20 : Fin 27)
    · subst h20; simp [wlFinStk, Function.update]
    · by_cases h23 : k = (23 : Fin 27)
      · subst h23; simp [wlFinStk, Function.update]
      · simp [wlFinStk, Function.update, h20, h23]
  have hfg : Function.update (Function.update S (20 : Fin 27) (true :: S 20))
      (23 : Fin 27) (false :: S 23) = wlFinStk S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (44 : Fin 168), (A, B, C, true, E), S⟩ =
      some ⟨some (45 : Fin 168), (A, B, C, true, E),
        Function.update (Function.update S (20 : Fin 27) (true :: S 20))
          (23 : Fin 27) (false :: S 23)⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (45 : Fin 168), (A, B, C, true, E), stk⟩ : walkPhaseTM.Cfg)) hfg)

/-- **FIN carry-out clear (label 44, D = false).** With reg slot D = false the branch takes the
    goto path: no push, register and stack unchanged, advance to FIN_C(45). -/
theorem wl_fin_false (A B C : Option Bool) (E : Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (44 : Fin 168), (A, B, C, false, E), S⟩ =
    some ⟨some (45 : Fin 168), (A, B, C, false, E), S⟩ := by rfl

/-- **FIN_C carry-out set (label 45, E = true).** From label 45 with reg slot E = s.2.2.2.2 = true,
    FIN_C pushes a true digit into SumC@21, then advances to RESTORE_C(46). Register unchanged. -/
theorem wl_fin_c_true (A B C : Option Bool) (D : Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (45 : Fin 168), (A, B, C, D, true), S⟩ =
    some ⟨some (46 : Fin 168), (A, B, C, D, true),
      Function.update S (21 : Fin 27) (true :: S 21)⟩ := by rfl

/-- **FIN_C carry-out clear (label 45, E = false).** With reg slot E = false the branch takes the
    goto path: no push, register and stack unchanged, advance to RESTORE_C(46). -/
theorem wl_fin_c_false (A B C : Option Bool) (D : Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (45 : Fin 168), (A, B, C, D, false), S⟩ =
    some ⟨some (46 : Fin 168), (A, B, C, D, false), S⟩ := by rfl

#print axioms wl_fin_true
#print axioms wl_fin_false
#print axioms wl_fin_c_true
#print axioms wl_fin_c_false

/-- **SKELETON -> FUSED** (label 60): foldr skeleton and-tag `[f,t,f]` onto O@18 (outer=false,
    mid=true, inner=false), advance to FUSED(41). Post-stack O@18 = `false :: true :: false :: S 18`.
    Structurally identical to E1 (wl_e1_step) — same tag emission, different target label. -/
theorem wl_skeleton_step (v : CCReg) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (60 : Fin 168), v, S⟩ =
    some ⟨some (41 : Fin 168), v,
      Function.update S (18 : Fin 27) (false :: true :: false :: S (18 : Fin 27))⟩ := by
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (60 : Fin 168), v, S⟩ =
      some ⟨some (41 : Fin 168), v,
        Function.update
          (Function.update
            (Function.update S (18 : Fin 27) (false :: S (18 : Fin 27)))
            (18 : Fin 27) (true :: false :: S (18 : Fin 27)))
          (18 : Fin 27) (false :: true :: false :: S (18 : Fin 27))⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (41 : Fin 168), v, stk⟩ : walkPhaseTM.Cfg))
      (wl_update3_same_slot S (false :: S (18 : Fin 27))
        (true :: false :: S (18 : Fin 27)) (false :: true :: false :: S (18 : Fin 27))))

#print axioms wl_skeleton_step
-- ================= B.2 inc 3 — component 3: general nested-descent lemma (wlDepletionL decrease) =====
-- The compute-loop depletion measure wlDepletionL (§5.1 nested well-founded witness) strictly decreases
-- under FUSED's three-pop transformation whenever it is positive. Lockstep is NOT assumed and never was:
-- the decrease rides the universal Nat identity `L.tail.length = L.length - 1` over the three operand
-- stacks Ctr@17 / CONST@16 / STR@14, so every emptiness pattern — equal-width (CC1) or pass-through
-- (CC3-shaped, const/stride exhaust before the counter per the probe-cellcycle width invariant) — is
-- covered uniformly by one measure-level lemma. Machine grounding for a reachable pass-through
-- transition follows below.

/-- Universal Nat identity: tailing any list drops its length by exactly one. Truncated subtraction makes
    this hold for `[]` as well (`0 - 1 = 0` in ℕ), so no emptiness case split is needed downstream. -/
lemma wl_tail_len (L : List Bool) : L.tail.length = L.length - 1 := by
  cases L with
  | nil => simp
  | cons b r => simp

/-- Three-list depletion core: tailing three lists strictly decreases their total length exactly when the
    total was positive. The arithmetic heart of the nested descent — pure List/ℕ, no TM, no stuck branches. -/
lemma wl_three_tail_decrease (a b c : List Bool) (h : 0 < a.length + b.length + c.length) :
    a.tail.length + b.tail.length + c.tail.length < a.length + b.length + c.length := by
  simp only [wl_tail_len]
  omega

/-- **General nested-descent lemma (measure level).** Tailing the three compute-loop operand stacks
    Ctr@17 / CONST@16 / STR@14 strictly decreases `wlDepletionL` whenever it is positive. This is the
    pattern-agnostic well-founded witness for the compute loop: FUSED pops one head from each non-empty
    stack (δ WalkPhase.lean:483-490), so every emptiness pattern decreases the measure by the number of
    non-empty stacks (1, 2, or 3) and is bounded below by 0 — RETAIN/COMPUTE never touch these slots. -/
theorem wlDepletionL_tail_decrease (S : Fin 27 → List Bool)
    (h : 0 < wlDepletionL S) :
    wlDepletionL (Function.update
      (Function.update (Function.update S (14 : Fin 27) (S 14).tail)
        (16 : Fin 27) (S 16).tail)
      (17 : Fin 27) (S 17).tail) < wlDepletionL S := by
  -- reading the updated stack at 14/16/17 yields the tails
  have r14 : (Function.update (Function.update (Function.update S (14 : Fin 27) (S 14).tail)
      (16 : Fin 27) (S 16).tail) (17 : Fin 27) (S 17).tail) (14 : Fin 27) = (S (14 : Fin 27)).tail := by
    simp [Function.update]
  have r16 : (Function.update (Function.update (Function.update S (14 : Fin 27) (S 14).tail)
      (16 : Fin 27) (S 16).tail) (17 : Fin 27) (S 17).tail) (16 : Fin 27) = (S (16 : Fin 27)).tail := by
    simp [Function.update]
  have r17 : (Function.update (Function.update (Function.update S (14 : Fin 27) (S 14).tail)
      (16 : Fin 27) (S 16).tail) (17 : Fin 27) (S 17).tail) (17 : Fin 27) = (S (17 : Fin 27)).tail := by
    simp [Function.update]
  simp only [wlDepletionL, r14, r16, r17] at h ⊢
  exact wl_three_tail_decrease (S (14 : Fin 27)) (S (16 : Fin 27)) (S (17 : Fin 27)) h

-- Machine grounding — reachable pass-through FUSED transition. Per the width invariant the counter
-- outlasts its operands, so the Ctr-only pattern (CONST/STR already exhausted) is a real execution state;
-- `allNone`'s catch-all arm fires on reg A = some and routes to RETAIN(42). The mirror pass-through
-- shapes reduce by the identical idiom (probe-validated); the measure decrease is wlDepletionL_tail_decrease.

/-- **FUSED pass-through (Ctr-only).** From label 41 with Ctr@17 = `x :: a` non-empty and CONST@16 /
    STR@14 empty, pop 17 returns `some x` into reg A, pops 16/14 return none, `allNone` is false via its
    catch-all arm, and the step advances to RETAIN(42). Ctr shrinks by one head; CONST/STR stay empty;
    carries (D/E) unchanged. δ WalkPhase.lean:483-490. -/
theorem wl_fused_passthrough_ctr (v : CCReg) (x : Bool) (a : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (41 : Fin 168), v, wlFusedStk (x :: a) [] [] S⟩ =
    some ⟨some (42 : Fin 168), (some x, none, none, v.2.2.2.1, v.2.2.2.2),
      wlFusedStk a [] [] S⟩ := by
  have hpt : ∀ k, Function.update
      (Function.update (Function.update (wlFusedStk (x :: a) [] [] S) (17 : Fin 27) a)
        (16 : Fin 27) [])
      (14 : Fin 27) [] k = wlFusedStk a [] [] S k := by
    intro k
    by_cases h17 : k = (17 : Fin 27)
    · subst h17; simp [wlFusedStk, Function.update]
    · by_cases h16 : k = (16 : Fin 27)
      · subst h16; simp [wlFusedStk, Function.update]
      · by_cases h14 : k = (14 : Fin 27)
        · subst h14; simp [wlFusedStk, Function.update]
        · simp [wlFusedStk, Function.update, h17, h16, h14]
  have hfg : Function.update
      (Function.update (Function.update (wlFusedStk (x :: a) [] [] S) (17 : Fin 27) a)
        (16 : Fin 27) [])
      (14 : Fin 27) [] = wlFusedStk a [] [] S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (41 : Fin 168), v, wlFusedStk (x :: a) [] [] S⟩ =
      some ⟨some (42 : Fin 168), (some x, none, none, v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (Function.update (wlFusedStk (x :: a) [] [] S) (17 : Fin 27) a)
            (16 : Fin 27) [])
          (14 : Fin 27) []⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (42 : Fin 168), (some x, none, none, v.2.2.2.1, v.2.2.2.2), stk⟩ :
          walkPhaseTM.Cfg)) hfg)

#print axioms wl_tail_len
#print axioms wl_three_tail_decrease
#print axioms wlDepletionL_tail_decrease
#print axioms wl_fused_passthrough_ctr
-- ================= B.2 inc 4a — termination-measure order + compute-loop nested descent witness =====
-- Design §4 fixes μ(c) as a lexicographic triple over ℕ×ℕ×ℕ — (phasesRemaining, fuelRemaining,
-- cellWork). This increment lands the two well-foundedness facts the lex-descent theorem rests on:
--   1. μ's codomain order is well-founded — no infinite descending chain of measure values, so a
--      process whose measure strictly decreases each step must terminate (the witness walk_terminates
--      rides on).
--   2. The compute-loop depletion wlDepletionL is a standalone well-founded descent quantity — §5.1
--      requires it stated as its own fact, not folded into the flat lex chain (RETAIN/COMPUTE deplete
--      nothing, so no uniform per-step descent exists in the compute loop).
-- Gated remainder (NOT landed here): config-indexed μ evaluation awaits regionOf : Fin 168 →
-- WalkRegion; cellWork's flat stage⊕drain component awaits activeDrainRemainder + B/R stage maps;
-- the per-step descent obligation (every walkPhaseTM.step drops μ) + walk_terminates follow once those
-- land. No termination is claimed by this increment (design §7 evidence gate).

/-- **Measure-codomain order is well-founded (termination witness).** The strict lexicographic order
    on ℕ×ℕ×ℕ — μ's codomain (design §4) — admits no infinite descending chain: orientation confirmed
    first-component-dominant (`Prod.Lex` with nested `· < ·`). Any process whose measure strictly
    decreases in this order each step therefore terminates. Orienting it against actual
    `walkPhaseTM.step` transitions is the gated per-step descent obligation (regionOf + full cellWork). -/
theorem wl_measure_order_wf :
    WellFounded (fun post pre : ℕ × ℕ × ℕ =>
      Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) post pre) := by
  infer_instance

/-- **Compute-loop nested descent witness (§5.1).** The depletion measure `wlDepletionL` is a
    well-founded descent quantity: no infinite chain of stacks with strictly decreasing depletion.
    Paired with `wlDepletionL_tail_decrease` (each FUSED pops one head per non-empty operand stack,
    dropping the sum) and `wlDepletionL_empty` (base 0 on empty working stacks), this is the nested
    well-founded argument for the compute loop — stated as its own fact per §5.1's caveat that a
    uniform per-step descent cannot cover RETAIN/COMPUTE, so the loop is witnessed by depletion alone. -/
theorem wl_depletion_descent_wf :
    WellFounded (fun S' S : Fin 27 → List Bool => wlDepletionL S' < wlDepletionL S) := by
  infer_instance

#print axioms wl_measure_order_wf
#print axioms wl_depletion_descent_wf


-- ================= B.2 inc 4c — μ assembly: mode-dependent cellWork + wlMeasure ================
-- Owner ruling (2026-12-19): μ = (phasesRemaining, fuelRemaining, cellWork) with the outer components
-- stable and the innermost component MODE-DEPENDENT — compute loop rides `wlDepletionL` (nested WF
-- witness, §5.1:107), FIN..E10 rides `lex(stagesRemaining, activeDrainRemainder)`, and the DRAIN tail
-- (§8: rDrain→halt is driven by cellWork, not fuel) rides the explicit bounded work measure |O@18|.
-- Governing principle: the measure describes the machine's actual progress — NOT a forced flat 4-chain
-- that pretends every step decreases one universal scalar. RETAIN/COMPUTE are μ-neutral under the
-- E-chain interpretation BY DESIGN; they descend under compute-loop depletion instead. This lands the
-- assembled μ + evaluation lemmas (§6:117 "assemble μ"); the descent theorem (mode transitions + local
-- per-mode WF descent) is GATED — no termination claimed here (§7 evidence gate).

/-- Cell-work execution mode — which within-cell descent interpretation applies at a label. -/
inductive WlCellWorkMode where
  | compute   -- FUSED/RETAIN/COMPUTE: nested depletion wlDepletionL (§5.1 caveat)
  | chain     -- FIN..E10 (+ rMat handoff): lex(stagesRemaining, activeDrainRemainder)
  | drain     -- DRAIN terminus (158): explicit bounded work measure |O@18| (§8)
  | idle      -- off-cell: no within-cell work
  deriving DecidableEq

/-- Mode indicator — δ-code grounded, finer than regionOf. Each active label maps to exactly one
    cell-work interpretation (mode exclusivity is structural: this is a total function). -/
def wlCellWorkModeOfLabel (l : Fin 168) : WlCellWorkMode :=
  if l.val ≤ 40 then .idle            -- prelude (0–35) + L-selection MAT (36–40)
  else if l.val ≤ 43 then .compute    -- L FUSED/RETAIN/COMPUTE (41–43)
  else if l.val ≤ 58 then .chain      -- L FIN..E10 (44–58)
  else if l.val ≤ 60 then .idle       -- L DRIVER(59)/SKELETON(60)
  else if l.val ≤ 116 then .idle      -- A section (61–116; dual-fuel workstream)
  else if l.val ≤ 119 then .compute   -- B FUSED/RETAIN/COMPUTE (117–119)
  else if l.val ≤ 129 then .chain     -- B FIN_C..E10 (120–129)
  else if l.val ≤ 131 then .idle      -- B DRIVER(130)/SKELETON_B(131)
  else if l.val ≤ 136 then .chain     -- rMat handoff PF/PT chains (132–136)
  else if l.val ≤ 139 then .compute   -- rDrain FUSED/RETAIN/COMPUTE (137–139)
  else if l.val ≤ 154 then .chain     -- rDrain FIN..E10 (140–154)
  else if l.val ≤ 157 then .idle      -- rDrain DRIVER(155)/BASE_TT(156)/SKEL_R(157)
  else if l.val = 158 then .drain     -- DRAIN terminus (158)
  else if l.val ≤ 160 then .idle      -- CTR_SEED (159–160)
  else if l.val ≤ 166 then .idle      -- CONST_DRAIN_A(161) + GEN chain (162–166)
  else .idle                          -- label 167 dead δ-default

/-- Max chain-stage rank per region — reverse-rank base for wlStagesRemaining. Exhaustive over all
    seven regions (a catch-all `_` pattern here would drag Classical.choice into the dependency chain).
    DRAIN's rank 16 is a separate mode, not part of rDrain's FIN..E10 chain, so rDrain's max stays 15. -/
def wlRegionChainMax : WalkRegion → ℕ
  | .prelude => 0   -- no cell cycle
  | .L => 15        -- E10 rank
  | .A => 0         -- dual-fuel workstream; no FIN..E10 chain here
  | .B => 10        -- E10 rank (reduced cluster)
  | .rMat => 2      -- PT2_B rank
  | .rDrain => 15   -- E10 rank
  | .halt => 0      -- terminal

/-- stagesRemaining — reverse-rank of the current cell-stage (chain mode); decreases along FIN..E10.
    Only consulted in chain mode; compute/drain labels' values are unused (their descent rides
    depletion / |O| respectively). -/
def wlStagesRemaining (l : Fin 168) : ℕ :=
  match wlCellStage l with
  | some r => wlRegionChainMax (regionOf l) - r
  | none => 0

/-- Mode-tagged cell-work value — the innermost μ component changes with the active execution phase.
    A single globally-interpreted third component cannot honestly represent compute-loop depletion AND
    the FIN..E10 stage⊕drain hybrid, so the mode is carried in the type. -/
inductive WlCellMeasure where
  | depletion (n : ℕ)        -- compute loop: wlDepletionL (nested WF witness, §5.1:107)
  | chainStage (s d : ℕ)     -- FIN..E10: lex(stagesRemaining s, activeDrainRemainder d)
  | drainWork (n : ℕ)        -- DRAIN tail: |O@18| bounded work (§8)
  | idle                     -- off-cell: no within-cell work
  deriving DecidableEq

/-- cellWork — mode-selected within-cell descent quantity. -/
def wlCellWork (l : Fin 168) (stk : Fin 27 → List Bool) : WlCellMeasure :=
  match wlCellWorkModeOfLabel l with
  | .compute => .depletion (wlDepletionL stk)
  | .chain => .chainStage (wlStagesRemaining l) (wlActiveDrainRemainder l stk)
  | .drain => .drainWork (wlActiveDrainRemainder l stk)
  | .idle => .idle

/-- μ — the lexicographic termination measure assembled over the landed substrate. Outer components
    stable; cellWork mode-dependent. Descent theorem gated (mode transitions + local per-mode WF). -/
def wlMeasure (l : Fin 168) (stk : Fin 27 → List Bool) : ℕ × ℕ × WlCellMeasure :=
  let r := regionOf l
  (wlPhasesRemaining r, wlFuelRemaining r stk, wlCellWork l stk)

/-- Evaluation pins — mode indicator (label-only; one per mode + boundaries). -/
example : wlCellWorkModeOfLabel ⟨41, by decide⟩ = .compute := rfl
example : wlCellWorkModeOfLabel ⟨137, by decide⟩ = .compute := rfl
example : wlCellWorkModeOfLabel ⟨44, by decide⟩ = .chain := rfl
example : wlCellWorkModeOfLabel ⟨132, by decide⟩ = .chain := rfl
example : wlCellWorkModeOfLabel ⟨154, by decide⟩ = .chain := rfl
example : wlCellWorkModeOfLabel ⟨158, by decide⟩ = .drain := rfl
example : wlCellWorkModeOfLabel ⟨60, by decide⟩ = .idle := rfl
example : wlCellWorkModeOfLabel ⟨130, by decide⟩ = .idle := rfl

/-- Evaluation pins — stagesRemaining (label-only; region boundaries). -/
example : wlStagesRemaining ⟨44, by decide⟩ = 14 := rfl   -- L FIN  (15-1)
example : wlStagesRemaining ⟨58, by decide⟩ = 0 := rfl    -- L E10  (15-15)
example : wlStagesRemaining ⟨120, by decide⟩ = 9 := rfl   -- B FIN_C (10-1)
example : wlStagesRemaining ⟨129, by decide⟩ = 0 := rfl   -- B E10  (10-10)
example : wlStagesRemaining ⟨132, by decide⟩ = 2 := rfl   -- rMat branch (2-0)
example : wlStagesRemaining ⟨136, by decide⟩ = 0 := rfl   -- rMat PT2_B (2-2)
example : wlStagesRemaining ⟨140, by decide⟩ = 14 := rfl  -- rDrain FIN (15-1)
example : wlStagesRemaining ⟨154, by decide⟩ = 0 := rfl   -- rDrain E10 (15-15)

/-- Evaluation pins — regionChainMax. -/
example : wlRegionChainMax .L = 15 := rfl
example : wlRegionChainMax .B = 10 := rfl
example : wlRegionChainMax .rMat = 2 := rfl
example : wlRegionChainMax .rDrain = 15 := rfl

/-- Evaluation pins — cellWork mode-dispatch (structural, definitional; no concrete stack needed). -/
example (stk : Fin 27 → List Bool) :
    wlCellWork ⟨41, by decide⟩ stk = .depletion (wlDepletionL stk) := rfl
example (stk : Fin 27 → List Bool) :
    wlCellWork ⟨158, by decide⟩ stk = .drainWork (wlActiveDrainRemainder ⟨158, by decide⟩ stk) := rfl
example (stk : Fin 27 → List Bool) :
    wlCellWork ⟨60, by decide⟩ stk = .idle := rfl

/-- Evaluation pin — concrete μ evaluation (L FIN, empty stacks): regionOf 44 = .L; phases = 6-1 = 5;
    fuel = |@5| = 0; cellWork = chainStage (15-1) 0. -/
example : wlMeasure ⟨44, by decide⟩ (fun _ => []) = (5, 0, .chainStage 14 0) := rfl

#print axioms WlCellWorkMode
#print axioms wlCellWorkModeOfLabel
#print axioms wlRegionChainMax
#print axioms wlStagesRemaining
#print axioms WlCellMeasure
#print axioms wlCellWork
#print axioms wlMeasure


-- ================= B.2 inc 4d — chain-mode drain-descent measure core (owner req 3) ==============
-- Owner ruling req 3 (local descent): prove WF descent WITHIN each mode, not a universal per-step
-- scalar. The compute loop's nested witness (`wlDepletionL_tail_decrease` + `wl_depletion_descent_wf`)
-- is landed; this lands the CHAIN-mode analog. Every E-chain / rDrain drain loop self-iterates by
-- tailing its source slot (pop one → push to O@18, stay on the label), so `wlActiveDrainRemainder`
-- drops by exactly one per iteration while `stagesRemaining` rides the (unchanged) label. Tailing the
-- source slot is the universal witness — pattern-agnostic across E3 lenS@23 / E5 SumS@20 / E8 lenH@22 /
-- E10 head@19 / DRAIN O@18, exactly as `wl_three_tail_decrease` covers every compute-loop emptiness
-- pattern. Pure List/ℕ + slot map; machine grounding rides the landed per-label `wl_e*_some` step-facts
-- (the step-tie that realizes this tailing transform on walkPhaseTM.step is the follow-up).

/-- **Chain-mode drain descent (measure level, some-case core).** Tailing the source slot of a drain
    label decreases `wlActiveDrainRemainder` by exactly one — the universal witness behind every E-chain
    and rDrain drain loop's self-iteration step. Pure List/ℕ + slot map; no TM (machine grounding rides
    the per-label `wl_e*_some` step-facts). Analog of `wlDepletionL_tail_decrease` for the compute loop. -/
theorem wlActiveDrainRemainder_slot_tail_decrease (l : Fin 168) (k : Fin 27) (S : Fin 27 → List Bool)
    (hslot : wlDrainSlot l = some k) :
    wlActiveDrainRemainder l (Function.update S k (S k).tail)
      = (wlActiveDrainRemainder l S) - 1 := by
  have hR : wlActiveDrainRemainder l S = (S k).length := by
    simp [wlActiveDrainRemainder, hslot]
  have hL : wlActiveDrainRemainder l (Function.update S k (S k).tail) = ((S k).tail).length := by
    simp [wlActiveDrainRemainder, hslot, Function.update]
  rw [hL, hR, wl_tail_len]

/-- **Strict decrease when the drained source is non-empty** — the some-case of every drain loop
    (`b :: rest`): one self-iteration drops the remainder by exactly one, bounded below by 0. -/
theorem wlActiveDrainRemainder_slot_tail_decrease_strict (l : Fin 168) (k : Fin 27)
    (S : Fin 27 → List Bool) (hslot : wlDrainSlot l = some k) (h : 0 < (S k).length) :
    wlActiveDrainRemainder l (Function.update S k (S k).tail) < wlActiveDrainRemainder l S := by
  have hR : wlActiveDrainRemainder l S = (S k).length := by
    simp [wlActiveDrainRemainder, hslot]
  rw [wlActiveDrainRemainder_slot_tail_decrease l k S hslot, hR]
  omega

/-- Instantiation pin — E3's drain slot (the pattern's first concrete site). -/
example : wlDrainSlot ⟨51, by decide⟩ = some (23 : Fin 27) := rfl

/-- **E3 drain-descent tie (some-case).** From label 51 with lenS@23 = `b :: rest`, the step tails the
    source slot; `wlActiveDrainRemainder` drops by exactly one (stagesRemaining rides the label, constant). -/
example (b : Bool) (rest o : List Bool) (S : Fin 27 → List Bool) :
    wlActiveDrainRemainder ⟨51, by decide⟩ (wlE3Stk rest (false :: o) S)
      < wlActiveDrainRemainder ⟨51, by decide⟩ (wlE3Stk (b :: rest) o S) := by
  simp [wlActiveDrainRemainder, wlDrainSlot, wlDrainSlotAux, wlE3Stk]

#print axioms wlActiveDrainRemainder_slot_tail_decrease
#print axioms wlActiveDrainRemainder_slot_tail_decrease_strict


-- ================= B.2 inc 4e — E3/E5/E8/E10 some-case step-ties (owner descent roadmap step 1) ====
-- Per-label some-case step-ties for the four L E-chain drain loops. Each is a CONJUNCTION of
--   (a) the actual `walkPhaseTM.step` transition — discharged by the landed `wl_e*_some` step-fact, so
--       the machine pop (`reg.1 := some b`) and destination push (O@18) are part of the statement, and
--   (b) the strict decrease of `wlActiveDrainRemainder` across that transition's pre → post stacks.
-- Safeguard honored: an abstract list-tail theorem never stands in for the machine-transition theorem —
-- conjunct (a) IS the machine step; conjunct (b) is computed on the exact stacks (a) produces. Source
-- nonemptiness is structural (`b :: rest`); the pop and destination value ride (a); the decrease rides (b).
-- Tied to `wlActiveDrainRemainder` (not full `WlCellMeasure`): `stagesRemaining` rides the unchanged
-- self-loop label, and the general lex order on `WlCellMeasure` is gated ("general WF assembly later").

/-- **E3 some-case step-tie.** Label 51, lenS@23 = `b :: rest`: the machine pops `b` → reg.1, pushes
    constant `false` → O@18, self-loops on 51 (wl_e3_some), and the drain remainder strictly drops. -/
theorem wl_e3_some_step_tie (v : CCReg) (b : Bool) (rest o : List Bool) (S : Fin 27 → List Bool) :
    (walkPhaseTM.step ⟨some (51 : Fin 168), v, wlE3Stk (b :: rest) o S⟩ =
      some ⟨some (51 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlE3Stk rest (false :: o) S⟩) ∧
    (wlActiveDrainRemainder ⟨51, by decide⟩ (wlE3Stk rest (false :: o) S)
      < wlActiveDrainRemainder ⟨51, by decide⟩ (wlE3Stk (b :: rest) o S)) :=
  ⟨wl_e3_some v b rest o S, by
    simp [wlActiveDrainRemainder, wlDrainSlot, wlDrainSlotAux, wlE3Stk]⟩

/-- **E5 some-case step-tie.** Label 53, SumS@20 = `b :: rest`: the machine pops `b` → reg.1, pushes the
    popped value `b` → O@18, self-loops on 53 (wl_e5_some), and the drain remainder strictly drops. -/
theorem wl_e5_some_step_tie (v : CCReg) (b : Bool) (rest o : List Bool) (S : Fin 27 → List Bool) :
    (walkPhaseTM.step ⟨some (53 : Fin 168), v, wlE5Stk (b :: rest) o S⟩ =
      some ⟨some (53 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlE5Stk rest (b :: o) S⟩) ∧
    (wlActiveDrainRemainder ⟨53, by decide⟩ (wlE5Stk rest (b :: o) S)
      < wlActiveDrainRemainder ⟨53, by decide⟩ (wlE5Stk (b :: rest) o S)) :=
  ⟨wl_e5_some v b rest o S, by
    simp [wlActiveDrainRemainder, wlDrainSlot, wlDrainSlotAux, wlE5Stk]⟩

/-- **E8 some-case step-tie.** Label 56, lenH@22 = `b :: rest`: the machine pops `b` → reg.1, pushes
    constant `false` → O@18, self-loops on 56 (wl_e8_some), and the drain remainder strictly drops. -/
theorem wl_e8_some_step_tie (v : CCReg) (b : Bool) (rest o : List Bool) (S : Fin 27 → List Bool) :
    (walkPhaseTM.step ⟨some (56 : Fin 168), v, wlE8Stk (b :: rest) o S⟩ =
      some ⟨some (56 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlE8Stk rest (false :: o) S⟩) ∧
    (wlActiveDrainRemainder ⟨56, by decide⟩ (wlE8Stk rest (false :: o) S)
      < wlActiveDrainRemainder ⟨56, by decide⟩ (wlE8Stk (b :: rest) o S)) :=
  ⟨wl_e8_some v b rest o S, by
    simp [wlActiveDrainRemainder, wlDrainSlot, wlDrainSlotAux, wlE8Stk]⟩

/-- **E10 some-case step-tie.** Label 58, head@19 = `b :: rest`: the machine pops `b` → reg.1, pushes the
    popped value `b` → O@18, self-loops on 58 (wl_e10_some), and the drain remainder strictly drops. -/
theorem wl_e10_some_step_tie (v : CCReg) (b : Bool) (rest o : List Bool) (S : Fin 27 → List Bool) :
    (walkPhaseTM.step ⟨some (58 : Fin 168), v, wlE10Stk (b :: rest) o S⟩ =
      some ⟨some (58 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlE10Stk rest (b :: o) S⟩) ∧
    (wlActiveDrainRemainder ⟨58, by decide⟩ (wlE10Stk rest (b :: o) S)
      < wlActiveDrainRemainder ⟨58, by decide⟩ (wlE10Stk (b :: rest) o S)) :=
  ⟨wl_e10_some v b rest o S, by
    simp [wlActiveDrainRemainder, wlDrainSlot, wlDrainSlotAux, wlE10Stk]⟩

#print axioms wl_e3_some_step_tie
#print axioms wl_e5_some_step_tie
#print axioms wl_e8_some_step_tie
#print axioms wl_e10_some_step_tie


-- ================= B.2 inc 4f — none-case advancement + stagesRemaining descent (roadmap step 2) ====
-- When a drain loop's source exhausts, the machine advances the label and `stagesRemaining` (reverse-rank)
-- drops. Each none-case step-tie is a CONJUNCTION of (a) the actual `walkPhaseTM.step` transition —
-- discharged by the landed `wl_e*_none` step-fact (source empty → advance, reg.1 := none, stack unchanged)
-- — and (b) the strict decrease of `stagesRemaining` across that advancement. This is the FIRST-COMPONENT
-- drop of the chain-mode lex pair: in the none-case the drained source was empty so `wlActiveDrainRemainder`
-- was already 0 and stays 0 at the next (push-only) label; the descent rides `stagesRemaining`. Proved by
-- kernel `decide` (concrete Nat inequality — no native_decide in lib).
--
-- **E10 boundary (deliberately NOT here):** E10(58)→DRIVER(59) exits the cell cycle. Label 59 is `.idle`
-- mode and `wlStagesRemaining 58 = wlStagesRemaining 59 = 0`, so there is no `stagesRemaining` descent —
-- it is a chain→idle MODE TRANSITION, deferred to the mode-transition step (roadmap step 7). Only the
-- within-chain none-cases E3→E4, E5→E6, E8→E9 land here.

/-- **E3 none-case step-tie.** Label 51 exhausts lenS@23 → advance to E4(52) (wl_e3_none); `stagesRemaining`
    drops 7 → 6 (first-component drop of the chain lex pair). -/
theorem wl_e3_none_step_tie (v : CCReg) (o : List Bool) (S : Fin 27 → List Bool) :
    (walkPhaseTM.step ⟨some (51 : Fin 168), v, wlE3Stk [] o S⟩ =
      some ⟨some (52 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlE3Stk [] o S⟩) ∧
    (wlStagesRemaining ⟨52, by decide⟩ < wlStagesRemaining ⟨51, by decide⟩) :=
  ⟨wl_e3_none v o S, by decide⟩

/-- **E5 none-case step-tie.** Label 53 exhausts SumS@20 → advance to E6(54) (wl_e5_none); `stagesRemaining`
    drops 5 → 4. -/
theorem wl_e5_none_step_tie (v : CCReg) (o : List Bool) (S : Fin 27 → List Bool) :
    (walkPhaseTM.step ⟨some (53 : Fin 168), v, wlE5Stk [] o S⟩ =
      some ⟨some (54 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlE5Stk [] o S⟩) ∧
    (wlStagesRemaining ⟨54, by decide⟩ < wlStagesRemaining ⟨53, by decide⟩) :=
  ⟨wl_e5_none v o S, by decide⟩

/-- **E8 none-case step-tie.** Label 56 exhausts lenH@22 → advance to E9(57) (wl_e8_none); `stagesRemaining`
    drops 2 → 1. -/
theorem wl_e8_none_step_tie (v : CCReg) (o : List Bool) (S : Fin 27 → List Bool) :
    (walkPhaseTM.step ⟨some (56 : Fin 168), v, wlE8Stk [] o S⟩ =
      some ⟨some (57 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlE8Stk [] o S⟩) ∧
    (wlStagesRemaining ⟨57, by decide⟩ < wlStagesRemaining ⟨56, by decide⟩) :=
  ⟨wl_e8_none v o S, by decide⟩

/-- E10 boundary guard — the chain exit does NOT descend `stagesRemaining` (both 0); it is a chain→idle
    mode transition deferred to roadmap step 7. -/
example : wlStagesRemaining ⟨58, by decide⟩ = 0 := rfl
example : wlStagesRemaining ⟨59, by decide⟩ = 0 := rfl

#print axioms wl_e3_none_step_tie
#print axioms wl_e5_none_step_tie
#print axioms wl_e8_none_step_tie


-- ================= B.2 inc 4g — push-tag step-ties (roadmap step 3) =================
-- The six unconditional within-chain push-tags E1/E2/E4/E6/E7/E9. Each push-tag step-tie is a CONJUNCTION
-- of (a) the actual `walkPhaseTM.step` transition — discharged by the landed `wl_e*_step` step-fact —
-- (b) `stagesRemaining` decreasing by EXACTLY ONE across the label advancement, and (c) the destination
-- effect: the pushed tag lands at the head of O@18.
--
-- Watch-point honored ("a push is not automatically progress"): the stage decrement (b) is the termination
-- witness; the pushed resource's DESTINATION (conjunct (c), slot O@18) and DISPOSITION are verified and
-- documented so the push is accounted for, never assumed. All six tags are emitted to O@18 (the output
-- stack): E4/E9 push the lenPref terminator `true`; E1 pushes cell-and `[f,t,f]`, E2 sym-var `[f,f,f]`,
-- E6 not `[f,f,t]`, E7 head-var `[f,f,f]` (innermost value lands at the head). DISPOSITION: these tags
-- accumulate into O@18 as part of the walk's output representation; they are NOT the termination witness
-- and do not need to descend — the bounded stage decrement is.
--
-- E10→DRIVER boundary (owner requirement 3): NOT here. E9(57)→E10(58) is within-chain (both `.chain`
-- mode). The chain exit E10(58)→DRIVER(59) is a chain→idle MODE TRANSITION, separately classified and
-- deferred to roadmap step 7 — it is not a push-tag tie.

/-- **E1 push-tag step-tie** (49→50): cell-and tag `[f,t,f]` → O@18 (wl_e1_step); `stagesRemaining`
    drops by exactly one (9 = 8 + 1); the tag lands at the head of O@18. -/
theorem wl_e1_step_tie (v : CCReg) (S : Fin 27 → List Bool) :
    (walkPhaseTM.step ⟨some (49 : Fin 168), v, S⟩ =
      some ⟨some (50 : Fin 168), v,
        Function.update S (18 : Fin 27) (false :: true :: false :: S (18 : Fin 27))⟩) ∧
    (wlStagesRemaining ⟨49, by decide⟩ = wlStagesRemaining ⟨50, by decide⟩ + 1) ∧
    ((Function.update S (18 : Fin 27) (false :: true :: false :: S (18 : Fin 27)))
      (18 : Fin 27) = false :: true :: false :: S (18 : Fin 27)) :=
  ⟨wl_e1_step v S, by decide, by simp [Function.update]⟩

/-- **E2 push-tag step-tie** (50→51): sym-var tag `[f,f,f]` → O@18 (wl_e2_step); `stagesRemaining`
    drops by exactly one (8 = 7 + 1); the tag lands at the head of O@18. -/
theorem wl_e2_step_tie (v : CCReg) (S : Fin 27 → List Bool) :
    (walkPhaseTM.step ⟨some (50 : Fin 168), v, S⟩ =
      some ⟨some (51 : Fin 168), v,
        Function.update S (18 : Fin 27) (false :: false :: false :: S (18 : Fin 27))⟩) ∧
    (wlStagesRemaining ⟨50, by decide⟩ = wlStagesRemaining ⟨51, by decide⟩ + 1) ∧
    ((Function.update S (18 : Fin 27) (false :: false :: false :: S (18 : Fin 27)))
      (18 : Fin 27) = false :: false :: false :: S (18 : Fin 27)) :=
  ⟨wl_e2_step v S, by decide, by simp [Function.update]⟩

/-- **E4 push-tag step-tie** (52→53): lenPref terminator `true` → O@18 (wl_e4_step); `stagesRemaining`
    drops by exactly one (6 = 5 + 1); the terminator lands at the head of O@18. -/
theorem wl_e4_step_tie (v : CCReg) (S : Fin 27 → List Bool) :
    (walkPhaseTM.step ⟨some (52 : Fin 168), v, S⟩ =
      some ⟨some (53 : Fin 168), v,
        Function.update S (18 : Fin 27) (true :: S (18 : Fin 27))⟩) ∧
    (wlStagesRemaining ⟨52, by decide⟩ = wlStagesRemaining ⟨53, by decide⟩ + 1) ∧
    ((Function.update S (18 : Fin 27) (true :: S (18 : Fin 27)))
      (18 : Fin 27) = true :: S (18 : Fin 27)) :=
  ⟨wl_e4_step v S, by decide, by simp [Function.update]⟩

/-- **E6 push-tag step-tie** (54→55): not tag `[f,f,t]` → O@18 (wl_e6_step); `stagesRemaining` drops by
    exactly one (4 = 3 + 1); the tag lands at the head of O@18. -/
theorem wl_e6_step_tie (v : CCReg) (S : Fin 27 → List Bool) :
    (walkPhaseTM.step ⟨some (54 : Fin 168), v, S⟩ =
      some ⟨some (55 : Fin 168), v,
        Function.update S (18 : Fin 27) (true :: false :: false :: S (18 : Fin 27))⟩) ∧
    (wlStagesRemaining ⟨54, by decide⟩ = wlStagesRemaining ⟨55, by decide⟩ + 1) ∧
    ((Function.update S (18 : Fin 27) (true :: false :: false :: S (18 : Fin 27)))
      (18 : Fin 27) = true :: false :: false :: S (18 : Fin 27)) :=
  ⟨wl_e6_step v S, by decide, by simp [Function.update]⟩

/-- **E7 push-tag step-tie** (55→56): head-var tag `[f,f,f]` → O@18 (wl_e7_step); `stagesRemaining` drops
    by exactly one (3 = 2 + 1); the tag lands at the head of O@18. -/
theorem wl_e7_step_tie (v : CCReg) (S : Fin 27 → List Bool) :
    (walkPhaseTM.step ⟨some (55 : Fin 168), v, S⟩ =
      some ⟨some (56 : Fin 168), v,
        Function.update S (18 : Fin 27) (false :: false :: false :: S (18 : Fin 27))⟩) ∧
    (wlStagesRemaining ⟨55, by decide⟩ = wlStagesRemaining ⟨56, by decide⟩ + 1) ∧
    ((Function.update S (18 : Fin 27) (false :: false :: false :: S (18 : Fin 27)))
      (18 : Fin 27) = false :: false :: false :: S (18 : Fin 27)) :=
  ⟨wl_e7_step v S, by decide, by simp [Function.update]⟩

/-- **E9 push-tag step-tie** (57→58): head lenPref terminator `true` → O@18 (wl_e9_step);
    `stagesRemaining` drops by exactly one (1 = 0 + 1); the terminator lands at the head of O@18. -/
theorem wl_e9_step_tie (v : CCReg) (S : Fin 27 → List Bool) :
    (walkPhaseTM.step ⟨some (57 : Fin 168), v, S⟩ =
      some ⟨some (58 : Fin 168), v,
        Function.update S (18 : Fin 27) (true :: S (18 : Fin 27))⟩) ∧
    (wlStagesRemaining ⟨57, by decide⟩ = wlStagesRemaining ⟨58, by decide⟩ + 1) ∧
    ((Function.update S (18 : Fin 27) (true :: S (18 : Fin 27)))
      (18 : Fin 27) = true :: S (18 : Fin 27)) :=
  ⟨wl_e9_step v S, by decide, by simp [Function.update]⟩

/-- E10→DRIVER boundary guard — the chain exit is NOT a push-tag tie. E9 lands on E10(58), still
    `.chain`; the exit E10(58)→DRIVER(59) is a separately classified chain→idle mode transition (step 7). -/
example : wlStagesRemaining ⟨58, by decide⟩ = 0 := rfl

#print axioms wl_e1_step_tie
#print axioms wl_e2_step_tie
#print axioms wl_e4_step_tie
#print axioms wl_e6_step_tie
#print axioms wl_e7_step_tie
#print axioms wl_e9_step_tie


-- ================= B.2 inc 4h — RESTORE_C/RESTORE_S/NEWCTR step-ties (roadmap step 4, drains) ====
-- The three between-cell restore/newctr drain loops. Popped-value drain loops (same idiom as E5/E10) that
-- refill the wlDepletionL stacks from the per-cell save stacks: RESTORE_C drains Rc@24 → CONST@16,
-- RESTORE_S drains Rs@25 → STR@14, NEWCTR drains SumC@21 → Ctr@17.
--
-- Each some-case step-tie is a CONJUNCTION of (a) the actual `walkPhaseTM.step` transition (landed
-- `wl_restore_*_some` / `wl_newctr_some`) and (b) the strict decrease of `wlActiveDrainRemainder` on the
-- SOURCE slot across the self-loop. Each none-case step-tie is a CONJUNCTION of (a) the landed exhaustion
-- step-fact (source empty → advance, reg.1 := none) and (b) the strict decrease of `stagesRemaining`
-- across the label advancement (46→47→48→49, all within-chain).
--
-- U-7 honored: NEWCTR's push to Ctr@17 is EVIDENCE OF PROGRESS, never the termination witness. The witness
-- for every tie here is the source-slot drain remainder (some) or stagesRemaining (none) — the Ctr ledger /
-- depletion-stack refills are disposition, documented but not load-bearing for descent. NEWCTR's none-case
-- runs a register-only carry `load` (reg last two slots → false,false — cell-entry discipline); it does not
-- touch the stack and is not a measure component tied here.

/-- **RESTORE_C some-case step-tie** (46): drain Rc@24 → CONST@16 (wl_restore_c_some); `activeDrainRemainder`
    on the source slot 24 strictly drops across the self-loop. -/
theorem wl_restore_c_some_step_tie (v : CCReg) (b : Bool) (rest o : List Bool) (S : Fin 27 → List Bool) :
    (walkPhaseTM.step ⟨some (46 : Fin 168), v, wlRCStk (b :: rest) o S⟩ =
      some ⟨some (46 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlRCStk rest (b :: o) S⟩) ∧
    (wlActiveDrainRemainder ⟨46, by decide⟩ (wlRCStk rest (b :: o) S)
      < wlActiveDrainRemainder ⟨46, by decide⟩ (wlRCStk (b :: rest) o S)) :=
  ⟨wl_restore_c_some v b rest o S, by
    simp [wlActiveDrainRemainder, wlDrainSlot, wlDrainSlotAux, wlRCStk]⟩

/-- **RESTORE_S some-case step-tie** (47): drain Rs@25 → STR@14 (wl_restore_s_some); `activeDrainRemainder`
    on the source slot 25 strictly drops across the self-loop. -/
theorem wl_restore_s_some_step_tie (v : CCReg) (b : Bool) (rest o : List Bool) (S : Fin 27 → List Bool) :
    (walkPhaseTM.step ⟨some (47 : Fin 168), v, wlRSStk (b :: rest) o S⟩ =
      some ⟨some (47 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlRSStk rest (b :: o) S⟩) ∧
    (wlActiveDrainRemainder ⟨47, by decide⟩ (wlRSStk rest (b :: o) S)
      < wlActiveDrainRemainder ⟨47, by decide⟩ (wlRSStk (b :: rest) o S)) :=
  ⟨wl_restore_s_some v b rest o S, by
    simp [wlActiveDrainRemainder, wlDrainSlot, wlDrainSlotAux, wlRSStk]⟩

/-- **NEWCTR some-case step-tie** (48): drain SumC@21 → Ctr@17 (wl_newctr_some); `activeDrainRemainder` on
    the source slot 21 strictly drops across the self-loop. U-7: the Ctr@17 push is evidence of progress,
    NOT the termination witness — the witness is the SumC@21 drain remainder decrease below. -/
theorem wl_newctr_some_step_tie (v : CCReg) (b : Bool) (rest o : List Bool) (S : Fin 27 → List Bool) :
    (walkPhaseTM.step ⟨some (48 : Fin 168), v, wlNCStk (b :: rest) o S⟩ =
      some ⟨some (48 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlNCStk rest (b :: o) S⟩) ∧
    (wlActiveDrainRemainder ⟨48, by decide⟩ (wlNCStk rest (b :: o) S)
      < wlActiveDrainRemainder ⟨48, by decide⟩ (wlNCStk (b :: rest) o S)) :=
  ⟨wl_newctr_some v b rest o S, by
    simp [wlActiveDrainRemainder, wlDrainSlot, wlDrainSlotAux, wlNCStk]⟩

/-- **RESTORE_C none-case step-tie** (46→47): exhaust Rc@24 → advance RESTORE_S (wl_restore_c_none);
    `stagesRemaining` strictly drops (12 → 11). -/
theorem wl_restore_c_none_step_tie (v : CCReg) (o : List Bool) (S : Fin 27 → List Bool) :
    (walkPhaseTM.step ⟨some (46 : Fin 168), v, wlRCStk [] o S⟩ =
      some ⟨some (47 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlRCStk [] o S⟩) ∧
    (wlStagesRemaining ⟨47, by decide⟩ < wlStagesRemaining ⟨46, by decide⟩) :=
  ⟨wl_restore_c_none v o S, by decide⟩

/-- **RESTORE_S none-case step-tie** (47→48): exhaust Rs@25 → advance NEWCTR (wl_restore_s_none);
    `stagesRemaining` strictly drops (11 → 10). -/
theorem wl_restore_s_none_step_tie (v : CCReg) (o : List Bool) (S : Fin 27 → List Bool) :
    (walkPhaseTM.step ⟨some (47 : Fin 168), v, wlRSStk [] o S⟩ =
      some ⟨some (48 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlRSStk [] o S⟩) ∧
    (wlStagesRemaining ⟨48, by decide⟩ < wlStagesRemaining ⟨47, by decide⟩) :=
  ⟨wl_restore_s_none v o S, by decide⟩

/-- **NEWCTR none-case step-tie** (48→49): exhaust SumC@21 → carry `load` → advance E1 (wl_newctr_none);
    `stagesRemaining` strictly drops (10 → 9). The register-only carry reset (last two slots → false,false)
    is the cell-entry discipline; it does not touch the stack and is not a measure component here. U-7:
    evidence, not witness. -/
theorem wl_newctr_none_step_tie (v : CCReg) (o : List Bool) (S : Fin 27 → List Bool) :
    (walkPhaseTM.step ⟨some (48 : Fin 168), v, wlNCStk [] o S⟩ =
      some ⟨some (49 : Fin 168), (none, v.2.1, v.2.2.1, false, false),
        wlNCStk [] o S⟩) ∧
    (wlStagesRemaining ⟨49, by decide⟩ < wlStagesRemaining ⟨48, by decide⟩) :=
  ⟨wl_newctr_none v o S, by decide⟩

#print axioms wl_restore_c_some_step_tie
#print axioms wl_restore_s_some_step_tie
#print axioms wl_newctr_some_step_tie
#print axioms wl_restore_c_none_step_tie
#print axioms wl_restore_s_none_step_tie
#print axioms wl_newctr_none_step_tie


-- ================= B.2 inc 4i — FIN/FIN_C branch step-ties (roadmap step 4, branches) ====
-- The two carry-out branch labels FIN(44) and FIN_C(45). Each branches on a register slot — FIN on slot D
-- (= s.2.2.2.1), FIN_C on slot E (= s.2.2.2.2) — and BOTH branches advance the label by one; only the push
-- differs (the true branch emits a carry-out digit, the false branch is a no-push goto). Each branch
-- step-tie is a CONJUNCTION of (a) the actual `walkPhaseTM.step` transition (landed `wl_fin_*`) and (b) the
-- strict decrease of `stagesRemaining` across the label advancement (FIN 44→45: 14→13; FIN_C 45→46: 13→12).
--
-- Destination/disposition (documented, not the witness): the true branches emit carry-out digits into slots
-- that LATER drain loops consume — FIN true pushes a true sum digit into SumS@20 and a false length marker
-- into lenS@23 (wlFinStk); FIN_C true pushes a true digit into SumC@21. These slots are drained by
-- E5(53)/E3(51)/NEWCTR(48) respectively, so the emissions set up future drain work; they do NOT increase any
-- measure component at labels 44/45 (neither is a drain label — wlDrainSlot 44 = wlDrainSlot 45 = none, so
-- activeDrainRemainder is 0 there). The false branches push nothing. The termination witness for every tie
-- here is the stagesRemaining label advance; the carry-out pushes are disposition.

/-- **FIN true-branch step-tie** (44→45): D=true emits carry-out to SumS@20 + lenS@23 (wlFinStk) and advances
    to FIN_C (wl_fin_true); `stagesRemaining` strictly drops (14 → 13). -/
theorem wl_fin_true_step_tie (A B C : Option Bool) (E : Bool) (S : Fin 27 → List Bool) :
    (walkPhaseTM.step ⟨some (44 : Fin 168), (A, B, C, true, E), S⟩ =
      some ⟨some (45 : Fin 168), (A, B, C, true, E), wlFinStk S⟩) ∧
    (wlStagesRemaining ⟨45, by decide⟩ < wlStagesRemaining ⟨44, by decide⟩) :=
  ⟨wl_fin_true A B C E S, by decide⟩

/-- **FIN false-branch step-tie** (44→45): D=false is a no-push goto to FIN_C (wl_fin_false); register and
    stack unchanged; `stagesRemaining` strictly drops (14 → 13). -/
theorem wl_fin_false_step_tie (A B C : Option Bool) (E : Bool) (S : Fin 27 → List Bool) :
    (walkPhaseTM.step ⟨some (44 : Fin 168), (A, B, C, false, E), S⟩ =
      some ⟨some (45 : Fin 168), (A, B, C, false, E), S⟩) ∧
    (wlStagesRemaining ⟨45, by decide⟩ < wlStagesRemaining ⟨44, by decide⟩) :=
  ⟨wl_fin_false A B C E S, by decide⟩

/-- **FIN_C true-branch step-tie** (45→46): E=true emits carry-out to SumC@21 and advances to RESTORE_C
    (wl_fin_c_true); `stagesRemaining` strictly drops (13 → 12). -/
theorem wl_fin_c_true_step_tie (A B C : Option Bool) (D : Bool) (S : Fin 27 → List Bool) :
    (walkPhaseTM.step ⟨some (45 : Fin 168), (A, B, C, D, true), S⟩ =
      some ⟨some (46 : Fin 168), (A, B, C, D, true),
        Function.update S (21 : Fin 27) (true :: S (21 : Fin 27))⟩) ∧
    (wlStagesRemaining ⟨46, by decide⟩ < wlStagesRemaining ⟨45, by decide⟩) :=
  ⟨wl_fin_c_true A B C D S, by decide⟩

/-- **FIN_C false-branch step-tie** (45→46): E=false is a no-push goto to RESTORE_C (wl_fin_c_false);
    register and stack unchanged; `stagesRemaining` strictly drops (13 → 12). -/
theorem wl_fin_c_false_step_tie (A B C : Option Bool) (D : Bool) (S : Fin 27 → List Bool) :
    (walkPhaseTM.step ⟨some (45 : Fin 168), (A, B, C, D, false), S⟩ =
      some ⟨some (46 : Fin 168), (A, B, C, D, false), S⟩) ∧
    (wlStagesRemaining ⟨46, by decide⟩ < wlStagesRemaining ⟨45, by decide⟩) :=
  ⟨wl_fin_c_false A B C D S, by decide⟩

/-- carry-out destination guards — FIN true emits into SumS@20 + lenS@23 (wlFinStk). -/
example : ∀ S : Fin 27 → List Bool, wlFinStk S (20 : Fin 27) = true :: S (20 : Fin 27) := by
  intro S; simp [wlFinStk]
example : ∀ S : Fin 27 → List Bool, wlFinStk S (23 : Fin 27) = false :: S (23 : Fin 27) := by
  intro S; simp [wlFinStk]

#print axioms wl_fin_true_step_tie
#print axioms wl_fin_false_step_tie
#print axioms wl_fin_c_true_step_tie
#print axioms wl_fin_c_false_step_tie


-- ================= B.2 inc 4j — DRAIN-tail step-tie (roadmap step 5) ====
-- The DRAIN terminus label 158 (rDrain region). δ-code (WalkPhase.lean:1476-1484) is structurally identical
-- to E5's popped-value drain idiom — pop O → branch on reg.1 → push popped value → self-loop — except source
-- = O@18, destination = SCRATCH@10, and exhaustion goes to `halt` instead of a goto. Label 158 is `.drain`
-- mode (wlCellWorkModeOfLabel), and wlCellWork .drain => .drainWork (wlActiveDrainRemainder l stk); since
-- wlDrainSlot 158 = some 18, wlActiveDrainRemainder 158 = |O@18|. So the DRAIN-tail descent measure is
-- wlActiveDrainRemainder 158 — here it IS the cellWork drain component (design §5.1:105, §8: O@18's
-- exhaustion is rDrain-phase work; rDrain→halt is cellWork-driven, not fuel).
--
-- The none-case (O@18 empty → halt) is the termination base, not a descent step; documented as disposition,
-- left for the global assembly (step 7). U-7: SCRATCH@10 is a working stack — pushed values are disposition,
-- never the witness; the witness is the O@18 drain remainder.

/-- DRAIN stack shape (source O@18 + destination SCRATCH@10); mirrors wlE5Stk convention. -/
def wlDrainStk (o scr : List Bool) (S : Fin 27 → List Bool) : Fin 27 → List Bool :=
  fun k => if k = (18 : Fin 27) then o else if k = (10 : Fin 27) then scr else S k

/-- **DRAIN drain (some).** label 158, O@18 = `b :: rest`: pop `b` → reg.1, push popped value `b` →
    SCRATCH@10, self-loop 158. δ WalkPhase.lean:1476-1484. Mirrors wl_e5_some (slots 20/18 → 18/10). -/
theorem wl_drain_some (v : CCReg) (b : Bool) (rest scr : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (158 : Fin 168), v, wlDrainStk (b :: rest) scr S⟩ =
    some ⟨some (158 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      wlDrainStk rest (b :: scr) S⟩ := by
  have hpt : ∀ k, Function.update
      (Function.update (wlDrainStk (b :: rest) scr S) (18 : Fin 27) rest)
      (10 : Fin 27) (b :: scr) k = wlDrainStk rest (b :: scr) S k := by
    intro k
    by_cases h18 : k = (18 : Fin 27)
    · subst h18; simp [wlDrainStk, Function.update]
    · by_cases h10 : k = (10 : Fin 27)
      · subst h10; simp [wlDrainStk, Function.update]
      · simp [wlDrainStk, Function.update, h18, h10]
  have hfg : Function.update
      (Function.update (wlDrainStk (b :: rest) scr S) (18 : Fin 27) rest)
      (10 : Fin 27) (b :: scr) = wlDrainStk rest (b :: scr) S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (158 : Fin 168), v, wlDrainStk (b :: rest) scr S⟩ =
      some ⟨some (158 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (wlDrainStk (b :: rest) scr S) (18 : Fin 27) rest)
          (10 : Fin 27) (b :: scr)⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (158 : Fin 168),
          (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

/-- **DRAIN some-case step-tie** (158): drain O@18 → SCRATCH@10 (wl_drain_some); `activeDrainRemainder` on
    the source slot 18 (= |O@18|, the cellWork drain component) strictly drops across the self-loop. -/
theorem wl_drain_some_step_tie (v : CCReg) (b : Bool) (rest scr : List Bool) (S : Fin 27 → List Bool) :
    (walkPhaseTM.step ⟨some (158 : Fin 168), v, wlDrainStk (b :: rest) scr S⟩ =
      some ⟨some (158 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlDrainStk rest (b :: scr) S⟩) ∧
    (wlActiveDrainRemainder ⟨158, by decide⟩ (wlDrainStk rest (b :: scr) S)
      < wlActiveDrainRemainder ⟨158, by decide⟩ (wlDrainStk (b :: rest) scr S)) :=
  ⟨wl_drain_some v b rest scr S, by
    simp [wlActiveDrainRemainder, wlDrainSlot, wlDrainSlotAux, wlDrainStk]⟩

/-- sanity: the drain measure at 158 reads O@18 (slot-map drift guard). -/
example (S : Fin 27 → List Bool) :
    wlActiveDrainRemainder ⟨158, by decide⟩ (wlDrainStk [true, false] [] S) = 2 := by
  simp [wlActiveDrainRemainder, wlDrainSlot, wlDrainSlotAux, wlDrainStk]

#print axioms wl_drain_some
#print axioms wl_drain_some_step_tie


-- ================= B.2 inc 4k — compute-loop step-ties (roadmap step 6) ====
-- The compute loop FUSED(41) → RETAIN(42) → COMPUTE(43) → FUSED(41) is the last cell-work mode without
-- step-ties (chain: incs 4e/4f/4g; restore/newctr + FIN/FIN_C: incs 4h/4i; DRAIN tail: inc 4j). Per the
-- §5.1 caveat this is the one mode with NO uniform per-step descent: RETAIN/COMPUTE deplete nothing, so
-- the loop is witnessed by the nested depletion argument — FUSED's strict drop of `wlDepletionL` (the
-- cellWork `.depletion` component at all three labels; drift-guarded below) plus μ-neutral routing back.
--
-- Grounding: mathlib `pop k` writes back `(S k).tail` unconditionally (StackTuringMachine.lean:160), so
-- FUSED's stack transform is uniformly "tail slots 17/16/14" for every emptiness pattern — exactly the
-- LHS of the landed `wlDepletionL_tail_decrease`. The ties below pin the reachable patterns as
-- machine-grounded conjunctions: all-nonempty (δ WalkPhase.lean:483-490) and Ctr-only pass-through (the
-- width invariant's exhaustion tail, disposition at the passthrough lemma). Mirror shapes (CONST-only,
-- STR-only, mixed) reduce by the identical idiom; their measure-level coverage is wlDepletionL_tail_decrease.
--
-- The RETAIN/COMPUTE ties are μ-NEUTRALITY conjunctions: transition + `wlDepletionL` invariance (they
-- push to H@19/lenH@22/Rc@24/Rs@25 and SumS@20/lenS@23/SumC@21 — never 14/16/17). RETAIN is pinned in
-- its lockstep (all-some) form, the continuation of the all-nonempty FUSED outcome; the non-lockstep
-- branches are μ-neutral by the same slot-disjointness and route to COMPUTE(43) — disposition for the
-- global assembly. The FUSED all-none case (`wl_fused_allnone` → FIN(44)) is the termination base, not a
-- descent step. U-7: the H/lenH/Rc/Rs/SumS/lenS/SumC pushes are disposition, never the witness — the
-- witness is the wlDepletionL drop at FUSED. No termination claimed (§7 evidence gate); mode-transition
-- ordering and the global descent obligation remain gated (step 7).

/-- **wlDepletionL on the FUSED stack shape** (evaluation pin / drift guard): reads the three operand
    slots Ctr@17 / CONST@16 / STR@14 as lengths, in wlFusedStk argument order. -/
theorem wlDepletionL_fusedStk (a b c : List Bool) (S : Fin 27 → List Bool) :
    wlDepletionL (wlFusedStk a b c S) = a.length + b.length + c.length := by
  simp [wlDepletionL, wlFusedStk]; omega

/-- **FUSED all-nonempty some-case step-tie** (41): the main depletion step. The machine pops one head
    from each operand stack into reg A/B/C and advances to RETAIN(42) (wl_fused_some), and `wlDepletionL`
    strictly drops by exactly 3 across the step. -/
theorem wl_fused_some_step_tie (v : CCReg) (x y z : Bool) (a b c : List Bool) (S : Fin 27 → List Bool) :
    (walkPhaseTM.step ⟨some (41 : Fin 168), v, wlFusedStk (x::a) (y::b) (z::c) S⟩ =
      some ⟨some (42 : Fin 168), (some x, some y, some z, v.2.2.2.1, v.2.2.2.2),
        wlFusedStk a b c S⟩) ∧
    (wlDepletionL (wlFusedStk a b c S) < wlDepletionL (wlFusedStk (x::a) (y::b) (z::c) S)) :=
  ⟨wl_fused_some v x y z a b c S, by
    simp only [wlDepletionL_fusedStk]
    simp only [List.length_cons]
    omega⟩

/-- **FUSED pass-through (Ctr-only) some-case step-tie** (41): the width invariant's exhaustion tail —
    Ctr@17 non-empty, CONST@16 / STR@14 empty. The machine pops `some x` → reg A, the empty pops return
    none, `allNone`'s catch-all arm fires, and the step advances to RETAIN(42) (wl_fused_passthrough_ctr);
    `wlDepletionL` strictly drops by exactly 1. -/
theorem wl_fused_passthrough_ctr_step_tie (v : CCReg) (x : Bool) (a : List Bool) (S : Fin 27 → List Bool) :
    (walkPhaseTM.step ⟨some (41 : Fin 168), v, wlFusedStk (x::a) [] [] S⟩ =
      some ⟨some (42 : Fin 168), (some x, none, none, v.2.2.2.1, v.2.2.2.2),
        wlFusedStk a [] [] S⟩) ∧
    (wlDepletionL (wlFusedStk a [] [] S) < wlDepletionL (wlFusedStk (x::a) [] [] S)) :=
  ⟨wl_fused_passthrough_ctr v x a S, by
    simp only [wlDepletionL_fusedStk]
    simp only [List.length_cons, List.length_nil]
    omega⟩

/-- **RETAIN lockstep μ-neutrality tie** (42): with reg A/B/C all `some` (the all-nonempty FUSED outcome),
    RETAIN pushes H@19 / lenH@22 / Rc@24 / Rs@25 and advances to COMPUTE(43) (wl_retain_step); none of
    those slots is a wlDepletionL operand, so the depletion is invariant — μ-neutral routing, by design
    (§5.1 caveat: no uniform per-step descent exists at RETAIN). -/
theorem wl_retain_lockstep_neutral (x y z c4 c5 : Bool) (S : Fin 27 → List Bool) :
    (walkPhaseTM.step ⟨some (42 : Fin 168), (some x, some y, some z, c4, c5), S⟩ =
      some ⟨some (43 : Fin 168), (some x, some y, some z, c4, c5), wlRetainStk x y z S⟩) ∧
    (wlDepletionL (wlRetainStk x y z S) = wlDepletionL S) :=
  ⟨wl_retain_step x y z c4 c5 S, by
    simp [wlDepletionL, wlRetainStk]⟩

/-- **COMPUTE μ-neutrality tie** (43): COMPUTE pushes SumS@20 / lenS@23 / SumC@21, loads the carry-outs
    into reg D/E, and routes back to FUSED(41) (wl_compute_step); none of those slots is a wlDepletionL
    operand, so the depletion is invariant — μ-neutral routing that always returns the loop to its descent
    step. -/
theorem wl_compute_neutral (v : CCReg) (S : Fin 27 → List Bool) :
    (walkPhaseTM.step ⟨some (43 : Fin 168), v, S⟩ =
      some ⟨some (41 : Fin 168),
        (v.1, v.2.1, v.2.2.1, faCarryO v.1 v.2.1 v.2.2.2.1, faCarryO v.1 v.2.2.1 v.2.2.2.2),
        wlComputeStk v S⟩) ∧
    (wlDepletionL (wlComputeStk v S) = wlDepletionL S) :=
  ⟨wl_compute_step v S, by
    simp [wlDepletionL, wlComputeStk]⟩

/-- sanity: the tie's measure IS the cellWork `.depletion` component at all three compute labels
    (mode-indicator drift guard; wlCellWorkModeOfLabel 41–43 = .compute). -/
example (S : Fin 27 → List Bool) :
    wlCellWork ⟨41, by decide⟩ S = .depletion (wlDepletionL S) := rfl
example (S : Fin 27 → List Bool) :
    wlCellWork ⟨42, by decide⟩ S = .depletion (wlDepletionL S) := rfl
example (S : Fin 27 → List Bool) :
    wlCellWork ⟨43, by decide⟩ S = .depletion (wlDepletionL S) := rfl

#print axioms wlDepletionL_fusedStk
#print axioms wl_fused_some_step_tie
#print axioms wl_fused_passthrough_ctr_step_tie
#print axioms wl_retain_lockstep_neutral
#print axioms wl_compute_neutral


-- ================= B.2 inc 4l — mode-transition ordering + first region tie (roadmap step 7) ====
-- Step 7's first half: the MODE-TRANSITION ORDERING. Each cell-work mode exits only at the floor of its
-- own descent witness — the boundary discipline of the tiered composition (§5.1 ruling: no flat per-step
-- descent exists; RETAIN/COMPUTE are μ-neutral by design). Three exits land here, each a CONJUNCTION of
-- (a) the actual `walkPhaseTM.step` transition (landed step-fact) and (b) the exiting mode's measure at
-- its floor:
--   1. compute→chain: FUSED(41) all-none → FIN(44); wlDepletionL = 0 (inc 4k left this as "termination
--      base, not a descent step" — it is the discharge of the compute witness).
--   2. chain→idle: E10(58) exhaustion → DRIVER(59); stagesRemaining = 0 ∧ drainRemainder = 0. This
--      discharges the boundary guard inc 4f deferred ("chain exit does not descend stagesRemaining —
--      mode transition, deferred to roadmap step 7"): there is no descent BECAUSE both components are
--      already at floor; the chain's lex witness is exhausted, not violated.
--   3. drain→halt: DRAIN(158) none → halt (post-label `none`); |O@18| = 0. Inc 4j left this as "the
--      termination base ... left for the global assembly (step 7)". This is WalkLedger's first halt
--      fact: mathlib `halt` yields ⟨none, v, S⟩, so the step result is `some ⟨none, ...⟩`.
--
-- **First machine-level region-transition drop.** The L-driver exhaustion arm DRIVER(59) none →
-- CONST_DRAIN_A(161) is the first concrete instance of the deferred "regionOf + step transitions"
-- connection (line-167 comment): the transition fact `wl_ldriver_none` conjoined with regionOf
-- evaluations (.L → .A, owner-steered boundary calls), the L fuel slot at floor (TMARK@5 = []), and
-- the measure-component-1 drop via `wlPhasesRemaining_lt_of_phase_lt` (phase 1 < 2 ⇒ wlPhasesRemaining
-- .A = 4 < 5 = wlPhasesRemaining .L). The fuel-floor conjunct documents WHY the exit fires (fuel
-- exhausted); the phase drop is what the descent obligation consumes.
--
-- **Tiered composition structure (for the record).** The walk's termination shape is three nested
-- discharge levels: (i) per-cell — each mode's witness bottoms out (depletion / stages⊕drain / |O|),
-- witnessed by incs 4e–4k's ties; (ii) per-region — each driver visit pops one marker fuel, so cells
-- are finite per region (driver some-step ties, inc 2); (iii) across regions — fuel exhaustion fires a
-- region transition that drops wlPhasesRemaining (this increment's first instance). The exits below are
-- the boundary discipline of level (i)+(iii): no exit fires above its witness's floor.
--
-- **What remains gated for `walk_terminates` (explicit inventory — §7 evidence gate stays OPEN):**
--   • cycle-return composition: SKELETON(60) → core → E10 → DRIVER(59) as one finite cell path (the
--     driver-section comment already flags this as riding the B.2 measure work); without it, per-cell
--     iteration is not yet composed into a per-region bound.
--   • step facts for the B / rMat / rDrain cell cycles (only stage maps cover those label sets; their
--     ties are "structurally analogous" per §5.1 but unlanded).
--   • A-section dual-fuel workstream (RUNW@1 + RFWD@6; wlFuelSlot .A = none by design — zero-width
--     guardrail, no contamination of the general map).
--   • remaining region transitions as machine facts (B→rMat→rDrain); rDrain→halt is grounded at the
--     cell-work level by wl_drain_none above, but the region-level attachment rides the cycle-return.
--   • ~~`iterateWalk` / `halted` definitions~~ — **DISCHARGED by inc 4q**: `wlHalted`,
--     `wlIterateWalk`, `wlWalkTerminates` now exist (the §4 statement shape is code); the descent
--     obligations above can be stated against them.
-- No termination is claimed (U-7: pushes and register loads here are disposition, never witnesses;
-- the witnesses are the floor pins and the phase drop).

/-- **DRAIN termination base.** Label 158 with O@18 = [] exhausts the drain source → `halt`: the step
    result is a HALTED config (`some ⟨none, ...⟩` — mathlib `halt` yields label `none`, never a Fin
    index). First halt fact in WalkLedger; δ WalkPhase.lean:1476-1484 exhaustion arm. -/
theorem wl_drain_none (v : CCReg) (scr : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (158 : Fin 168), v, wlDrainStk [] scr S⟩ =
    some ⟨none, (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), wlDrainStk [] scr S⟩ := by
  have hpt : ∀ k, Function.update (wlDrainStk [] scr S) (18 : Fin 27) [] k = wlDrainStk [] scr S k := by
    intro k
    by_cases hk : k = (18 : Fin 27)
    · subst hk; simp [wlDrainStk, Function.update]
    · simp [wlDrainStk, Function.update, hk]
  have hfg : Function.update (wlDrainStk [] scr S) (18 : Fin 27) [] = wlDrainStk [] scr S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (158 : Fin 168), v, wlDrainStk [] scr S⟩ =
      some ⟨none, (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update (wlDrainStk [] scr S) (18 : Fin 27) []⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨none, (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

/-- **E10 exit step-tie** (58→59): chain→idle mode transition (wl_e10_none) at the FLOOR of both chain
    components — `stagesRemaining 58 = 0` and the active drain remainder (H@19) is empty. Discharges the
    inc-4f boundary guard: the exit has no stagesRemaining descent because the lex witness is exhausted,
    not violated. -/
theorem wl_e10_exit_step_tie (v : CCReg) (o : List Bool) (S : Fin 27 → List Bool) :
    (walkPhaseTM.step ⟨some (58 : Fin 168), v, wlE10Stk [] o S⟩ =
      some ⟨some (59 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlE10Stk [] o S⟩) ∧
    (wlStagesRemaining ⟨58, by decide⟩ = 0 ∧
     wlActiveDrainRemainder ⟨58, by decide⟩ (wlE10Stk [] o S) = 0) :=
  ⟨wl_e10_none v o S, by
    refine ⟨rfl, ?_⟩
    simp [wlActiveDrainRemainder, wlDrainSlot, wlDrainSlotAux, wlE10Stk]⟩

/-- **Compute exhaustion step-tie** (41→44): compute→chain mode transition (wl_fused_allnone) at the
    FLOOR of the depletion witness — `wlDepletionL = 0` on the all-empty operand shape. The discharge
    of inc 4k's "termination base" note: the nested depletion argument bottoms out exactly here, and
    chain mode begins fresh (stagesRemaining 44 = 14, drift guard below). -/
theorem wl_fused_allnone_step_tie (v : CCReg) (S : Fin 27 → List Bool) :
    (walkPhaseTM.step ⟨some (41 : Fin 168), v, wlFusedStk [] [] [] S⟩ =
      some ⟨some (44 : Fin 168), (none, none, none, v.2.2.2.1, v.2.2.2.2),
        wlFusedStk [] [] [] S⟩) ∧
    (wlDepletionL (wlFusedStk [] [] [] S) = 0) :=
  ⟨wl_fused_allnone v S, by simp [wlDepletionL_fusedStk]⟩

/-- **Drain exit step-tie** (158→halt): drain→halt termination at the FLOOR of the drain witness —
    |O@18| = 0. Conjoins wl_drain_none with the floor pin; the post-config's label `none` IS the halt. -/
theorem wl_drain_exit_step_tie (v : CCReg) (scr : List Bool) (S : Fin 27 → List Bool) :
    (walkPhaseTM.step ⟨some (158 : Fin 168), v, wlDrainStk [] scr S⟩ =
      some ⟨none, (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), wlDrainStk [] scr S⟩) ∧
    (wlActiveDrainRemainder ⟨158, by decide⟩ (wlDrainStk [] scr S) = 0) :=
  ⟨wl_drain_none v scr S, by
    simp [wlActiveDrainRemainder, wlDrainSlot, wlDrainSlotAux, wlDrainStk]⟩

/-- **First machine-level region-transition tie** (59→161): L-driver exhaustion → CONST_DRAIN_A. The
    transition (wl_ldriver_none) conjoined with: regionOf evaluations (.L → .A per the owner-steered
    boundary calls), the L fuel slot at floor (TMARK@5 = [] — why the exit fires), and the measure-
    component-1 drop `wlPhasesRemaining .A < wlPhasesRemaining .L` (phase 1 < 2). First concrete
    instance of the deferred regionOf+step connection; the pattern the remaining region transitions
    will repeat. -/
theorem wl_ldriver_exit_region_tie (v : CCReg) (S : Fin 27 → List Bool) :
    (walkPhaseTM.step ⟨some (59 : Fin 168), v, wlLDrvStk [] S⟩ =
      some ⟨some (161 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlLDrvStk [] S⟩) ∧
    (regionOf ⟨59, by decide⟩ = .L ∧ regionOf ⟨161, by decide⟩ = .A ∧
     wlFuelRemaining .L (wlLDrvStk [] S) = 0 ∧
     wlPhasesRemaining .A < wlPhasesRemaining .L) :=
  ⟨wl_ldriver_none v S, by
    refine ⟨rfl, rfl, ?_, ?_⟩
    · simp [wlFuelRemaining, wlFuelSlot, wlLDrvStk]
    · exact wlPhasesRemaining_lt_of_phase_lt .L .A (by decide)⟩

/-- drift guards — the compute exit lands at a fresh chain start; region evaluations are definitional. -/
example : wlStagesRemaining ⟨44, by decide⟩ = 14 := rfl
example : regionOf ⟨59, by decide⟩ = .L := rfl
example : regionOf ⟨161, by decide⟩ = .A := rfl

#print axioms wl_drain_none
#print axioms wl_e10_exit_step_tie
#print axioms wl_fused_allnone_step_tie
#print axioms wl_drain_exit_step_tie
#print axioms wl_ldriver_exit_region_tie

-- ================= B.2 inc 4m — reachability substrate + chain advance/branch lex-descent =====
-- (roadmap step 7, KEYSTONE start: cycle-return composition)
--
-- **What this increment lands.** The first pieces of the cycle-return composition — the obligation
-- that turns the landed per-label step-ties into a finite cell path. Three layers:
--
--   1. **Orbit / reachability substrate.** `wlOrbit N cfg` is the orbit monad `(flip bind
--      walkPhaseTM.step)^[N] (some cfg)` — the same monad the peel law (`wl_peel_q_run`) rides.
--      `wlReachesLabel l cfg` asserts some iterate's orbit carries label `l`. `wl_orbit_succ` is the
--      peel-at-one lemma (one machine step extends the orbit by one). This is the statement shape the
--      eventual `walk_terminates` will quantify over; it does NOT yet define `iterateWalk`/`halted`
--      (the §4 statement shape remains deferred — blocker inventory item 5; SUPERSEDED: inc 4q landed
--      `wlHalted`/`wlIterateWalk`/`wlWalkTerminates`).
--
--   2. **Chain measure (§5.1 hybrid, label-resolved).** `wlChainMeasure cfg = lex(stagesRemaining,
--      activeDrainRemainder)` with `wlChainLabel` pinning the chain-cycle labels FIN..E10 = 44..58.
--      This is exactly the §5.1 cellWork hybrid for the E-chain/restore phases; `wl_chain_lex_wf`
--      records its well-foundedness (the order the reachability assembly will induct on).
--
--   3. **Advance/branch-label descent.** `wl_chain_advance_descent` covers the eight chain labels whose
--      EVERY step advances within the chain with a `stagesRemaining` drop — FIN(44) [D-branch],
--      FIN_C(45) [E-branch], E1(49), E2(50), E4(52), E6(54), E7(55), E9(57). Each case invokes a landed
--      step-tie; `cfg'` is INFERRED from the tie's step equation (no hardcoded stacks), and the lex
--      descent is the first-component drop, discharged by kernel `decide` on the concrete stages values.
--      No drain self-loops occur at these labels, so no stack massaging is needed here.
--
-- **What is deliberately NOT landed (next increments).**
--   • Drain-label descent — RESTORE_C(46), RESTORE_S(47), NEWCTR(48), E3(51), E5(53), E8(56), E10(58).
--     These self-loop (some-case: remainder drops, stages constant) or advance/exit (none-case). The
--     some-cases need the stack re-expressed in `wlRCStk`/`wlRSStk`/`wlNCStk`/`wlE3Stk`/… shape
--     (`S = wlXStk (S src) (S dst) S` pointwise) before a tie applies; E10's none-case EXITS to
--     DRIVER(59), outside the chain range, so the full descent conclusion must be the disjunction
--     `cfg'.l = some 59 ∨ (wlChainLabel cfg' ∧ lex-descent)` rather than descent alone.
--   • WF assembly — well-founded induction on `wlChainMeasure` turning per-step descent into
--     `wlReachesLabel 59` for chain configs (the "chain phase is finite" half of cycle return).
--   • Compute-phase nested depletion (§5.1 caveat: RETAIN/COMPUTE deplete nothing, so no flat per-step
--     descent exists at 41..43; the witness is `wlDepletionL` decrease under `wl_depletion_descent_wf`).
--
-- **Evidence gates respected (U-7 / §7).** No termination is claimed and no step-count bound is stated;
-- this increment lands substrate + a verified descent fragment only. The Ctr/register pushes appearing
-- in the tie equations are disposition, never witnesses — the witnesses are the stagesRemaining drops.

/-- Orbit monad: N machine steps from cfg, as an Option (short-circuits on halt). Shared with the peel
    law's `(flip bind walkPhaseTM.step)^[N]` monad. -/
def wlOrbit (N : ℕ) (cfg : walkPhaseTM.Cfg) : Option walkPhaseTM.Cfg :=
  (flip bind walkPhaseTM.step)^[N] (some cfg)

/-- Label carried by the orbit at step N (`none` if the orbit halted before N). -/
def wlOrbitLabel (N : ℕ) (cfg : walkPhaseTM.Cfg) : Option (Fin 168) :=
  (wlOrbit N cfg).bind (fun c => c.l)

/-- Reaches label l: some iterate's orbit has label `some l`. -/
def wlReachesLabel (l : Fin 168) (cfg : walkPhaseTM.Cfg) : Prop :=
  ∃ N, wlOrbitLabel N cfg = some l

/-- **Orbit peel-at-one.** One machine step extends the orbit by one: `wlOrbit (N+1) cfg` is the orbit
    of the step result. The bridge between single-step ties and multi-step reachability. -/
theorem wl_orbit_succ {cfg cfg' : walkPhaseTM.Cfg}
    (h : walkPhaseTM.step cfg = some cfg') (N : ℕ) :
    wlOrbit N.succ cfg = wlOrbit N cfg' := by
  simp only [wlOrbit]
  rw [Function.iterate_succ_apply]
  -- (flip bind step) (some cfg) is defeq to step cfg, so h closes it directly.
  have hbind : (flip bind walkPhaseTM.step) (some cfg) = some cfg' := by
    show walkPhaseTM.step cfg = some cfg'
    exact h
  rw [hbind]

/-- cfg sits at a chain-cycle label (FIN..E10 = 44..58). -/
def wlChainLabel (cfg : walkPhaseTM.Cfg) : Prop :=
  ∃ l : Fin 168, cfg.l = some l ∧ 44 ≤ l.val ∧ l.val ≤ 58

/-- Chain cell-work measure (§5.1 hybrid): lex(stagesRemaining, activeDrainRemainder), label-resolved. -/
def wlChainMeasure (cfg : walkPhaseTM.Cfg) : ℕ × ℕ :=
  match cfg.l with
  | some l => (wlStagesRemaining l, wlActiveDrainRemainder l cfg.stk)
  | none => (0, 0)

/-- Well-foundedness of the chain lex order — the order the reachability assembly will induct on. -/
theorem wl_chain_lex_wf :
    WellFounded (Prod.Lex (· < ·) (· < ·) : ℕ × ℕ → ℕ × ℕ → Prop) := by
  infer_instance

/-- **Chain advance/branch-label descent.** The eight chain labels whose every step advances within the
    chain with a `stagesRemaining` drop: FIN(44), FIN_C(45), E1(49), E2(50), E4(52), E6(54), E7(55),
    E9(57). Each step lands at another chain label with strictly smaller `wlChainMeasure` (first-component
    drop). `cfg'` is inferred from the invoked tie's step equation; the lex descent is discharged by
    kernel `decide` on the concrete stages values. No drain self-loops occur here, so no stack
    massaging is needed — contrast the drain labels (RESTORE/NEWCTR/E3/E5/E8/E10), deferred. -/
theorem wl_chain_advance_descent (l : Fin 168) (v : CCReg) (S : Fin 27 → List Bool)
    (hl : l = (44 : Fin 168) ∨ l = (45 : Fin 168) ∨ l = (49 : Fin 168) ∨ l = (50 : Fin 168) ∨
          l = (52 : Fin 168) ∨ l = (54 : Fin 168) ∨ l = (55 : Fin 168) ∨ l = (57 : Fin 168)) :
    ∃ cfg' : walkPhaseTM.Cfg,
      walkPhaseTM.step ⟨some l, v, S⟩ = some cfg' ∧
      wlChainLabel cfg' ∧
      Prod.Lex (· < ·) (· < ·) (wlChainMeasure cfg') (wlChainMeasure ⟨some l, v, S⟩) := by
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- FIN(44): branch on register component D (4th).
    rcases v with ⟨A, B, C, D, E⟩
    cases D
    · have ht := wl_fin_false_step_tie A B C E S
      refine ⟨_, ht.1, ⟨45, rfl, by decide, by decide⟩, ?_⟩
      simp only [wlChainMeasure, Prod.lex_iff]
      exact Or.inl (by decide)
    · have ht := wl_fin_true_step_tie A B C E S
      refine ⟨_, ht.1, ⟨45, rfl, by decide, by decide⟩, ?_⟩
      simp only [wlChainMeasure, Prod.lex_iff]
      exact Or.inl (by decide)
  · -- FIN_C(45): branch on register component E (5th).
    rcases v with ⟨A, B, C, D, E⟩
    cases E
    · have ht := wl_fin_c_false_step_tie A B C D S
      refine ⟨_, ht.1, ⟨46, rfl, by decide, by decide⟩, ?_⟩
      simp only [wlChainMeasure, Prod.lex_iff]
      exact Or.inl (by decide)
    · have ht := wl_fin_c_true_step_tie A B C D S
      refine ⟨_, ht.1, ⟨46, rfl, by decide, by decide⟩, ?_⟩
      simp only [wlChainMeasure, Prod.lex_iff]
      exact Or.inl (by decide)
  · -- E1(49): unconditional push-tag advance (49→50).
    have ht := wl_e1_step_tie v S
    refine ⟨_, ht.1, ⟨50, rfl, by decide, by decide⟩, ?_⟩
    simp only [wlChainMeasure, Prod.lex_iff]
    exact Or.inl (by decide)
  · -- E2(50): unconditional push-tag advance (50→51).
    have ht := wl_e2_step_tie v S
    refine ⟨_, ht.1, ⟨51, rfl, by decide, by decide⟩, ?_⟩
    simp only [wlChainMeasure, Prod.lex_iff]
    exact Or.inl (by decide)
  · -- E4(52): unconditional push-tag advance (52→53).
    have ht := wl_e4_step_tie v S
    refine ⟨_, ht.1, ⟨53, rfl, by decide, by decide⟩, ?_⟩
    simp only [wlChainMeasure, Prod.lex_iff]
    exact Or.inl (by decide)
  · -- E6(54): unconditional push-tag advance (54→55).
    have ht := wl_e6_step_tie v S
    refine ⟨_, ht.1, ⟨55, rfl, by decide, by decide⟩, ?_⟩
    simp only [wlChainMeasure, Prod.lex_iff]
    exact Or.inl (by decide)
  · -- E7(55): unconditional push-tag advance (55→56).
    have ht := wl_e7_step_tie v S
    refine ⟨_, ht.1, ⟨56, rfl, by decide, by decide⟩, ?_⟩
    simp only [wlChainMeasure, Prod.lex_iff]
    exact Or.inl (by decide)
  · -- E9(57): unconditional push-tag advance (57→58).
    have ht := wl_e9_step_tie v S
    refine ⟨_, ht.1, ⟨58, rfl, by decide, by decide⟩, ?_⟩
    simp only [wlChainMeasure, Prod.lex_iff]
    exact Or.inl (by decide)

/-- drift guards — orbit substrate is definitional; chain measure reduces on concrete labels. -/
example (cfg : walkPhaseTM.Cfg) : wlOrbit 0 cfg = some cfg := rfl
example : wlStagesRemaining ⟨44, by decide⟩ = 14 := rfl
example : wlStagesRemaining ⟨58, by decide⟩ = 0 := rfl

#print axioms wl_orbit_succ
#print axioms wl_chain_lex_wf
#print axioms wl_chain_advance_descent

-- ================= B.2 inc 4n — drain-label descent (roadmap step 7, keystone: cycle-return) =================
-- The seven chain DRAIN labels — RESTORE_C(46), RESTORE_S(47), NEWCTR(48), E3(51), E5(53), E8(56),
-- E10(58). Unlike inc 4m's advance/branch labels, drain labels SELF-LOOP while their source slot is
-- nonempty (burning wlActiveDrainRemainder) and advance only when it exhausts; E10's exhaustion EXITS
-- the chain to DRIVER(59). U-7: the Ctr/SumC pushes are evidence of progress, NEVER the witness — the
-- witnesses are source-slot remainder decreases (some-step) and stagesRemaining drops (none-step).
--
-- Each label gets three facts, all sorryAx-free:
--   * wl_*_descent_shaped — descent for stacks already in wlXStk src dst S form; case-split on src
--     ([] vs b::rest) so the landed step-ties apply directly (no massaging rewrites). The per-label core.
--   * wl*Stk_eta — any stack is wlXStk-shaped at its source/dest slots (pointwise bridge).
--   * wl_*_descent — arbitrary-stack wrapper (eta + rewrite transport), matching inc 4m's advance-lemma
--     interface: the uniform "chain config exits-to-59 or lex-descends" picture.
--
-- Conclusion: `cfg'.l = some 59 ∨ (wlChainLabel cfg' ∧ Prod.Lex wlChainMeasure descent)`. The exit
-- disjunct fires only for E10-none (chain→idle mode transition; both measure components are 0 there,
-- pinned by wl_e10_exit_step_tie). WF assembly (well-founded induction on wlChainMeasure → wlReachesLabel
-- 59) and the compute nested-depletion argument remain deferred to focused follow-ups.

-- ---------- RESTORE_C (46): Rc@24 → CONST@16 ----------
theorem wl_restore_c_descent_shaped (v : CCReg) (src dst : List Bool) (S : Fin 27 → List Bool) :
    ∃ cfg' : walkPhaseTM.Cfg,
      walkPhaseTM.step ⟨some (46 : Fin 168), v, wlRCStk src dst S⟩ = some cfg' ∧
      (cfg'.l = some (59 : Fin 168) ∨
       (wlChainLabel cfg' ∧
        Prod.Lex (· < ·) (· < ·) (wlChainMeasure cfg')
          (wlChainMeasure ⟨some (46 : Fin 168), v, wlRCStk src dst S⟩))) := by
  cases src with
  | nil =>
    have htie := wl_restore_c_none_step_tie v dst S
    refine ⟨_, htie.1, Or.inr ⟨⟨47, rfl, by decide, by decide⟩, ?_⟩⟩
    simp only [wlChainMeasure, Prod.lex_iff]
    exact Or.inl (by decide)
  | cons b rest =>
    have htie := wl_restore_c_some_step_tie v b rest dst S
    refine ⟨_, htie.1, Or.inr ⟨⟨46, rfl, by decide, by decide⟩, ?_⟩⟩
    simp only [wlChainMeasure, Prod.lex_iff]
    exact Or.inr ⟨trivial, htie.2⟩

-- ---------- RESTORE_S (47): Rs@25 → STR@14 ----------
theorem wl_restore_s_descent_shaped (v : CCReg) (src dst : List Bool) (S : Fin 27 → List Bool) :
    ∃ cfg' : walkPhaseTM.Cfg,
      walkPhaseTM.step ⟨some (47 : Fin 168), v, wlRSStk src dst S⟩ = some cfg' ∧
      (cfg'.l = some (59 : Fin 168) ∨
       (wlChainLabel cfg' ∧
        Prod.Lex (· < ·) (· < ·) (wlChainMeasure cfg')
          (wlChainMeasure ⟨some (47 : Fin 168), v, wlRSStk src dst S⟩))) := by
  cases src with
  | nil =>
    have htie := wl_restore_s_none_step_tie v dst S
    refine ⟨_, htie.1, Or.inr ⟨⟨48, rfl, by decide, by decide⟩, ?_⟩⟩
    simp only [wlChainMeasure, Prod.lex_iff]
    exact Or.inl (by decide)
  | cons b rest =>
    have htie := wl_restore_s_some_step_tie v b rest dst S
    refine ⟨_, htie.1, Or.inr ⟨⟨47, rfl, by decide, by decide⟩, ?_⟩⟩
    simp only [wlChainMeasure, Prod.lex_iff]
    exact Or.inr ⟨trivial, htie.2⟩

-- ---------- NEWCTR (48): SumC@21 → Ctr@17 ----------
theorem wl_newctr_descent_shaped (v : CCReg) (src dst : List Bool) (S : Fin 27 → List Bool) :
    ∃ cfg' : walkPhaseTM.Cfg,
      walkPhaseTM.step ⟨some (48 : Fin 168), v, wlNCStk src dst S⟩ = some cfg' ∧
      (cfg'.l = some (59 : Fin 168) ∨
       (wlChainLabel cfg' ∧
        Prod.Lex (· < ·) (· < ·) (wlChainMeasure cfg')
          (wlChainMeasure ⟨some (48 : Fin 168), v, wlNCStk src dst S⟩))) := by
  cases src with
  | nil =>
    have htie := wl_newctr_none_step_tie v dst S
    refine ⟨_, htie.1, Or.inr ⟨⟨49, rfl, by decide, by decide⟩, ?_⟩⟩
    simp only [wlChainMeasure, Prod.lex_iff]
    exact Or.inl (by decide)
  | cons b rest =>
    have htie := wl_newctr_some_step_tie v b rest dst S
    refine ⟨_, htie.1, Or.inr ⟨⟨48, rfl, by decide, by decide⟩, ?_⟩⟩
    simp only [wlChainMeasure, Prod.lex_iff]
    exact Or.inr ⟨trivial, htie.2⟩

-- ---------- E3 (51): lenS@23 → O@18 ----------
theorem wl_e3_descent_shaped (v : CCReg) (src dst : List Bool) (S : Fin 27 → List Bool) :
    ∃ cfg' : walkPhaseTM.Cfg,
      walkPhaseTM.step ⟨some (51 : Fin 168), v, wlE3Stk src dst S⟩ = some cfg' ∧
      (cfg'.l = some (59 : Fin 168) ∨
       (wlChainLabel cfg' ∧
        Prod.Lex (· < ·) (· < ·) (wlChainMeasure cfg')
          (wlChainMeasure ⟨some (51 : Fin 168), v, wlE3Stk src dst S⟩))) := by
  cases src with
  | nil =>
    have htie := wl_e3_none_step_tie v dst S
    refine ⟨_, htie.1, Or.inr ⟨⟨52, rfl, by decide, by decide⟩, ?_⟩⟩
    simp only [wlChainMeasure, Prod.lex_iff]
    exact Or.inl (by decide)
  | cons b rest =>
    have htie := wl_e3_some_step_tie v b rest dst S
    refine ⟨_, htie.1, Or.inr ⟨⟨51, rfl, by decide, by decide⟩, ?_⟩⟩
    simp only [wlChainMeasure, Prod.lex_iff]
    exact Or.inr ⟨trivial, htie.2⟩

-- ---------- E5 (53): SumS@20 → O@18 ----------
theorem wl_e5_descent_shaped (v : CCReg) (src dst : List Bool) (S : Fin 27 → List Bool) :
    ∃ cfg' : walkPhaseTM.Cfg,
      walkPhaseTM.step ⟨some (53 : Fin 168), v, wlE5Stk src dst S⟩ = some cfg' ∧
      (cfg'.l = some (59 : Fin 168) ∨
       (wlChainLabel cfg' ∧
        Prod.Lex (· < ·) (· < ·) (wlChainMeasure cfg')
          (wlChainMeasure ⟨some (53 : Fin 168), v, wlE5Stk src dst S⟩))) := by
  cases src with
  | nil =>
    have htie := wl_e5_none_step_tie v dst S
    refine ⟨_, htie.1, Or.inr ⟨⟨54, rfl, by decide, by decide⟩, ?_⟩⟩
    simp only [wlChainMeasure, Prod.lex_iff]
    exact Or.inl (by decide)
  | cons b rest =>
    have htie := wl_e5_some_step_tie v b rest dst S
    refine ⟨_, htie.1, Or.inr ⟨⟨53, rfl, by decide, by decide⟩, ?_⟩⟩
    simp only [wlChainMeasure, Prod.lex_iff]
    exact Or.inr ⟨trivial, htie.2⟩

-- ---------- E8 (56): lenH@22 → O@18 ----------
theorem wl_e8_descent_shaped (v : CCReg) (src dst : List Bool) (S : Fin 27 → List Bool) :
    ∃ cfg' : walkPhaseTM.Cfg,
      walkPhaseTM.step ⟨some (56 : Fin 168), v, wlE8Stk src dst S⟩ = some cfg' ∧
      (cfg'.l = some (59 : Fin 168) ∨
       (wlChainLabel cfg' ∧
        Prod.Lex (· < ·) (· < ·) (wlChainMeasure cfg')
          (wlChainMeasure ⟨some (56 : Fin 168), v, wlE8Stk src dst S⟩))) := by
  cases src with
  | nil =>
    have htie := wl_e8_none_step_tie v dst S
    refine ⟨_, htie.1, Or.inr ⟨⟨57, rfl, by decide, by decide⟩, ?_⟩⟩
    simp only [wlChainMeasure, Prod.lex_iff]
    exact Or.inl (by decide)
  | cons b rest =>
    have htie := wl_e8_some_step_tie v b rest dst S
    refine ⟨_, htie.1, Or.inr ⟨⟨56, rfl, by decide, by decide⟩, ?_⟩⟩
    simp only [wlChainMeasure, Prod.lex_iff]
    exact Or.inr ⟨trivial, htie.2⟩

-- ---------- E10 (58): head@19 → O@18; none-case EXITS to DRIVER(59) ----------
theorem wl_e10_descent_shaped (v : CCReg) (src dst : List Bool) (S : Fin 27 → List Bool) :
    ∃ cfg' : walkPhaseTM.Cfg,
      walkPhaseTM.step ⟨some (58 : Fin 168), v, wlE10Stk src dst S⟩ = some cfg' ∧
      (cfg'.l = some (59 : Fin 168) ∨
       (wlChainLabel cfg' ∧
        Prod.Lex (· < ·) (· < ·) (wlChainMeasure cfg')
          (wlChainMeasure ⟨some (58 : Fin 168), v, wlE10Stk src dst S⟩))) := by
  cases src with
  | nil =>
    -- source empty → EXITS the chain to DRIVER(59). Mode transition, no lex descent.
    have htie := wl_e10_exit_step_tie v dst S
    refine ⟨_, htie.1, Or.inl rfl⟩
  | cons b rest =>
    have htie := wl_e10_some_step_tie v b rest dst S
    refine ⟨_, htie.1, Or.inr ⟨⟨58, rfl, by decide, by decide⟩, ?_⟩⟩
    simp only [wlChainMeasure, Prod.lex_iff]
    exact Or.inr ⟨trivial, htie.2⟩

-- ================= arbitrary-stack wrappers (eta bridge + rewrite transport) =================

-- E3 stack eta: any stack is wlE3Stk-shaped at its source/dest slots.
theorem wlE3Stk_eta (S : Fin 27 → List Bool) : wlE3Stk (S 23) (S 18) S = S := by
  funext k
  simp only [wlE3Stk]
  by_cases h23 : k = (23 : Fin 27) <;> by_cases h18 : k = (18 : Fin 27) <;> simp [h23, h18]

-- E3(51) drain descent, ARBITRARY stack (matches inc 4m advance-lemma interface).
theorem wl_e3_descent (v : CCReg) (S : Fin 27 → List Bool) :
    ∃ cfg' : walkPhaseTM.Cfg,
      walkPhaseTM.step ⟨some (51 : Fin 168), v, S⟩ = some cfg' ∧
      (cfg'.l = some (59 : Fin 168) ∨
       (wlChainLabel cfg' ∧
        Prod.Lex (· < ·) (· < ·) (wlChainMeasure cfg')
          (wlChainMeasure ⟨some (51 : Fin 168), v, S⟩))) := by
  have hshaped := wl_e3_descent_shaped v (S 23) (S 18) S
  have heta : wlE3Stk (S 23) (S 18) S = S := wlE3Stk_eta S
  obtain ⟨cfg', hstep, hdesc⟩ := hshaped
  refine ⟨cfg', ?_, ?_⟩
  · rw [heta] at hstep; exact hstep
  · rw [heta] at hdesc; exact hdesc

#print axioms wl_e3_descent
#print axioms wlE3Stk_eta

-- ---------- RESTORE_C (46) arbitrary wrapper ----------
theorem wlRCStk_eta (S : Fin 27 → List Bool) : wlRCStk (S 24) (S 16) S = S := by
  funext k
  simp only [wlRCStk]
  by_cases h24 : k = (24 : Fin 27) <;> by_cases h16 : k = (16 : Fin 27) <;> simp [h24, h16]

theorem wl_restore_c_descent (v : CCReg) (S : Fin 27 → List Bool) :
    ∃ cfg' : walkPhaseTM.Cfg,
      walkPhaseTM.step ⟨some (46 : Fin 168), v, S⟩ = some cfg' ∧
      (cfg'.l = some (59 : Fin 168) ∨
       (wlChainLabel cfg' ∧
        Prod.Lex (· < ·) (· < ·) (wlChainMeasure cfg')
          (wlChainMeasure ⟨some (46 : Fin 168), v, S⟩))) := by
  have hshaped := wl_restore_c_descent_shaped v (S 24) (S 16) S
  have heta : wlRCStk (S 24) (S 16) S = S := wlRCStk_eta S
  obtain ⟨cfg', hstep, hdesc⟩ := hshaped
  refine ⟨cfg', ?_, ?_⟩
  · rw [heta] at hstep; exact hstep
  · rw [heta] at hdesc; exact hdesc

-- ---------- RESTORE_S (47) arbitrary wrapper ----------
theorem wlRSStk_eta (S : Fin 27 → List Bool) : wlRSStk (S 25) (S 14) S = S := by
  funext k
  simp only [wlRSStk]
  by_cases h25 : k = (25 : Fin 27) <;> by_cases h14 : k = (14 : Fin 27) <;> simp [h25, h14]

theorem wl_restore_s_descent (v : CCReg) (S : Fin 27 → List Bool) :
    ∃ cfg' : walkPhaseTM.Cfg,
      walkPhaseTM.step ⟨some (47 : Fin 168), v, S⟩ = some cfg' ∧
      (cfg'.l = some (59 : Fin 168) ∨
       (wlChainLabel cfg' ∧
        Prod.Lex (· < ·) (· < ·) (wlChainMeasure cfg')
          (wlChainMeasure ⟨some (47 : Fin 168), v, S⟩))) := by
  have hshaped := wl_restore_s_descent_shaped v (S 25) (S 14) S
  have heta : wlRSStk (S 25) (S 14) S = S := wlRSStk_eta S
  obtain ⟨cfg', hstep, hdesc⟩ := hshaped
  refine ⟨cfg', ?_, ?_⟩
  · rw [heta] at hstep; exact hstep
  · rw [heta] at hdesc; exact hdesc

-- ---------- NEWCTR (48) arbitrary wrapper ----------
theorem wlNCStk_eta (S : Fin 27 → List Bool) : wlNCStk (S 21) (S 17) S = S := by
  funext k
  simp only [wlNCStk]
  by_cases h21 : k = (21 : Fin 27) <;> by_cases h17 : k = (17 : Fin 27) <;> simp [h21, h17]

theorem wl_newctr_descent (v : CCReg) (S : Fin 27 → List Bool) :
    ∃ cfg' : walkPhaseTM.Cfg,
      walkPhaseTM.step ⟨some (48 : Fin 168), v, S⟩ = some cfg' ∧
      (cfg'.l = some (59 : Fin 168) ∨
       (wlChainLabel cfg' ∧
        Prod.Lex (· < ·) (· < ·) (wlChainMeasure cfg')
          (wlChainMeasure ⟨some (48 : Fin 168), v, S⟩))) := by
  have hshaped := wl_newctr_descent_shaped v (S 21) (S 17) S
  have heta : wlNCStk (S 21) (S 17) S = S := wlNCStk_eta S
  obtain ⟨cfg', hstep, hdesc⟩ := hshaped
  refine ⟨cfg', ?_, ?_⟩
  · rw [heta] at hstep; exact hstep
  · rw [heta] at hdesc; exact hdesc

-- ---------- E5 (53) arbitrary wrapper ----------
theorem wlE5Stk_eta (S : Fin 27 → List Bool) : wlE5Stk (S 20) (S 18) S = S := by
  funext k
  simp only [wlE5Stk]
  by_cases h20 : k = (20 : Fin 27) <;> by_cases h18 : k = (18 : Fin 27) <;> simp [h20, h18]

theorem wl_e5_descent (v : CCReg) (S : Fin 27 → List Bool) :
    ∃ cfg' : walkPhaseTM.Cfg,
      walkPhaseTM.step ⟨some (53 : Fin 168), v, S⟩ = some cfg' ∧
      (cfg'.l = some (59 : Fin 168) ∨
       (wlChainLabel cfg' ∧
        Prod.Lex (· < ·) (· < ·) (wlChainMeasure cfg')
          (wlChainMeasure ⟨some (53 : Fin 168), v, S⟩))) := by
  have hshaped := wl_e5_descent_shaped v (S 20) (S 18) S
  have heta : wlE5Stk (S 20) (S 18) S = S := wlE5Stk_eta S
  obtain ⟨cfg', hstep, hdesc⟩ := hshaped
  refine ⟨cfg', ?_, ?_⟩
  · rw [heta] at hstep; exact hstep
  · rw [heta] at hdesc; exact hdesc

-- ---------- E8 (56) arbitrary wrapper ----------
theorem wlE8Stk_eta (S : Fin 27 → List Bool) : wlE8Stk (S 22) (S 18) S = S := by
  funext k
  simp only [wlE8Stk]
  by_cases h22 : k = (22 : Fin 27) <;> by_cases h18 : k = (18 : Fin 27) <;> simp [h22, h18]

theorem wl_e8_descent (v : CCReg) (S : Fin 27 → List Bool) :
    ∃ cfg' : walkPhaseTM.Cfg,
      walkPhaseTM.step ⟨some (56 : Fin 168), v, S⟩ = some cfg' ∧
      (cfg'.l = some (59 : Fin 168) ∨
       (wlChainLabel cfg' ∧
        Prod.Lex (· < ·) (· < ·) (wlChainMeasure cfg')
          (wlChainMeasure ⟨some (56 : Fin 168), v, S⟩))) := by
  have hshaped := wl_e8_descent_shaped v (S 22) (S 18) S
  have heta : wlE8Stk (S 22) (S 18) S = S := wlE8Stk_eta S
  obtain ⟨cfg', hstep, hdesc⟩ := hshaped
  refine ⟨cfg', ?_, ?_⟩
  · rw [heta] at hstep; exact hstep
  · rw [heta] at hdesc; exact hdesc

-- ---------- E10 (58) arbitrary wrapper ----------
theorem wlE10Stk_eta (S : Fin 27 → List Bool) : wlE10Stk (S 19) (S 18) S = S := by
  funext k
  simp only [wlE10Stk]
  by_cases h19 : k = (19 : Fin 27) <;> by_cases h18 : k = (18 : Fin 27) <;> simp [h19, h18]

theorem wl_e10_descent (v : CCReg) (S : Fin 27 → List Bool) :
    ∃ cfg' : walkPhaseTM.Cfg,
      walkPhaseTM.step ⟨some (58 : Fin 168), v, S⟩ = some cfg' ∧
      (cfg'.l = some (59 : Fin 168) ∨
       (wlChainLabel cfg' ∧
        Prod.Lex (· < ·) (· < ·) (wlChainMeasure cfg')
          (wlChainMeasure ⟨some (58 : Fin 168), v, S⟩))) := by
  have hshaped := wl_e10_descent_shaped v (S 19) (S 18) S
  have heta : wlE10Stk (S 19) (S 18) S = S := wlE10Stk_eta S
  obtain ⟨cfg', hstep, hdesc⟩ := hshaped
  refine ⟨cfg', ?_, ?_⟩
  · rw [heta] at hstep; exact hstep
  · rw [heta] at hdesc; exact hdesc

#print axioms wlRCStk_eta
#print axioms wl_restore_c_descent
#print axioms wlRSStk_eta
#print axioms wl_restore_s_descent
#print axioms wlNCStk_eta
#print axioms wl_newctr_descent
#print axioms wlE5Stk_eta
#print axioms wl_e5_descent
#print axioms wlE8Stk_eta
#print axioms wl_e8_descent
#print axioms wlE10Stk_eta
#print axioms wl_e10_descent

#print axioms wl_restore_c_descent_shaped
#print axioms wl_restore_s_descent_shaped
#print axioms wl_newctr_descent_shaped
#print axioms wl_e3_descent_shaped
#print axioms wl_e5_descent_shaped
#print axioms wl_e8_descent_shaped
#print axioms wl_e10_descent_shaped

-- ================= B.2 inc 4o — WF assembly: chain phase reaches DRIVER(59) (roadmap step 7 keystone) =================
-- The well-founded assembly that turns the landed per-label descent (inc 4m advance/branch + inc 4n
-- drain) into multi-step reachability: every chain config (FIN..E10 = 44..58) reaches DRIVER(59).
-- This is the "chain phase is finite" half of cycle return — and the first well-founded induction in
-- the WalkLedger track (the prior WF facts wl_measure_order_wf / wl_depletion_descent_wf were
-- statements only; nothing consumed them until now).
--
-- **What this increment lands.** Four layers, all sorryAx-free:
--   1. Orbit-composition bridges. `wl_reaches_of_step` (descend branch: one step + successor
--      reachability lifts back through the peel law) and `wl_reaches_driver_of_exit` (exit branch:
--      one step to a DRIVER-labelled config reaches 59 in one step). These are the inductive glue.
--   2. `wl_chain_label_cases_all`: the finite 15-way label case-split, kernel `decide` under a local
--      maxRecDepth bump (sanctioned pattern; no native_decide). Routes each chain label to its tie.
--   3. `wl_chain_step_descent`: combined per-step descent over all 15 chain labels — advance labels
--      route to inc 4m's `wl_chain_advance_descent` (Or-chain hypothesis discharged by `decide`),
--      drain labels to inc 4n's arbitrary-stack wrappers. Conclusion is the disjunction
--      `cfg'.l = some 59 ∨ (wlChainLabel cfg' ∧ Prod.Lex wlChainMeasure descent)`.
--   4. `wl_chain_reaches_driver`: the assembly itself — `WellFounded.fix` on the pullback of the
--      chain lex order onto configs (`Prod.Lex` of `wlChainMeasure`, WF by `infer_instance`). The IH
--      orientation matches descent: `r cfg' cfg` iff `wlChainMeasure cfg' <lex wlChainMeasure cfg`.
--
-- **Evidence gates respected (U-7 / §7).** This lands REACHABILITY of DRIVER(59) from chain configs —
-- NOT a termination claim and NOT a step-count bound. The full `walk_terminates` statement still needs
-- the compute-phase nested depletion (§5.1 caveat: RETAIN/COMPUTE at 41..43 sit outside the chain range
-- 44..58 and ride `wlDepletionL`, not this lex order) — LANDED by inc 4p-C — plus the `iterateWalk`/
-- `halted` definitions (§4 shape, blocker inventory item 5) — LANDED by inc 4q. What remains are the
-- descent obligations (cycle-return composition, region transitions). The Ctr/register pushes in the tie
-- equations remain disposition, never witnesses — the witnesses are stagesRemaining / drain-remainder drops.
-- ===== Layer 1: orbit-composition bridges (single-step descent -> multi-step reachability) =====

theorem wl_reaches_of_step {l : Fin 168} {cfg cfg' : walkPhaseTM.Cfg}
    (hstep : walkPhaseTM.step cfg = some cfg')
    (h : wlReachesLabel l cfg') : wlReachesLabel l cfg := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N + 1, ?_⟩
  simp only [wlOrbitLabel]
  have hpeel : wlOrbit (N + 1) cfg = wlOrbit N cfg' := wl_orbit_succ hstep N
  rw [hpeel]
  exact hN

theorem wl_reaches_driver_of_exit {cfg cfg' : walkPhaseTM.Cfg}
    (hstep : walkPhaseTM.step cfg = some cfg')
    (hl : cfg'.l = some (59 : Fin 168)) : wlReachesLabel (59 : Fin 168) cfg := by
  refine ⟨1, ?_⟩
  simp only [wlOrbitLabel]
  have h1 : wlOrbit 1 cfg = some cfg' := by
    have hp := wl_orbit_succ hstep 0
    simpa [wlOrbit] using hp
  rw [h1]
  exact hl

-- ===== Layer 2: chain label case-split (finite decidable; kernel decide + maxRecDepth) =====

set_option maxRecDepth 40000 in
theorem wl_chain_label_cases_all : ∀ (l : Fin 168), 44 ≤ l.val → l.val ≤ 58 →
    l = (44 : Fin 168) ∨ l = 45 ∨ l = 46 ∨ l = 47 ∨ l = 48 ∨ l = 49 ∨ l = 50 ∨
    l = 51 ∨ l = 52 ∨ l = 53 ∨ l = 54 ∨ l = 55 ∨ l = 56 ∨ l = 57 ∨ l = 58 := by
  decide

-- ===== Layer 3: combined chain step-descent (dispatch over the 15 chain labels) =====

theorem wl_chain_step_descent (cfg : walkPhaseTM.Cfg) (hchain : wlChainLabel cfg) :
    ∃ cfg' : walkPhaseTM.Cfg,
      walkPhaseTM.step cfg = some cfg' ∧
      (cfg'.l = some (59 : Fin 168) ∨
       (wlChainLabel cfg' ∧ Prod.Lex (· < ·) (· < ·) (wlChainMeasure cfg') (wlChainMeasure cfg))) := by
  rcases cfg with ⟨l0, v, S⟩
  obtain ⟨l, hl, hlo, hhi⟩ := hchain
  have hl' : l0 = some l := by simpa using hl
  subst hl'
  have hcases := wl_chain_label_cases_all l hlo hhi
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- 44 FIN (advance, D-branch)
    obtain ⟨cfg', hstep, hc, hlex⟩ := wl_chain_advance_descent (44 : Fin 168) v S (by decide)
    exact ⟨cfg', hstep, Or.inr ⟨hc, hlex⟩⟩
  · -- 45 FIN_C (advance, E-branch)
    obtain ⟨cfg', hstep, hc, hlex⟩ := wl_chain_advance_descent (45 : Fin 168) v S (by decide)
    exact ⟨cfg', hstep, Or.inr ⟨hc, hlex⟩⟩
  · -- 46 RESTORE_C (drain)
    exact wl_restore_c_descent v S
  · -- 47 RESTORE_S (drain)
    exact wl_restore_s_descent v S
  · -- 48 NEWCTR (drain)
    exact wl_newctr_descent v S
  · -- 49 E1 (advance)
    obtain ⟨cfg', hstep, hc, hlex⟩ := wl_chain_advance_descent (49 : Fin 168) v S (by decide)
    exact ⟨cfg', hstep, Or.inr ⟨hc, hlex⟩⟩
  · -- 50 E2 (advance)
    obtain ⟨cfg', hstep, hc, hlex⟩ := wl_chain_advance_descent (50 : Fin 168) v S (by decide)
    exact ⟨cfg', hstep, Or.inr ⟨hc, hlex⟩⟩
  · -- 51 E3 (drain)
    exact wl_e3_descent v S
  · -- 52 E4 (advance)
    obtain ⟨cfg', hstep, hc, hlex⟩ := wl_chain_advance_descent (52 : Fin 168) v S (by decide)
    exact ⟨cfg', hstep, Or.inr ⟨hc, hlex⟩⟩
  · -- 53 E5 (drain)
    exact wl_e5_descent v S
  · -- 54 E6 (advance)
    obtain ⟨cfg', hstep, hc, hlex⟩ := wl_chain_advance_descent (54 : Fin 168) v S (by decide)
    exact ⟨cfg', hstep, Or.inr ⟨hc, hlex⟩⟩
  · -- 55 E7 (advance)
    obtain ⟨cfg', hstep, hc, hlex⟩ := wl_chain_advance_descent (55 : Fin 168) v S (by decide)
    exact ⟨cfg', hstep, Or.inr ⟨hc, hlex⟩⟩
  · -- 56 E8 (drain)
    exact wl_e8_descent v S
  · -- 57 E9 (advance)
    obtain ⟨cfg', hstep, hc, hlex⟩ := wl_chain_advance_descent (57 : Fin 168) v S (by decide)
    exact ⟨cfg', hstep, Or.inr ⟨hc, hlex⟩⟩
  · -- 58 E10 (drain; none-case exits to DRIVER 59)
    exact wl_e10_descent v S

-- ===== Layer 4: the well-founded assembly =====

theorem wl_chain_reaches_driver : ∀ (cfg : walkPhaseTM.Cfg), wlChainLabel cfg →
    wlReachesLabel (59 : Fin 168) cfg := by
  intro cfg
  have hwf : WellFounded (fun c1 c2 : walkPhaseTM.Cfg =>
      Prod.Lex (· < ·) (· < ·) (wlChainMeasure c1) (wlChainMeasure c2)) := by infer_instance
  exact hwf.fix (C := fun cfg => wlChainLabel cfg → wlReachesLabel (59 : Fin 168) cfg)
    (fun cfg ih hchain => by
      obtain ⟨cfg', hstep, hdesc⟩ := wl_chain_step_descent cfg hchain
      cases hdesc with
      | inl hexit => exact wl_reaches_driver_of_exit hstep hexit
      | inr hdesc' =>
        obtain ⟨hchain', hlex⟩ := hdesc'
        exact wl_reaches_of_step hstep (ih cfg' hlex hchain'))
    cfg

#print axioms wl_reaches_of_step
#print axioms wl_reaches_driver_of_exit
#print axioms wl_chain_label_cases_all
#print axioms wl_chain_step_descent
#print axioms wl_chain_reaches_driver

-- ================= B.2 inc 4p-C — compute-phase nested-depletion WF assembly (sub-inc C) =================
-- **What this increment lands.** The §5.1 compute-loop termination argument, sorryAx-free:
--   1. `wl_reaches_of_exit` — generalized one-step exit bridge (inc 4o's DRIVER-only bridge, label
--      generalized): a step into an `l`-labelled config reaches `l` in one orbit step.
--   2. μ-routing ties: `wl_retain_routes_compute` (every RETAIN(42) step lands at COMPUTE(43); all four
--      δ branches end in goto 43) and `wl_compute_routes_fused` (COMPUTE(43) self-loops to FUSED(41),
--      riding inc 4p's `wl_compute_neutral`). Neither routing label touches a wlDepletionL operand:
--      depletion is invariant — μ-neutral.
--   3. `wl_fused_step_cases` — eight-pattern FUSED(41) step-case lemma over arbitrary stacks:
--      mirror-shape rewrite + emptiness case-split routes each pattern to its inc 4p-A tie; conclusion
--      exposes successor components and disjoins exit-to-FIN(44) vs RETAIN(42)-with-strict-drop.
--   4. `wl_fused_reaches_fin` — the nested WF assembly: strong induction on a bound above wlDepletionL;
--      each FUSED step either exits or drops the measure and routes back through the μ-neutral pair to
--      a FUSED config with strictly smaller measure — the IH re-applies at the original bound.
--   5. `wl_compute_reaches_fin` — headline: every compute-phase config (wlComputeLabel: 41/42/43)
--      reaches FIN(44).
--
-- **Architecture note.** Component lemmas are stated over explicit `(v : CCReg) (S : Fin 27 → List Bool)`
-- with successor components EXPOSED (reg'/stk'), so routing chains without opacity; opaque-cfg consumers
-- bridge by defeq (K ≡ Fin 27, Γ ≡ Bool), exactly as inc 4o's `wl_chain_step_descent` does. RETAIN's
-- proof case-splits reg A/B/C into eight concrete shapes — δ's dependent push-match resolves only when
-- the register is concrete (the stuck-match form does not unify with a plain match under rfl).
--
-- **Evidence gates respected (U-7 / §5.1).** This lands REACHABILITY of FIN(44) from compute-phase
-- configs — NOT a termination claim and NOT a step-count bound. The Ctr/register pushes in the tie
-- equations remain disposition, never witnesses — the witness is the wlDepletionL drop at each FUSED
-- pop. Still outstanding for `walk_terminates`: the descent obligations (cycle-return composition,
-- region transitions) and the B.4 ledger bound; the §4 statement shape itself landed in inc 4q
-- (`wlHalted`/`wlIterateWalk`/`wlWalkTerminates`). B.2/B.3/B.3′/B.4 remain separate claims
-- (line-4640 discipline).

/-- **Generalized one-step exit bridge** (inc 4o's `wl_reaches_driver_of_exit` with the label
    generalized): a step into a config carrying label `l` reaches `l` in one orbit step. Orbit-composition
    glue for the compute-phase assembly; mirrors the inc 4o peel-law proof verbatim. -/
theorem wl_reaches_of_exit {cfg cfg' : walkPhaseTM.Cfg} {l : Fin 168}
    (hstep : walkPhaseTM.step cfg = some cfg') (hl : cfg'.l = some l) :
    wlReachesLabel l cfg := by
  refine ⟨1, ?_⟩
  simp only [wlOrbitLabel]
  have h1 : wlOrbit 1 cfg = some cfg' := by
    have hp := wl_orbit_succ hstep 0
    simpa [wlOrbit] using hp
  rw [h1]
  exact hl

/-- **RETAIN μ-routing tie (label 42).** Every RETAIN step lands at COMPUTE(43) and leaves
    `wlDepletionL` invariant. δ WalkPhase.lean: the four branch outcomes (reg B/C emptiness) all end in
    goto 43; the pushes touch H@19 / lenH@22 / Rc@24 / Rs@25 — none is a wlDepletionL operand
    (Ctr@17 / CONST@16 / STR@14). Proof case-splits reg A/B/C into eight concrete shapes: δ's dependent
    push-match resolves only on a concrete register, so each branch carries its explicit Function.update
    tower (nesting = execution order, inc 4m template) and pointwise invariance readings at 14/16/17. -/
theorem wl_retain_routes_compute (v : CCReg) (S : Fin 27 → List Bool) :
    ∃ (reg' : CCReg) (stk' : Fin 27 → List Bool),
      walkPhaseTM.step ⟨some (42 : Fin 168), v, S⟩ =
        some ⟨some (43 : Fin 168), reg', stk'⟩ ∧
      wlDepletionL stk' = wlDepletionL S := by
  rcases v with ⟨oa, ob, oc, c4, c5⟩
  rcases oa with _ | t <;> rcases ob with _ | y <;> rcases oc with _ | z
  · -- A=none, B=none, C=none: pushes 19, 22
    refine ⟨(none, none, none, c4, c5),
      Function.update
        (Function.update S (19 : Fin 27) (false :: S (19 : Fin 27)))
        (22 : Fin 27) (false :: S (22 : Fin 27)),
      ?_, ?_⟩
    · exact rfl
    · have r14 : (Function.update
          (Function.update S (19 : Fin 27) (false :: S (19 : Fin 27)))
          (22 : Fin 27) (false :: S (22 : Fin 27))) (14 : Fin 27) = S (14 : Fin 27) := by
        simp [Function.update]
      have r16 : (Function.update
          (Function.update S (19 : Fin 27) (false :: S (19 : Fin 27)))
          (22 : Fin 27) (false :: S (22 : Fin 27))) (16 : Fin 27) = S (16 : Fin 27) := by
        simp [Function.update]
      have r17 : (Function.update
          (Function.update S (19 : Fin 27) (false :: S (19 : Fin 27)))
          (22 : Fin 27) (false :: S (22 : Fin 27))) (17 : Fin 27) = S (17 : Fin 27) := by
        simp [Function.update]
      simp only [wlDepletionL, r14, r16, r17]
  · -- A=none, B=none, C=some z: pushes 19, 22, 25
    refine ⟨(none, none, some z, c4, c5),
      Function.update
        (Function.update
          (Function.update S (19 : Fin 27) (false :: S (19 : Fin 27)))
          (22 : Fin 27) (false :: S (22 : Fin 27)))
        (25 : Fin 27) (z :: S (25 : Fin 27)),
      ?_, ?_⟩
    · exact rfl
    · have r14 : (Function.update
          (Function.update
            (Function.update S (19 : Fin 27) (false :: S (19 : Fin 27)))
            (22 : Fin 27) (false :: S (22 : Fin 27)))
          (25 : Fin 27) (z :: S (25 : Fin 27))) (14 : Fin 27) = S (14 : Fin 27) := by
        simp [Function.update]
      have r16 : (Function.update
          (Function.update
            (Function.update S (19 : Fin 27) (false :: S (19 : Fin 27)))
            (22 : Fin 27) (false :: S (22 : Fin 27)))
          (25 : Fin 27) (z :: S (25 : Fin 27))) (16 : Fin 27) = S (16 : Fin 27) := by
        simp [Function.update]
      have r17 : (Function.update
          (Function.update
            (Function.update S (19 : Fin 27) (false :: S (19 : Fin 27)))
            (22 : Fin 27) (false :: S (22 : Fin 27)))
          (25 : Fin 27) (z :: S (25 : Fin 27))) (17 : Fin 27) = S (17 : Fin 27) := by
        simp [Function.update]
      simp only [wlDepletionL, r14, r16, r17]
  · -- A=none, B=some y, C=none: pushes 19, 22, 24
    refine ⟨(none, some y, none, c4, c5),
      Function.update
        (Function.update
          (Function.update S (19 : Fin 27) (false :: S (19 : Fin 27)))
          (22 : Fin 27) (false :: S (22 : Fin 27)))
        (24 : Fin 27) (y :: S (24 : Fin 27)),
      ?_, ?_⟩
    · exact rfl
    · have r14 : (Function.update
          (Function.update
            (Function.update S (19 : Fin 27) (false :: S (19 : Fin 27)))
            (22 : Fin 27) (false :: S (22 : Fin 27)))
          (24 : Fin 27) (y :: S (24 : Fin 27))) (14 : Fin 27) = S (14 : Fin 27) := by
        simp [Function.update]
      have r16 : (Function.update
          (Function.update
            (Function.update S (19 : Fin 27) (false :: S (19 : Fin 27)))
            (22 : Fin 27) (false :: S (22 : Fin 27)))
          (24 : Fin 27) (y :: S (24 : Fin 27))) (16 : Fin 27) = S (16 : Fin 27) := by
        simp [Function.update]
      have r17 : (Function.update
          (Function.update
            (Function.update S (19 : Fin 27) (false :: S (19 : Fin 27)))
            (22 : Fin 27) (false :: S (22 : Fin 27)))
          (24 : Fin 27) (y :: S (24 : Fin 27))) (17 : Fin 27) = S (17 : Fin 27) := by
        simp [Function.update]
      simp only [wlDepletionL, r14, r16, r17]
  · -- A=none, lockstep B=some y, C=some z: pushes 19, 22, 24, 25
    refine ⟨(none, some y, some z, c4, c5),
      Function.update
        (Function.update
          (Function.update
            (Function.update S (19 : Fin 27) (false :: S (19 : Fin 27)))
            (22 : Fin 27) (false :: S (22 : Fin 27)))
          (24 : Fin 27) (y :: S (24 : Fin 27)))
        (25 : Fin 27) (z :: S (25 : Fin 27)),
      ?_, ?_⟩
    · exact rfl
    · have r14 : (Function.update
          (Function.update
            (Function.update
              (Function.update S (19 : Fin 27) (false :: S (19 : Fin 27)))
              (22 : Fin 27) (false :: S (22 : Fin 27)))
            (24 : Fin 27) (y :: S (24 : Fin 27)))
          (25 : Fin 27) (z :: S (25 : Fin 27))) (14 : Fin 27) = S (14 : Fin 27) := by
        simp [Function.update]
      have r16 : (Function.update
          (Function.update
            (Function.update
              (Function.update S (19 : Fin 27) (false :: S (19 : Fin 27)))
              (22 : Fin 27) (false :: S (22 : Fin 27)))
            (24 : Fin 27) (y :: S (24 : Fin 27)))
          (25 : Fin 27) (z :: S (25 : Fin 27))) (16 : Fin 27) = S (16 : Fin 27) := by
        simp [Function.update]
      have r17 : (Function.update
          (Function.update
            (Function.update
              (Function.update S (19 : Fin 27) (false :: S (19 : Fin 27)))
              (22 : Fin 27) (false :: S (22 : Fin 27)))
            (24 : Fin 27) (y :: S (24 : Fin 27)))
          (25 : Fin 27) (z :: S (25 : Fin 27))) (17 : Fin 27) = S (17 : Fin 27) := by
        simp [Function.update]
      simp only [wlDepletionL, r14, r16, r17]
  · -- A=some t, B=none, C=none: pushes 19, 22
    refine ⟨(some t, none, none, c4, c5),
      Function.update
        (Function.update S (19 : Fin 27) (t :: S (19 : Fin 27)))
        (22 : Fin 27) (false :: S (22 : Fin 27)),
      ?_, ?_⟩
    · exact rfl
    · have r14 : (Function.update
          (Function.update S (19 : Fin 27) (t :: S (19 : Fin 27)))
          (22 : Fin 27) (false :: S (22 : Fin 27))) (14 : Fin 27) = S (14 : Fin 27) := by
        simp [Function.update]
      have r16 : (Function.update
          (Function.update S (19 : Fin 27) (t :: S (19 : Fin 27)))
          (22 : Fin 27) (false :: S (22 : Fin 27))) (16 : Fin 27) = S (16 : Fin 27) := by
        simp [Function.update]
      have r17 : (Function.update
          (Function.update S (19 : Fin 27) (t :: S (19 : Fin 27)))
          (22 : Fin 27) (false :: S (22 : Fin 27))) (17 : Fin 27) = S (17 : Fin 27) := by
        simp [Function.update]
      simp only [wlDepletionL, r14, r16, r17]
  · -- A=some t, B=none, C=some z: pushes 19, 22, 25
    refine ⟨(some t, none, some z, c4, c5),
      Function.update
        (Function.update
          (Function.update S (19 : Fin 27) (t :: S (19 : Fin 27)))
          (22 : Fin 27) (false :: S (22 : Fin 27)))
        (25 : Fin 27) (z :: S (25 : Fin 27)),
      ?_, ?_⟩
    · exact rfl
    · have r14 : (Function.update
          (Function.update
            (Function.update S (19 : Fin 27) (t :: S (19 : Fin 27)))
            (22 : Fin 27) (false :: S (22 : Fin 27)))
          (25 : Fin 27) (z :: S (25 : Fin 27))) (14 : Fin 27) = S (14 : Fin 27) := by
        simp [Function.update]
      have r16 : (Function.update
          (Function.update
            (Function.update S (19 : Fin 27) (t :: S (19 : Fin 27)))
            (22 : Fin 27) (false :: S (22 : Fin 27)))
          (25 : Fin 27) (z :: S (25 : Fin 27))) (16 : Fin 27) = S (16 : Fin 27) := by
        simp [Function.update]
      have r17 : (Function.update
          (Function.update
            (Function.update S (19 : Fin 27) (t :: S (19 : Fin 27)))
            (22 : Fin 27) (false :: S (22 : Fin 27)))
          (25 : Fin 27) (z :: S (25 : Fin 27))) (17 : Fin 27) = S (17 : Fin 27) := by
        simp [Function.update]
      simp only [wlDepletionL, r14, r16, r17]
  · -- A=some t, B=some y, C=none: pushes 19, 22, 24
    refine ⟨(some t, some y, none, c4, c5),
      Function.update
        (Function.update
          (Function.update S (19 : Fin 27) (t :: S (19 : Fin 27)))
          (22 : Fin 27) (false :: S (22 : Fin 27)))
        (24 : Fin 27) (y :: S (24 : Fin 27)),
      ?_, ?_⟩
    · exact rfl
    · have r14 : (Function.update
          (Function.update
            (Function.update S (19 : Fin 27) (t :: S (19 : Fin 27)))
            (22 : Fin 27) (false :: S (22 : Fin 27)))
          (24 : Fin 27) (y :: S (24 : Fin 27))) (14 : Fin 27) = S (14 : Fin 27) := by
        simp [Function.update]
      have r16 : (Function.update
          (Function.update
            (Function.update S (19 : Fin 27) (t :: S (19 : Fin 27)))
            (22 : Fin 27) (false :: S (22 : Fin 27)))
          (24 : Fin 27) (y :: S (24 : Fin 27))) (16 : Fin 27) = S (16 : Fin 27) := by
        simp [Function.update]
      have r17 : (Function.update
          (Function.update
            (Function.update S (19 : Fin 27) (t :: S (19 : Fin 27)))
            (22 : Fin 27) (false :: S (22 : Fin 27)))
          (24 : Fin 27) (y :: S (24 : Fin 27))) (17 : Fin 27) = S (17 : Fin 27) := by
        simp [Function.update]
      simp only [wlDepletionL, r14, r16, r17]
  · -- A=some t, lockstep B=some y, C=some z: pushes 19, 22, 24, 25
    refine ⟨(some t, some y, some z, c4, c5),
      Function.update
        (Function.update
          (Function.update
            (Function.update S (19 : Fin 27) (t :: S (19 : Fin 27)))
            (22 : Fin 27) (false :: S (22 : Fin 27)))
          (24 : Fin 27) (y :: S (24 : Fin 27)))
        (25 : Fin 27) (z :: S (25 : Fin 27)),
      ?_, ?_⟩
    · exact rfl
    · have r14 : (Function.update
          (Function.update
            (Function.update
              (Function.update S (19 : Fin 27) (t :: S (19 : Fin 27)))
              (22 : Fin 27) (false :: S (22 : Fin 27)))
            (24 : Fin 27) (y :: S (24 : Fin 27)))
          (25 : Fin 27) (z :: S (25 : Fin 27))) (14 : Fin 27) = S (14 : Fin 27) := by
        simp [Function.update]
      have r16 : (Function.update
          (Function.update
            (Function.update
              (Function.update S (19 : Fin 27) (t :: S (19 : Fin 27)))
              (22 : Fin 27) (false :: S (22 : Fin 27)))
            (24 : Fin 27) (y :: S (24 : Fin 27)))
          (25 : Fin 27) (z :: S (25 : Fin 27))) (16 : Fin 27) = S (16 : Fin 27) := by
        simp [Function.update]
      have r17 : (Function.update
          (Function.update
            (Function.update
              (Function.update S (19 : Fin 27) (t :: S (19 : Fin 27)))
              (22 : Fin 27) (false :: S (22 : Fin 27)))
            (24 : Fin 27) (y :: S (24 : Fin 27)))
          (25 : Fin 27) (z :: S (25 : Fin 27))) (17 : Fin 27) = S (17 : Fin 27) := by
        simp [Function.update]
      simp only [wlDepletionL, r14, r16, r17]

/-- **COMPUTE μ-routing tie (label 43).** COMPUTE self-loops to FUSED(41) with `wlDepletionL` invariant
    — rides inc 4p's `wl_compute_neutral` directly (pushes SumS@20 / lenS@23 / SumC@21, loads the
    carry-outs into reg D/E; no operand slot touched). -/
theorem wl_compute_routes_fused (v : CCReg) (S : Fin 27 → List Bool) :
    ∃ (reg' : CCReg) (stk' : Fin 27 → List Bool),
      walkPhaseTM.step ⟨some (43 : Fin 168), v, S⟩ =
        some ⟨some (41 : Fin 168), reg', stk'⟩ ∧
      wlDepletionL stk' = wlDepletionL S := by
  have ht := wl_compute_neutral v S
  exact ⟨(v.1, v.2.1, v.2.2.1, faCarryO v.1 v.2.1 v.2.2.2.1,
      faCarryO v.1 v.2.2.1 v.2.2.2.2),
    wlComputeStk v S, ht.1, ht.2⟩

/-- **FUSED step-case lemma (label 41, eight-pattern coverage).** From ANY FUSED config — arbitrary
    stack, no lockstep assumption — the step either exits to FIN(44) (all operands empty) or advances to
    RETAIN(42) with `wlDepletionL` strictly dropped. Mirror-shape rewrite (`S = wlFusedStk (S 17)
    (S 16) (S 14) S`) + emptiness case-split routes each pattern to its inc 4p-A tie; successor
    components are EXPOSED so the μ-routing ties chain without opacity. Decrease facts: exact drops
    ride the landed `_step_tie` conjunctions where available, else `wlDepletionL_fusedStk` + arithmetic. -/
theorem wl_fused_step_cases (v : CCReg) (S : Fin 27 → List Bool) :
    ∃ (l' : Fin 168) (reg' : CCReg) (stk' : Fin 27 → List Bool),
      walkPhaseTM.step ⟨some (41 : Fin 168), v, S⟩ = some ⟨some l', reg', stk'⟩ ∧
      (l' = (44 : Fin 168) ∨
       (l' = (42 : Fin 168) ∧ wlDepletionL stk' < wlDepletionL S)) := by
  have hshape : S = wlFusedStk (S 17) (S 16) (S 14) S := by
    funext k
    by_cases h17 : k = (17 : Fin 27)
    · subst h17; simp [wlFusedStk]
    · by_cases h16 : k = (16 : Fin 27)
      · subst h16; simp [wlFusedStk, h17]
      · by_cases h14 : k = (14 : Fin 27)
        · subst h14; simp [wlFusedStk, h17, h16]
        · simp [wlFusedStk, h17, h16, h14]
  rw [hshape]
  generalize ha17 : S (17 : Fin 27) = A17
  generalize ha16 : S (16 : Fin 27) = A16
  generalize ha14 : S (14 : Fin 27) = A14
  rcases A17 with _ | ⟨x, a⟩ <;> rcases A16 with _ | ⟨y, b⟩ <;> rcases A14 with _ | ⟨z, c⟩
  · -- (nil, nil, nil): all-none → FIN(44)
    refine ⟨(44 : Fin 168), (none, none, none, v.2.2.2.1, v.2.2.2.2),
      wlFusedStk [] [] [] S, ?_, Or.inl rfl⟩
    exact wl_fused_allnone v S
  · -- (nil, nil, z::c): STR only → RETAIN(42)
    refine ⟨(42 : Fin 168), (none, none, some z, v.2.2.2.1, v.2.2.2.2),
      wlFusedStk [] [] c S, ?_, Or.inr ⟨rfl, ?_⟩⟩
    · exact wl_fused_str_only v z c S
    · simp [wlDepletionL_fusedStk]
  · -- (nil, y::b, nil): CONST only → RETAIN(42)
    refine ⟨(42 : Fin 168), (none, some y, none, v.2.2.2.1, v.2.2.2.2),
      wlFusedStk [] b [] S, ?_, Or.inr ⟨rfl, ?_⟩⟩
    · exact wl_fused_const_only v y b S
    · simp [wlDepletionL_fusedStk]
  · -- (nil, y::b, z::c): CONST+STR → RETAIN(42)
    refine ⟨(42 : Fin 168), (none, some y, some z, v.2.2.2.1, v.2.2.2.2),
      wlFusedStk [] b c S, ?_, Or.inr ⟨rfl, ?_⟩⟩
    · exact wl_fused_const_str v y z b c S
    · simp [wlDepletionL_fusedStk]; omega
  · -- (x::a, nil, nil): Ctr only → RETAIN(42)
    refine ⟨(42 : Fin 168), (some x, none, none, v.2.2.2.1, v.2.2.2.2),
      wlFusedStk a [] [] S, ?_, Or.inr ⟨rfl, ?_⟩⟩
    · exact wl_fused_passthrough_ctr v x a S
    · exact (wl_fused_passthrough_ctr_step_tie v x a S).2
  · -- (x::a, nil, z::c): Ctr+STR → RETAIN(42)
    refine ⟨(42 : Fin 168), (some x, none, some z, v.2.2.2.1, v.2.2.2.2),
      wlFusedStk a [] c S, ?_, Or.inr ⟨rfl, ?_⟩⟩
    · exact wl_fused_ctr_str v x z a c S
    · simp [wlDepletionL_fusedStk]; omega
  · -- (x::a, y::b, nil): Ctr+CONST → RETAIN(42)
    refine ⟨(42 : Fin 168), (some x, some y, none, v.2.2.2.1, v.2.2.2.2),
      wlFusedStk a b [] S, ?_, Or.inr ⟨rfl, ?_⟩⟩
    · exact wl_fused_ctr_const v x y a b S
    · simp [wlDepletionL_fusedStk]; omega
  · -- (x::a, y::b, z::c): all nonempty → RETAIN(42)
    refine ⟨(42 : Fin 168), (some x, some y, some z, v.2.2.2.1, v.2.2.2.2),
      wlFusedStk a b c S, ?_, Or.inr ⟨rfl, ?_⟩⟩
    · exact wl_fused_some v x y z a b c S
    · exact (wl_fused_some_step_tie v x y z a b c S).2

/-- **Compute-phase nested depletion — the §5.1 WF argument.** Every FUSED(41) config reaches FIN(44).
    Strong induction on a bound `d` above `wlDepletionL`: each FUSED step either exits (one-step bridge)
    or drops the measure and routes back through the μ-neutral RETAIN→COMPUTE pair to a FUSED config
    with strictly smaller depletion. The IH re-applies at the ORIGINAL bound `wlDepletionL S` — the drop
    is strict, so `wlDepletionL S < d` discharges the side condition and the recursion is well-founded
    on ℕ. This is the nested-depletion witness §5.1 demanded: NOT a flat stage⊕drain chain, and the Ctr
    pushes remain disposition — the witness is the operand-stack drop at each FUSED pop. -/
theorem wl_fused_reaches_fin {cfg : walkPhaseTM.Cfg}
    (h41 : cfg.l = some (41 : Fin 168)) :
    wlReachesLabel (44 : Fin 168) cfg := by
  have key : ∀ (d : ℕ), ∀ (cfg' : walkPhaseTM.Cfg), cfg'.l = some (41 : Fin 168) →
      wlDepletionL cfg'.stk < d → wlReachesLabel (44 : Fin 168) cfg' := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro cfg' h41' hdep'
      rcases cfg' with ⟨l0, v, S⟩
      have hl0 : l0 = some (41 : Fin 168) := by simpa using h41'
      subst hl0
      obtain ⟨l', reg', stk', hstep, hdesc⟩ := wl_fused_step_cases v S
      cases hdesc with
      | inl hexit =>
        subst hexit
        exact wl_reaches_of_exit hstep rfl
      | inr hcont =>
        obtain ⟨h42', hdec⟩ := hcont
        subst h42'
        obtain ⟨reg₂, stk₂, hr1, hdep1⟩ := wl_retain_routes_compute reg' stk'
        obtain ⟨reg₃, stk₃, hr2, hdep2⟩ := wl_compute_routes_fused reg₂ stk₂
        have hlt : wlDepletionL stk₃ < wlDepletionL S := by
          rw [hdep2, hdep1]; exact hdec
        have hreach : wlReachesLabel (44 : Fin 168)
            ⟨some (41 : Fin 168), reg₃, stk₃⟩ :=
          ih (wlDepletionL S) hdep' ⟨some (41 : Fin 168), reg₃, stk₃⟩ rfl hlt
        exact wl_reaches_of_step hstep
          (wl_reaches_of_step hr1 (wl_reaches_of_step hr2 hreach))
  exact key (wlDepletionL cfg.stk + 1) cfg h41 (Nat.lt_succ_self _)

/-- Compute-phase label membership (FUSED 41 / RETAIN 42 / COMPUTE 43) — the §5.1 region outside the
    chain range 44..58, riding `wlDepletionL` rather than the chain lex order. -/
def wlComputeLabel (cfg : walkPhaseTM.Cfg) : Prop :=
  ∃ l : Fin 168, cfg.l = some l ∧ (l.val = 41 ∨ l.val = 42 ∨ l.val = 43)

/-- **Sub-inc C headline.** Every compute-phase config reaches FIN(44). RETAIN/COMPUTE entry routes
    first (defeq-bridged application of the μ-routing ties, inc 4o pattern), then the FUSED nested-depletion
    assembly applies. REACHABILITY only — not a termination claim, not a step-count bound; `walk_terminates`
    still needs the descent obligations (cycle-return composition, region transitions) and the B.4 ledger
    bound — the §4 statement shape itself landed in inc 4q. -/
theorem wl_compute_reaches_fin {cfg : walkPhaseTM.Cfg} (hcomp : wlComputeLabel cfg) :
    wlReachesLabel (44 : Fin 168) cfg := by
  obtain ⟨l, hl, hrng⟩ := hcomp
  have hcases : l = (41 : Fin 168) ∨ l = (42 : Fin 168) ∨ l = (43 : Fin 168) := by
    rcases hrng with h | h | h
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))
  rcases hcases with rfl | rfl | rfl
  · -- FUSED(41)
    exact wl_fused_reaches_fin hl
  · -- RETAIN(42): route ×2 then FUSED assembly
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (42 : Fin 168) := by simpa using hl
    subst hl0
    obtain ⟨reg₂, stk₂, hr1, _⟩ := wl_retain_routes_compute v S
    obtain ⟨reg₃, stk₃, hr2, _⟩ := wl_compute_routes_fused reg₂ stk₂
    exact wl_reaches_of_step hr1
      (wl_reaches_of_step hr2
        (wl_fused_reaches_fin (cfg := ⟨some (41 : Fin 168), reg₃, stk₃⟩) rfl))
  · -- COMPUTE(43): route ×1 then FUSED assembly
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (43 : Fin 168) := by simpa using hl
    subst hl0
    obtain ⟨reg₃, stk₃, hr2, _⟩ := wl_compute_routes_fused v S
    exact wl_reaches_of_step hr2
      (wl_fused_reaches_fin (cfg := ⟨some (41 : Fin 168), reg₃, stk₃⟩) rfl)

#print axioms wl_reaches_of_exit
#print axioms wl_retain_routes_compute
#print axioms wl_compute_routes_fused
#print axioms wl_fused_step_cases
#print axioms wl_fused_reaches_fin
#print axioms wl_compute_reaches_fin

-- ================= B.2 inc 4q — iterateWalk/halted definitions: the §4 statement shape (blocker item 5) =================
-- **What this increment lands.** The walk_terminates STATEMENT SHAPE (§4: `∃ N, halted (iterateWalk
-- inst N)` — existence only), as code:
--   1. `wlHalted` — label `none` is halt (mathlib semantics; `TM2.step ⟨none,_,_⟩ = none`).
--   2. `wlIterateWalk M T n w residue N` — the orbit monad from `cfgWalkPhase`, shared with the peel
--      law's `(flip bind step)^[N]` form via `wlOrbit`.
--   3. `wlWalkTerminates` — the statement shape as a Prop def. NOT proved here: the descent obligation
--      rides blocker-inventory items 1–4 (cycle-return composition, B/rMat/rDrain step facts, region
--      transitions). Zero-sorry policy: shape stated, proof comes with the assembly.
--   4. Grounding: `wl_step_none_iff` (step-at-halt behavior), `wl_orbit_succ_bind` (peel-at-one, bind
--      form), `wl_orbit_none_iff` — BOTH readings of §4's `halted (iterateWalk inst N)` are faithful
--      and interchangeable (orbit short-circuit ⟺ some iterate halted); `wl_drain_none_halted` ties
--      `wlHalted` to the first machine-level halt fact already in the file.
--
-- **What is deliberately NOT landed.** The `walk_terminates` theorem itself (gated — see above); any
-- numeric bound (AC-5d: B.4's job, separate statement, never conflated — line-4640 discipline).
--
-- **Evidence gates respected (U-7 / §7).** No termination is claimed; the Prop def is a statement
-- shape, not evidence. The residue parameter is quantified but irrelevant to B.2/B.4 (§9.36.I: the
-- walk never consumes below the peel point).

/-- **Halted config** — label `none` (mathlib halt semantics: the `halt` statement yields label
    `none`, never a Fin index; `TM2.step ⟨none, _, _⟩ = none`). The predicate the §4 walk_terminates
    statement quantifies over. -/
def wlHalted (cfg : walkPhaseTM.Cfg) : Prop := cfg.l = none

/-- **iterateWalk (§4 statement shape)** — the orbit monad from the instance's entry config: N steps
    of `walkPhaseTM.step` from `cfgWalkPhase M T n w residue`, short-circuiting to `none` once the
    machine halts (`TM2.step` at a halted config is `none`, and bind propagates it). Shared with the
    peel law's `(flip bind walkPhaseTM.step)^[N]` monad via `wlOrbit`. The residue parameter is
    quantified but irrelevant to B.2/B.4 (§9.36.I: the walk never consumes below the peel point). -/
def wlIterateWalk (M : SimpleTM) (T n : ℕ) (w residue : List Bool) (N : ℕ) :
    Option walkPhaseTM.Cfg :=
  wlOrbit N (cfgWalkPhase M T n w residue)

/-- A halted config steps to `none` — the orbit short-circuit's base fact. -/
theorem wl_step_none_of_halted {cfg : walkPhaseTM.Cfg} (h : wlHalted cfg) :
    walkPhaseTM.step cfg = none := by
  rcases cfg with ⟨l, v, S⟩
  have hl : l = none := h
  subst hl
  rfl

/-- Only a halted config steps to `none`: an active label's step is always `some …`. -/
theorem wl_halted_of_step_none {cfg : walkPhaseTM.Cfg} (h : walkPhaseTM.step cfg = none) :
    wlHalted cfg := by
  rcases cfg with ⟨l, v, S⟩
  cases l with
  | none => exact rfl
  | some l' =>
    -- step ⟨some l', v, S⟩ reduces to `some …`, contradicting h
    have hne : walkPhaseTM.step ⟨some l', v, S⟩ ≠ none := by
      show (some _ : Option walkPhaseTM.Cfg) ≠ none
      intro hc; cases hc
    exact absurd h hne

/-- Step-at-halt iff: `step cfg = none ↔ wlHalted cfg` (the two directions above). -/
theorem wl_step_none_iff {cfg : walkPhaseTM.Cfg} :
    walkPhaseTM.step cfg = none ↔ wlHalted cfg :=
  ⟨wl_halted_of_step_none, wl_step_none_of_halted⟩

/-- Orbit peel-at-one, bind form: `wlOrbit (N+1) cfg = (wlOrbit N cfg) >>= step`. The bridge that
    lets halt facts propagate through the orbit monad. -/
theorem wl_orbit_succ_bind (N : ℕ) (cfg : walkPhaseTM.Cfg) :
    wlOrbit N.succ cfg = (wlOrbit N cfg) >>= walkPhaseTM.step := by
  simp only [wlOrbit, Function.iterate_succ_apply']
  rfl

/-- If the orbit short-circuits, some iterate IS a halted config: the first `none` appears exactly
    one step after the machine reaches a label-`none` config. Induction on N; the zero case is
    impossible (`wlOrbit 0 cfg = some cfg`). -/
theorem wl_orbit_none_reaches {cfg : walkPhaseTM.Cfg} :
    ∀ N, wlOrbit N cfg = none → ∃ k c, wlOrbit k cfg = some c ∧ wlHalted c := by
  intro N
  induction N with
  | zero =>
    intro hN
    have h0 : wlOrbit 0 cfg = some cfg := rfl
    rw [h0] at hN
    cases hN
  | succ m ih =>
    intro hN
    have hb := wl_orbit_succ_bind m cfg
    rw [hb] at hN
    -- hN : (wlOrbit m cfg) >>= step = none
    have hcases : wlOrbit m cfg = none ∨ ∃ c, wlOrbit m cfg = some c := by
      cases ho : wlOrbit m cfg with
      | none => exact Or.inl rfl
      | some c => exact Or.inr ⟨c, rfl⟩
    rcases hcases with ho | ⟨c, hc⟩
    · exact ih ho
    · have hstep : walkPhaseTM.step c = none := by
        rw [hc] at hN
        exact hN
      exact ⟨m, c, hc, wl_step_none_iff.mp hstep⟩

/-- **Halt equivalence** — both readings of §4's `halted (iterateWalk inst N)` are faithful:
    `∃ N, iterateWalk = none` (orbit short-circuit) ⟺ `∃ N c, iterateWalk N = some c ∧ wlHalted c`
    (some iterate is halted). The forward direction needs the induction above; the backward one is
    one bind step. -/
theorem wl_orbit_none_iff {cfg : walkPhaseTM.Cfg} :
    (∃ N, wlOrbit N cfg = none) ↔ ∃ N c, wlOrbit N cfg = some c ∧ wlHalted c := by
  constructor
  · intro h
    rcases h with ⟨N, hN⟩
    exact wl_orbit_none_reaches N hN
  · rintro ⟨N, c, hc, hl⟩
    refine ⟨N.succ, ?_⟩
    rw [wl_orbit_succ_bind, hc]
    exact wl_step_none_of_halted hl

/-- **The B.2 statement shape (§4, blocker inventory item 5 LANDED as a Prop).** The walk halts
    after finitely many steps: some iterate of `wlIterateWalk` is a halted config. Existence only —
    NO numeric bound (B.4's job, AC-5d; the 1498 anchor stays an anchor, never a theorem). The
    eventual `walk_terminates` theorem takes `(h : WalkInstanceValid n w)` as hypothesis and is NOT
    landed here: its descent obligation rides the gated cycle-return composition, B/rMat/rDrain cell
    step facts, and region-transition machine facts (blocker inventory items 1–4). Zero-sorry policy:
    the shape is stated, the proof comes with the assembly. -/
def wlWalkTerminates (M : SimpleTM) (T n : ℕ) (w residue : List Bool) : Prop :=
  ∃ N c, wlIterateWalk M T n w residue N = some c ∧ wlHalted c

/-- The statement shape's two equivalent forms (§4 orbit reading vs config-level reading), via the
    halt equivalence. -/
theorem wl_walk_terminates_iff_orbit_none {M : SimpleTM} {T n : ℕ} {w residue : List Bool} :
    wlWalkTerminates M T n w residue ↔ ∃ N, wlIterateWalk M T n w residue N = none := by
  constructor
  · rintro ⟨N, c, hc, hl⟩
    refine ⟨N.succ, ?_⟩
    show wlOrbit N.succ (cfgWalkPhase M T n w residue) = none
    rw [wl_orbit_succ_bind]
    have hc' : wlOrbit N (cfgWalkPhase M T n w residue) = some c := hc
    rw [hc']
    exact wl_step_none_of_halted hl
  · intro h
    rcases h with ⟨N, hN⟩
    obtain ⟨k, c, hc, hl⟩ := wl_orbit_none_reaches N hN
    exact ⟨k, c, hc, hl⟩

-- pin: iterateWalk at zero steps is the entry config
example (M : SimpleTM) (T n : ℕ) (w residue : List Bool) :
    wlIterateWalk M T n w residue 0 = some (cfgWalkPhase M T n w residue) := rfl

-- pin: the first halt fact in WalkLedger (wl_drain_none's successor) satisfies wlHalted
/-- **Grounding pin** — the first machine-level halt fact in WalkLedger (`wl_drain_none`: DRAIN(158)
    with O@18 = [] exhausts → `halt`) satisfies the new `wlHalted` predicate: the step result is
    literally a halted config. -/
theorem wl_drain_none_halted (v : CCReg) (scr : List Bool) (S : Fin 27 → List Bool) :
    ∃ c, walkPhaseTM.step ⟨some (158 : Fin 168), v, wlDrainStk [] scr S⟩ = some c ∧ wlHalted c := by
  exact ⟨⟨none, (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), wlDrainStk [] scr S⟩,
    wl_drain_none v scr S, rfl⟩

#print axioms wl_step_none_of_halted
#print axioms wl_halted_of_step_none
#print axioms wl_step_none_iff
#print axioms wl_orbit_succ_bind
#print axioms wl_orbit_none_reaches
#print axioms wl_orbit_none_iff
#print axioms wl_walk_terminates_iff_orbit_none
#print axioms wl_drain_none_halted

-- ================= B.2 inc 4q-B — mode-boundary composition: compute phase reaches DRIVER(59) =================
-- **What this increment lands.** The first composition ACROSS a mode boundary, stitching the two
-- landed phase assemblies through FIN(44):
--   1. `wl_orbit_add` — orbit additivity (`Function.iterate_add_apply` + `Nat.add_comm`): the first
--      N steps landing at `c` let any M-step continuation from `c` compose onto the original orbit.
--   2. `wl_orbit_label_eq_some` — an orbit-label equation unpacks to an intermediate config (the
--      orbit cannot short-circuit when its bind carries a label).
--   3. `wl_compute_reaches_driver` — headline: every compute-phase config (41/42/43) reaches
--      DRIVER(59). Route: inc 4p-C → FIN(44); extract the intermediate; FIN(44) ∈ chain range
--      44..58; inc 4o's chain WF assembly → DRIVER(59); orbits compose by `wl_orbit_add`. The
--      compute witness (wlDepletionL drop) and the chain witness (stages⊕drain lex drop) chain
--      through the mode boundary at FIN(44).
--
-- **What is deliberately NOT landed.** Cycle-return composition proper (SKELETON(60) entry into the
-- core, B/rMat/rDrain cell-cycle step facts, region transitions as machine facts — blocker inventory
-- items 1–4); any termination claim; any step-count bound.
--
-- **Evidence gates respected (U-7 / §7).** REACHABILITY of DRIVER(59) only. The Ctr/register pushes
-- in the underlying ties remain disposition, never witnesses — the witnesses are the wlDepletionL
-- drop (compute phase) and the stages⊕drain lex drop (chain phase).

/-- **Orbit additivity.** `wlOrbit (N + M) cfg = wlOrbit M c` whenever the first N steps land at `c`
    — iterate-additivity (`Function.iterate_add_apply` + `Nat.add_comm`) through the orbit monad. The
    composition glue for chaining reachability results across phase boundaries. -/
theorem wl_orbit_add {cfg : walkPhaseTM.Cfg} {N M : ℕ} {c : walkPhaseTM.Cfg}
    (h : wlOrbit N cfg = some c) : wlOrbit (N + M) cfg = wlOrbit M c := by
  have hinner : (flip bind walkPhaseTM.step)^[N] (some cfg) = some c := h
  simp only [wlOrbit]
  rw [Nat.add_comm, Function.iterate_add_apply, hinner]

/-- **Label extraction.** An orbit-label equation `wlOrbitLabel N cfg = some l` unpacks to an
    intermediate config: `∃ c, wlOrbit N cfg = some c ∧ c.l = some l`. (The orbit cannot be `none` —
    its bind would be `none`, not `some l`.) Note: `Option.ne_none_iff_exists` yields the equation in
    `some c = o` orientation in this toolchain — `.symm` it. -/
theorem wl_orbit_label_eq_some {cfg : walkPhaseTM.Cfg} {N : ℕ} {l : Fin 168}
    (h : wlOrbitLabel N cfg = some l) :
    ∃ c, wlOrbit N cfg = some c ∧ c.l = some l := by
  have hne : wlOrbit N cfg ≠ none := by
    intro hn
    have h2 : wlOrbitLabel N cfg = none := by
      show (wlOrbit N cfg).bind (fun x => x.l) = none
      rw [hn]
      rfl
    rw [h2] at h
    cases h
  rcases Option.ne_none_iff_exists.mp hne with ⟨c, hc⟩
  refine ⟨c, hc.symm, ?_⟩
  have h' : (wlOrbit N cfg).bind (fun x => x.l) = some l := h
  rw [hc.symm] at h'
  simpa using h'

/-- **Mode-boundary composition — headline.** Every compute-phase config (labels 41/42/43) reaches
    DRIVER(59): inc 4p-C routes to FIN(44), the intermediate config is extracted, FIN(44) sits in the
    chain range 44..58, and inc 4o's chain WF assembly carries it to DRIVER(59); the orbits compose by
    `wl_orbit_add`. First composition ACROSS a mode boundary — the compute witness (wlDepletionL drop)
    and the chain witness (stages⊕drain lex drop) chain through FIN(44). REACHABILITY only: not
    `walk_terminates`, not a step-count bound; cycle-return composition (SKELETON entry + region
    transitions) remains gated. -/
theorem wl_compute_reaches_driver {cfg : walkPhaseTM.Cfg} (hcomp : wlComputeLabel cfg) :
    wlReachesLabel (59 : Fin 168) cfg := by
  -- 1. compute phase reaches FIN(44) (inc 4p-C)
  obtain ⟨N, hN⟩ := wl_compute_reaches_fin hcomp
  -- 2. extract the intermediate config at step N
  obtain ⟨c, hc, hl⟩ := wl_orbit_label_eq_some hN
  -- 3. c sits at a chain label (44 ∈ 44..58)
  have hchain : wlChainLabel c := ⟨(44 : Fin 168), hl, by decide, by decide⟩
  -- 4. chain configs reach DRIVER(59) (inc 4o)
  obtain ⟨M, hM⟩ := wl_chain_reaches_driver c hchain
  -- 5. compose the orbits: N steps to c, then M steps from c
  refine ⟨N + M, ?_⟩
  show (wlOrbit (N + M) cfg).bind (fun x => x.l) = some (59 : Fin 168)
  rw [wl_orbit_add hc]
  exact hM

#print axioms wl_orbit_add
#print axioms wl_orbit_label_eq_some
#print axioms wl_compute_reaches_driver

-- ================= B.2 inc 4q-C — SKELETON(60) reaches DRIVER(59): the cell-core segment closes =================
-- **What this increment lands.** `wl_skeleton_reaches_driver` — every SKELETON(60) config reaches
-- DRIVER(59). The stitch: one step into the compute phase (`wl_skeleton_step`, already landed:
-- foldr and-tag [f,t,f] → O@18, goto FUSED(41)) composed with inc 4q-B's mode-boundary assembly
-- (compute class → FIN(44) → chain WF → DRIVER(59)). This completes the SKELETON→core→DRIVER
-- segment of the cycle-return path — blocker inventory item 1's entry-to-exit leg.
--
-- **What is deliberately NOT landed.** The per-region fuel iteration (each DRIVER visit pops one
-- TMARK marker — inc 2's driver ties ground it, but composing N cell visits into a per-region bound
-- is the remaining cycle-return work); B/rMat/rDrain cell-cycle step facts; region transitions.
--
-- **Evidence gates respected (U-7 / §7).** REACHABILITY only — not a termination claim, not a
-- step-count bound. The skeleton push to O@18 is disposition; the witnesses remain the wlDepletionL
-- drop (compute phase) and the stages⊕drain lex drop (chain phase).

/-- **SKELETON → DRIVER** (label 60 configs reach 59). One step into FUSED(41) via the landed
    `wl_skeleton_step` (dependent-stack defeq bridge, inc 4o pattern), then the compute class
    reaches DRIVER(59) via inc 4q-B. The cell-core segment of cycle return: entry-to-exit. -/
theorem wl_skeleton_reaches_driver {cfg : walkPhaseTM.Cfg}
    (h60 : cfg.l = some (60 : Fin 168)) :
    wlReachesLabel (59 : Fin 168) cfg := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (60 : Fin 168) := by simpa using h60
  subst hl0
  have hstep := wl_skeleton_step v S
  exact wl_reaches_of_step hstep
    (wl_compute_reaches_driver ⟨(41 : Fin 168), rfl, Or.inl rfl⟩)

#print axioms wl_skeleton_reaches_driver

-- ================= B.2 inc 4r — L-region per-visit loop body: one cell visit returns to DRIVER(59) =================
-- **What this increment lands.** `wl_ldriver_visit_return` — from a DRIVER(59) config with a
-- TMARK@5 marker present, one full cell visit (driver pop → SKELETON(60) → compute phase
-- → FIN(44) → chain WF → E10 exhaustion) returns to DRIVER(59). Composes the landed driver fuel
-- tie (`wl_ldriver_some`, inc 2) with the cycle-return stitch (`wl_skeleton_reaches_driver`,
-- inc 4q-C) through `wl_reaches_of_step`. The per-visit loop body of L-region fuel iteration.
--
-- **What is deliberately NOT landed.** T-visit composition (cells(L) = T): the reached config's
-- stack is opaque to the reachability results, so slot-5 invariance along the cell path must be
-- proved first — no δ case for labels 41–58/60 writes slot 5 (verified: SKELETON updates 18;
-- FUSED pops 14/16/17; RETAIN pushes 19/22/24/25; COMPUTE pushes 20/21/23; FIN pushes 20/23;
-- FIN_C pushes 21; RESTORE 24→16 / 25→14; NEWCTR 21→17; E-chain drains 23/20/22/19 → O@18) —
-- then WF induction over the marker count. See the driver-tie docstring above.
--
-- **Evidence gates respected (U-7 / §7).** REACHABILITY only — not a termination claim, not a
-- step-count bound.

/-- **One L cell visit returns to the driver.** From label 59 with TMARK@5 = marker :: tRest:
    one step pops the marker into register.1 and advances to SKELETON(60) (`wl_ldriver_some`),
    whose config reaches DRIVER(59) via the compute phase and chain WF assembly (inc 4q-C).
    The loop body of the fuel iteration; iterating it T times is cells(L) = T, gated on slot-5
    invariance + WF induction. -/
theorem wl_ldriver_visit_return
    (v : CCReg) (tRest : List Bool) (marker : Bool) (S : Fin 27 → List Bool) :
    wlReachesLabel (59 : Fin 168)
      ⟨some (59 : Fin 168), v, wlLDrvStk (marker :: tRest) S⟩ := by
  have hstep := wl_ldriver_some v tRest marker S
  exact wl_reaches_of_step hstep (wl_skeleton_reaches_driver rfl)

#print axioms wl_ldriver_visit_return

-- ================= B.2 inc 4s-1 — slot-5 (TMARK) invariance battery, chunk 1: push-only labels =================
-- **What this increment lands.** Eight per-step TMARK@5 invariance lemmas for the push-only
-- cell-path labels: FIN(44), FIN_C(45), E1(49), E2(50), E4(52), E6(54), E7(55), E9(57). Each says:
-- given a step equation from a config at the label, the successor's TMARK@5 equals the source's.
-- This is chunk 1 of the invariance battery that gates L-region fuel iteration (cells(L) = T):
-- the reached config's stack is opaque to the reachability results, so slot-5 preservation along
-- the cell path must be proved per-label before the orbit-level lift and WF induction can ride.
-- δ audit: no case for labels 41–58/60 writes slot 5 — only DRIVER(59) pops TMARK@5 (WalkPhase.lean:623).
--
-- **Proof-engineering notes (reusable).**
--   * `rw [fact] at hstep` FAILS across the Λ/Fin 168 and K/Fin 27 definitional boundaries — rw
--     matches at implicit transparency, where the substituted hypothesis's literals are not
--     syntactically identical to the fact's. Use `Eq.trans hstep.symm hf` + `Option.some.inj`
--     instead: unification runs at default transparency and the defeq bridges close.
--   * After substituting the successor config, slot reads like `(update S 18 tower) 5 = S 5` close
--     by plain `rfl` (default transparency unfolds Function.update's ite + decides 5 ≠ 18); simp/
--     rw get stuck on the unreduced tuple-literal projections instead.
--   * FIN/FIN_C branch on register slots D/E: rcases the CCReg nested 5-product, then `cases` the
--     Bool slot — two branches per lemma, each riding the matching wl_fin_*/wl_fin_c_* fact.
--
-- **What is deliberately NOT landed.** The drain labels (46/47/48/51/53/56/58 — cons/nil case
-- splits + eta bridges), the compute cluster (41 FUSED / 42 RETAIN / 43 COMPUTE), SKELETON(60),
-- the unified `wl_step_tmark_inv` over the whole cell range, and the orbit-level lift. Those are
-- chunks 4s-2/4s-3/4s-4.
--
-- **Evidence gates respected (U-7 / §7).** Per-step stack-slot facts only — no termination claim,
-- no step-count bound.

-- ===== FIN (44): branches on register slot D; pushes 20/23 when set =====

/-- **TMARK@5 invariance — FIN(44).** Any step from a label-44 config preserves slot 5 (TMARK):
    the D-branch pushes true→SumS@20 / false→lenS@23 at most, register and all other slots untouched.
    Proof: rcases + register destructuring (`CCReg` = nested 5-product), case-split on the D carry
    slot, then combine the step equation with `wl_fin_true`/`wl_fin_false` via Eq.trans +
    Option.some.inj (NOT rw-at-hstep — see inc 4s-1 header). Slot-5 read closes by rfl. -/
theorem wl_tmark_inv_fin {cfg cfg' : walkPhaseTM.Cfg} (h44 : cfg.l = some (44 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.stk (5 : Fin 27) = cfg.stk (5 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (44 : Fin 168) := by simpa using h44
  subst hl0
  rcases v with ⟨A, B, C, D, E⟩
  cases D with
  | true =>
    have hf := wl_fin_true A B C E S
    have hc' : cfg' = (⟨some (45 : Fin 168), (A, B, C, true, E), wlFinStk S⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl
  | false =>
    have hf := wl_fin_false A B C E S
    have hc' : cfg' = (⟨some (45 : Fin 168), (A, B, C, false, E), S⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl

-- ===== FIN_C (45): branches on register slot E; pushes 21 when set =====

/-- **TMARK@5 invariance — FIN_C(45).** Any step from a label-45 config preserves slot 5: the
    E-branch pushes true→SumC@21 at most. Same proof shape as `wl_tmark_inv_fin`. -/
theorem wl_tmark_inv_fin_c {cfg cfg' : walkPhaseTM.Cfg} (h45 : cfg.l = some (45 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.stk (5 : Fin 27) = cfg.stk (5 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (45 : Fin 168) := by simpa using h45
  subst hl0
  rcases v with ⟨A, B, C, D, E⟩
  cases E with
  | true =>
    have hf := wl_fin_c_true A B C D S
    have hc' : cfg' = (⟨some (46 : Fin 168), (A, B, C, D, true),
        Function.update S (21 : Fin 27) (true :: S (21 : Fin 27))⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl
  | false =>
    have hf := wl_fin_c_false A B C D S
    have hc' : cfg' = (⟨some (46 : Fin 168), (A, B, C, D, false), S⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl

-- ===== E1 (49) =====

/-- **TMARK@5 invariance — E1(49).** Triple push [f,t,f] → O@18; slot 5 untouched (update at 18,
    5 ≠ 18). Arbitrary stack and register — no case split. -/
theorem wl_tmark_inv_e1 {cfg cfg' : walkPhaseTM.Cfg} (h49 : cfg.l = some (49 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.stk (5 : Fin 27) = cfg.stk (5 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (49 : Fin 168) := by simpa using h49
  subst hl0
  have hf := wl_e1_step v S
  have hc' : cfg' = (⟨some (50 : Fin 168), v,
      Function.update S (18 : Fin 27) (false :: true :: false :: S (18 : Fin 27))⟩ : walkPhaseTM.Cfg) :=
    Option.some.inj (Eq.trans hstep.symm hf)
  subst hc'
  rfl

-- ===== E2 (50) =====

/-- **TMARK@5 invariance — E2(50).** Triple push [f,f,f] → O@18; slot 5 untouched. -/
theorem wl_tmark_inv_e2 {cfg cfg' : walkPhaseTM.Cfg} (h50 : cfg.l = some (50 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.stk (5 : Fin 27) = cfg.stk (5 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (50 : Fin 168) := by simpa using h50
  subst hl0
  have hf := wl_e2_step v S
  have hc' : cfg' = (⟨some (51 : Fin 168), v,
      Function.update S (18 : Fin 27) (false :: false :: false :: S (18 : Fin 27))⟩ : walkPhaseTM.Cfg) :=
    Option.some.inj (Eq.trans hstep.symm hf)
  subst hc'
  rfl

-- ===== E4 (52) =====

/-- **TMARK@5 invariance — E4(52).** Single push t → O@18; slot 5 untouched. -/
theorem wl_tmark_inv_e4 {cfg cfg' : walkPhaseTM.Cfg} (h52 : cfg.l = some (52 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.stk (5 : Fin 27) = cfg.stk (5 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (52 : Fin 168) := by simpa using h52
  subst hl0
  have hf := wl_e4_step v S
  have hc' : cfg' = (⟨some (53 : Fin 168), v,
      Function.update S (18 : Fin 27) (true :: S (18 : Fin 27))⟩ : walkPhaseTM.Cfg) :=
    Option.some.inj (Eq.trans hstep.symm hf)
  subst hc'
  rfl

-- ===== E6 (54) =====

/-- **TMARK@5 invariance — E6(54).** Triple push [f,f,t] → O@18 (tower order per `wl_e6_step`:
    true :: false :: false); slot 5 untouched. -/
theorem wl_tmark_inv_e6 {cfg cfg' : walkPhaseTM.Cfg} (h54 : cfg.l = some (54 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.stk (5 : Fin 27) = cfg.stk (5 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (54 : Fin 168) := by simpa using h54
  subst hl0
  have hf := wl_e6_step v S
  have hc' : cfg' = (⟨some (55 : Fin 168), v,
      Function.update S (18 : Fin 27) (true :: false :: false :: S (18 : Fin 27))⟩ : walkPhaseTM.Cfg) :=
    Option.some.inj (Eq.trans hstep.symm hf)
  subst hc'
  rfl

-- ===== E7 (55) =====

/-- **TMARK@5 invariance — E7(55).** Triple push [f,f,f] → O@18; slot 5 untouched. -/
theorem wl_tmark_inv_e7 {cfg cfg' : walkPhaseTM.Cfg} (h55 : cfg.l = some (55 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.stk (5 : Fin 27) = cfg.stk (5 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (55 : Fin 168) := by simpa using h55
  subst hl0
  have hf := wl_e7_step v S
  have hc' : cfg' = (⟨some (56 : Fin 168), v,
      Function.update S (18 : Fin 27) (false :: false :: false :: S (18 : Fin 27))⟩ : walkPhaseTM.Cfg) :=
    Option.some.inj (Eq.trans hstep.symm hf)
  subst hc'
  rfl

-- ===== E9 (57) =====

/-- **TMARK@5 invariance — E9(57).** Single push t → O@18; slot 5 untouched. -/
theorem wl_tmark_inv_e9 {cfg cfg' : walkPhaseTM.Cfg} (h57 : cfg.l = some (57 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.stk (5 : Fin 27) = cfg.stk (5 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (57 : Fin 168) := by simpa using h57
  subst hl0
  have hf := wl_e9_step v S
  have hc' : cfg' = (⟨some (58 : Fin 168), v,
      Function.update S (18 : Fin 27) (true :: S (18 : Fin 27))⟩ : walkPhaseTM.Cfg) :=
    Option.some.inj (Eq.trans hstep.symm hf)
  subst hc'
  rfl

#print axioms wl_tmark_inv_fin
#print axioms wl_tmark_inv_fin_c
#print axioms wl_tmark_inv_e1
#print axioms wl_tmark_inv_e2
#print axioms wl_tmark_inv_e4
#print axioms wl_tmark_inv_e6
#print axioms wl_tmark_inv_e7
#print axioms wl_tmark_inv_e9

-- ================= B.2 inc 4s-2 — slot-5 (TMARK) invariance battery, chunk 2: drain labels =================
-- **What this increment lands.** Seven per-step TMARK@5 invariance lemmas for the drain labels:
-- RESTORE_C(46), RESTORE_S(47), NEWCTR(48), E3(51), E5(53), E8(56), E10(58). Each: given a step
-- equation from a config at the label, the successor's TMARK@5 equals the source's. Chunk 2 of the
-- battery gating L-region fuel iteration (cells(L) = T); with chunk 1 (push-only labels), every
-- cell-path label except the compute cluster (41 FUSED / 42 RETAIN / 43 COMPUTE) and SKELETON(60)
-- is covered.
--
-- **Drain mechanics (reusable, verified on E3 first then templated ×7).** Each drain label pops a
-- source slot and pushes to a target slot (self-loop while nonempty, advance on exhaustion). The
-- opaque-cfg proof route:
--   1. eta-bridge: `have heta : wlXStk (S drain) (S target) S = S := wlXStk_eta S`, then
--      `rw [← heta] at hstep` puts the step equation's stack into shape form;
--   2. `generalize hs : S (drain : Fin 27) = src at hstep` + `cases src` splits the drained slot's
--      cons/nil structure INSIDE hstep (no auxiliary disjunction needed);
--   3. per branch: ride the shaped `wl_*_some`/`wl_*_none` fact via
--      `Option.some.inj (Eq.trans hstep.symm hf)`, subst, and read slot 5 by plain `rfl`
--      (the shape defs pin only drain/target slots — slot 5 is inherited from S).
--   The house's arbitrary-stack descent wrappers (inc 4n) use the same eta-bridge direction; this
--   increment adds the reverse rewrite + generalize-at-hypothesis mechanics for opaque cfgs.
--
-- **What is deliberately NOT landed.** Compute cluster 41/42/43 + SKELETON(60) (chunk 4s-3),
-- unified `wl_step_tmark_inv` over the cell range + orbit-level lift (4s-4).
--
-- **Evidence gates respected (U-7 / §7).** Per-step stack-slot facts only — no termination claim,
-- no step-count bound.

-- ===== RESTORE_C (46): drain slot 24 → target 16 =====

/-- **TMARK@5 invariance — RESTORE_C(46).** Any step from a label-46 config preserves slot 5: the
    drain pops Rc@24 and pushes to CONST@16 (self-loop) or advances to RESTORE_S(47) on exhaustion;
    neither writes slot 5. Proof: eta-bridge into `wlRCStk` shape, generalize + cases-split the
    drained slot, ride `wl_restore_c_some/none`, read slot 5 by rfl. -/
theorem wl_tmark_inv_restore_c {cfg cfg' : walkPhaseTM.Cfg} (h46 : cfg.l = some (46 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.stk (5 : Fin 27) = cfg.stk (5 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (46 : Fin 168) := by simpa using h46
  subst hl0
  have heta : wlRCStk (S (24 : Fin 27)) (S (16 : Fin 27)) S = S := wlRCStk_eta S
  rw [← heta] at hstep
  generalize hs : S (24 : Fin 27) = src at hstep
  cases src with
  | nil =>
    have hf := wl_restore_c_none v (S (16 : Fin 27)) S
    have hc' : cfg' = (⟨some (47 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlRCStk [] (S (16 : Fin 27)) S⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl
  | cons b rest =>
    have hf := wl_restore_c_some v b rest (S (16 : Fin 27)) S
    have hc' : cfg' = (⟨some (46 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlRCStk rest (b :: S (16 : Fin 27)) S⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl

-- ===== RESTORE_S (47): drain slot 25 → target 14 =====

/-- **TMARK@5 invariance — RESTORE_S(47).** Drain pops Rs@25 → STR@14 (self-loop) or advances to
    NEWCTR(48); slot 5 untouched. Same mechanics as `wl_tmark_inv_restore_c`. -/
theorem wl_tmark_inv_restore_s {cfg cfg' : walkPhaseTM.Cfg} (h47 : cfg.l = some (47 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.stk (5 : Fin 27) = cfg.stk (5 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (47 : Fin 168) := by simpa using h47
  subst hl0
  have heta : wlRSStk (S (25 : Fin 27)) (S (14 : Fin 27)) S = S := wlRSStk_eta S
  rw [← heta] at hstep
  generalize hs : S (25 : Fin 27) = src at hstep
  cases src with
  | nil =>
    have hf := wl_restore_s_none v (S (14 : Fin 27)) S
    have hc' : cfg' = (⟨some (48 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlRSStk [] (S (14 : Fin 27)) S⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl
  | cons b rest =>
    have hf := wl_restore_s_some v b rest (S (14 : Fin 27)) S
    have hc' : cfg' = (⟨some (47 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlRSStk rest (b :: S (14 : Fin 27)) S⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl

-- ===== NEWCTR (48): drain slot 21 → target 17 =====

/-- **TMARK@5 invariance — NEWCTR(48).** Drain pops SumC@21 → Ctr@17 (self-loop) or advances to
    E1(49) with the cell-entry carry reset (register slots 4/5 := false); slot 5 untouched. -/
theorem wl_tmark_inv_newctr {cfg cfg' : walkPhaseTM.Cfg} (h48 : cfg.l = some (48 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.stk (5 : Fin 27) = cfg.stk (5 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (48 : Fin 168) := by simpa using h48
  subst hl0
  have heta : wlNCStk (S (21 : Fin 27)) (S (17 : Fin 27)) S = S := wlNCStk_eta S
  rw [← heta] at hstep
  generalize hs : S (21 : Fin 27) = src at hstep
  cases src with
  | nil =>
    have hf := wl_newctr_none v (S (17 : Fin 27)) S
    have hc' : cfg' = (⟨some (49 : Fin 168), (none, v.2.1, v.2.2.1, false, false),
        wlNCStk [] (S (17 : Fin 27)) S⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl
  | cons b rest =>
    have hf := wl_newctr_some v b rest (S (17 : Fin 27)) S
    have hc' : cfg' = (⟨some (48 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlNCStk rest (b :: S (17 : Fin 27)) S⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl

-- ===== E3 (51): drain slot 23 → target 18 =====

/-- **TMARK@5 invariance — E3(51).** Drain pops lenS@23 → pushes false onto O@18 (self-loop) or
    advances to E4(52); slot 5 untouched. First drain label proved — the mechanics template for
    chunk 2. -/
theorem wl_tmark_inv_e3 {cfg cfg' : walkPhaseTM.Cfg} (h51 : cfg.l = some (51 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.stk (5 : Fin 27) = cfg.stk (5 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (51 : Fin 168) := by simpa using h51
  subst hl0
  have heta : wlE3Stk (S (23 : Fin 27)) (S (18 : Fin 27)) S = S := wlE3Stk_eta S
  rw [← heta] at hstep
  generalize hs : S (23 : Fin 27) = src at hstep
  cases src with
  | nil =>
    have hf := wl_e3_none v (S (18 : Fin 27)) S
    have hc' : cfg' = (⟨some (52 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlE3Stk [] (S (18 : Fin 27)) S⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl
  | cons b rest =>
    have hf := wl_e3_some v b rest (S (18 : Fin 27)) S
    have hc' : cfg' = (⟨some (51 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlE3Stk rest (false :: S (18 : Fin 27)) S⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl

-- ===== E5 (53): drain slot 20 → target 18 =====

/-- **TMARK@5 invariance — E5(53).** Drain pops SumS@20 → pushes popped digit onto O@18 (self-loop)
    or advances to E6(54); slot 5 untouched. -/
theorem wl_tmark_inv_e5 {cfg cfg' : walkPhaseTM.Cfg} (h53 : cfg.l = some (53 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.stk (5 : Fin 27) = cfg.stk (5 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (53 : Fin 168) := by simpa using h53
  subst hl0
  have heta : wlE5Stk (S (20 : Fin 27)) (S (18 : Fin 27)) S = S := wlE5Stk_eta S
  rw [← heta] at hstep
  generalize hs : S (20 : Fin 27) = src at hstep
  cases src with
  | nil =>
    have hf := wl_e5_none v (S (18 : Fin 27)) S
    have hc' : cfg' = (⟨some (54 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlE5Stk [] (S (18 : Fin 27)) S⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl
  | cons b rest =>
    have hf := wl_e5_some v b rest (S (18 : Fin 27)) S
    have hc' : cfg' = (⟨some (53 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlE5Stk rest (b :: S (18 : Fin 27)) S⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl

-- ===== E8 (56): drain slot 22 → target 18 =====

/-- **TMARK@5 invariance — E8(56).** Drain pops lenH@22 → pushes false onto O@18 (self-loop) or
    advances to E9(57); slot 5 untouched. -/
theorem wl_tmark_inv_e8 {cfg cfg' : walkPhaseTM.Cfg} (h56 : cfg.l = some (56 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.stk (5 : Fin 27) = cfg.stk (5 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (56 : Fin 168) := by simpa using h56
  subst hl0
  have heta : wlE8Stk (S (22 : Fin 27)) (S (18 : Fin 27)) S = S := wlE8Stk_eta S
  rw [← heta] at hstep
  generalize hs : S (22 : Fin 27) = src at hstep
  cases src with
  | nil =>
    have hf := wl_e8_none v (S (18 : Fin 27)) S
    have hc' : cfg' = (⟨some (57 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlE8Stk [] (S (18 : Fin 27)) S⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl
  | cons b rest =>
    have hf := wl_e8_some v b rest (S (18 : Fin 27)) S
    have hc' : cfg' = (⟨some (56 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlE8Stk rest (false :: S (18 : Fin 27)) S⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl

-- ===== E10 (58): drain slot 19 → target 18 =====

/-- **TMARK@5 invariance — E10(58).** Drain pops H@19 → pushes popped digit onto O@18 (self-loop)
    or advances to DRIVER(59); slot 5 untouched. The E-chain's final drain — with chunk 1 and this
    chunk, every cell-path label except the compute cluster (41/42/43) and SKELETON(60) is covered. -/
theorem wl_tmark_inv_e10 {cfg cfg' : walkPhaseTM.Cfg} (h58 : cfg.l = some (58 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.stk (5 : Fin 27) = cfg.stk (5 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (58 : Fin 168) := by simpa using h58
  subst hl0
  have heta : wlE10Stk (S (19 : Fin 27)) (S (18 : Fin 27)) S = S := wlE10Stk_eta S
  rw [← heta] at hstep
  generalize hs : S (19 : Fin 27) = src at hstep
  cases src with
  | nil =>
    have hf := wl_e10_none v (S (18 : Fin 27)) S
    have hc' : cfg' = (⟨some (59 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlE10Stk [] (S (18 : Fin 27)) S⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl
  | cons b rest =>
    have hf := wl_e10_some v b rest (S (18 : Fin 27)) S
    have hc' : cfg' = (⟨some (58 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlE10Stk rest (b :: S (18 : Fin 27)) S⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl

#print axioms wl_tmark_inv_restore_c
#print axioms wl_tmark_inv_restore_s
#print axioms wl_tmark_inv_newctr
#print axioms wl_tmark_inv_e3
#print axioms wl_tmark_inv_e5
#print axioms wl_tmark_inv_e8
#print axioms wl_tmark_inv_e10

-- ================= B.2 inc 4s-3 — slot-5 (TMARK) invariance battery, chunk 3: compute cluster + SKELETON =================
-- **What this increment lands.** Five declarations completing the slot-5 invariance battery:
--   * `wlFusedStk_eta` — the 8th shape-eta bridge (completes the E3/RC/RS/NC/E5/E8/E10 family);
--   * `wl_tmark_inv_fused` (41), `wl_tmark_inv_retain` (42), `wl_tmark_inv_compute` (43),
--     `wl_tmark_inv_skeleton` (60) — per-step TMARK@5 preservation for the compute cluster and
--     SKELETON. **With chunks 1–3, every cell-path label (41–58, 60) has per-step slot-5
--     invariance** — the coverage goal that gates the unified orbit-level lift (4s-4).
--
-- **Cluster mechanics.**
--   * FUSED(41): three operand pops + allNone branch; successor stack always wlFusedStk-shaped.
--     The inline funext shape bridge from `wl_fused_step_cases` does NOT survive the dependent-stack
--     boundary (its by_cases hypotheses fail to rewrite the unfolded ite when S is the rcased
--     dependent stack) — instead land `wlFusedStk_eta` in the family's standard style and ride the
--     chunk-2 reverse eta bridge. Then generalize×3 + rcases×8 over Ctr@17/CONST@16/STR@14, one
--     `wl_fused_*` pattern fact per branch.
--   * RETAIN(42): register-option-dependent pushes (19/22 always; 24/25 on some). No landed fact
--     covers the non-all-some register patterns explicitly, so the 8-way split lands fresh rfl
--     step equations with towers copied from `wl_retain_routes_compute`'s branch structure
--     (19 innermost → 22 → 24 → 25 outermost; each nested update parenthesized — an unparenthesized
--     tower mis-parses as over-application).
--   * COMPUTE(43)/SKELETON(60): arbitrary-stack facts — the chunk-1 pattern verbatim.
--
-- **What is deliberately NOT landed.** Unified `wl_step_tmark_inv` over the cell range + orbit-level
-- lift → WF induction over marker count → cells(L) = T (chunk 4s-4).
--
-- **Evidence gates respected (U-7 / §7).** Per-step stack-slot facts only — no termination claim,
-- no step-count bound.

-- ===== wlFusedStk_eta: completes the shape-eta family (8th member, after E3/RC/RS/NC/E5/E8/E10) =====

/-- **Shape-eta bridge — wlFusedStk (8th family member).** Any stack is determined by its three
    FUSED operand slots: `wlFusedStk (S 17) (S 16) (S 14) S = S`. Completes the eta family
    (E3/RC/RS/NC/E5/E8/E10 + this), proved in the family's standard style (funext + simp only +
    chained by_cases). -/
theorem wlFusedStk_eta (S : Fin 27 → List Bool) :
    wlFusedStk (S (17 : Fin 27)) (S (16 : Fin 27)) (S (14 : Fin 27)) S = S := by
  funext k
  simp only [wlFusedStk]
  by_cases h17 : k = (17 : Fin 27) <;> by_cases h16 : k = (16 : Fin 27) <;>
    by_cases h14 : k = (14 : Fin 27) <;> simp [h17, h16, h14]

-- ===== FUSED (41): three operand pops; all-none → FIN(44), else RETAIN(42) =====

/-- **TMARK@5 invariance — FUSED(41).** Any step from a label-41 config preserves slot 5: the three
    operand pops (Ctr@17/CONST@16/STR@14) write no stack slots, and the successor is always
    `wlFusedStk`-shaped (popped tails) → slot 5 inherited from S. Proof: eta bridge into shape form,
    generalize×3 + rcases×8 over the operand stacks, ride the eight `wl_fused_*` pattern facts
    (all-none → FIN(44); seven others → RETAIN(42)). -/
theorem wl_tmark_inv_fused {cfg cfg' : walkPhaseTM.Cfg} (h41 : cfg.l = some (41 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.stk (5 : Fin 27) = cfg.stk (5 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (41 : Fin 168) := by simpa using h41
  subst hl0
  -- eta bridge (chunk-2 pattern): shape at actual slot values = S
  have heta : wlFusedStk (S (17 : Fin 27)) (S (16 : Fin 27)) (S (14 : Fin 27)) S = S :=
    wlFusedStk_eta S
  rw [← heta] at hstep
  generalize ha17 : S (17 : Fin 27) = A17 at hstep
  generalize ha16 : S (16 : Fin 27) = A16 at hstep
  generalize ha14 : S (14 : Fin 27) = A14 at hstep
  rcases A17 with _ | ⟨x, a⟩ <;> rcases A16 with _ | ⟨y, b⟩ <;> rcases A14 with _ | ⟨z, c⟩
  · -- (nil, nil, nil): all-none → FIN(44)
    have hf := wl_fused_allnone v S
    have hc' : cfg' = (⟨some (44 : Fin 168), (none, none, none, v.2.2.2.1, v.2.2.2.2),
        wlFusedStk [] [] [] S⟩ : walkPhaseTM.Cfg) := Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl
  · -- (nil, nil, z::c): STR only → RETAIN(42)
    have hf := wl_fused_str_only v z c S
    have hc' : cfg' = (⟨some (42 : Fin 168), (none, none, some z, v.2.2.2.1, v.2.2.2.2),
        wlFusedStk [] [] c S⟩ : walkPhaseTM.Cfg) := Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl
  · -- (nil, y::b, nil): CONST only → RETAIN(42)
    have hf := wl_fused_const_only v y b S
    have hc' : cfg' = (⟨some (42 : Fin 168), (none, some y, none, v.2.2.2.1, v.2.2.2.2),
        wlFusedStk [] b [] S⟩ : walkPhaseTM.Cfg) := Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl
  · -- (nil, y::b, z::c): CONST+STR → RETAIN(42)
    have hf := wl_fused_const_str v y z b c S
    have hc' : cfg' = (⟨some (42 : Fin 168), (none, some y, some z, v.2.2.2.1, v.2.2.2.2),
        wlFusedStk [] b c S⟩ : walkPhaseTM.Cfg) := Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl
  · -- (x::a, nil, nil): CTR only → RETAIN(42)
    have hf := wl_fused_passthrough_ctr v x a S
    have hc' : cfg' = (⟨some (42 : Fin 168), (some x, none, none, v.2.2.2.1, v.2.2.2.2),
        wlFusedStk a [] [] S⟩ : walkPhaseTM.Cfg) := Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl
  · -- (x::a, nil, z::c): CTR+STR → RETAIN(42)
    have hf := wl_fused_ctr_str v x z a c S
    have hc' : cfg' = (⟨some (42 : Fin 168), (some x, none, some z, v.2.2.2.1, v.2.2.2.2),
        wlFusedStk a [] c S⟩ : walkPhaseTM.Cfg) := Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl
  · -- (x::a, y::b, nil): CTR+CONST → RETAIN(42)
    have hf := wl_fused_ctr_const v x y a b S
    have hc' : cfg' = (⟨some (42 : Fin 168), (some x, some y, none, v.2.2.2.1, v.2.2.2.2),
        wlFusedStk a b [] S⟩ : walkPhaseTM.Cfg) := Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl
  · -- (x::a, y::b, z::c): all some → RETAIN(42)
    have hf := wl_fused_some v x y z a b c S
    have hc' : cfg' = (⟨some (42 : Fin 168), (some x, some y, some z, v.2.2.2.1, v.2.2.2.2),
        wlFusedStk a b c S⟩ : walkPhaseTM.Cfg) := Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl

-- ===== RETAIN (42): pushes 19/22 (+24/25 on register options); -> COMPUTE(43) =====

/-- **TMARK@5 invariance — RETAIN(42).** Any step from a label-42 config preserves slot 5: pushes at
    19/22 always, plus 24/25 when the register's Option slots are some; register preserved; →
    COMPUTE(43). Proof: 8-way register split (rcases on the three Option components), per-branch
    successor tower by rfl (same towers as `wl_retain_routes_compute`'s branches), slot 5 by rfl. -/
theorem wl_tmark_inv_retain {cfg cfg' : walkPhaseTM.Cfg} (h42 : cfg.l = some (42 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.stk (5 : Fin 27) = cfg.stk (5 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (42 : Fin 168) := by simpa using h42
  subst hl0
  rcases v with ⟨oa, ob, oc, c4, c5⟩
  rcases oa with _ | t <;> rcases ob with _ | y <;> rcases oc with _ | z
  · -- A=none, B=none, C=none: register preserved, -> COMPUTE(43)
    have hf : walkPhaseTM.step ⟨some (42 : Fin 168), (none, none, none, c4, c5), S⟩ =
        some ⟨some (43 : Fin 168), (none, none, none, c4, c5),
      (Function.update (Function.update S (19 : Fin 27) (false :: S (19 : Fin 27))) (22 : Fin 27) (false :: S (22 : Fin 27)))⟩ := rfl
    have hc' : cfg' = (⟨some (43 : Fin 168), (none, none, none, c4, c5),
      (Function.update (Function.update S (19 : Fin 27) (false :: S (19 : Fin 27))) (22 : Fin 27) (false :: S (22 : Fin 27)))⟩ : walkPhaseTM.Cfg) := Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl

  · -- A=none, B=none, C=some z: register preserved, -> COMPUTE(43)
    have hf : walkPhaseTM.step ⟨some (42 : Fin 168), (none, none, some z, c4, c5), S⟩ =
        some ⟨some (43 : Fin 168), (none, none, some z, c4, c5),
      (Function.update (Function.update (Function.update S (19 : Fin 27) (false :: S (19 : Fin 27))) (22 : Fin 27) (false :: S (22 : Fin 27))) (25 : Fin 27) (z :: S (25 : Fin 27)))⟩ := rfl
    have hc' : cfg' = (⟨some (43 : Fin 168), (none, none, some z, c4, c5),
      (Function.update (Function.update (Function.update S (19 : Fin 27) (false :: S (19 : Fin 27))) (22 : Fin 27) (false :: S (22 : Fin 27))) (25 : Fin 27) (z :: S (25 : Fin 27)))⟩ : walkPhaseTM.Cfg) := Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl

  · -- A=none, B=some y, C=none: register preserved, -> COMPUTE(43)
    have hf : walkPhaseTM.step ⟨some (42 : Fin 168), (none, some y, none, c4, c5), S⟩ =
        some ⟨some (43 : Fin 168), (none, some y, none, c4, c5),
      (Function.update (Function.update (Function.update S (19 : Fin 27) (false :: S (19 : Fin 27))) (22 : Fin 27) (false :: S (22 : Fin 27))) (24 : Fin 27) (y :: S (24 : Fin 27)))⟩ := rfl
    have hc' : cfg' = (⟨some (43 : Fin 168), (none, some y, none, c4, c5),
      (Function.update (Function.update (Function.update S (19 : Fin 27) (false :: S (19 : Fin 27))) (22 : Fin 27) (false :: S (22 : Fin 27))) (24 : Fin 27) (y :: S (24 : Fin 27)))⟩ : walkPhaseTM.Cfg) := Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl

  · -- A=none, B=some y, C=some z: register preserved, -> COMPUTE(43)
    have hf : walkPhaseTM.step ⟨some (42 : Fin 168), (none, some y, some z, c4, c5), S⟩ =
        some ⟨some (43 : Fin 168), (none, some y, some z, c4, c5),
      (Function.update (Function.update (Function.update (Function.update S (19 : Fin 27) (false :: S (19 : Fin 27))) (22 : Fin 27) (false :: S (22 : Fin 27))) (24 : Fin 27) (y :: S (24 : Fin 27))) (25 : Fin 27) (z :: S (25 : Fin 27)))⟩ := rfl
    have hc' : cfg' = (⟨some (43 : Fin 168), (none, some y, some z, c4, c5),
      (Function.update (Function.update (Function.update (Function.update S (19 : Fin 27) (false :: S (19 : Fin 27))) (22 : Fin 27) (false :: S (22 : Fin 27))) (24 : Fin 27) (y :: S (24 : Fin 27))) (25 : Fin 27) (z :: S (25 : Fin 27)))⟩ : walkPhaseTM.Cfg) := Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl

  · -- A=some t, B=none, C=none: register preserved, -> COMPUTE(43)
    have hf : walkPhaseTM.step ⟨some (42 : Fin 168), (some t, none, none, c4, c5), S⟩ =
        some ⟨some (43 : Fin 168), (some t, none, none, c4, c5),
      (Function.update (Function.update S (19 : Fin 27) (t :: S (19 : Fin 27))) (22 : Fin 27) (false :: S (22 : Fin 27)))⟩ := rfl
    have hc' : cfg' = (⟨some (43 : Fin 168), (some t, none, none, c4, c5),
      (Function.update (Function.update S (19 : Fin 27) (t :: S (19 : Fin 27))) (22 : Fin 27) (false :: S (22 : Fin 27)))⟩ : walkPhaseTM.Cfg) := Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl

  · -- A=some t, B=none, C=some z: register preserved, -> COMPUTE(43)
    have hf : walkPhaseTM.step ⟨some (42 : Fin 168), (some t, none, some z, c4, c5), S⟩ =
        some ⟨some (43 : Fin 168), (some t, none, some z, c4, c5),
      (Function.update (Function.update (Function.update S (19 : Fin 27) (t :: S (19 : Fin 27))) (22 : Fin 27) (false :: S (22 : Fin 27))) (25 : Fin 27) (z :: S (25 : Fin 27)))⟩ := rfl
    have hc' : cfg' = (⟨some (43 : Fin 168), (some t, none, some z, c4, c5),
      (Function.update (Function.update (Function.update S (19 : Fin 27) (t :: S (19 : Fin 27))) (22 : Fin 27) (false :: S (22 : Fin 27))) (25 : Fin 27) (z :: S (25 : Fin 27)))⟩ : walkPhaseTM.Cfg) := Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl

  · -- A=some t, B=some y, C=none: register preserved, -> COMPUTE(43)
    have hf : walkPhaseTM.step ⟨some (42 : Fin 168), (some t, some y, none, c4, c5), S⟩ =
        some ⟨some (43 : Fin 168), (some t, some y, none, c4, c5),
      (Function.update (Function.update (Function.update S (19 : Fin 27) (t :: S (19 : Fin 27))) (22 : Fin 27) (false :: S (22 : Fin 27))) (24 : Fin 27) (y :: S (24 : Fin 27)))⟩ := rfl
    have hc' : cfg' = (⟨some (43 : Fin 168), (some t, some y, none, c4, c5),
      (Function.update (Function.update (Function.update S (19 : Fin 27) (t :: S (19 : Fin 27))) (22 : Fin 27) (false :: S (22 : Fin 27))) (24 : Fin 27) (y :: S (24 : Fin 27)))⟩ : walkPhaseTM.Cfg) := Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl

  · -- A=some t, B=some y, C=some z: register preserved, -> COMPUTE(43)
    have hf : walkPhaseTM.step ⟨some (42 : Fin 168), (some t, some y, some z, c4, c5), S⟩ =
        some ⟨some (43 : Fin 168), (some t, some y, some z, c4, c5),
      (Function.update (Function.update (Function.update (Function.update S (19 : Fin 27) (t :: S (19 : Fin 27))) (22 : Fin 27) (false :: S (22 : Fin 27))) (24 : Fin 27) (y :: S (24 : Fin 27))) (25 : Fin 27) (z :: S (25 : Fin 27)))⟩ := rfl
    have hc' : cfg' = (⟨some (43 : Fin 168), (some t, some y, some z, c4, c5),
      (Function.update (Function.update (Function.update (Function.update S (19 : Fin 27) (t :: S (19 : Fin 27))) (22 : Fin 27) (false :: S (22 : Fin 27))) (24 : Fin 27) (y :: S (24 : Fin 27))) (25 : Fin 27) (z :: S (25 : Fin 27)))⟩ : walkPhaseTM.Cfg) := Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl

-- ===== COMPUTE (43): pushes faSumO digits → 20/21, false → 23; loads carries; → FUSED(41) =====

/-- **TMARK@5 invariance — COMPUTE(43).** Any step from a label-43 config preserves slot 5: pushes
    faSumO digits at 20/21 and false at 23 (`wlComputeStk`), loads carries into the register; →
    FUSED(41). Arbitrary-stack fact — chunk-1 pattern. -/
theorem wl_tmark_inv_compute {cfg cfg' : walkPhaseTM.Cfg} (h43 : cfg.l = some (43 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.stk (5 : Fin 27) = cfg.stk (5 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (43 : Fin 168) := by simpa using h43
  subst hl0
  have hf := wl_compute_step v S
  have hc' : cfg' = (⟨some (41 : Fin 168),
      (v.1, v.2.1, v.2.2.1, faCarryO v.1 v.2.1 v.2.2.2.1, faCarryO v.1 v.2.2.1 v.2.2.2.2),
      wlComputeStk v S⟩ : walkPhaseTM.Cfg) := Option.some.inj (Eq.trans hstep.symm hf)
  subst hc'
  rfl

-- ===== SKELETON (60): folds [f,t,f] onto O@18; → FUSED(41) =====

/-- **TMARK@5 invariance — SKELETON(60).** Any step from a label-60 config preserves slot 5: folds
    the [f,t,f] and-tag onto O@18; → FUSED(41). Arbitrary-stack fact — chunk-1 pattern. With this
    lemma, EVERY cell-path label (41–58, 60) has per-step TMARK@5 invariance — the battery's
    coverage goal; chunk 4s-4 assembles the unified orbit-level lift. -/
theorem wl_tmark_inv_skeleton {cfg cfg' : walkPhaseTM.Cfg} (h60 : cfg.l = some (60 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.stk (5 : Fin 27) = cfg.stk (5 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (60 : Fin 168) := by simpa using h60
  subst hl0
  have hf := wl_skeleton_step v S
  have hc' : cfg' = (⟨some (41 : Fin 168), v,
      Function.update S (18 : Fin 27) (false :: true :: false :: S (18 : Fin 27))⟩ :
      walkPhaseTM.Cfg) := Option.some.inj (Eq.trans hstep.symm hf)
  subst hc'
  rfl

#print axioms wlFusedStk_eta
#print axioms wl_tmark_inv_fused
#print axioms wl_tmark_inv_retain
#print axioms wl_tmark_inv_compute
#print axioms wl_tmark_inv_skeleton

-- ================= B.2 inc 4s-4 — orbit assembly: unified invariance + cell-path closure + orbit lift =================
-- **What this increment lands.** Four declarations assembling the slot-5 battery (4s-1/2/3) into
-- the machinery fuel iteration needs:
--   * `wlCellPathLabel` — the cell-path label predicate: compute phase (41–43) ∨ chain cycle
--     (44–58) ∨ SKELETON(60). Exactly the labels whose δ cases write no stack slot 5.
--   * `wl_step_tmark_inv` — unified per-step TMARK@5 invariance over the whole cell range: one
--     case-split on the predicate, label resolution via Fin.eq_of_val_eq / wl_chain_label_cases_all,
--     and the 20 per-label battery lemmas. The battery's coverage goal, packaged.
--   * `wl_cell_succ_label` (Lemma A) — cell-path closure: successors of cell configs stay in range
--     or exit to DRIVER(59); the only exit is E10(58)'s exhaustion branch. Assembled from the
--     fused/retain/compute routing facts, wl_chain_advance_descent (8 non-branching chain labels),
--     and the seven arbitrary-stack drain descents.
--   * `wl_orbit_tmark_const` — orbit-level slot-5 preservation under a cell-range hypothesis:
--     TMARK@5 is constant from an orbit's start to any index whose predecessors are all cell
--     configs — INCLUDING the step into DRIVER(59), because the battery's hypothesis sits on the
--     SOURCE label (only steps FROM 59 pop TMARK). Induction on N via wl_orbit_succ_bind +
--     Option-bind reduction.
--
-- **Design notes landed in-file.**
--   * The lift's range hypothesis covers indices < N only; the target index N may carry label 59.
--     The IH carries the slot-5 equality (not a cell-label conclusion at N), and the range
--     hypothesis supplies the cell config at index k for the battery step.
--   * `rw [term]` on a structure-projection goal leaves the iota-reduction open — an explicit `rfl`
--     line is required after it (Lean 4's rw closer runs at reduced transparency).
--   * Membership arguments to multi-arg lemmas must be parenthesized when generated: application
--     is left-associative, so `f x Or.inl rfl` mis-parses as `(f x Or.inl) rfl`.
--
-- **What is deliberately NOT landed.** Fuel iteration proper (WF induction over marker count →
-- cells(L) = T): the range discharge (Lemma A + first-reach minimality → the lift's hypothesis) and
-- the visit-count loop. That is inc 4s-5.
--
-- **Evidence gates respected (U-7 / §7).** Per-step and orbit-level stack-slot facts only — no
-- termination claim, no step-count bound.

/-- **Cell-path label predicate.** Compute phase (FUSED/RETAIN/COMPUTE = 41–43), chain cycle
    (FIN..E10 = 44–58), or SKELETON(60) — exactly the labels whose δ cases write no stack slot 5
    (TMARK). Only DRIVER(59) pops TMARK@5. -/
def wlCellPathLabel (cfg : walkPhaseTM.Cfg) : Prop :=
  wlComputeLabel cfg ∨ wlChainLabel cfg ∨ cfg.l = some (60 : Fin 168)

theorem wl_step_tmark_inv {cfg cfg' : walkPhaseTM.Cfg}
    (hcell : wlCellPathLabel cfg) (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.stk (5 : Fin 27) = cfg.stk (5 : Fin 27) := by
  rcases hcell with hcomp | hchain | h60
  · obtain ⟨l, hl, hlo⟩ := hcomp
    have hcases : l = (41 : Fin 168) ∨ l = 42 ∨ l = 43 := by
      rcases hlo with h | h | h
      · exact Or.inl (Fin.eq_of_val_eq h)
      · exact Or.inr (Or.inl (Fin.eq_of_val_eq h))
      · exact Or.inr (Or.inr (Fin.eq_of_val_eq h))
    rcases hcases with rfl | rfl | rfl
    · exact wl_tmark_inv_fused hl hstep
    · exact wl_tmark_inv_retain hl hstep
    · exact wl_tmark_inv_compute hl hstep
  · obtain ⟨l, hl, hlo, hhi⟩ := hchain
    have hcases := wl_chain_label_cases_all l hlo hhi
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact wl_tmark_inv_fin hl hstep
    · exact wl_tmark_inv_fin_c hl hstep
    · exact wl_tmark_inv_restore_c hl hstep
    · exact wl_tmark_inv_restore_s hl hstep
    · exact wl_tmark_inv_newctr hl hstep
    · exact wl_tmark_inv_e1 hl hstep
    · exact wl_tmark_inv_e2 hl hstep
    · exact wl_tmark_inv_e3 hl hstep
    · exact wl_tmark_inv_e4 hl hstep
    · exact wl_tmark_inv_e5 hl hstep
    · exact wl_tmark_inv_e6 hl hstep
    · exact wl_tmark_inv_e7 hl hstep
    · exact wl_tmark_inv_e8 hl hstep
    · exact wl_tmark_inv_e9 hl hstep
    · exact wl_tmark_inv_e10 hl hstep
  · exact wl_tmark_inv_skeleton h60 hstep

/-- **Cell-path closure (Lemma A).** Any step from a cell-path config lands in the cell range
    again or exits to DRIVER(59) — the only exit is E10(58)'s exhaustion branch. Assembled from:
    `wl_fused_step_cases` / `wl_retain_routes_compute` / `wl_compute_step` (compute phase),
    `wl_chain_advance_descent` (the eight non-branching chain labels 44/45/49/50/52/54/55/57),
    the seven arbitrary-stack drain descents (46/47/48/51/53/56/58), and `wl_skeleton_step`.
    This is the fact that lets fuel iteration prove "the orbit stays in cell labels until the
    first DRIVER visit". -/
theorem wl_cell_succ_label {cfg cfg' : walkPhaseTM.Cfg}
    (hcell : wlCellPathLabel cfg) (hstep : walkPhaseTM.step cfg = some cfg') :
    wlCellPathLabel cfg' ∨ cfg'.l = some (59 : Fin 168) := by
  rcases cfg with ⟨l0, v, S⟩
  rcases hcell with hcomp | hchain | h60
  · obtain ⟨l, hl, hlo⟩ := hcomp
    have hl' : l0 = some l := by simpa using hl
    subst hl'
    have hcases : l = (41 : Fin 168) ∨ l = 42 ∨ l = 43 := by
      rcases hlo with h | h | h
      · exact Or.inl (Fin.eq_of_val_eq h)
      · exact Or.inr (Or.inl (Fin.eq_of_val_eq h))
      · exact Or.inr (Or.inr (Fin.eq_of_val_eq h))
    rcases hcases with rfl | rfl | rfl
    · -- FUSED(41): successor is FIN(44) or RETAIN(42)
      obtain ⟨l', reg', stk', hseq, hlcases⟩ := wl_fused_step_cases v S
      have hc'l : cfg'.l = some l' := by
        rw [Option.some.inj (Eq.trans hstep.symm hseq)]
        rfl
      rcases hlcases with h44 | ⟨h42, _⟩
      · exact Or.inl (Or.inr (Or.inl ⟨(44 : Fin 168), by rw [hc'l, h44], by decide, by decide⟩))
      · exact Or.inl (Or.inl ⟨(42 : Fin 168), by rw [hc'l, h42], Or.inr (Or.inl rfl)⟩)
    · -- RETAIN(42): successor is COMPUTE(43)
      obtain ⟨reg', stk', hseq, _⟩ := wl_retain_routes_compute v S
      have hc'l : cfg'.l = some (43 : Fin 168) := by
        rw [Option.some.inj (Eq.trans hstep.symm hseq)]
        rfl
      exact Or.inl (Or.inl ⟨(43 : Fin 168), hc'l, Or.inr (Or.inr rfl)⟩)
    · -- COMPUTE(43): successor is FUSED(41)
      have hc'l : cfg'.l = some (41 : Fin 168) := by
        rw [Option.some.inj (Eq.trans hstep.symm (wl_compute_step v S))]
        rfl
      exact Or.inl (Or.inl ⟨(41 : Fin 168), hc'l, Or.inl rfl⟩)
  · obtain ⟨l, hl, hlo, hhi⟩ := hchain
    have hl' : l0 = some l := by simpa using hl
    subst hl'
    have hcases := wl_chain_label_cases_all l hlo hhi
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- FIN(44): advance-descent (successor stays in chain)
      obtain ⟨c', hseq, hchain_c', _⟩ := wl_chain_advance_descent (44 : Fin 168) v S (Or.inl rfl)
      have hc' : cfg' = c' := Option.some.inj (Eq.trans hstep.symm hseq)
      subst hc'
      exact Or.inl (Or.inr (Or.inl hchain_c'))
    · -- FIN_C(45): advance-descent (successor stays in chain)
      obtain ⟨c', hseq, hchain_c', _⟩ := wl_chain_advance_descent (45 : Fin 168) v S (Or.inr (Or.inl rfl))
      have hc' : cfg' = c' := Option.some.inj (Eq.trans hstep.symm hseq)
      subst hc'
      exact Or.inl (Or.inr (Or.inl hchain_c'))
    · -- RESTORE_C(46): drain descent (successor is 59 or still in chain)
      obtain ⟨c', hseq, hlcases⟩ := wl_restore_c_descent v S
      have hc' : cfg' = c' := Option.some.inj (Eq.trans hstep.symm hseq)
      subst hc'
      rcases hlcases with h59 | ⟨hchain_c', _⟩
      · exact Or.inr h59
      · exact Or.inl (Or.inr (Or.inl hchain_c'))
    · -- RESTORE_S(47): drain descent (successor is 59 or still in chain)
      obtain ⟨c', hseq, hlcases⟩ := wl_restore_s_descent v S
      have hc' : cfg' = c' := Option.some.inj (Eq.trans hstep.symm hseq)
      subst hc'
      rcases hlcases with h59 | ⟨hchain_c', _⟩
      · exact Or.inr h59
      · exact Or.inl (Or.inr (Or.inl hchain_c'))
    · -- NEWCTR(48): drain descent (successor is 59 or still in chain)
      obtain ⟨c', hseq, hlcases⟩ := wl_newctr_descent v S
      have hc' : cfg' = c' := Option.some.inj (Eq.trans hstep.symm hseq)
      subst hc'
      rcases hlcases with h59 | ⟨hchain_c', _⟩
      · exact Or.inr h59
      · exact Or.inl (Or.inr (Or.inl hchain_c'))
    · -- E1(49): advance-descent (successor stays in chain)
      obtain ⟨c', hseq, hchain_c', _⟩ := wl_chain_advance_descent (49 : Fin 168) v S (Or.inr (Or.inr (Or.inl rfl)))
      have hc' : cfg' = c' := Option.some.inj (Eq.trans hstep.symm hseq)
      subst hc'
      exact Or.inl (Or.inr (Or.inl hchain_c'))
    · -- E2(50): advance-descent (successor stays in chain)
      obtain ⟨c', hseq, hchain_c', _⟩ := wl_chain_advance_descent (50 : Fin 168) v S (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      have hc' : cfg' = c' := Option.some.inj (Eq.trans hstep.symm hseq)
      subst hc'
      exact Or.inl (Or.inr (Or.inl hchain_c'))
    · -- E3(51): drain descent (successor is 59 or still in chain)
      obtain ⟨c', hseq, hlcases⟩ := wl_e3_descent v S
      have hc' : cfg' = c' := Option.some.inj (Eq.trans hstep.symm hseq)
      subst hc'
      rcases hlcases with h59 | ⟨hchain_c', _⟩
      · exact Or.inr h59
      · exact Or.inl (Or.inr (Or.inl hchain_c'))
    · -- E4(52): advance-descent (successor stays in chain)
      obtain ⟨c', hseq, hchain_c', _⟩ := wl_chain_advance_descent (52 : Fin 168) v S (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      have hc' : cfg' = c' := Option.some.inj (Eq.trans hstep.symm hseq)
      subst hc'
      exact Or.inl (Or.inr (Or.inl hchain_c'))
    · -- E5(53): drain descent (successor is 59 or still in chain)
      obtain ⟨c', hseq, hlcases⟩ := wl_e5_descent v S
      have hc' : cfg' = c' := Option.some.inj (Eq.trans hstep.symm hseq)
      subst hc'
      rcases hlcases with h59 | ⟨hchain_c', _⟩
      · exact Or.inr h59
      · exact Or.inl (Or.inr (Or.inl hchain_c'))
    · -- E6(54): advance-descent (successor stays in chain)
      obtain ⟨c', hseq, hchain_c', _⟩ := wl_chain_advance_descent (54 : Fin 168) v S (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      have hc' : cfg' = c' := Option.some.inj (Eq.trans hstep.symm hseq)
      subst hc'
      exact Or.inl (Or.inr (Or.inl hchain_c'))
    · -- E7(55): advance-descent (successor stays in chain)
      obtain ⟨c', hseq, hchain_c', _⟩ := wl_chain_advance_descent (55 : Fin 168) v S (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      have hc' : cfg' = c' := Option.some.inj (Eq.trans hstep.symm hseq)
      subst hc'
      exact Or.inl (Or.inr (Or.inl hchain_c'))
    · -- E8(56): drain descent (successor is 59 or still in chain)
      obtain ⟨c', hseq, hlcases⟩ := wl_e8_descent v S
      have hc' : cfg' = c' := Option.some.inj (Eq.trans hstep.symm hseq)
      subst hc'
      rcases hlcases with h59 | ⟨hchain_c', _⟩
      · exact Or.inr h59
      · exact Or.inl (Or.inr (Or.inl hchain_c'))
    · -- E9(57): advance-descent (successor stays in chain)
      obtain ⟨c', hseq, hchain_c', _⟩ := wl_chain_advance_descent (57 : Fin 168) v S (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))
      have hc' : cfg' = c' := Option.some.inj (Eq.trans hstep.symm hseq)
      subst hc'
      exact Or.inl (Or.inr (Or.inl hchain_c'))
    · -- E10(58): drain descent (successor is 59 or still in chain)
      obtain ⟨c', hseq, hlcases⟩ := wl_e10_descent v S
      have hc' : cfg' = c' := Option.some.inj (Eq.trans hstep.symm hseq)
      subst hc'
      rcases hlcases with h59 | ⟨hchain_c', _⟩
      · exact Or.inr h59
      · exact Or.inl (Or.inr (Or.inl hchain_c'))
  · -- SKELETON(60): successor is FUSED(41)
    have hl' : l0 = some (60 : Fin 168) := by simpa using h60
    subst hl'
    have hc'l : cfg'.l = some (41 : Fin 168) := by
      rw [Option.some.inj (Eq.trans hstep.symm (wl_skeleton_step v S))]
      rfl
    exact Or.inl (Or.inl ⟨(41 : Fin 168), hc'l, Or.inl rfl⟩)

/-- **Orbit-level TMARK@5 preservation.** Along any orbit whose predecessors (indices < N) are all
    cell-path configs, the config at index N has the same slot 5 as the orbit's start — including
    the step INTO DRIVER(59), because the battery's hypothesis is on the SOURCE label (steps from
    41–58/60 write no slot 5; only steps FROM 59 pop TMARK). Induction on N: the range hypothesis
    supplies the cell config at index k, `wl_orbit_succ_bind` + Option-bind reduction relate the
    step to `wl_step_tmark_inv`, and the IH carries the slot-5 equality. Fuel iteration discharges
    the range hypothesis via `wl_cell_succ_label` + first-reach minimality. -/
theorem wl_orbit_tmark_const {cfg : walkPhaseTM.Cfg} :
    ∀ N, (∀ j < N, ∃ c, wlOrbit j cfg = some c ∧ wlCellPathLabel c) →
      ∀ cN, wlOrbit N cfg = some cN → cN.stk (5 : Fin 27) = cfg.stk (5 : Fin 27) := by
  intro N
  induction N with
  | zero =>
    intro _ cN horbit
    have h0 : wlOrbit 0 cfg = some cfg := rfl
    rw [h0] at horbit
    have hcN : cN = cfg := Option.some.inj horbit.symm
    subst hcN
    rfl
  | succ k ih =>
    intro hrange cN horbit
    obtain ⟨c, horbit_k, hcell_c⟩ := hrange k (Nat.lt_succ_self k)
    have htmark_k : c.stk (5 : Fin 27) = cfg.stk (5 : Fin 27) :=
      ih (fun j hj => hrange j (by omega)) c horbit_k
    have hseq : walkPhaseTM.step c = some cN := by
      have h1 := wl_orbit_succ_bind k cfg
      rw [horbit_k] at h1
      have h2 : (some c) >>= walkPhaseTM.step = walkPhaseTM.step c := rfl
      rw [h2] at h1
      rw [horbit] at h1
      exact h1.symm
    have htmark := wl_step_tmark_inv hcell_c hseq
    exact htmark.trans htmark_k

#print axioms wl_step_tmark_inv
#print axioms wl_cell_succ_label
#print axioms wl_orbit_tmark_const

#print axioms wlCellPathLabel
#print axioms wl_step_tmark_inv
#print axioms wl_cell_succ_label
#print axioms wl_orbit_tmark_const

-- ================= B.2 inc 4s-5a — fuel-iteration prerequisites: successor existence + range closure =================
-- **What this increment lands.** Two declarations that discharge the orbit lift's range hypothesis
-- (inc 4s-5b will assemble them into the visit-consume lemma):
--   * `wl_cell_succ_exists` — every cell-path config has an explicit some-successor. The existence
--     half Lemma A presupposes: assembled from the fused/retain/compute routing facts,
--     wl_chain_advance_descent (8 non-branching chain labels), and the 7 drain descents.
--   * `wl_orbit_cell_upto_first_driver` — range closure: if N is a first-reach index for DRIVER(59)
--     from a cell-path config, every j ≤ N has an orbit config in cell range ∪ {59}. Induction on
--     j; the 59-case below N contradicts minimality.
--
-- **Why these two.** `wl_orbit_tmark_const` (4s-4) requires "∀ j < N, orbit j is a cell config".
-- The discharge route: first-reach minimality gives label ≠ 59 below N; range closure + Lemma A
-- give cell ∨ 59 at every j ≤ N; combining yields cell at every j < N. Successor existence keeps
-- the orbit alive through the induction (cell configs never halt — only DRIVER's none-branch exits).
--
-- **What is deliberately NOT landed.** First-reach extraction (Nat.find / least-index), the
-- visit-consume lemma (one marker per visit), and the fuel-iteration WF induction. Those are
-- inc 4s-5b/5c.
--
-- **Evidence gates respected (U-7 / §7).** Orbit-range facts only — no termination claim, no
-- step-count bound.

/-- **Cell configs never halt.** Every `wlCellPathLabel` config has an explicit some-successor —
    assembled from the routing facts (`wl_fused_step_cases`, `wl_retain_routes_compute`,
    `wl_compute_step`), `wl_chain_advance_descent` (the eight non-branching chain labels), and the
    seven arbitrary-stack drain descents. This is the existence half that Lemma A's hypothesis
    presupposes; the range-closure induction needs it to keep the orbit alive at every index. -/
theorem wl_cell_succ_exists {cfg : walkPhaseTM.Cfg} (hcell : wlCellPathLabel cfg) :
    ∃ cfg', walkPhaseTM.step cfg = some cfg' := by
  rcases cfg with ⟨l0, v, S⟩
  rcases hcell with hcomp | hchain | h60
  · obtain ⟨l, hl, hlo⟩ := hcomp
    have hl' : l0 = some l := by simpa using hl
    subst hl'
    have hcases : l = (41 : Fin 168) ∨ l = 42 ∨ l = 43 := by
      rcases hlo with h | h | h
      · exact Or.inl (Fin.eq_of_val_eq h)
      · exact Or.inr (Or.inl (Fin.eq_of_val_eq h))
      · exact Or.inr (Or.inr (Fin.eq_of_val_eq h))
    rcases hcases with rfl | rfl | rfl
    · -- FUSED(41)
      obtain ⟨l', reg', stk', hseq, _⟩ := wl_fused_step_cases v S
      exact ⟨_, hseq⟩
    · -- RETAIN(42)
      obtain ⟨reg', stk', hseq, _⟩ := wl_retain_routes_compute v S
      exact ⟨_, hseq⟩
    · -- COMPUTE(43)
      exact ⟨_, wl_compute_step v S⟩
  · obtain ⟨l, hl, hlo, hhi⟩ := hchain
    have hl' : l0 = some l := by simpa using hl
    subst hl'
    have hcases := wl_chain_label_cases_all l hlo hhi
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- FIN(44)
      obtain ⟨c', hseq, _, _⟩ := wl_chain_advance_descent (44 : Fin 168) v S (Or.inl rfl)
      exact ⟨c', hseq⟩
    · -- FIN_C(45)
      obtain ⟨c', hseq, _, _⟩ := wl_chain_advance_descent (45 : Fin 168) v S (Or.inr (Or.inl rfl))
      exact ⟨c', hseq⟩
    · -- RESTORE_C(46)
      obtain ⟨c', hseq, _⟩ := wl_restore_c_descent v S
      exact ⟨c', hseq⟩
    · -- RESTORE_S(47)
      obtain ⟨c', hseq, _⟩ := wl_restore_s_descent v S
      exact ⟨c', hseq⟩
    · -- NEWCTR(48)
      obtain ⟨c', hseq, _⟩ := wl_newctr_descent v S
      exact ⟨c', hseq⟩
    · -- E1(49)
      obtain ⟨c', hseq, _, _⟩ := wl_chain_advance_descent (49 : Fin 168) v S (Or.inr (Or.inr (Or.inl rfl)))
      exact ⟨c', hseq⟩
    · -- E2(50)
      obtain ⟨c', hseq, _, _⟩ := wl_chain_advance_descent (50 : Fin 168) v S (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      exact ⟨c', hseq⟩
    · -- E3(51)
      obtain ⟨c', hseq, _⟩ := wl_e3_descent v S
      exact ⟨c', hseq⟩
    · -- E4(52)
      obtain ⟨c', hseq, _, _⟩ := wl_chain_advance_descent (52 : Fin 168) v S (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      exact ⟨c', hseq⟩
    · -- E5(53)
      obtain ⟨c', hseq, _⟩ := wl_e5_descent v S
      exact ⟨c', hseq⟩
    · -- E6(54)
      obtain ⟨c', hseq, _, _⟩ := wl_chain_advance_descent (54 : Fin 168) v S (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      exact ⟨c', hseq⟩
    · -- E7(55)
      obtain ⟨c', hseq, _, _⟩ := wl_chain_advance_descent (55 : Fin 168) v S (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      exact ⟨c', hseq⟩
    · -- E8(56)
      obtain ⟨c', hseq, _⟩ := wl_e8_descent v S
      exact ⟨c', hseq⟩
    · -- E9(57)
      obtain ⟨c', hseq, _, _⟩ := wl_chain_advance_descent (57 : Fin 168) v S (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))
      exact ⟨c', hseq⟩
    · -- E10(58)
      obtain ⟨c', hseq, _⟩ := wl_e10_descent v S
      exact ⟨c', hseq⟩
  · -- SKELETON(60)
    have hl' : l0 = some (60 : Fin 168) := by simpa using h60
    subst hl'
    exact ⟨_, wl_skeleton_step v S⟩

-- ===== Range closure: up to the first DRIVER visit, the orbit stays in cell range ∪ {59} =====

/-- **Range closure up to first DRIVER.** If `N` is an index where the orbit from a cell-path
    config carries label 59 and no earlier index does (first-reach minimality), then every
    `j ≤ N` has an orbit config that is a cell-path config or carries label 59. Induction on j:
    `wl_cell_succ_exists` keeps the orbit alive, `wl_cell_succ_label` keeps successors in range,
    and a label-59 config below N contradicts minimality. Fuel iteration uses this (with the
    59-case excluded below N) to discharge `wl_orbit_tmark_const`'s range hypothesis. -/
theorem wl_orbit_cell_upto_first_driver {cfg : walkPhaseTM.Cfg} (hcell0 : wlCellPathLabel cfg)
    {N : ℕ} (hmin : ∀ m < N, wlOrbitLabel m cfg ≠ some (59 : Fin 168)) :
    ∀ j ≤ N, ∃ c, wlOrbit j cfg = some c ∧
      (wlCellPathLabel c ∨ c.l = some (59 : Fin 168)) := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨cfg, rfl, Or.inl hcell0⟩
  | succ k ih =>
    intro hk1
    obtain ⟨c, horbit_k, hrange_k⟩ := ih (by omega)
    rcases hrange_k with hcell_c | h59_c
    · -- c is a cell config: successor exists, Lemma A keeps it in range
      obtain ⟨c', hseq⟩ := wl_cell_succ_exists hcell_c
      have horbit_k1 : wlOrbit k.succ cfg = some c' := by
        have h1 := wl_orbit_succ_bind k cfg
        rw [horbit_k] at h1
        have h2 : (some c) >>= walkPhaseTM.step = walkPhaseTM.step c := rfl
        rw [h2, hseq] at h1
        exact h1
      exact ⟨c', horbit_k1, wl_cell_succ_label hcell_c hseq⟩
    · -- c.l = some 59 with k < N contradicts first-reach minimality
      exfalso
      have hlabel : wlOrbitLabel k cfg = some (59 : Fin 168) := by
        show (wlOrbit k cfg).bind (fun x => x.l) = some (59 : Fin 168)
        rw [horbit_k]
        exact h59_c
      exact hmin k (by omega) hlabel

#print axioms wl_cell_succ_exists
#print axioms wl_orbit_cell_upto_first_driver

-- ================= B.2 inc 4s-5b — first-reach extraction + the visit-consume lemma =================
-- **What this increment lands.** Two declarations closing the L-region fuel-iteration loop body:
--   * `wl_orbit_least_label` — any reached label has a LEAST orbit index carrying it, with no
--     earlier index doing so (least-number principle over `wlReachesLabel`: `Nat.find` +
--     `find_spec`/`find_min`). Generic over the label; instantiated at DRIVER(59).
--   * `wl_ldriver_visit_consume` — one full L-cell visit consumes exactly one TMARK: from
--     DRIVER(59) with `marker :: tRest` at slot 5, the orbit reaches a config at label 59 whose
--     slot 5 is `tRest`.
--
-- **Visit-consume composition** (all pieces pre-landed; this increment is pure assembly):
--   1. driver pop — `wl_ldriver_some`: cfg₀ → SKELETON(60) with slot 5 = `tRest`, marker into
--      register.1;
--   2. first reach from SKELETON — `wl_skeleton_reaches_driver` + `wl_orbit_least_label` give the
--      least visit index N with minimality;
--   3. range closure (4s-5a) — every j ≤ N has an orbit config in cell range ∪ {59}; below N the
--      59-case contradicts minimality → cell configs everywhere below N = the lift's hypothesis;
--   4. orbit lift (4s-4) — slot 5 constant from cfg₁ to index N: c₂.stk 5 = cfg₁.stk 5 = `tRest`;
--   5. re-indexing — `wl_orbit_succ` on the driver-pop equation: orbit (N+1) cfg₀ = orbit N cfg₁.
--
-- **What is deliberately NOT landed.** The fuel-iteration induction itself (marker-list recursion →
-- TMARK empty → driver-none exit) and its tie to `cells(L) = T`. That is inc 4s-5c.
--
-- **Evidence gates respected (U-7 / §7).** Existence-only visit facts — no numeric step bound, no
-- termination claim; the B.4 ledger bound remains a separate statement (AC-5c/5d).

/-- **Least reach index.** Any reached label has a LEAST orbit index carrying it, with no earlier
    index doing so — the least-number principle (`Nat.find` + `find_spec`/`find_min`) wrapped over
    `wlReachesLabel`. Fuel iteration uses it to pick the first DRIVER(59) visit index, which is what
    makes the range-closure hypothesis (cell configs below N) and the orbit lift applicable. -/
theorem wl_orbit_least_label {l : Fin 168} {cfg : walkPhaseTM.Cfg}
    (hreach : wlReachesLabel l cfg) :
    ∃ N, wlOrbitLabel N cfg = some l ∧ ∀ m < N, wlOrbitLabel m cfg ≠ some l := by
  refine ⟨Nat.find hreach, Nat.find_spec hreach, ?_⟩
  intro m hm hpm
  exact Nat.find_min hreach hm hpm

/-- **One L-cell visit consumes exactly one TMARK.** From DRIVER(59) with `marker :: tRest` at
    slot 5, the orbit reaches a config at label 59 whose slot 5 is `tRest`. Composition: driver pop
    (`wl_ldriver_some` → SKELETON(60) with slot 5 = `tRest`, marker into register.1) + first reach
    from SKELETON (`wl_skeleton_reaches_driver` + `wl_orbit_least_label`) + range closure
    (`wl_orbit_cell_upto_first_driver`, 4s-5a) discharging the lift's hypothesis + orbit lift
    (`wl_orbit_tmark_const`, 4s-4) carrying slot 5 across the cell path + `wl_orbit_succ`
    re-indexing back to the driver config. The visit index is N.succ (driver pop + N cell-path
    steps). This is the loop body of the L-region fuel iteration (cells(L) = T). -/
theorem wl_ldriver_visit_consume (v : CCReg) (marker : Bool) (tRest : List Bool)
    (S : Fin 27 → List Bool) :
    ∃ (N : ℕ) (cfg₂ : walkPhaseTM.Cfg),
      wlOrbit N.succ ⟨some (59 : Fin 168), v, wlLDrvStk (marker :: tRest) S⟩ = some cfg₂ ∧
      cfg₂.l = some (59 : Fin 168) ∧
      cfg₂.stk (5 : Fin 27) = tRest := by
  -- Step 1: driver pop — cfg₀ steps to the SKELETON config cfg₁ with slot 5 = tRest
  have hstep₀ := wl_ldriver_some v tRest marker S
  let cfg₁ : walkPhaseTM.Cfg := ⟨some (60 : Fin 168),
    (some marker, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), wlLDrvStk tRest S⟩
  have hcell₁ : wlCellPathLabel cfg₁ := Or.inr (Or.inr rfl)
  -- Step 2: first reach of DRIVER(59) from cfg₁, with minimality
  have hreach : wlReachesLabel (59 : Fin 168) cfg₁ := wl_skeleton_reaches_driver rfl
  obtain ⟨N, hreach_N, hmin_N⟩ := wl_orbit_least_label hreach
  -- Step 3: range closure at cfg₁ → the lift's hypothesis (cell configs below N)
  have hrangecfg₁ : ∀ j < N, ∃ c, wlOrbit j cfg₁ = some c ∧ wlCellPathLabel c := by
    intro j hj
    obtain ⟨c, horbit_j, hrange_j⟩ := wl_orbit_cell_upto_first_driver hcell₁ hmin_N j (by omega)
    rcases hrange_j with hcell_c | h59_c
    · exact ⟨c, horbit_j, hcell_c⟩
    · exfalso
      have hlabel : wlOrbitLabel j cfg₁ = some (59 : Fin 168) := by
        show (wlOrbit j cfg₁).bind (fun x => x.l) = some (59 : Fin 168)
        rw [horbit_j]
        exact h59_c
      exact hmin_N j hj hlabel
  -- Step 4: orbit lift at cfg₁ — the config at index N has slot 5 = cfg₁.stk 5 = tRest
  obtain ⟨c₂, horbit_N, hc₂l⟩ := wl_orbit_label_eq_some hreach_N
  have htmark : c₂.stk (5 : Fin 27) = cfg₁.stk (5 : Fin 27) :=
    wl_orbit_tmark_const N hrangecfg₁ c₂ horbit_N
  have hc₁stk5 : cfg₁.stk (5 : Fin 27) = tRest := rfl
  -- Step 5: compose with the driver pop — orbit (N+1) cfg₀ = orbit N cfg₁
  refine ⟨N, c₂, ?_, hc₂l, htmark.trans hc₁stk5⟩
  have hcomp := wl_orbit_succ hstep₀ N
  rw [hcomp]
  exact horbit_N

#print axioms wl_orbit_least_label
#print axioms wl_ldriver_visit_consume

-- ================= B.2 inc 4s-5c — the fuel-iteration induction: cells(L) markers all consumed =================
-- **What this increment lands.** The L-region fuel iteration proper — four declarations:
--   * `wl_ldriver_some_gen` — driver pop generalized to ARBITRARY stacks (the landed
--     `wl_ldriver_some` is wlLDrvStk-shaped; the induction needs opaque reached configs).
--   * `wl_ldriver_visit_consume_gen` — visit-consume (4s-5b) generalized the same way.
--   * `wl_L_fuel_iterate_aux` / `wl_L_fuel_iterate` — **from any DRIVER(59) config, some orbit
--     reaches a DRIVER config with TMARK@5 = []**: plain structural induction on the marker list,
--     one visit per cons cell. With `wl_ldriver_none`, the reached empty-TMARK config steps to
--     A-ENTRY(161) — the L-region exit condition.
--
-- **Induction structure.** `tmark = []`: k = 0, the config itself. `tmark = marker :: tRest`: one
-- visit (`wl_ldriver_visit_consume_gen`) reaches a config at label 59 with slot 5 = `tRest`; the IH
-- applies there (label 59 ✓, slot 5 = tRest ✓); orbits compose via `Function.iterate_add`.
--
-- **Transparency trap documented in-file.** rcases leaves the stack at the abstract
-- walkPhaseTM.K/Γ type; rewriting with a hypothesis whose LHS carries `some (59 : Fin 168)` against
-- such a target hits the Λ/Fin 168 implicit-transparency boundary (same family as inc 4s-1's
-- rw-at-hstep failure). The composition therefore goes through type-directed Eq.trans/congrArg —
-- defeq checks at default transparency — with rw only on generic patterns (iterate_add, comp_apply).
--
-- **Evidence gates respected (U-7 / §7).** Existence-only: "some orbit reaches empty TMARK" — no
-- numeric step bound, no termination claim beyond the orbit existence; the B.4 ledger bound is a
-- separate statement (AC-5c/5d), never conflated.

/-- **Driver pop, generalized to arbitrary stacks.** From label DRIVER(59) with slot 5 =
    `marker :: tRest`, one step goes to SKELETON(60) with slot 5 := `tRest` (update tower), marker
    into register.1. Proof: rewrite the goal's stack into update-tower form (the slot-5 read then
    reduces to the cons form) and evaluate δ by rfl. Note: rewriting INTO a hypothesis hits the
    Λ/Fin 168 implicit-transparency boundary, so the rewrite goes goal-side only. -/
theorem wl_ldriver_some_gen (v : CCReg) (marker : Bool) (tRest : List Bool)
    (stk : Fin 27 → List Bool) (h5 : stk (5 : Fin 27) = marker :: tRest) :
    walkPhaseTM.step ⟨some (59 : Fin 168), v, stk⟩ =
    some ⟨some (60 : Fin 168), (some marker, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update stk (5 : Fin 27) tRest⟩ := by
  -- Rewrite the goal's stack into update-tower form (slot-5 read reduces to the cons form),
  -- then δ evaluates by rfl. Rewriting INTO a hypothesis hits the Λ/Fin 168 implicit-transparency
  -- boundary, so the rewrite goes goal-side only.
  have hupd : Function.update stk (5 : Fin 27) (marker :: tRest) = stk := by
    funext k
    by_cases hk : k = (5 : Fin 27) <;> simp [Function.update, hk, h5]
  rw [← hupd]
  rfl

/-- **Visit-consume, generalized to arbitrary stacks** (`wl_ldriver_visit_consume`'s stack was
    `wlLDrvStk`-shaped; the fuel iteration needs the opaque reached configs). Same composition:
    driver pop (`wl_ldriver_some_gen`) + first reach from SKELETON (`wl_skeleton_reaches_driver` +
    `wl_orbit_least_label`) + range closure (`wl_orbit_cell_upto_first_driver`) discharging the
    lift's hypothesis + orbit lift (`wl_orbit_tmark_const`) carrying slot 5 across the cell path +
    `wl_orbit_succ` re-indexing. One visit consumes exactly one TMARK: slot 5 goes `marker :: tRest`
    → `tRest`. -/
theorem wl_ldriver_visit_consume_gen (v : CCReg) (marker : Bool) (tRest : List Bool)
    (stk : Fin 27 → List Bool) (h5 : stk (5 : Fin 27) = marker :: tRest) :
    ∃ (N : ℕ) (cfg₂ : walkPhaseTM.Cfg),
      wlOrbit N.succ ⟨some (59 : Fin 168), v, stk⟩ = some cfg₂ ∧
      cfg₂.l = some (59 : Fin 168) ∧
      cfg₂.stk (5 : Fin 27) = tRest := by
  have hstep₀ := wl_ldriver_some_gen v marker tRest stk h5
  let cfg₁ : walkPhaseTM.Cfg := ⟨some (60 : Fin 168),
    (some marker, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), Function.update stk (5 : Fin 27) tRest⟩
  have hcell₁ : wlCellPathLabel cfg₁ := Or.inr (Or.inr rfl)
  have hreach : wlReachesLabel (59 : Fin 168) cfg₁ := wl_skeleton_reaches_driver rfl
  obtain ⟨N, hreach_N, hmin_N⟩ := wl_orbit_least_label hreach
  have hrangecfg₁ : ∀ j < N, ∃ c, wlOrbit j cfg₁ = some c ∧ wlCellPathLabel c := by
    intro j hj
    obtain ⟨c, horbit_j, hrange_j⟩ := wl_orbit_cell_upto_first_driver hcell₁ hmin_N j (by omega)
    rcases hrange_j with hcell_c | h59_c
    · exact ⟨c, horbit_j, hcell_c⟩
    · exfalso
      have hlabel : wlOrbitLabel j cfg₁ = some (59 : Fin 168) := by
        show (wlOrbit j cfg₁).bind (fun x => x.l) = some (59 : Fin 168)
        rw [horbit_j]
        exact h59_c
      exact hmin_N j hj hlabel
  obtain ⟨c₂, horbit_N, hc₂l⟩ := wl_orbit_label_eq_some hreach_N
  have htmark : c₂.stk (5 : Fin 27) = cfg₁.stk (5 : Fin 27) :=
    wl_orbit_tmark_const N hrangecfg₁ c₂ horbit_N
  have hc₁stk5 : cfg₁.stk (5 : Fin 27) = tRest := rfl
  refine ⟨N, c₂, ?_, hc₂l, htmark.trans hc₁stk5⟩
  have hcomp := wl_orbit_succ hstep₀ N
  rw [hcomp]
  exact horbit_N

/-- **Fuel iteration, marker-list induction.** For every TMARK list `tmark`, any DRIVER(59) config
    with slot 5 = `tmark` has an orbit reaching a DRIVER config whose slot 5 is `[]`. Plain
    structural induction on `tmark`: nil case is the config itself (k = 0); cons case runs one
    visit (`wl_ldriver_visit_consume_gen`, marker consumed, slot 5 = `tRest`) and applies the IH at
    the reached config. Orbit composition uses `Function.iterate_add` + `comp_apply` — NO rw on the
    visit equation, because rcases leaves the stack at the abstract walkPhaseTM.K/Γ type and
    rewriting against `some (59 : Fin 168)` there hits the Λ/Fin 168 implicit-transparency boundary;
    the chain goes through type-directed `Eq.trans`/`congrArg` instead. -/
theorem wl_L_fuel_iterate_aux : ∀ (tmark : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (59 : Fin 168) → cfg.stk (5 : Fin 27) = tmark →
      ∃ (k : ℕ) (cfg' : walkPhaseTM.Cfg),
        wlOrbit k cfg = some cfg' ∧ cfg'.l = some (59 : Fin 168) ∧
        cfg'.stk (5 : Fin 27) = [] := by
  intro tmark
  induction tmark with
  | nil =>
    intro cfg h59 hstk
    refine ⟨0, cfg, ?_, h59, hstk⟩
    show wlOrbit 0 cfg = some cfg
    rfl
  | cons marker tRest ih =>
    intro cfg h59 hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (59 : Fin 168) := by simpa using h59
    subst hl0
    obtain ⟨N, cfg₂, horbit, hc₂l, hc₂stk⟩ := wl_ldriver_visit_consume_gen v marker tRest S hstk
    obtain ⟨k', c'', horbit', hc''l, hc''stk⟩ := ih cfg₂ hc₂l hc₂stk
    -- Orbit composition WITHOUT rw on horbit: rcases left S at the abstract walkPhaseTM.K/Γ type,
    -- and rewriting with a hypothesis whose LHS carries `some (59 : Fin 168)` against that target
    -- hits the Λ/Fin 168 implicit-transparency boundary. Type-directed Eq.trans/congrArg chain
    -- instead (defeq checks at default transparency); the iterate_add + comp_apply rws are safe
    -- because their patterns are generic.
    have hcomp : wlOrbit (k' + N.succ) ⟨some (59 : Fin 168), v, S⟩ = some c'' := by
      have h2 : (flip bind walkPhaseTM.step)^[N.succ]
          (some ⟨some (59 : Fin 168), v, S⟩) = some cfg₂ := horbit
      have h3 : (flip bind walkPhaseTM.step)^[k'] (some cfg₂) = some c'' := horbit'
      have h4 : (flip bind walkPhaseTM.step)^[k']
          ((flip bind walkPhaseTM.step)^[N.succ]
            (some ⟨some (59 : Fin 168), v, S⟩)) = some c'' :=
        Eq.trans (congrArg _ h2) h3
      have h1 : (flip bind walkPhaseTM.step)^[k' + N.succ]
          (some ⟨some (59 : Fin 168), v, S⟩) =
        (flip bind walkPhaseTM.step)^[k']
          ((flip bind walkPhaseTM.step)^[N.succ]
            (some ⟨some (59 : Fin 168), v, S⟩)) := by
        rw [Function.iterate_add, Function.comp_apply]
      exact Eq.trans h1 h4
    refine ⟨k' + N.succ, c'', hcomp, hc''l, hc''stk⟩

/-- **Fuel iteration (config form).** From any DRIVER(59) config, some orbit reaches a DRIVER
    config with TMARK@5 = [] — all markers consumed after finitely many visits. The L-region exit
    condition: from the reached config, `wl_ldriver_none` steps to A-ENTRY(161). This is the
    existence-only core of `cells(L) = T`; no numeric step bound (the B.4 ledger bound remains a
    separate statement, AC-5c/5d). -/
theorem wl_L_fuel_iterate {cfg : walkPhaseTM.Cfg} (h59 : cfg.l = some (59 : Fin 168)) :
    ∃ (k : ℕ) (cfg' : walkPhaseTM.Cfg),
      wlOrbit k cfg = some cfg' ∧ cfg'.l = some (59 : Fin 168) ∧
      cfg'.stk (5 : Fin 27) = [] :=
  wl_L_fuel_iterate_aux (cfg.stk (5 : Fin 27)) cfg h59 rfl

#print axioms wl_ldriver_some_gen
#print axioms wl_ldriver_visit_consume_gen
#print axioms wl_L_fuel_iterate_aux
#print axioms wl_L_fuel_iterate

-- ================= B.2 inc 4t — the L-region exit: DRIVER configs reach CONST_DRAIN_A(161) =================
-- **What this increment lands.** The L-region exit condition — two declarations:
--   * `wl_ldriver_none_step` — from ANY config at DRIVER(59) with TMARK@5 = [] (opaque stack),
--     one step exists to a config at CONST_DRAIN_A(161), register.1 := none. The arbitrary-stack
--     analogue of the landed `wl_ldriver_none` (which is wlLDrvStk-shaped).
--   * `wl_L_exit_reaches_161` — **from any DRIVER(59) config, some orbit reaches label 161**:
--     fuel iteration consumes all markers → empty-TMARK DRIVER config → one none-step to 161.
--
-- **Why this closes the L-region story (existence-only).** The walk enters L with TMARK@5 =
-- replicate T false; each cell visit consumes one marker (4s-5b/5c); after T visits TMARK is empty
-- and the driver-none step exits to CONST_DRAIN_A(161). This is the exit half of cells(L) = T in
-- its existence-only form — no numeric step bound (the B.4 ledger bound remains a separate
-- statement, AC-5c/5d). `wlWalkTerminates`'s full assembly still rides blocker items 1–4.
--
-- **Proof mechanics documented in-file.** (1) rcases leaves slot-5 hypotheses at unreduced
-- projection form — reduce once before simp/exact use. (2) congrArg's function argument needs an
-- EXPLICIT lambda here; the `_` placeholder mis-elaborates. (3) rw is safe in the exit composition
-- because the fuel-iteration orbit equation's LHS carries a bare cfg variable — the Λ/Fin 168
-- implicit-transparency boundary only fires when a hypothesis LHS carries a literal config against
-- an abstract-typed target.
--
-- **Evidence gates respected (U-7 / §7).** Existence-only: "some orbit reaches 161" — no numeric
-- bound, no termination claim beyond orbit existence.

/-- **Driver-none existence step, arbitrary stacks.** From ANY config at DRIVER(59) with TMARK@5
    = [] (opaque stack — not `wlLDrvStk`-shaped; the fuel iteration reaches such configs), one step
    exists to a config at CONST_DRAIN_A(161) with register.1 := none. δ evaluated by rfl on the
    update-shaped stack (slot-5 read reduces to nil form); connected goal-side via `congrArg` with
    an EXPLICIT lambda + `Eq.trans` — the `_` placeholder mis-elaborates congrArg's function
    argument here, and rewriting into hypotheses hits the Λ/Fin 168 implicit-transparency boundary.
    Note: rcases leaves the slot-5 hypothesis at unreduced projection form; reduce it once before
    simp/exact use. -/
theorem wl_ldriver_none_step {cfg : walkPhaseTM.Cfg} (h59 : cfg.l = some (59 : Fin 168))
    (h5 : cfg.stk (5 : Fin 27) = []) :
    ∃ c', walkPhaseTM.step cfg = some c' ∧ c'.l = some (161 : Fin 168) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (59 : Fin 168) := by simpa using h59
  subst hl0
  -- rcases leaves h5 at the unreduced projection form; reduce it once for simp/exact use
  have h5' : S (5 : Fin 27) = [] := h5
  -- δ on the update-shaped stack: slot-5 read reduces to nil form → goto 161, register.1 := none
  have hstep : walkPhaseTM.step ⟨some (59 : Fin 168), v, Function.update S (5 : Fin 27) []⟩ =
      some ⟨some (161 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update (Function.update S (5 : Fin 27) []) (5 : Fin 27) []⟩ := rfl
  -- connect goal-side: step C S = step C (update S 5 []) via an EXPLICIT lambda — the `_`
  -- placeholder mis-elaborates congrArg's function argument here
  have hcong : walkPhaseTM.step ⟨some (59 : Fin 168), v, S⟩ =
      walkPhaseTM.step ⟨some (59 : Fin 168), v, Function.update S (5 : Fin 27) []⟩ := by
    have hupd : Function.update S (5 : Fin 27) [] = S := by
      funext k
      by_cases hk : k = (5 : Fin 27)
      · subst hk; exact h5'.symm
      · simp [Function.update, hk]
    exact congrArg (fun I => walkPhaseTM.step ⟨some (59 : Fin 168), v, I⟩) hupd.symm
  refine ⟨⟨some (161 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
    Function.update (Function.update S (5 : Fin 27) []) (5 : Fin 27) []⟩, ?_, rfl⟩
  exact Eq.trans hcong hstep

/-- **L-region exit (existence-only).** From any config at DRIVER(59), some orbit reaches
    CONST_DRAIN_A(161): fuel iteration (`wl_L_fuel_iterate`, 4s-5c) consumes all markers down to an
    empty-TMARK DRIVER config, then one `wl_ldriver_none_step` exits to 161. This is the L-region
    exit condition — a component of `wlWalkTerminates`'s L obligation (existence-only per AC-5d;
    the full assembly rides the gated cycle-return composition, B/rMat/rDrain cell step facts, and
    region-transition machine facts). Composition note: rw is safe here because the fuel-iteration
    orbit equation's LHS carries a bare cfg variable — no literal `some (59 : Fin 168)` against an
    abstract-typed target. -/
theorem wl_L_exit_reaches_161 {cfg : walkPhaseTM.Cfg} (h59 : cfg.l = some (59 : Fin 168)) :
    ∃ N, wlOrbitLabel N cfg = some (161 : Fin 168) := by
  obtain ⟨k, cfg', horbit, hc'l, hc's⟩ := wl_L_fuel_iterate h59
  obtain ⟨c'', hstep', hc''l⟩ := wl_ldriver_none_step hc'l hc's
  have h1 : wlOrbit k.succ cfg = some c'' := by
    rw [wl_orbit_succ_bind, horbit]
    exact hstep'
  refine ⟨k.succ, ?_⟩
  show (wlOrbit k.succ cfg).bind (fun x => x.l) = some (161 : Fin 168)
  rw [h1]
  exact hc''l

#print axioms wl_ldriver_none_step
#print axioms wl_L_exit_reaches_161

-- ================= B.2 inc 4u — descent-tree lift: every cell-path config exits to CONST_DRAIN_A(161) =================
-- **What this increment lands.** The L-region narrative closed at the config level — two
-- declarations, both pure assembly:
--   * `wl_cell_reaches_driver` — every wlCellPathLabel config (compute 41–43 ∨ chain 44–58 ∨
--     SKELETON 60) reaches DRIVER(59). Case analysis over the three pre-landed reachability
--     lemmas: wl_compute_reaches_driver (via FIN 44), wl_chain_reaches_driver (inc 4o: WF fix over
--     wlChainMeasure), wl_skeleton_reaches_driver.
--   * `wl_cell_exit_reaches_161` — every cell-path config eventually reaches CONST_DRAIN_A(161):
--     reach DRIVER(59), consume all TMARK markers (fuel iteration, 4s-5c), one driver-none step to
--     161 (inc 4t). Two-phase composition through wl_orbit_add.
--
-- **Why this is assembly, not new machinery.** The descent tree was already standing: inc 4o's WF
-- fix over the chain lex measure, inc 4p-C's compute→FIN route, inc 4q-C's SKELETON step, and
-- wl_orbit_add's iterate-additivity glue. This increment connects them at the wlCellPathLabel level
-- and composes with the 4t exit.
--
-- **Evidence gates respected (U-7 / §7).** Existence-only: "some orbit reaches 161" — no numeric
-- step bound, no termination claim beyond orbit existence. `wlWalkTerminates`'s full assembly still
-- rides blocker items 1–4 (cycle-return composition for the other regions, region transitions as
-- machine facts).

/-- **Descent-tree lift: every cell-path config reaches DRIVER(59).** Case analysis on
    `wlCellPathLabel`: the compute phase (41–43) rides `wl_compute_reaches_driver` (via FIN(44),
    inc 4p-C), the chain cycle (44–58) rides `wl_chain_reaches_driver` (inc 4o: WF fix over
    `wlChainMeasure` = lex(stagesRemaining, activeDrainRemainder), with `wl_chain_step_descent` as
    the step relation and `wl_reaches_driver_of_exit` for the exit branch), and SKELETON(60) rides
    `wl_skeleton_reaches_driver`. Pure assembly — no new descent machinery. -/
theorem wl_cell_reaches_driver {cfg : walkPhaseTM.Cfg} (hcell : wlCellPathLabel cfg) :
    wlReachesLabel (59 : Fin 168) cfg := by
  rcases hcell with hcomp | hchain | h60
  · exact wl_compute_reaches_driver hcomp
  · exact wl_chain_reaches_driver cfg hchain
  · exact wl_skeleton_reaches_driver h60

/-- **Every cell-path config exits to CONST_DRAIN_A(161).** The full L-region narrative in
    existence-only form: from any compute/chain/SKELETON config, the orbit first reaches DRIVER(59)
    (`wl_cell_reaches_driver`), then the fuel iteration consumes all TMARK markers and one
    driver-none step exits to 161 (`wl_L_exit_reaches_161`, inc 4t). Two-phase composition through
    `wl_orbit_add` (iterate-additivity). This is the config-level statement that the L region drains
    — a component of `wlWalkTerminates`'s L obligation; existence-only per AC-5d, no numeric step
    bound (the B.4 ledger bound remains a separate statement). -/
theorem wl_cell_exit_reaches_161 {cfg : walkPhaseTM.Cfg} (hcell : wlCellPathLabel cfg) :
    ∃ N, wlOrbitLabel N cfg = some (161 : Fin 168) := by
  obtain ⟨N, hN⟩ := wl_cell_reaches_driver hcell
  obtain ⟨cN, horbitN, hcNl⟩ := wl_orbit_label_eq_some hN
  obtain ⟨M, hM⟩ := wl_L_exit_reaches_161 hcNl
  refine ⟨N + M, ?_⟩
  show (wlOrbit (N + M) cfg).bind (fun x => x.l) = some (161 : Fin 168)
  rw [wl_orbit_add horbitN]
  exact hM

#print axioms wl_cell_reaches_driver
#print axioms wl_cell_exit_reaches_161

-- ================= B.2 inc 5a — B/rDrain push-only cell-cycle step facts (blocker item 2, first leg) =================
-- **What this increment lands.** The first step-fact battery for the post-L regions: eight labels
-- across B (123/124/125/126/128/131) and rDrain (156/157), all "push tag onto O@18 + goto" with
-- registers untouched — the wl_e1_step / wl_e6_step pattern (rfl unfolds δ into the same-slot
-- update tower; `wl_update3_same_slot` collapses it to the last write; single-push labels ride
-- plain rfl per wl_e4_step). Grounding: WalkPhase.lean δ code — B section :1155-1269, R section
-- :1319-1486.
--
-- **Storage convention (pinned by landed wl_e6_step).** Each push PREPENDS its value, so the final
-- O@18 list is the REVERSE of δ source order; the δ comments ([f,f,t] etc.) describe the tag in
-- stream order (what DRAIN's reversal eventually emits), the lemmas state storage form. B2 and
-- BASE_TT are the non-palindromic discriminators: source [t,f,f] → storage `false :: false :: true`.
--
-- **What is deliberately NOT landed.** The drain-loop labels (RESTORE_S 121, NEWCTR 122, E8 127,
-- E10 129), the branch/pop labels (FUSED_B 117, RETAIN_B 118, COMPUTE_B 119, FIN_C 120, DRIVER 130),
-- all of rMat (132–136: selection-branch + PF/PT drain materialization), and the rest of rDrain
-- (137–155: full dual-fuel cell cycle + R_DRIVER). Those are subsequent increments of blocker item
-- 2; this battery is their foundation — every cell visit emits these tags.
--
-- **Evidence gates respected (U-7 / §7).** Raw δ transition facts only — no reachability, no
-- termination claim, no step bound. These are the per-label transition facts §5.1's cellWork
-- descent lemmas ride on.

-- ===== B section: push-only labels =====

/-- **B1 -> B2** (label 123): cell-and tag [f,t,f] onto O@18, advance to B2(124). Storage =
    reverse of source = [f,t,f] (palindromic). Registers untouched. -/
theorem wl_b1_step (v : CCReg) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (123 : Fin 168), v, S⟩ =
    some ⟨some (124 : Fin 168), v,
      Function.update S (18 : Fin 27) (false :: true :: false :: S (18 : Fin 27))⟩ := by
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (123 : Fin 168), v, S⟩ =
      some ⟨some (124 : Fin 168), v,
        Function.update
          (Function.update
            (Function.update S (18 : Fin 27) (false :: S (18 : Fin 27)))
            (18 : Fin 27) (true :: false :: S (18 : Fin 27)))
          (18 : Fin 27) (false :: true :: false :: S (18 : Fin 27))⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (124 : Fin 168), v, stk⟩ : walkPhaseTM.Cfg))
      (wl_update3_same_slot S (false :: S (18 : Fin 27))
        (true :: false :: S (18 : Fin 27)) (false :: true :: false :: S (18 : Fin 27))))

/-- **B2 -> E6** (label 124): tt literal, δ source [t,f,f] → storage [f,f,t] onto O@18, advance
    to E6(125). Registers untouched. -/
theorem wl_b2_step (v : CCReg) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (124 : Fin 168), v, S⟩ =
    some ⟨some (125 : Fin 168), v,
      Function.update S (18 : Fin 27) (false :: false :: true :: S (18 : Fin 27))⟩ := by
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (124 : Fin 168), v, S⟩ =
      some ⟨some (125 : Fin 168), v,
        Function.update
          (Function.update
            (Function.update S (18 : Fin 27) (true :: S (18 : Fin 27)))
            (18 : Fin 27) (false :: true :: S (18 : Fin 27)))
          (18 : Fin 27) (false :: false :: true :: S (18 : Fin 27))⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (125 : Fin 168), v, stk⟩ : walkPhaseTM.Cfg))
      (wl_update3_same_slot S (true :: S (18 : Fin 27))
        (false :: true :: S (18 : Fin 27)) (false :: false :: true :: S (18 : Fin 27))))

/-- **B-E6 -> B-E7** (label 125): not tag, δ source [f,f,t] → storage [t,f,f] onto O@18, advance
    to E7(126). Identical shape to L's E6(54) (wl_e6_step). Registers untouched. -/
theorem wl_b_e6_step (v : CCReg) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (125 : Fin 168), v, S⟩ =
    some ⟨some (126 : Fin 168), v,
      Function.update S (18 : Fin 27) (true :: false :: false :: S (18 : Fin 27))⟩ := by
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (125 : Fin 168), v, S⟩ =
      some ⟨some (126 : Fin 168), v,
        Function.update
          (Function.update
            (Function.update S (18 : Fin 27) (false :: S (18 : Fin 27)))
            (18 : Fin 27) (false :: false :: S (18 : Fin 27)))
          (18 : Fin 27) (true :: false :: false :: S (18 : Fin 27))⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (126 : Fin 168), v, stk⟩ : walkPhaseTM.Cfg))
      (wl_update3_same_slot S (false :: S (18 : Fin 27))
        (false :: false :: S (18 : Fin 27)) (true :: false :: false :: S (18 : Fin 27))))

/-- **B-E7 -> B-E8** (label 126): head var tag [f,f,f] onto O@18, advance to E8(127). Registers
    untouched. -/
theorem wl_b_e7_step (v : CCReg) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (126 : Fin 168), v, S⟩ =
    some ⟨some (127 : Fin 168), v,
      Function.update S (18 : Fin 27) (false :: false :: false :: S (18 : Fin 27))⟩ := by
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (126 : Fin 168), v, S⟩ =
      some ⟨some (127 : Fin 168), v,
        Function.update
          (Function.update
            (Function.update S (18 : Fin 27) (false :: S (18 : Fin 27)))
            (18 : Fin 27) (false :: false :: S (18 : Fin 27)))
          (18 : Fin 27) (false :: false :: false :: S (18 : Fin 27))⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (127 : Fin 168), v, stk⟩ : walkPhaseTM.Cfg))
      (wl_update3_same_slot S (false :: S (18 : Fin 27))
        (false :: false :: S (18 : Fin 27)) (false :: false :: false :: S (18 : Fin 27))))

/-- **B-E9 -> B-E10** (label 128): lenPref terminator `true` onto O@18, advance to E10(129).
    Single push — plain rfl (wl_e4_step / wl_e9_step pattern). Registers untouched. -/
theorem wl_b_e9_step (v : CCReg) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (128 : Fin 168), v, S⟩ =
    some ⟨some (129 : Fin 168), v, Function.update S (18 : Fin 27) (true :: S (18 : Fin 27))⟩ := by
  rfl

/-- **SKELETON_B -> FUSED_B** (label 131): foldr and-tag [f,t,f] onto O@18 before each cell unit,
    advance to FUSED_B(117). Registers untouched. -/
theorem wl_skel_b_step (v : CCReg) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (131 : Fin 168), v, S⟩ =
    some ⟨some (117 : Fin 168), v,
      Function.update S (18 : Fin 27) (false :: true :: false :: S (18 : Fin 27))⟩ := by
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (131 : Fin 168), v, S⟩ =
      some ⟨some (117 : Fin 168), v,
        Function.update
          (Function.update
            (Function.update S (18 : Fin 27) (false :: S (18 : Fin 27)))
            (18 : Fin 27) (true :: false :: S (18 : Fin 27)))
          (18 : Fin 27) (false :: true :: false :: S (18 : Fin 27))⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (117 : Fin 168), v, stk⟩ : walkPhaseTM.Cfg))
      (wl_update3_same_slot S (false :: S (18 : Fin 27))
        (true :: false :: S (18 : Fin 27)) (false :: true :: false :: S (18 : Fin 27))))

-- ===== rDrain: push-only labels =====

/-- **BASE_TT -> DRAIN** (label 156): foldr base case, δ source [t,f,f] → storage [f,f,t] onto
    O@18 (the last bits of the walk), advance to DRAIN(158). Registers untouched. -/
theorem wl_base_tt_step (v : CCReg) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (156 : Fin 168), v, S⟩ =
    some ⟨some (158 : Fin 168), v,
      Function.update S (18 : Fin 27) (false :: false :: true :: S (18 : Fin 27))⟩ := by
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (156 : Fin 168), v, S⟩ =
      some ⟨some (158 : Fin 168), v,
        Function.update
          (Function.update
            (Function.update S (18 : Fin 27) (true :: S (18 : Fin 27)))
            (18 : Fin 27) (false :: true :: S (18 : Fin 27)))
          (18 : Fin 27) (false :: false :: true :: S (18 : Fin 27))⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (158 : Fin 168), v, stk⟩ : walkPhaseTM.Cfg))
      (wl_update3_same_slot S (true :: S (18 : Fin 27))
        (false :: true :: S (18 : Fin 27)) (false :: false :: true :: S (18 : Fin 27))))

/-- **SKEL_R -> FUSED_R** (label 157): foldr skeleton and-tag [f,t,f] onto O@18 before each cell,
    advance to FUSED_R(137). Registers untouched. -/
theorem wl_skel_r_step (v : CCReg) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (157 : Fin 168), v, S⟩ =
    some ⟨some (137 : Fin 168), v,
      Function.update S (18 : Fin 27) (false :: true :: false :: S (18 : Fin 27))⟩ := by
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (157 : Fin 168), v, S⟩ =
      some ⟨some (137 : Fin 168), v,
        Function.update
          (Function.update
            (Function.update S (18 : Fin 27) (false :: S (18 : Fin 27)))
            (18 : Fin 27) (true :: false :: S (18 : Fin 27)))
          (18 : Fin 27) (false :: true :: false :: S (18 : Fin 27))⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (137 : Fin 168), v, stk⟩ : walkPhaseTM.Cfg))
      (wl_update3_same_slot S (false :: S (18 : Fin 27))
        (true :: false :: S (18 : Fin 27)) (false :: true :: false :: S (18 : Fin 27))))

#print axioms wl_b1_step
#print axioms wl_b2_step
#print axioms wl_b_e6_step
#print axioms wl_b_e7_step
#print axioms wl_b_e9_step
#print axioms wl_skel_b_step
#print axioms wl_base_tt_step
#print axioms wl_skel_r_step

-- ================= B.2 inc 5b — B drain-loop step facts (blocker item 2, second leg) =================
-- **What this increment lands.** The four B-section drain-loop labels with some/none cases:
-- RESTORE_S(121) Rs@25→stride@14, NEWCTR(122) SumC@21→Ctr@17 (exhaustion = carry-reset load →
-- B1), E8(127) lenH@22→O@18 constant-false emission, E10(129) head@19→O@18 popped-value emission.
-- All four are δ-structurally identical to their L twins (47/48/56/58); the shaped stack families
-- (wlRSStk/wlNCStk/wlE8Stk/wlE10Stk) are label-independent slot assignments and transfer as-is.
-- Bodies derived mechanically from the landed L lemmas by label-token swap ((l : Fin 168) tokens
-- only — Fin 27 slot indices untouched), then re-verified against the B δ code (WalkPhase.lean
-- :1187-1194, :1195-1211, :1237-1243, :1248-1256).
--
-- **What is deliberately NOT landed.** The B branch/pop labels (FUSED_B 117, RETAIN_B 118,
-- COMPUTE_B 119, FIN_C 120, DRIVER 130), all of rMat (132–136), and the rDrain drain battery
-- (RESTORE_C 142, RESTORE_S 143, NEWCTR 144, E3 147, E5 149, E8 152, E10 154 — same twin-lemma
-- pattern, next increment). No descent lemmas yet: those ride the B chain WF assembly once every
-- B label has raw facts.
--
-- **Evidence gates respected (U-7 / §7).** Raw δ transition facts only — no reachability, no
-- termination claim, no step bound.

/-- **B RESTORE_S (some).** label 121, Rs@25 = `b :: rest`: pop `b` → reg.1, push `b` → stride@14, self-loop 121. δ WalkPhase.lean:1187-1194. Mirrors wl_restore_s_some (L 47) — identical δ structure, shaped family wlRSStk transfers as-is. -/
theorem wl_b_restore_s_some (v : CCReg) (b : Bool) (rest o : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (121 : Fin 168), v, wlRSStk (b :: rest) o S⟩ =
    some ⟨some (121 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      wlRSStk rest (b :: o) S⟩ := by
  have hpt : ∀ k, Function.update
      (Function.update (wlRSStk (b :: rest) o S) (25 : Fin 27) rest)
      (14 : Fin 27) (b :: o) k = wlRSStk rest (b :: o) S k := by
    intro k
    by_cases h25 : k = (25 : Fin 27)
    · subst h25; simp [wlRSStk, Function.update]
    · by_cases h14 : k = (14 : Fin 27)
      · subst h14; simp [wlRSStk, Function.update]
      · simp [wlRSStk, Function.update, h25, h14]
  have hfg : Function.update
      (Function.update (wlRSStk (b :: rest) o S) (25 : Fin 27) rest)
      (14 : Fin 27) (b :: o) = wlRSStk rest (b :: o) S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (121 : Fin 168), v, wlRSStk (b :: rest) o S⟩ =
      some ⟨some (121 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (wlRSStk (b :: rest) o S) (25 : Fin 27) rest)
          (14 : Fin 27) (b :: o)⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (121 : Fin 168),
          (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

/-- **B RESTORE_S (none).** label 121, Rs@25 empty: exhaust → NEWCTR(122), reg.1 := none, stack unchanged. δ WalkPhase.lean:1187-1194. -/
theorem wl_b_restore_s_none (v : CCReg) (o : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (121 : Fin 168), v, wlRSStk [] o S⟩ =
    some ⟨some (122 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      wlRSStk [] o S⟩ := by
  have hpt : ∀ k, Function.update (wlRSStk [] o S) (25 : Fin 27) [] k = wlRSStk [] o S k := by
    intro k
    by_cases hk : k = (25 : Fin 27)
    · subst hk; simp [wlRSStk, Function.update]
    · simp [wlRSStk, Function.update, hk]
  have hfg : Function.update (wlRSStk [] o S) (25 : Fin 27) [] = wlRSStk [] o S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (121 : Fin 168), v, wlRSStk [] o S⟩ =
      some ⟨some (122 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update (wlRSStk [] o S) (25 : Fin 27) []⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (122 : Fin 168),
          (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

/-- **B NEWCTR (some).** label 122, SumC@21 = `b :: rest`: pop `b` → reg.1, push `b` → Ctr@17, self-loop 122. δ WalkPhase.lean:1195-1211. Mirrors wl_newctr_some (L 48) — shaped family wlNCStk transfers as-is. -/
theorem wl_b_newctr_some (v : CCReg) (b : Bool) (rest o : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (122 : Fin 168), v, wlNCStk (b :: rest) o S⟩ =
    some ⟨some (122 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      wlNCStk rest (b :: o) S⟩ := by
  have hpt : ∀ k, Function.update
      (Function.update (wlNCStk (b :: rest) o S) (21 : Fin 27) rest)
      (17 : Fin 27) (b :: o) k = wlNCStk rest (b :: o) S k := by
    intro k
    by_cases h21 : k = (21 : Fin 27)
    · subst h21; simp [wlNCStk, Function.update]
    · by_cases h17 : k = (17 : Fin 27)
      · subst h17; simp [wlNCStk, Function.update]
      · simp [wlNCStk, Function.update, h21, h17]
  have hfg : Function.update
      (Function.update (wlNCStk (b :: rest) o S) (21 : Fin 27) rest)
      (17 : Fin 27) (b :: o) = wlNCStk rest (b :: o) S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (122 : Fin 168), v, wlNCStk (b :: rest) o S⟩ =
      some ⟨some (122 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (wlNCStk (b :: rest) o S) (21 : Fin 27) rest)
          (17 : Fin 27) (b :: o)⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (122 : Fin 168),
          (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

/-- **B NEWCTR (none).** label 122, SumC@21 empty: reset carries (`load`) → B1(123), reg = (none,·,·,false,false), stack unchanged — the cell-entry carry discipline. δ WalkPhase.lean:1195-1211. -/
theorem wl_b_newctr_none (v : CCReg) (o : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (122 : Fin 168), v, wlNCStk [] o S⟩ =
    some ⟨some (123 : Fin 168), (none, v.2.1, v.2.2.1, false, false),
      wlNCStk [] o S⟩ := by
  have hpt : ∀ k, Function.update (wlNCStk [] o S) (21 : Fin 27) [] k = wlNCStk [] o S k := by
    intro k
    by_cases hk : k = (21 : Fin 27)
    · subst hk; simp [wlNCStk, Function.update]
    · simp [wlNCStk, Function.update, hk]
  have hfg : Function.update (wlNCStk [] o S) (21 : Fin 27) [] = wlNCStk [] o S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (122 : Fin 168), v, wlNCStk [] o S⟩ =
      some ⟨some (123 : Fin 168), (none, v.2.1, v.2.2.1, false, false),
        Function.update (wlNCStk [] o S) (21 : Fin 27) []⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (123 : Fin 168),
          (none, v.2.1, v.2.2.1, false, false), stk⟩ : walkPhaseTM.Cfg)) hfg)

/-- **B E8 drain (some).** label 127, lenH@22 = `b :: rest`: pop `b` → reg.1, push constant `false` → O@18 (lenH falses), self-loop 127. δ WalkPhase.lean:1237-1243. Mirrors wl_e8_some (L 56) — shaped family wlE8Stk transfers as-is. -/
theorem wl_b_e8_some (v : CCReg) (b : Bool) (rest o : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (127 : Fin 168), v, wlE8Stk (b :: rest) o S⟩ =
    some ⟨some (127 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      wlE8Stk rest (false :: o) S⟩ := by
  have hpt : ∀ k, Function.update
      (Function.update (wlE8Stk (b :: rest) o S) (22 : Fin 27) rest)
      (18 : Fin 27) (false :: o) k = wlE8Stk rest (false :: o) S k := by
    intro k
    by_cases h22 : k = (22 : Fin 27)
    · subst h22; simp [wlE8Stk, Function.update]
    · by_cases h18 : k = (18 : Fin 27)
      · subst h18; simp [wlE8Stk, Function.update]
      · simp [wlE8Stk, Function.update, h22, h18]
  have hfg : Function.update
      (Function.update (wlE8Stk (b :: rest) o S) (22 : Fin 27) rest)
      (18 : Fin 27) (false :: o) = wlE8Stk rest (false :: o) S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (127 : Fin 168), v, wlE8Stk (b :: rest) o S⟩ =
      some ⟨some (127 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (wlE8Stk (b :: rest) o S) (22 : Fin 27) rest)
          (18 : Fin 27) (false :: o)⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (127 : Fin 168),
          (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

/-- **B E8 drain (none).** label 127, lenH@22 empty: exhaust → E9(128), reg.1 := none, stack unchanged. δ WalkPhase.lean:1237-1243. -/
theorem wl_b_e8_none (v : CCReg) (o : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (127 : Fin 168), v, wlE8Stk [] o S⟩ =
    some ⟨some (128 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      wlE8Stk [] o S⟩ := by
  have hpt : ∀ k, Function.update (wlE8Stk [] o S) (22 : Fin 27) [] k = wlE8Stk [] o S k := by
    intro k
    by_cases hk : k = (22 : Fin 27)
    · subst hk; simp [wlE8Stk, Function.update]
    · simp [wlE8Stk, Function.update, hk]
  have hfg : Function.update (wlE8Stk [] o S) (22 : Fin 27) [] = wlE8Stk [] o S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (127 : Fin 168), v, wlE8Stk [] o S⟩ =
      some ⟨some (128 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update (wlE8Stk [] o S) (22 : Fin 27) []⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (128 : Fin 168),
          (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

/-- **B E10 drain (some).** label 129, head@19 = `b :: rest`: pop `b` → reg.1, push popped value `b` → O@18, self-loop 129. δ WalkPhase.lean:1248-1256. Mirrors wl_e10_some (L 58) — shaped family wlE10Stk transfers as-is. -/
theorem wl_b_e10_some (v : CCReg) (b : Bool) (rest o : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (129 : Fin 168), v, wlE10Stk (b :: rest) o S⟩ =
    some ⟨some (129 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      wlE10Stk rest (b :: o) S⟩ := by
  have hpt : ∀ k, Function.update
      (Function.update (wlE10Stk (b :: rest) o S) (19 : Fin 27) rest)
      (18 : Fin 27) (b :: o) k = wlE10Stk rest (b :: o) S k := by
    intro k
    by_cases h19 : k = (19 : Fin 27)
    · subst h19; simp [wlE10Stk, Function.update]
    · by_cases h18 : k = (18 : Fin 27)
      · subst h18; simp [wlE10Stk, Function.update]
      · simp [wlE10Stk, Function.update, h19, h18]
  have hfg : Function.update
      (Function.update (wlE10Stk (b :: rest) o S) (19 : Fin 27) rest)
      (18 : Fin 27) (b :: o) = wlE10Stk rest (b :: o) S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (129 : Fin 168), v, wlE10Stk (b :: rest) o S⟩ =
      some ⟨some (129 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (wlE10Stk (b :: rest) o S) (19 : Fin 27) rest)
          (18 : Fin 27) (b :: o)⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (129 : Fin 168),
          (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

/-- **B E10 drain (none).** label 129, head@19 empty: exhaust → DRIVER(130), reg.1 := none, stack unchanged. δ WalkPhase.lean:1248-1256. -/
theorem wl_b_e10_none (v : CCReg) (o : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (129 : Fin 168), v, wlE10Stk [] o S⟩ =
    some ⟨some (130 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      wlE10Stk [] o S⟩ := by
  have hpt : ∀ k, Function.update (wlE10Stk [] o S) (19 : Fin 27) [] k = wlE10Stk [] o S k := by
    intro k
    by_cases hk : k = (19 : Fin 27)
    · subst hk; simp [wlE10Stk, Function.update]
    · simp [wlE10Stk, Function.update, hk]
  have hfg : Function.update (wlE10Stk [] o S) (19 : Fin 27) [] = wlE10Stk [] o S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (129 : Fin 168), v, wlE10Stk [] o S⟩ =
      some ⟨some (130 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update (wlE10Stk [] o S) (19 : Fin 27) []⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (130 : Fin 168),
          (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

#print axioms wl_b_restore_s_some
#print axioms wl_b_restore_s_none
#print axioms wl_b_newctr_some
#print axioms wl_b_newctr_none
#print axioms wl_b_e8_some
#print axioms wl_b_e8_none
#print axioms wl_b_e10_some
#print axioms wl_b_e10_none

-- ================= B.2 inc 5c — rDrain drain-loop step facts (blocker item 2, third leg) =================
-- **What this increment lands.** The seven rDrain drain-loop labels with some/none cases:
-- RESTORE_C(142) Rc@24→CONST@16, RESTORE_S(143) Rs@25→STR@14, NEWCTR(144) SumC@21→Ctr@17
-- (exhaustion = carry-reset load → E1), E3(147) lenS@23→O@18 constant-false, E5(149) SumS@20→O@18
-- popped-value, E8(152) lenH@22→O@18 constant-false, E10(154) head@19→O@18 popped-value →
-- R_DRIVER(155). All seven are δ-structurally identical to their L twins (46/47/48/51/53/56/58);
-- the shaped stack families (wlRCStk/wlRSStk/wlNCStk/wlE3Stk/wlE5Stk/wlE8Stk/wlE10Stk) are
-- label-independent slot assignments and transfer as-is. Bodies derived mechanically from the landed
-- L lemmas by label-token swap ((l : Fin 168) tokens only — Fin 27 slot indices untouched),
-- re-verified against the rDrain δ code (WalkPhase.lean :1365-1455). Green first-try.
--
-- **What is deliberately NOT landed.** The rDrain compute cluster (FUSED_R 137, RETAIN_R 138,
-- COMPUTE_R 139 — dual-fuel), R_DRIVER(155) TMARK2@4 fuel structure, all of rMat (132–136), and the
-- B branch/pop labels. Descent lemmas still ride the per-region chain WF assemblies once every label
-- has raw facts.
--
-- **Evidence gates respected (U-7 / §7).** Raw δ transition facts only — no reachability, no
-- termination claim, no step bound.

/-- **R RESTORE_C (some).** label 142, Rc@24 = `b :: rest`: pop `b` → reg.1, push `b` → CONST@16 (self-maintaining; region R's CONST is constant), self-loop 142. δ WalkPhase.lean:1365-1373. Mirrors wl_restore_c_some — shaped family transfers as-is. -/
theorem wl_r_restore_c_some (v : CCReg) (b : Bool) (rest o : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (142 : Fin 168), v, wlRCStk (b :: rest) o S⟩ =
    some ⟨some (142 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      wlRCStk rest (b :: o) S⟩ := by
  have hpt : ∀ k, Function.update
      (Function.update (wlRCStk (b :: rest) o S) (24 : Fin 27) rest)
      (16 : Fin 27) (b :: o) k = wlRCStk rest (b :: o) S k := by
    intro k
    by_cases h24 : k = (24 : Fin 27)
    · subst h24; simp [wlRCStk, Function.update]
    · by_cases h16 : k = (16 : Fin 27)
      · subst h16; simp [wlRCStk, Function.update]
      · simp [wlRCStk, Function.update, h24, h16]
  have hfg : Function.update
      (Function.update (wlRCStk (b :: rest) o S) (24 : Fin 27) rest)
      (16 : Fin 27) (b :: o) = wlRCStk rest (b :: o) S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (142 : Fin 168), v, wlRCStk (b :: rest) o S⟩ =
      some ⟨some (142 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (wlRCStk (b :: rest) o S) (24 : Fin 27) rest)
          (16 : Fin 27) (b :: o)⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (142 : Fin 168),
          (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

/-- **R RESTORE_C (none).** label 142, Rc@24 empty: exhaust → RESTORE_S(143), reg.1 := none, stack unchanged. δ WalkPhase.lean:1365-1373. Mirrors wl_restore_c_none — shaped family transfers as-is. -/
theorem wl_r_restore_c_none (v : CCReg) (o : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (142 : Fin 168), v, wlRCStk [] o S⟩ =
    some ⟨some (143 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      wlRCStk [] o S⟩ := by
  have hpt : ∀ k, Function.update (wlRCStk [] o S) (24 : Fin 27) [] k = wlRCStk [] o S k := by
    intro k
    by_cases hk : k = (24 : Fin 27)
    · subst hk; simp [wlRCStk, Function.update]
    · simp [wlRCStk, Function.update, hk]
  have hfg : Function.update (wlRCStk [] o S) (24 : Fin 27) [] = wlRCStk [] o S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (142 : Fin 168), v, wlRCStk [] o S⟩ =
      some ⟨some (143 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update (wlRCStk [] o S) (24 : Fin 27) []⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (143 : Fin 168),
          (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

/-- **R RESTORE_S (some).** label 143, Rs@25 = `b :: rest`: pop `b` → reg.1, push `b` → STR@14, self-loop 143. δ WalkPhase.lean:1374-1381. Mirrors wl_restore_s_some — shaped family transfers as-is. -/
theorem wl_r_restore_s_some (v : CCReg) (b : Bool) (rest o : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (143 : Fin 168), v, wlRSStk (b :: rest) o S⟩ =
    some ⟨some (143 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      wlRSStk rest (b :: o) S⟩ := by
  have hpt : ∀ k, Function.update
      (Function.update (wlRSStk (b :: rest) o S) (25 : Fin 27) rest)
      (14 : Fin 27) (b :: o) k = wlRSStk rest (b :: o) S k := by
    intro k
    by_cases h25 : k = (25 : Fin 27)
    · subst h25; simp [wlRSStk, Function.update]
    · by_cases h14 : k = (14 : Fin 27)
      · subst h14; simp [wlRSStk, Function.update]
      · simp [wlRSStk, Function.update, h25, h14]
  have hfg : Function.update
      (Function.update (wlRSStk (b :: rest) o S) (25 : Fin 27) rest)
      (14 : Fin 27) (b :: o) = wlRSStk rest (b :: o) S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (143 : Fin 168), v, wlRSStk (b :: rest) o S⟩ =
      some ⟨some (143 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (wlRSStk (b :: rest) o S) (25 : Fin 27) rest)
          (14 : Fin 27) (b :: o)⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (143 : Fin 168),
          (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

/-- **R RESTORE_S (none).** label 143, Rs@25 empty: exhaust → NEWCTR(144), reg.1 := none, stack unchanged. δ WalkPhase.lean:1374-1381. Mirrors wl_restore_s_none — shaped family transfers as-is. -/
theorem wl_r_restore_s_none (v : CCReg) (o : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (143 : Fin 168), v, wlRSStk [] o S⟩ =
    some ⟨some (144 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      wlRSStk [] o S⟩ := by
  have hpt : ∀ k, Function.update (wlRSStk [] o S) (25 : Fin 27) [] k = wlRSStk [] o S k := by
    intro k
    by_cases hk : k = (25 : Fin 27)
    · subst hk; simp [wlRSStk, Function.update]
    · simp [wlRSStk, Function.update, hk]
  have hfg : Function.update (wlRSStk [] o S) (25 : Fin 27) [] = wlRSStk [] o S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (143 : Fin 168), v, wlRSStk [] o S⟩ =
      some ⟨some (144 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update (wlRSStk [] o S) (25 : Fin 27) []⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (144 : Fin 168),
          (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

/-- **R NEWCTR (some).** label 144, SumC@21 = `b :: rest`: pop `b` → reg.1, push `b` → Ctr@17, self-loop 144. δ WalkPhase.lean:1382-1392. Mirrors wl_newctr_some — shaped family transfers as-is. -/
theorem wl_r_newctr_some (v : CCReg) (b : Bool) (rest o : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (144 : Fin 168), v, wlNCStk (b :: rest) o S⟩ =
    some ⟨some (144 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      wlNCStk rest (b :: o) S⟩ := by
  have hpt : ∀ k, Function.update
      (Function.update (wlNCStk (b :: rest) o S) (21 : Fin 27) rest)
      (17 : Fin 27) (b :: o) k = wlNCStk rest (b :: o) S k := by
    intro k
    by_cases h21 : k = (21 : Fin 27)
    · subst h21; simp [wlNCStk, Function.update]
    · by_cases h17 : k = (17 : Fin 27)
      · subst h17; simp [wlNCStk, Function.update]
      · simp [wlNCStk, Function.update, h21, h17]
  have hfg : Function.update
      (Function.update (wlNCStk (b :: rest) o S) (21 : Fin 27) rest)
      (17 : Fin 27) (b :: o) = wlNCStk rest (b :: o) S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (144 : Fin 168), v, wlNCStk (b :: rest) o S⟩ =
      some ⟨some (144 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (wlNCStk (b :: rest) o S) (21 : Fin 27) rest)
          (17 : Fin 27) (b :: o)⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (144 : Fin 168),
          (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

/-- **R NEWCTR (none).** label 144, SumC@21 empty: reset carries (`load`) → E1(145), reg = (none,·,·,false,false), stack unchanged — the cell-entry carry discipline. δ WalkPhase.lean:1382-1392. Mirrors wl_newctr_none — shaped family transfers as-is. -/
theorem wl_r_newctr_none (v : CCReg) (o : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (144 : Fin 168), v, wlNCStk [] o S⟩ =
    some ⟨some (145 : Fin 168), (none, v.2.1, v.2.2.1, false, false),
      wlNCStk [] o S⟩ := by
  have hpt : ∀ k, Function.update (wlNCStk [] o S) (21 : Fin 27) [] k = wlNCStk [] o S k := by
    intro k
    by_cases hk : k = (21 : Fin 27)
    · subst hk; simp [wlNCStk, Function.update]
    · simp [wlNCStk, Function.update, hk]
  have hfg : Function.update (wlNCStk [] o S) (21 : Fin 27) [] = wlNCStk [] o S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (144 : Fin 168), v, wlNCStk [] o S⟩ =
      some ⟨some (145 : Fin 168), (none, v.2.1, v.2.2.1, false, false),
        Function.update (wlNCStk [] o S) (21 : Fin 27) []⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (145 : Fin 168),
          (none, v.2.1, v.2.2.1, false, false), stk⟩ : walkPhaseTM.Cfg)) hfg)

/-- **R E3 drain (some).** label 147, lenS@23 = `b :: rest`: pop `b` → reg.1, push constant `false` → O@18 (lenS falses), self-loop 147. δ WalkPhase.lean:1405-1411. Mirrors wl_e3_some — shaped family transfers as-is. -/
theorem wl_r_e3_some (v : CCReg) (b : Bool) (rest o : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (147 : Fin 168), v, wlE3Stk (b :: rest) o S⟩ =
    some ⟨some (147 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      wlE3Stk rest (false :: o) S⟩ := by
  have hpt : ∀ k, Function.update
      (Function.update (wlE3Stk (b :: rest) o S) (23 : Fin 27) rest)
      (18 : Fin 27) (false :: o) k = wlE3Stk rest (false :: o) S k := by
    intro k
    by_cases h23 : k = (23 : Fin 27)
    · subst h23; simp [wlE3Stk, Function.update]
    · by_cases h18 : k = (18 : Fin 27)
      · subst h18; simp [wlE3Stk, Function.update]
      · simp [wlE3Stk, Function.update, h23, h18]
  have hfg : Function.update
      (Function.update (wlE3Stk (b :: rest) o S) (23 : Fin 27) rest)
      (18 : Fin 27) (false :: o) = wlE3Stk rest (false :: o) S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (147 : Fin 168), v, wlE3Stk (b :: rest) o S⟩ =
      some ⟨some (147 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (wlE3Stk (b :: rest) o S) (23 : Fin 27) rest)
          (18 : Fin 27) (false :: o)⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (147 : Fin 168),
          (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

/-- **R E3 drain (none).** label 147, lenS@23 empty: exhaust → E4(148), reg.1 := none, stack unchanged. δ WalkPhase.lean:1405-1411. Mirrors wl_e3_none — shaped family transfers as-is. -/
theorem wl_r_e3_none (v : CCReg) (o : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (147 : Fin 168), v, wlE3Stk [] o S⟩ =
    some ⟨some (148 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      wlE3Stk [] o S⟩ := by
  have hpt : ∀ k, Function.update (wlE3Stk [] o S) (23 : Fin 27) [] k = wlE3Stk [] o S k := by
    intro k
    by_cases hk : k = (23 : Fin 27)
    · subst hk; simp [wlE3Stk, Function.update]
    · simp [wlE3Stk, Function.update, hk]
  have hfg : Function.update (wlE3Stk [] o S) (23 : Fin 27) [] = wlE3Stk [] o S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (147 : Fin 168), v, wlE3Stk [] o S⟩ =
      some ⟨some (148 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update (wlE3Stk [] o S) (23 : Fin 27) []⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (148 : Fin 168),
          (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

/-- **R E5 drain (some).** label 149, SumS@20 = `b :: rest`: pop `b` → reg.1, push popped value `b` → O@18, self-loop 149. δ WalkPhase.lean:1416-1423. Mirrors wl_e5_some — shaped family transfers as-is. -/
theorem wl_r_e5_some (v : CCReg) (b : Bool) (rest o : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (149 : Fin 168), v, wlE5Stk (b :: rest) o S⟩ =
    some ⟨some (149 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      wlE5Stk rest (b :: o) S⟩ := by
  have hpt : ∀ k, Function.update
      (Function.update (wlE5Stk (b :: rest) o S) (20 : Fin 27) rest)
      (18 : Fin 27) (b :: o) k = wlE5Stk rest (b :: o) S k := by
    intro k
    by_cases h20 : k = (20 : Fin 27)
    · subst h20; simp [wlE5Stk, Function.update]
    · by_cases h18 : k = (18 : Fin 27)
      · subst h18; simp [wlE5Stk, Function.update]
      · simp [wlE5Stk, Function.update, h20, h18]
  have hfg : Function.update
      (Function.update (wlE5Stk (b :: rest) o S) (20 : Fin 27) rest)
      (18 : Fin 27) (b :: o) = wlE5Stk rest (b :: o) S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (149 : Fin 168), v, wlE5Stk (b :: rest) o S⟩ =
      some ⟨some (149 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (wlE5Stk (b :: rest) o S) (20 : Fin 27) rest)
          (18 : Fin 27) (b :: o)⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (149 : Fin 168),
          (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

/-- **R E5 drain (none).** label 149, SumS@20 empty: exhaust → E6(150), reg.1 := none, stack unchanged. δ WalkPhase.lean:1416-1423. Mirrors wl_e5_none — shaped family transfers as-is. -/
theorem wl_r_e5_none (v : CCReg) (o : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (149 : Fin 168), v, wlE5Stk [] o S⟩ =
    some ⟨some (150 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      wlE5Stk [] o S⟩ := by
  have hpt : ∀ k, Function.update (wlE5Stk [] o S) (20 : Fin 27) [] k = wlE5Stk [] o S k := by
    intro k
    by_cases hk : k = (20 : Fin 27)
    · subst hk; simp [wlE5Stk, Function.update]
    · simp [wlE5Stk, Function.update, hk]
  have hfg : Function.update (wlE5Stk [] o S) (20 : Fin 27) [] = wlE5Stk [] o S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (149 : Fin 168), v, wlE5Stk [] o S⟩ =
      some ⟨some (150 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update (wlE5Stk [] o S) (20 : Fin 27) []⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (150 : Fin 168),
          (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

/-- **R E8 drain (some).** label 152, lenH@22 = `b :: rest`: pop `b` → reg.1, push constant `false` → O@18 (lenH falses), self-loop 152. δ WalkPhase.lean:1436-1442. Mirrors wl_e8_some — shaped family transfers as-is. -/
theorem wl_r_e8_some (v : CCReg) (b : Bool) (rest o : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (152 : Fin 168), v, wlE8Stk (b :: rest) o S⟩ =
    some ⟨some (152 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      wlE8Stk rest (false :: o) S⟩ := by
  have hpt : ∀ k, Function.update
      (Function.update (wlE8Stk (b :: rest) o S) (22 : Fin 27) rest)
      (18 : Fin 27) (false :: o) k = wlE8Stk rest (false :: o) S k := by
    intro k
    by_cases h22 : k = (22 : Fin 27)
    · subst h22; simp [wlE8Stk, Function.update]
    · by_cases h18 : k = (18 : Fin 27)
      · subst h18; simp [wlE8Stk, Function.update]
      · simp [wlE8Stk, Function.update, h22, h18]
  have hfg : Function.update
      (Function.update (wlE8Stk (b :: rest) o S) (22 : Fin 27) rest)
      (18 : Fin 27) (false :: o) = wlE8Stk rest (false :: o) S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (152 : Fin 168), v, wlE8Stk (b :: rest) o S⟩ =
      some ⟨some (152 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (wlE8Stk (b :: rest) o S) (22 : Fin 27) rest)
          (18 : Fin 27) (false :: o)⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (152 : Fin 168),
          (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

/-- **R E8 drain (none).** label 152, lenH@22 empty: exhaust → E9(153), reg.1 := none, stack unchanged. δ WalkPhase.lean:1436-1442. Mirrors wl_e8_none — shaped family transfers as-is. -/
theorem wl_r_e8_none (v : CCReg) (o : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (152 : Fin 168), v, wlE8Stk [] o S⟩ =
    some ⟨some (153 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      wlE8Stk [] o S⟩ := by
  have hpt : ∀ k, Function.update (wlE8Stk [] o S) (22 : Fin 27) [] k = wlE8Stk [] o S k := by
    intro k
    by_cases hk : k = (22 : Fin 27)
    · subst hk; simp [wlE8Stk, Function.update]
    · simp [wlE8Stk, Function.update, hk]
  have hfg : Function.update (wlE8Stk [] o S) (22 : Fin 27) [] = wlE8Stk [] o S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (152 : Fin 168), v, wlE8Stk [] o S⟩ =
      some ⟨some (153 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update (wlE8Stk [] o S) (22 : Fin 27) []⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (153 : Fin 168),
          (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

/-- **R E10 drain (some).** label 154, head@19 = `b :: rest`: pop `b` → reg.1, push popped value `b` → O@18, self-loop 154. δ WalkPhase.lean:1447-1455. Mirrors wl_e10_some — shaped family transfers as-is. -/
theorem wl_r_e10_some (v : CCReg) (b : Bool) (rest o : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (154 : Fin 168), v, wlE10Stk (b :: rest) o S⟩ =
    some ⟨some (154 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      wlE10Stk rest (b :: o) S⟩ := by
  have hpt : ∀ k, Function.update
      (Function.update (wlE10Stk (b :: rest) o S) (19 : Fin 27) rest)
      (18 : Fin 27) (b :: o) k = wlE10Stk rest (b :: o) S k := by
    intro k
    by_cases h19 : k = (19 : Fin 27)
    · subst h19; simp [wlE10Stk, Function.update]
    · by_cases h18 : k = (18 : Fin 27)
      · subst h18; simp [wlE10Stk, Function.update]
      · simp [wlE10Stk, Function.update, h19, h18]
  have hfg : Function.update
      (Function.update (wlE10Stk (b :: rest) o S) (19 : Fin 27) rest)
      (18 : Fin 27) (b :: o) = wlE10Stk rest (b :: o) S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (154 : Fin 168), v, wlE10Stk (b :: rest) o S⟩ =
      some ⟨some (154 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (wlE10Stk (b :: rest) o S) (19 : Fin 27) rest)
          (18 : Fin 27) (b :: o)⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (154 : Fin 168),
          (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

/-- **R E10 drain (none).** label 154, head@19 empty: exhaust → R_DRIVER(155), reg.1 := none, stack unchanged. δ WalkPhase.lean:1447-1455. Mirrors wl_e10_none — shaped family transfers as-is. -/
theorem wl_r_e10_none (v : CCReg) (o : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (154 : Fin 168), v, wlE10Stk [] o S⟩ =
    some ⟨some (155 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      wlE10Stk [] o S⟩ := by
  have hpt : ∀ k, Function.update (wlE10Stk [] o S) (19 : Fin 27) [] k = wlE10Stk [] o S k := by
    intro k
    by_cases hk : k = (19 : Fin 27)
    · subst hk; simp [wlE10Stk, Function.update]
    · simp [wlE10Stk, Function.update, hk]
  have hfg : Function.update (wlE10Stk [] o S) (19 : Fin 27) [] = wlE10Stk [] o S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (154 : Fin 168), v, wlE10Stk [] o S⟩ =
      some ⟨some (155 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update (wlE10Stk [] o S) (19 : Fin 27) []⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (155 : Fin 168),
          (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

#print axioms wl_r_restore_c_some
#print axioms wl_r_restore_c_none
#print axioms wl_r_restore_s_some
#print axioms wl_r_restore_s_none
#print axioms wl_r_newctr_some
#print axioms wl_r_newctr_none
#print axioms wl_r_e3_some
#print axioms wl_r_e3_none
#print axioms wl_r_e5_some
#print axioms wl_r_e5_none
#print axioms wl_r_e8_some
#print axioms wl_r_e8_none
#print axioms wl_r_e10_some
#print axioms wl_r_e10_none

-- ================= B.2 inc 5d — rDrain FUSED_R step-fact battery (blocker item 2, fourth leg) =================
-- **What this increment lands.** The seven-case FUSED_R(137) battery — the compute-cluster entry
-- point of the rDrain region: every none/some combination of the three operand pops (Ctr@17 /
-- CONST@16 / STR@14). All-none → FIN_R(140) (`wl_r_fused_allnone`, the termination base case);
-- every nonempty combination → RETAIN_R(138) with the corresponding operand stacks shrunk by one
-- head (`wl_r_fused_some` + five mixed-case lemmas). δ-structurally identical to L's FUSED(41)
-- battery (WalkPhase.lean :1320-1327 vs :482-490); wlFusedStk is a label-independent slot
-- assignment and transfers as-is. Bodies derived mechanically from the landed L lemmas by
-- label-token swap ((l : Fin 168) tokens only — Fin 27 slot indices untouched). Green first-try.
--
-- **What is deliberately NOT landed.** RETAIN_R(138)/COMPUTE_R(139)/FIN_R(140)/FIN_C_R(141) (L
-- twins wl_retain_step/wl_compute_step/wl_fin_true/false/wl_fin_c_true/false), the rDrain E-chain
-- push-only labels (E1 145, E2 146, E4 148, E6 150, E7 151, E9 153 — L twins wl_e1_step etc.), the
-- B compute cluster (reduced variants — no pure token-swap path), and rMat. Descent lemmas ride the
-- per-region WF assemblies once every label has raw facts.
--
-- **Evidence gates respected (U-7 / §7).** Raw δ transition facts only — no reachability, no
-- termination claim, no step bound. The all-none case is the depletion base; the some cases shrink
-- operands (the wlDepletionL-style descent evidence, disposition-only here).

/-- **R FUSED all-none (termination base case).** From label 137 with all three operand stacks Ctr@17 / CONST@16 / STR@14 empty, the three pops return none, `allNone` holds, and the step advances to FIN_R(140). Register slots A/B/C := none; carries (D/E) and the stack are unchanged. δ WalkPhase.lean:1320-1327. Mirrors wl_fused_allnone — wlFusedStk transfers as-is. -/
theorem wl_r_fused_allnone (v : CCReg) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (137 : Fin 168), v, wlFusedStk [] [] [] S⟩ =
    some ⟨some (140 : Fin 168), (none, none, none, v.2.2.2.1, v.2.2.2.2),
      wlFusedStk [] [] [] S⟩ := by
  have hpt : ∀ k, Function.update
      (Function.update (Function.update (wlFusedStk [] [] [] S) (17 : Fin 27) [])
        (16 : Fin 27) [])
      (14 : Fin 27) [] k = wlFusedStk [] [] [] S k := by
    intro k
    by_cases h17 : k = (17 : Fin 27)
    · subst h17; simp [wlFusedStk, Function.update]
    · by_cases h16 : k = (16 : Fin 27)
      · subst h16; simp [wlFusedStk, Function.update]
      · by_cases h14 : k = (14 : Fin 27)
        · subst h14; simp [wlFusedStk, Function.update]
        · simp [wlFusedStk, Function.update, h17, h16, h14]
  have hfg : Function.update
      (Function.update (Function.update (wlFusedStk [] [] [] S) (17 : Fin 27) [])
        (16 : Fin 27) [])
      (14 : Fin 27) [] = wlFusedStk [] [] [] S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (137 : Fin 168), v, wlFusedStk [] [] [] S⟩ =
      some ⟨some (140 : Fin 168), (none, none, none, v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (Function.update (wlFusedStk [] [] [] S) (17 : Fin 27) [])
            (16 : Fin 27) [])
          (14 : Fin 27) []⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (140 : Fin 168), (none, none, none, v.2.2.2.1, v.2.2.2.2), stk⟩ :
          walkPhaseTM.Cfg)) hfg)

/-- **R FUSED all-nonempty (main depletion step).** From label 137 with all three operand stacks Ctr@17 = x::a, CONST@16 = y::b, STR@14 = z::c non-empty, the three pops return some x / some y / some z into reg slots A/B/C, `allNone` is false, and the step advances to RETAIN_R(138). Each operand stack shrinks by one head (a / b / c); carries (D/E) and the rest of the stack are unchanged. δ WalkPhase.lean:1320-1327. Mirrors wl_fused_some — wlFusedStk transfers as-is. -/
theorem wl_r_fused_some (v : CCReg) (x y z : Bool) (a b c : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (137 : Fin 168), v, wlFusedStk (x::a) (y::b) (z::c) S⟩ =
    some ⟨some (138 : Fin 168), (some x, some y, some z, v.2.2.2.1, v.2.2.2.2),
      wlFusedStk a b c S⟩ := by
  have hpt : ∀ k, Function.update
      (Function.update (Function.update (wlFusedStk (x::a) (y::b) (z::c) S) (17 : Fin 27) a)
        (16 : Fin 27) b)
      (14 : Fin 27) c k = wlFusedStk a b c S k := by
    intro k
    by_cases h17 : k = (17 : Fin 27)
    · subst h17; simp [wlFusedStk, Function.update]
    · by_cases h16 : k = (16 : Fin 27)
      · subst h16; simp [wlFusedStk, Function.update]
      · by_cases h14 : k = (14 : Fin 27)
        · subst h14; simp [wlFusedStk, Function.update]
        · simp [wlFusedStk, Function.update, h17, h16, h14]
  have hfg : Function.update
      (Function.update (Function.update (wlFusedStk (x::a) (y::b) (z::c) S) (17 : Fin 27) a)
        (16 : Fin 27) b)
      (14 : Fin 27) c = wlFusedStk a b c S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (137 : Fin 168), v, wlFusedStk (x::a) (y::b) (z::c) S⟩ =
      some ⟨some (138 : Fin 168), (some x, some y, some z, v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (Function.update (wlFusedStk (x::a) (y::b) (z::c) S) (17 : Fin 27) a)
            (16 : Fin 27) b)
          (14 : Fin 27) c⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (138 : Fin 168), (some x, some y, some z, v.2.2.2.1, v.2.2.2.2), stk⟩ :
          walkPhaseTM.Cfg)) hfg)

/-- **R FUSED const-only.** From label 137 with CONST@16 = y::b non-empty and Ctr@17 / STR@14 empty: `allNone` false (y? some), step advances to RETAIN_R(138). δ WalkPhase.lean:1320-1327. Mirrors wl_fused_const_only — wlFusedStk transfers as-is. -/
theorem wl_r_fused_const_only (v : CCReg) (y : Bool) (b : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (137 : Fin 168), v, wlFusedStk [] (y::b) [] S⟩ =
    some ⟨some (138 : Fin 168), (none, some y, none, v.2.2.2.1, v.2.2.2.2),
      wlFusedStk [] b [] S⟩ := by
  have hpt : ∀ k, Function.update
      (Function.update (Function.update (wlFusedStk [] (y::b) [] S) (17 : Fin 27) [])
        (16 : Fin 27) b)
      (14 : Fin 27) [] k = wlFusedStk [] b [] S k := by
    intro k
    by_cases h17 : k = (17 : Fin 27)
    · subst h17; simp [wlFusedStk, Function.update]
    · by_cases h16 : k = (16 : Fin 27)
      · subst h16; simp [wlFusedStk, Function.update]
      · by_cases h14 : k = (14 : Fin 27)
        · subst h14; simp [wlFusedStk, Function.update]
        · simp [wlFusedStk, Function.update, h17, h16, h14]
  have hfg : Function.update
      (Function.update (Function.update (wlFusedStk [] (y::b) [] S) (17 : Fin 27) [])
        (16 : Fin 27) b)
      (14 : Fin 27) [] = wlFusedStk [] b [] S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (137 : Fin 168), v, wlFusedStk [] (y::b) [] S⟩ =
      some ⟨some (138 : Fin 168), (none, some y, none, v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (Function.update (wlFusedStk [] (y::b) [] S) (17 : Fin 27) [])
            (16 : Fin 27) b)
          (14 : Fin 27) []⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (138 : Fin 168), (none, some y, none, v.2.2.2.1, v.2.2.2.2), stk⟩ :
          walkPhaseTM.Cfg)) hfg)

/-- **R FUSED str-only.** From label 137 with STR@14 = z::c non-empty and Ctr@17 / CONST@16 empty: `allNone` false (s? some), step advances to RETAIN_R(138). δ WalkPhase.lean:1320-1327. Mirrors wl_fused_str_only — wlFusedStk transfers as-is. -/
theorem wl_r_fused_str_only (v : CCReg) (z : Bool) (b : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (137 : Fin 168), v, wlFusedStk [] [] (z::b) S⟩ =
    some ⟨some (138 : Fin 168), (none, none, some z, v.2.2.2.1, v.2.2.2.2),
      wlFusedStk [] [] b S⟩ := by
  have hpt : ∀ k, Function.update
      (Function.update (Function.update (wlFusedStk [] [] (z::b) S) (17 : Fin 27) [])
        (16 : Fin 27) [])
      (14 : Fin 27) b k = wlFusedStk [] [] b S k := by
    intro k
    by_cases h17 : k = (17 : Fin 27)
    · subst h17; simp [wlFusedStk, Function.update]
    · by_cases h16 : k = (16 : Fin 27)
      · subst h16; simp [wlFusedStk, Function.update]
      · by_cases h14 : k = (14 : Fin 27)
        · subst h14; simp [wlFusedStk, Function.update]
        · simp [wlFusedStk, Function.update, h17, h16, h14]
  have hfg : Function.update
      (Function.update (Function.update (wlFusedStk [] [] (z::b) S) (17 : Fin 27) [])
        (16 : Fin 27) [])
      (14 : Fin 27) b = wlFusedStk [] [] b S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (137 : Fin 168), v, wlFusedStk [] [] (z::b) S⟩ =
      some ⟨some (138 : Fin 168), (none, none, some z, v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (Function.update (wlFusedStk [] [] (z::b) S) (17 : Fin 27) [])
            (16 : Fin 27) [])
          (14 : Fin 27) b⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (138 : Fin 168), (none, none, some z, v.2.2.2.1, v.2.2.2.2), stk⟩ :
          walkPhaseTM.Cfg)) hfg)

/-- **R FUSED ctr+const.** From label 137 with Ctr@17 = x::a and CONST@16 = y::b non-empty, STR@14 empty: `allNone` false, step advances to RETAIN_R(138). δ WalkPhase.lean:1320-1327. Mirrors wl_fused_ctr_const — wlFusedStk transfers as-is. -/
theorem wl_r_fused_ctr_const (v : CCReg) (x y : Bool) (a b : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (137 : Fin 168), v, wlFusedStk (x::a) (y::b) [] S⟩ =
    some ⟨some (138 : Fin 168), (some x, some y, none, v.2.2.2.1, v.2.2.2.2),
      wlFusedStk a b [] S⟩ := by
  have hpt : ∀ k, Function.update
      (Function.update (Function.update (wlFusedStk (x::a) (y::b) [] S) (17 : Fin 27) a)
        (16 : Fin 27) b)
      (14 : Fin 27) [] k = wlFusedStk a b [] S k := by
    intro k
    by_cases h17 : k = (17 : Fin 27)
    · subst h17; simp [wlFusedStk, Function.update]
    · by_cases h16 : k = (16 : Fin 27)
      · subst h16; simp [wlFusedStk, Function.update]
      · by_cases h14 : k = (14 : Fin 27)
        · subst h14; simp [wlFusedStk, Function.update]
        · simp [wlFusedStk, Function.update, h17, h16, h14]
  have hfg : Function.update
      (Function.update (Function.update (wlFusedStk (x::a) (y::b) [] S) (17 : Fin 27) a)
        (16 : Fin 27) b)
      (14 : Fin 27) [] = wlFusedStk a b [] S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (137 : Fin 168), v, wlFusedStk (x::a) (y::b) [] S⟩ =
      some ⟨some (138 : Fin 168), (some x, some y, none, v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (Function.update (wlFusedStk (x::a) (y::b) [] S) (17 : Fin 27) a)
            (16 : Fin 27) b)
          (14 : Fin 27) []⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (138 : Fin 168), (some x, some y, none, v.2.2.2.1, v.2.2.2.2), stk⟩ :
          walkPhaseTM.Cfg)) hfg)

/-- **R FUSED ctr+str.** From label 137 with Ctr@17 = x::a and STR@14 = z::c non-empty, CONST@16 empty: `allNone` false, step advances to RETAIN_R(138). δ WalkPhase.lean:1320-1327. Mirrors wl_fused_ctr_str — wlFusedStk transfers as-is. -/
theorem wl_r_fused_ctr_str (v : CCReg) (x z : Bool) (a c : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (137 : Fin 168), v, wlFusedStk (x::a) [] (z::c) S⟩ =
    some ⟨some (138 : Fin 168), (some x, none, some z, v.2.2.2.1, v.2.2.2.2),
      wlFusedStk a [] c S⟩ := by
  have hpt : ∀ k, Function.update
      (Function.update (Function.update (wlFusedStk (x::a) [] (z::c) S) (17 : Fin 27) a)
        (16 : Fin 27) [])
      (14 : Fin 27) c k = wlFusedStk a [] c S k := by
    intro k
    by_cases h17 : k = (17 : Fin 27)
    · subst h17; simp [wlFusedStk, Function.update]
    · by_cases h16 : k = (16 : Fin 27)
      · subst h16; simp [wlFusedStk, Function.update]
      · by_cases h14 : k = (14 : Fin 27)
        · subst h14; simp [wlFusedStk, Function.update]
        · simp [wlFusedStk, Function.update, h17, h16, h14]
  have hfg : Function.update
      (Function.update (Function.update (wlFusedStk (x::a) [] (z::c) S) (17 : Fin 27) a)
        (16 : Fin 27) [])
      (14 : Fin 27) c = wlFusedStk a [] c S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (137 : Fin 168), v, wlFusedStk (x::a) [] (z::c) S⟩ =
      some ⟨some (138 : Fin 168), (some x, none, some z, v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (Function.update (wlFusedStk (x::a) [] (z::c) S) (17 : Fin 27) a)
            (16 : Fin 27) [])
          (14 : Fin 27) c⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (138 : Fin 168), (some x, none, some z, v.2.2.2.1, v.2.2.2.2), stk⟩ :
          walkPhaseTM.Cfg)) hfg)

/-- **R FUSED const+str.** From label 137 with CONST@16 = y::b and STR@14 = z::c non-empty, Ctr@17 empty: `allNone` false, step advances to RETAIN_R(138). δ WalkPhase.lean:1320-1327. Mirrors wl_fused_const_str — wlFusedStk transfers as-is. -/
theorem wl_r_fused_const_str (v : CCReg) (y z : Bool) (b c : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (137 : Fin 168), v, wlFusedStk [] (y::b) (z::c) S⟩ =
    some ⟨some (138 : Fin 168), (none, some y, some z, v.2.2.2.1, v.2.2.2.2),
      wlFusedStk [] b c S⟩ := by
  have hpt : ∀ k, Function.update
      (Function.update (Function.update (wlFusedStk [] (y::b) (z::c) S) (17 : Fin 27) [])
        (16 : Fin 27) b)
      (14 : Fin 27) c k = wlFusedStk [] b c S k := by
    intro k
    by_cases h17 : k = (17 : Fin 27)
    · subst h17; simp [wlFusedStk, Function.update]
    · by_cases h16 : k = (16 : Fin 27)
      · subst h16; simp [wlFusedStk, Function.update]
      · by_cases h14 : k = (14 : Fin 27)
        · subst h14; simp [wlFusedStk, Function.update]
        · simp [wlFusedStk, Function.update, h17, h16, h14]
  have hfg : Function.update
      (Function.update (Function.update (wlFusedStk [] (y::b) (z::c) S) (17 : Fin 27) [])
        (16 : Fin 27) b)
      (14 : Fin 27) c = wlFusedStk [] b c S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (137 : Fin 168), v, wlFusedStk [] (y::b) (z::c) S⟩ =
      some ⟨some (138 : Fin 168), (none, some y, some z, v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (Function.update (wlFusedStk [] (y::b) (z::c) S) (17 : Fin 27) [])
            (16 : Fin 27) b)
          (14 : Fin 27) c⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (138 : Fin 168), (none, some y, some z, v.2.2.2.1, v.2.2.2.2), stk⟩ :
          walkPhaseTM.Cfg)) hfg)

#print axioms wl_r_fused_allnone
#print axioms wl_r_fused_some
#print axioms wl_r_fused_const_only
#print axioms wl_r_fused_str_only
#print axioms wl_r_fused_ctr_const
#print axioms wl_r_fused_ctr_str
#print axioms wl_r_fused_const_str

-- ================= B.2 inc 5e — rDrain front-end completion + E-chain (blocker item 2, fifth leg) =================
-- **What this increment lands.** Twelve lemmas completing rDrain's raw-fact coverage: every label
-- 137-158 now has step facts. Front-end: RETAIN_R(138) lockstep (`wl_r_retain_step` — the
-- all-nonempty outcome of FUSED_R), COMPUTE_R(139) (`wl_r_compute_step` — dual-sum + carry load,
-- self-loop to FUSED_R), FIN_R(140)/FIN_C_R(141) carry-out branch pairs (`wl_r_fin_true/false`,
-- `wl_r_fin_c_true/false`). E-chain push-only: E1(145), E2(146), E4(148), E6(150), E7(151), E9(153)
-- (`wl_r_e1_step` ... `wl_r_e9_step`) — tag emissions onto O@18 with successors retargeted to the
-- rDrain chain. All are δ-structurally identical to their L twins (WalkPhase.lean :1328-1446 vs
-- :497-621); wlRetainStk/wlComputeStk/wlFinStk transfer as-is; bodies derived mechanically by
-- label-token swap. Green first-try.
--
-- **rDrain raw-fact coverage after 5e** (complete): drivers (`wl_rdriver_some/none`, pre-existing),
-- FUSED_R battery (inc 5d), RETAIN_R/COMPUTE_R/FIN_R/FIN_C_R + E-chain push-only (this increment),
-- drain battery (inc 5c: RESTORE_C/RESTORE_S/NEWCTR/E3/E5/E8/E10 some/none), BASE_TT/SKEL_R push-only
-- (inc 5a). The rDrain region is now covered at the raw δ level end-to-end.
--
-- **What is deliberately NOT landed.** The B compute cluster (FUSED_B 117, RETAIN_B 118, COMPUTE_B
-- 119, FIN_C 120 — reduced variants: no CONST pop, no Rc branch, no SumS; FUSED_B skips FIN straight
-- to FIN_C — hand-crafted, no token-swap path), rMat (132-136 — needs new shaped families at
-- @11/@12/@13/@26), and all descent lemmas (they ride the per-region WF assemblies).
--
-- **Evidence gates respected (U-7 / §7).** Raw δ transition facts only — no reachability, no
-- termination claim, no step bound.

/-- **R RETAIN lockstep (label 138, all operands present).** From label 138 with reg A/B/C = some x / some y / some z (the FUSED_R all-nonempty outcome), RETAIN saves the Ctr operand into H@19, a length marker `false` into lenH@22, and — since both reg.B and reg.C are `some` — the CONST operand into Rc@24 and the STR operand into Rs@25, then advances to COMPUTE_R(139). The register is unchanged (no load); both branches resolve down the `some` path. δ WalkPhase.lean:1328-1341. Mirrors wl_retain_step — shaped families transfer as-is. -/
theorem wl_r_retain_step (x y z c4 c5 : Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (138 : Fin 168), (some x, some y, some z, c4, c5), S⟩ =
    some ⟨some (139 : Fin 168), (some x, some y, some z, c4, c5), wlRetainStk x y z S⟩ := by
  have hpt : ∀ k, Function.update
      (Function.update
        (Function.update
          (Function.update S (19 : Fin 27) (x :: S 19))
          (22 : Fin 27) (false :: S 22))
        (24 : Fin 27) (y :: S 24))
      (25 : Fin 27) (z :: S 25) k = wlRetainStk x y z S k := by
    intro k
    by_cases h19 : k = (19 : Fin 27)
    · subst h19; simp [wlRetainStk, Function.update]
    · by_cases h22 : k = (22 : Fin 27)
      · subst h22; simp [wlRetainStk, Function.update]
      · by_cases h24 : k = (24 : Fin 27)
        · subst h24; simp [wlRetainStk, Function.update]
        · by_cases h25 : k = (25 : Fin 27)
          · subst h25; simp [wlRetainStk, Function.update]
          · simp [wlRetainStk, Function.update, h19, h22, h24, h25]
  have hfg : Function.update
      (Function.update
        (Function.update
          (Function.update S (19 : Fin 27) (x :: S 19))
          (22 : Fin 27) (false :: S 22))
        (24 : Fin 27) (y :: S 24))
      (25 : Fin 27) (z :: S 25) = wlRetainStk x y z S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (138 : Fin 168), (some x, some y, some z, c4, c5), S⟩ =
      some ⟨some (139 : Fin 168), (some x, some y, some z, c4, c5),
        Function.update
          (Function.update
            (Function.update
              (Function.update S (19 : Fin 27) (x :: S 19))
              (22 : Fin 27) (false :: S 22))
            (24 : Fin 27) (y :: S 24))
          (25 : Fin 27) (z :: S 25)⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (139 : Fin 168), (some x, some y, some z, c4, c5), stk⟩ :
          walkPhaseTM.Cfg)) hfg)

/-- **R COMPUTE (label 139).** The arithmetic body of the rDrain compute loop: push the symmetric sum digit `faSumO` into SumS@20, a length marker `false` into lenS@23, the advance sum digit `faSumO` into SumC@21, then `load` the two carry-out bits `faCarryO` back into reg slots D/E (A/B/C pass through), and self-loop to FUSED_R(137). No branching — a single deterministic transition. δ WalkPhase.lean:1342-1351. Mirrors wl_compute_step — shaped families transfer as-is. -/
theorem wl_r_compute_step (v : CCReg) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (139 : Fin 168), v, S⟩ =
    some ⟨some (137 : Fin 168),
      (v.1, v.2.1, v.2.2.1, faCarryO v.1 v.2.1 v.2.2.2.1, faCarryO v.1 v.2.2.1 v.2.2.2.2),
      wlComputeStk v S⟩ := by
  have hpt : ∀ k, Function.update
      (Function.update
        (Function.update S (20 : Fin 27) (faSumO v.1 v.2.1 v.2.2.2.1 :: S 20))
        (23 : Fin 27) (false :: S 23))
      (21 : Fin 27) (faSumO v.1 v.2.2.1 v.2.2.2.2 :: S 21) k = wlComputeStk v S k := by
    intro k
    by_cases h20 : k = (20 : Fin 27)
    · subst h20; simp [wlComputeStk, Function.update]
    · by_cases h23 : k = (23 : Fin 27)
      · subst h23; simp [wlComputeStk, Function.update]
      · by_cases h21 : k = (21 : Fin 27)
        · subst h21; simp [wlComputeStk, Function.update]
        · simp [wlComputeStk, Function.update, h20, h23, h21]
  have hfg : Function.update
      (Function.update
        (Function.update S (20 : Fin 27) (faSumO v.1 v.2.1 v.2.2.2.1 :: S 20))
        (23 : Fin 27) (false :: S 23))
      (21 : Fin 27) (faSumO v.1 v.2.2.1 v.2.2.2.2 :: S 21) = wlComputeStk v S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (139 : Fin 168), v, S⟩ =
      some ⟨some (137 : Fin 168),
        (v.1, v.2.1, v.2.2.1, faCarryO v.1 v.2.1 v.2.2.2.1, faCarryO v.1 v.2.2.1 v.2.2.2.2),
        Function.update
          (Function.update
            (Function.update S (20 : Fin 27) (faSumO v.1 v.2.1 v.2.2.2.1 :: S 20))
            (23 : Fin 27) (false :: S 23))
          (21 : Fin 27) (faSumO v.1 v.2.2.1 v.2.2.2.2 :: S 21)⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (137 : Fin 168),
          (v.1, v.2.1, v.2.2.1, faCarryO v.1 v.2.1 v.2.2.2.1, faCarryO v.1 v.2.2.1 v.2.2.2.2), stk⟩ :
          walkPhaseTM.Cfg)) hfg)

/-- **R FIN carry-out set (label 140, D = true).** From label 140 with reg slot D = s.2.2.2.1 = true, FIN_R pushes a true sum digit into SumS@20 and a false length marker into lenS@23, then advances to FIN_C_R(141). Register unchanged (no load). δ WalkPhase.lean:1352-1358. Mirrors wl_fin_true — shaped families transfer as-is. -/
theorem wl_r_fin_true (A B C : Option Bool) (E : Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (140 : Fin 168), (A, B, C, true, E), S⟩ =
    some ⟨some (141 : Fin 168), (A, B, C, true, E), wlFinStk S⟩ := by
  have hpt : ∀ k, Function.update (Function.update S (20 : Fin 27) (true :: S 20))
      (23 : Fin 27) (false :: S 23) k = wlFinStk S k := by
    intro k
    by_cases h20 : k = (20 : Fin 27)
    · subst h20; simp [wlFinStk, Function.update]
    · by_cases h23 : k = (23 : Fin 27)
      · subst h23; simp [wlFinStk, Function.update]
      · simp [wlFinStk, Function.update, h20, h23]
  have hfg : Function.update (Function.update S (20 : Fin 27) (true :: S 20))
      (23 : Fin 27) (false :: S 23) = wlFinStk S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (140 : Fin 168), (A, B, C, true, E), S⟩ =
      some ⟨some (141 : Fin 168), (A, B, C, true, E),
        Function.update (Function.update S (20 : Fin 27) (true :: S 20))
          (23 : Fin 27) (false :: S 23)⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (141 : Fin 168), (A, B, C, true, E), stk⟩ : walkPhaseTM.Cfg)) hfg)

/-- **R FIN carry-out clear (label 140, D = false).** With reg slot D = false the branch takes the goto path: no push, register and stack unchanged, advance to FIN_C_R(141). δ WalkPhase.lean:1352-1358. Mirrors wl_fin_false — shaped families transfer as-is. -/
theorem wl_r_fin_false (A B C : Option Bool) (E : Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (140 : Fin 168), (A, B, C, false, E), S⟩ =
    some ⟨some (141 : Fin 168), (A, B, C, false, E), S⟩ := by rfl

/-- **R FIN_C carry-out set (label 141, E = true).** From label 141 with reg slot E = s.2.2.2.2 = true, FIN_C_R pushes a true digit into SumC@21, then advances to RESTORE_C_R(142). Register unchanged. δ WalkPhase.lean:1359-1364. Mirrors wl_fin_c_true — shaped families transfer as-is. -/
theorem wl_r_fin_c_true (A B C : Option Bool) (D : Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (141 : Fin 168), (A, B, C, D, true), S⟩ =
    some ⟨some (142 : Fin 168), (A, B, C, D, true),
      Function.update S (21 : Fin 27) (true :: S 21)⟩ := by rfl

/-- **R FIN_C carry-out clear (label 141, E = false).** With reg slot E = false the branch takes the goto path: no push, register and stack unchanged, advance to RESTORE_C_R(142). δ WalkPhase.lean:1359-1364. Mirrors wl_fin_c_false — shaped families transfer as-is. -/
theorem wl_r_fin_c_false (A B C : Option Bool) (D : Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (141 : Fin 168), (A, B, C, D, false), S⟩ =
    some ⟨some (142 : Fin 168), (A, B, C, D, false), S⟩ := by rfl

/-- **R E1 -> R E2** (label 145): cell-and tag [f,t,f] onto O@18, advance to E2(146). Storage = reverse of source = [f,t,f] (palindromic). Registers untouched. δ WalkPhase.lean:1393-1398. Mirrors wl_e1_step — shaped families transfer as-is. -/
theorem wl_r_e1_step (v : CCReg) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (145 : Fin 168), v, S⟩ =
    some ⟨some (146 : Fin 168), v,
      Function.update S (18 : Fin 27) (false :: true :: false :: S (18 : Fin 27))⟩ := by
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (145 : Fin 168), v, S⟩ =
      some ⟨some (146 : Fin 168), v,
        Function.update
          (Function.update
            (Function.update S (18 : Fin 27) (false :: S (18 : Fin 27)))
            (18 : Fin 27) (true :: false :: S (18 : Fin 27)))
          (18 : Fin 27) (false :: true :: false :: S (18 : Fin 27))⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (146 : Fin 168), v, stk⟩ : walkPhaseTM.Cfg))
      (wl_update3_same_slot S (false :: S (18 : Fin 27))
        (true :: false :: S (18 : Fin 27)) (false :: true :: false :: S (18 : Fin 27))))

/-- **R E2 -> R E3** (label 146): sym var tag [f,f,f] onto O@18, advance to E3(147). Registers untouched. δ WalkPhase.lean:1399-1404. Mirrors wl_e2_step — shaped families transfer as-is. -/
theorem wl_r_e2_step (v : CCReg) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (146 : Fin 168), v, S⟩ =
    some ⟨some (147 : Fin 168), v,
      Function.update S (18 : Fin 27) (false :: false :: false :: S (18 : Fin 27))⟩ := by
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (146 : Fin 168), v, S⟩ =
      some ⟨some (147 : Fin 168), v,
        Function.update
          (Function.update
            (Function.update S (18 : Fin 27) (false :: S (18 : Fin 27)))
            (18 : Fin 27) (false :: false :: S (18 : Fin 27)))
          (18 : Fin 27) (false :: false :: false :: S (18 : Fin 27))⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (147 : Fin 168), v, stk⟩ : walkPhaseTM.Cfg))
      (wl_update3_same_slot S (false :: S (18 : Fin 27))
        (false :: false :: S (18 : Fin 27)) (false :: false :: false :: S (18 : Fin 27))))

/-- **R E4 -> R E5** (label 148): push the lenPref terminator `true` onto O@18, advance to E5(149). Single push — plain rfl. Registers untouched. δ WalkPhase.lean:1412-1415. Mirrors wl_e4_step — shaped families transfer as-is. -/
theorem wl_r_e4_step (v : CCReg) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (148 : Fin 168), v, S⟩ =
    some ⟨some (149 : Fin 168), v, Function.update S (18 : Fin 27) (true :: S (18 : Fin 27))⟩ := by
  rfl

/-- **R E6 -> R E7** (label 150): not tag, δ source [f,f,t] → storage [t,f,f] onto O@18, advance to E7(151). Registers untouched. δ WalkPhase.lean:1424-1429. Mirrors wl_e6_step — shaped families transfer as-is. -/
theorem wl_r_e6_step (v : CCReg) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (150 : Fin 168), v, S⟩ =
    some ⟨some (151 : Fin 168), v,
      Function.update S (18 : Fin 27) (true :: false :: false :: S (18 : Fin 27))⟩ := by
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (150 : Fin 168), v, S⟩ =
      some ⟨some (151 : Fin 168), v,
        Function.update
          (Function.update
            (Function.update S (18 : Fin 27) (false :: S (18 : Fin 27)))
            (18 : Fin 27) (false :: false :: S (18 : Fin 27)))
          (18 : Fin 27) (true :: false :: false :: S (18 : Fin 27))⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (151 : Fin 168), v, stk⟩ : walkPhaseTM.Cfg))
      (wl_update3_same_slot S (false :: S (18 : Fin 27))
        (false :: false :: S (18 : Fin 27)) (true :: false :: false :: S (18 : Fin 27))))

/-- **R E7 -> R E8** (label 151): head var tag [f,f,f] onto O@18, advance to E8(152). Registers untouched. δ WalkPhase.lean:1430-1435. Mirrors wl_e7_step — shaped families transfer as-is. -/
theorem wl_r_e7_step (v : CCReg) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (151 : Fin 168), v, S⟩ =
    some ⟨some (152 : Fin 168), v,
      Function.update S (18 : Fin 27) (false :: false :: false :: S (18 : Fin 27))⟩ := by
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (151 : Fin 168), v, S⟩ =
      some ⟨some (152 : Fin 168), v,
        Function.update
          (Function.update
            (Function.update S (18 : Fin 27) (false :: S (18 : Fin 27)))
            (18 : Fin 27) (false :: false :: S (18 : Fin 27)))
          (18 : Fin 27) (false :: false :: false :: S (18 : Fin 27))⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (152 : Fin 168), v, stk⟩ : walkPhaseTM.Cfg))
      (wl_update3_same_slot S (false :: S (18 : Fin 27))
        (false :: false :: S (18 : Fin 27)) (false :: false :: false :: S (18 : Fin 27))))

/-- **R E9 -> R E10** (label 153): push the head lenPref terminator `true` onto O@18, advance to E10(154). Single push — plain rfl. Registers untouched. δ WalkPhase.lean:1443-1446. Mirrors wl_e9_step — shaped families transfer as-is. -/
theorem wl_r_e9_step (v : CCReg) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (153 : Fin 168), v, S⟩ =
    some ⟨some (154 : Fin 168), v, Function.update S (18 : Fin 27) (true :: S (18 : Fin 27))⟩ := by
  rfl

#print axioms wl_r_retain_step
#print axioms wl_r_compute_step
#print axioms wl_r_fin_true
#print axioms wl_r_fin_false
#print axioms wl_r_fin_c_true
#print axioms wl_r_fin_c_false
#print axioms wl_r_e1_step
#print axioms wl_r_e2_step
#print axioms wl_r_e4_step
#print axioms wl_r_e6_step
#print axioms wl_r_e7_step
#print axioms wl_r_e9_step

-- ================= B.2 inc 5f — B compute-cluster step facts (blocker item 2, sixth leg) =================
-- **What this increment lands.** The first HAND-CRAFTED increment of the post-L workstream (no
-- token-swap path — B's cluster is a reduced variant). Four labels, twelve lemmas + three shaped
-- families:
-- - FUSED_B(117) five-case battery (`wl_bfused_allnone` / `bsome` / `ctr_only` / `str_only` /
--   `ctr_str`): two operand pops (Ctr@17, STR@14); reg.B passes through UNPOPPED — the δ comment
--   "y? ≡ none, so allNone is exact" is a region invariant, not an assumption raw step facts may
--   make. The all-none branch reads reg.B too, so it splits on reg.B emptiness: reg.B = none →
--   FIN_C(120) (termination base; B skips FIN — no sym carry-out), reg.B = some y → RETAIN_B(118).
--   Reduction caveat discovered the hard way: with reg.A = none the `allNone` match must inspect
--   reg.B, so an arbitrary-v statement leaves δ STUCK on a non-constructor scrutinee — str_only is
--   stated with the concrete region-invariant register; the Ctr-present lemmas short-circuit at
--   reg.A = some and keep arbitrary v.
-- - RETAIN_B(118) four register-shape lemmas (`wl_bretain_step_some_none` / `none_some` /
--   `some_some` / `none_none`): H@19 ← d?-or-false, lenH marker false @22, Rs@25 ← s? on some only
--   (no Rc branch — const is never popped in region B); register unchanged. Covers every FUSED_B
--   successor shape 1:1.
-- - COMPUTE_B(119) (`wl_bcompute_step`): SumC-only advance + carry load (carryS dead-loaded
--   false), self-loop to FUSED_B(117). Single deterministic transition — bare rfl.
-- - FIN_C(120) carry-out branch pair (`wl_bfin_c_true/false`): push true digit @21 when set;
--   goto RESTORE_S(121) either way (no RESTORE_C — Rc never written in B). Bare rfl.
-- δ WalkPhase.lean :1156-1186. Mirrors the L battery structures (wl_fused_*, wl_retain_step,
-- wl_compute_step, wl_fin_c_true/false) adapted to B's reduced cluster.
--
-- **What is deliberately NOT landed.** rMat (132-136 — needs new shaped families at @11/@12/@13/
-- @26); all descent lemmas (they ride the per-region WF assemblies). With this increment, B's raw-fact
-- coverage is COMPLETE: drivers (`wl_bdriver_some/none`, pre-existing) + push-only (5a) + drain
-- battery (5b) + compute cluster (this).
--
-- **Evidence gates respected (U-7 / §7).** Raw δ transition facts only — no reachability, no
-- termination claim. The all-none case is the depletion base; the some cases shrink operands
-- (wlDepletionL-style descent evidence, disposition-only here).

-- ============ shaped families ============

/-- **B FUSED stack shape**: Ctr@17 / STR@14 layered over S (region B has no CONST operand —
    two slots instead of L's three). -/
def wlBFusedStk (a b : List Bool) (S : Fin 27 → List Bool) : Fin 27 → List Bool :=
  fun k => if k = (17 : Fin 27) then a
           else if k = (14 : Fin 27) then b
           else S k

/-- **B RETAIN stack shape (no Rs)**: H@19 ← h, lenH marker `false` @22. -/
def wlBRetainStkNoRs (h : Bool) (S : Fin 27 → List Bool) : Fin 27 → List Bool :=
  fun k => if k = (19 : Fin 27) then h :: S 19
           else if k = (22 : Fin 27) then false :: S 22
           else S k

/-- **B RETAIN stack shape (with Rs)**: H@19 ← h, lenH marker `false` @22, Rs@25 ← z. -/
def wlBRetainStkRs (h z : Bool) (S : Fin 27 → List Bool) : Fin 27 → List Bool :=
  fun k => if k = (19 : Fin 27) then h :: S 19
           else if k = (22 : Fin 27) then false :: S 22
           else if k = (25 : Fin 27) then z :: S 25
           else S k

-- ============ FUSED_B(117) battery ============

/-- **B FUSED all-none (termination base case)**: from label 117 with reg A/B/C = none/none/none
    and both operand stacks Ctr@17 / STR@14 empty, the two pops return none, `allNone` holds via
    its first arm, and the step advances to FIN_C(120) — region B skips FIN (no sym carry-out).
    Register and stack unchanged. Concrete register: the all-none branch reads reg.B too (it is
    NOT popped in region B), so this case is stated with reg.B = none concretely. -/
theorem wl_bfused_allnone (cS cC : Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (117 : Fin 168), (none, none, none, cS, cC),
        wlBFusedStk [] [] S⟩ =
    some ⟨some (120 : Fin 168), (none, none, none, cS, cC), wlBFusedStk [] [] S⟩ := by
  have hpt : ∀ k, Function.update
      (Function.update (wlBFusedStk [] [] S) (17 : Fin 27) [])
      (14 : Fin 27) [] k = wlBFusedStk [] [] S k := by
    intro k
    by_cases h17 : k = (17 : Fin 27)
    · subst h17; simp [wlBFusedStk, Function.update]
    · by_cases h14 : k = (14 : Fin 27)
      · subst h14; simp [wlBFusedStk, Function.update]
      · simp [wlBFusedStk, Function.update, h17, h14]
  have hfg : Function.update
      (Function.update (wlBFusedStk [] [] S) (17 : Fin 27) [])
      (14 : Fin 27) [] = wlBFusedStk [] [] S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (117 : Fin 168), (none, none, none, cS, cC),
            wlBFusedStk [] [] S⟩ =
      some ⟨some (120 : Fin 168), (none, none, none, cS, cC),
        Function.update
          (Function.update (wlBFusedStk [] [] S) (17 : Fin 27) [])
          (14 : Fin 27) []⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (120 : Fin 168), (none, none, none, cS, cC), stk⟩ :
          walkPhaseTM.Cfg)) hfg)

/-- **B FUSED reg.B present (δ-complete companion to all-none)**: from label 117 with both operand
    stacks empty but reg.B = some y (the region invariant says this never happens in B — nothing
    writes reg.B before 117 — but the raw step fact covers every δ pattern assumption-free), the
    two pops return none, `allNone` is false via its catch-all arm, and the step advances to
    RETAIN_B(118) with register and stack unchanged. -/
theorem wl_bfused_bsome (y cS cC : Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (117 : Fin 168), (none, some y, none, cS, cC),
        wlBFusedStk [] [] S⟩ =
    some ⟨some (118 : Fin 168), (none, some y, none, cS, cC), wlBFusedStk [] [] S⟩ := by
  have hpt : ∀ k, Function.update
      (Function.update (wlBFusedStk [] [] S) (17 : Fin 27) [])
      (14 : Fin 27) [] k = wlBFusedStk [] [] S k := by
    intro k
    by_cases h17 : k = (17 : Fin 27)
    · subst h17; simp [wlBFusedStk, Function.update]
    · by_cases h14 : k = (14 : Fin 27)
      · subst h14; simp [wlBFusedStk, Function.update]
      · simp [wlBFusedStk, Function.update, h17, h14]
  have hfg : Function.update
      (Function.update (wlBFusedStk [] [] S) (17 : Fin 27) [])
      (14 : Fin 27) [] = wlBFusedStk [] [] S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (117 : Fin 168), (none, some y, none, cS, cC),
            wlBFusedStk [] [] S⟩ =
      some ⟨some (118 : Fin 168), (none, some y, none, cS, cC),
        Function.update
          (Function.update (wlBFusedStk [] [] S) (17 : Fin 27) [])
          (14 : Fin 27) []⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (118 : Fin 168), (none, some y, none, cS, cC), stk⟩ :
          walkPhaseTM.Cfg)) hfg)

/-- **B FUSED Ctr-only**: from label 117 with Ctr@17 = x::a non-empty and STR@14 empty, pop 17
    returns `some x` into reg A, pop 14 returns none into reg C, `allNone` is false via its
    catch-all arm (reg A some), and the step advances to RETAIN_B(118). Reg B passes through
    unpopped (arbitrary); carries pass through. The Ctr stack shrinks by one head. -/
theorem wl_bfused_ctr_only (v : CCReg) (x : Bool) (a : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (117 : Fin 168), v, wlBFusedStk (x::a) [] S⟩ =
    some ⟨some (118 : Fin 168), (some x, v.2.1, none, v.2.2.2.1, v.2.2.2.2),
      wlBFusedStk a [] S⟩ := by
  have hpt : ∀ k, Function.update
      (Function.update (wlBFusedStk (x::a) [] S) (17 : Fin 27) a)
      (14 : Fin 27) [] k = wlBFusedStk a [] S k := by
    intro k
    by_cases h17 : k = (17 : Fin 27)
    · subst h17; simp [wlBFusedStk, Function.update]
    · by_cases h14 : k = (14 : Fin 27)
      · subst h14; simp [wlBFusedStk, Function.update]
      · simp [wlBFusedStk, Function.update, h17, h14]
  have hfg : Function.update
      (Function.update (wlBFusedStk (x::a) [] S) (17 : Fin 27) a)
      (14 : Fin 27) [] = wlBFusedStk a [] S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (117 : Fin 168), v, wlBFusedStk (x::a) [] S⟩ =
      some ⟨some (118 : Fin 168), (some x, v.2.1, none, v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (wlBFusedStk (x::a) [] S) (17 : Fin 27) a)
          (14 : Fin 27) []⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (118 : Fin 168), (some x, v.2.1, none, v.2.2.2.1, v.2.2.2.2), stk⟩ :
          walkPhaseTM.Cfg)) hfg)

/-- **B FUSED STR-only**: from label 117 with STR@14 = z::c non-empty and Ctr@17 empty, pop 14
    returns `some z` into reg C, pop 17 returns none into reg A, `allNone` is false via its
    catch-all arm (reg C some), and the step advances to RETAIN_B(118). Carries pass through.
    The STR stack shrinks by one head. Concrete register (reg.B = none, the region-invariant
    shape): with reg A = none the `allNone` match must inspect reg B, which is NOT popped in
    region B — an arbitrary-v statement would leave the δ term stuck on a non-constructor scrutinee
    (the Ctr-present lemmas short-circuit at reg A = some and so keep arbitrary v). The
    δ-complete companion for reg.B present + STR non-empty routes identically to `wl_bfused_bsome`'s
    outcome (RETAIN_B) and is unreachable under the invariant — deliberately not landed. -/
theorem wl_bfused_str_only (cS cC : Bool) (z : Bool) (c : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (117 : Fin 168), (none, none, some z, cS, cC),
        wlBFusedStk [] (z::c) S⟩ =
    some ⟨some (118 : Fin 168), (none, none, some z, cS, cC),
      wlBFusedStk [] c S⟩ := by
  have hpt : ∀ k, Function.update
      (Function.update (wlBFusedStk [] (z::c) S) (17 : Fin 27) [])
      (14 : Fin 27) c k = wlBFusedStk [] c S k := by
    intro k
    by_cases h17 : k = (17 : Fin 27)
    · subst h17; simp [wlBFusedStk, Function.update]
    · by_cases h14 : k = (14 : Fin 27)
      · subst h14; simp [wlBFusedStk, Function.update]
      · simp [wlBFusedStk, Function.update, h17, h14]
  have hfg : Function.update
      (Function.update (wlBFusedStk [] (z::c) S) (17 : Fin 27) [])
      (14 : Fin 27) c = wlBFusedStk [] c S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (117 : Fin 168), (none, none, some z, cS, cC),
            wlBFusedStk [] (z::c) S⟩ =
      some ⟨some (118 : Fin 168), (none, none, some z, cS, cC),
        Function.update
          (Function.update (wlBFusedStk [] (z::c) S) (17 : Fin 27) [])
          (14 : Fin 27) c⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (118 : Fin 168), (none, none, some z, cS, cC), stk⟩ :
          walkPhaseTM.Cfg)) hfg)

/-- **B FUSED Ctr+STR (main depletion step)**: from label 117 with both operand stacks Ctr@17 =
    x::a and STR@14 = z::c non-empty, the two pops return some x / some z into reg A/C, `allNone`
    is false via its catch-all arm, and the step advances to RETAIN_B(118). Each operand stack
    shrinks by one head; reg B passes through unpopped (arbitrary); carries pass through. -/
theorem wl_bfused_ctr_str (v : CCReg) (x z : Bool) (a c : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (117 : Fin 168), v, wlBFusedStk (x::a) (z::c) S⟩ =
    some ⟨some (118 : Fin 168), (some x, v.2.1, some z, v.2.2.2.1, v.2.2.2.2),
      wlBFusedStk a c S⟩ := by
  have hpt : ∀ k, Function.update
      (Function.update (wlBFusedStk (x::a) (z::c) S) (17 : Fin 27) a)
      (14 : Fin 27) c k = wlBFusedStk a c S k := by
    intro k
    by_cases h17 : k = (17 : Fin 27)
    · subst h17; simp [wlBFusedStk, Function.update]
    · by_cases h14 : k = (14 : Fin 27)
      · subst h14; simp [wlBFusedStk, Function.update]
      · simp [wlBFusedStk, Function.update, h17, h14]
  have hfg : Function.update
      (Function.update (wlBFusedStk (x::a) (z::c) S) (17 : Fin 27) a)
      (14 : Fin 27) c = wlBFusedStk a c S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (117 : Fin 168), v, wlBFusedStk (x::a) (z::c) S⟩ =
      some ⟨some (118 : Fin 168), (some x, v.2.1, some z, v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (wlBFusedStk (x::a) (z::c) S) (17 : Fin 27) a)
          (14 : Fin 27) c⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (118 : Fin 168), (some x, v.2.1, some z, v.2.2.2.1, v.2.2.2.2), stk⟩ :
          walkPhaseTM.Cfg)) hfg)

-- ============ RETAIN_B(118) register-shape battery ============

/-- **B RETAIN, reg A/C = some/none**: from label 118 with reg A = some x, reg C = none (the
    FUSED_B Ctr-only outcome), RETAIN saves the Ctr operand into H@19, a length marker `false`
    into lenH@22, and — reg C being none — skips the Rs push (no Rc branch: const is never popped
    in region B), then advances to COMPUTE_B(119). Register unchanged (no load); reg B passes
    through untouched. -/
theorem wl_bretain_step_some_none (v : CCReg) (x : Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (118 : Fin 168), (some x, v.2.1, none, v.2.2.2.1, v.2.2.2.2), S⟩ =
    some ⟨some (119 : Fin 168), (some x, v.2.1, none, v.2.2.2.1, v.2.2.2.2),
      wlBRetainStkNoRs x S⟩ := by
  have hpt : ∀ k, Function.update
      (Function.update S (19 : Fin 27) (x :: S 19))
      (22 : Fin 27) (false :: S 22) k = wlBRetainStkNoRs x S k := by
    intro k
    by_cases h19 : k = (19 : Fin 27)
    · subst h19; simp [wlBRetainStkNoRs, Function.update]
    · by_cases h22 : k = (22 : Fin 27)
      · subst h22; simp [wlBRetainStkNoRs, Function.update]
      · simp [wlBRetainStkNoRs, Function.update, h19, h22]
  have hfg : Function.update
      (Function.update S (19 : Fin 27) (x :: S 19))
      (22 : Fin 27) (false :: S 22) = wlBRetainStkNoRs x S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (118 : Fin 168), (some x, v.2.1, none, v.2.2.2.1, v.2.2.2.2), S⟩ =
      some ⟨some (119 : Fin 168), (some x, v.2.1, none, v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update S (19 : Fin 27) (x :: S 19))
          (22 : Fin 27) (false :: S 22)⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (119 : Fin 168), (some x, v.2.1, none, v.2.2.2.1, v.2.2.2.2), stk⟩ :
          walkPhaseTM.Cfg)) hfg)

/-- **B RETAIN, reg A/C = none/some**: from label 118 with reg A = none, reg C = some z (the
    FUSED_B STR-only outcome), RETAIN saves `false` into H@19 (reg A none defaults), a length
    marker `false` into lenH@22, and — reg C being some — the STR operand into Rs@25, then
    advances to COMPUTE_B(119). Register unchanged; reg B passes through untouched. -/
theorem wl_bretain_step_none_some (v : CCReg) (z : Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (118 : Fin 168), (none, v.2.1, some z, v.2.2.2.1, v.2.2.2.2), S⟩ =
    some ⟨some (119 : Fin 168), (none, v.2.1, some z, v.2.2.2.1, v.2.2.2.2),
      wlBRetainStkRs false z S⟩ := by
  have hpt : ∀ k, Function.update
      (Function.update
        (Function.update S (19 : Fin 27) (false :: S 19))
        (22 : Fin 27) (false :: S 22))
      (25 : Fin 27) (z :: S 25) k = wlBRetainStkRs false z S k := by
    intro k
    by_cases h19 : k = (19 : Fin 27)
    · subst h19; simp [wlBRetainStkRs, Function.update]
    · by_cases h22 : k = (22 : Fin 27)
      · subst h22; simp [wlBRetainStkRs, Function.update]
      · by_cases h25 : k = (25 : Fin 27)
        · subst h25; simp [wlBRetainStkRs, Function.update]
        · simp [wlBRetainStkRs, Function.update, h19, h22, h25]
  have hfg : Function.update
      (Function.update
        (Function.update S (19 : Fin 27) (false :: S 19))
        (22 : Fin 27) (false :: S 22))
      (25 : Fin 27) (z :: S 25) = wlBRetainStkRs false z S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (118 : Fin 168), (none, v.2.1, some z, v.2.2.2.1, v.2.2.2.2), S⟩ =
      some ⟨some (119 : Fin 168), (none, v.2.1, some z, v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update
            (Function.update S (19 : Fin 27) (false :: S 19))
            (22 : Fin 27) (false :: S 22))
          (25 : Fin 27) (z :: S 25)⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (119 : Fin 168), (none, v.2.1, some z, v.2.2.2.1, v.2.2.2.2), stk⟩ :
          walkPhaseTM.Cfg)) hfg)

/-- **B RETAIN, reg A/C = some/some**: from label 118 with reg A = some x, reg C = some z (the
    FUSED_B Ctr+STR outcome), RETAIN saves the Ctr operand into H@19, a length marker `false`
    into lenH@22, and the STR operand into Rs@25, then advances to COMPUTE_B(119). Register
    unchanged; reg B passes through untouched. -/
theorem wl_bretain_step_some_some (v : CCReg) (x z : Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (118 : Fin 168), (some x, v.2.1, some z, v.2.2.2.1, v.2.2.2.2), S⟩ =
    some ⟨some (119 : Fin 168), (some x, v.2.1, some z, v.2.2.2.1, v.2.2.2.2),
      wlBRetainStkRs x z S⟩ := by
  have hpt : ∀ k, Function.update
      (Function.update
        (Function.update S (19 : Fin 27) (x :: S 19))
        (22 : Fin 27) (false :: S 22))
      (25 : Fin 27) (z :: S 25) k = wlBRetainStkRs x z S k := by
    intro k
    by_cases h19 : k = (19 : Fin 27)
    · subst h19; simp [wlBRetainStkRs, Function.update]
    · by_cases h22 : k = (22 : Fin 27)
      · subst h22; simp [wlBRetainStkRs, Function.update]
      · by_cases h25 : k = (25 : Fin 27)
        · subst h25; simp [wlBRetainStkRs, Function.update]
        · simp [wlBRetainStkRs, Function.update, h19, h22, h25]
  have hfg : Function.update
      (Function.update
        (Function.update S (19 : Fin 27) (x :: S 19))
        (22 : Fin 27) (false :: S 22))
      (25 : Fin 27) (z :: S 25) = wlBRetainStkRs x z S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (118 : Fin 168), (some x, v.2.1, some z, v.2.2.2.1, v.2.2.2.2), S⟩ =
      some ⟨some (119 : Fin 168), (some x, v.2.1, some z, v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update
            (Function.update S (19 : Fin 27) (x :: S 19))
            (22 : Fin 27) (false :: S 22))
          (25 : Fin 27) (z :: S 25)⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (119 : Fin 168), (some x, v.2.1, some z, v.2.2.2.1, v.2.2.2.2), stk⟩ :
          walkPhaseTM.Cfg)) hfg)

/-- **B RETAIN, reg A/C = none/none**: from label 118 with reg A = none, reg C = none (the
    FUSED_B reg.B-present outcome — unreachable under the region invariant, δ-complete anyway),
    RETAIN saves `false` into H@19 and a length marker `false` into lenH@22, skips Rs, then
    advances to COMPUTE_B(119). Register unchanged; reg B passes through untouched. -/
theorem wl_bretain_step_none_none (v : CCReg) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (118 : Fin 168), (none, v.2.1, none, v.2.2.2.1, v.2.2.2.2), S⟩ =
    some ⟨some (119 : Fin 168), (none, v.2.1, none, v.2.2.2.1, v.2.2.2.2),
      wlBRetainStkNoRs false S⟩ := by
  have hpt : ∀ k, Function.update
      (Function.update S (19 : Fin 27) (false :: S 19))
      (22 : Fin 27) (false :: S 22) k = wlBRetainStkNoRs false S k := by
    intro k
    by_cases h19 : k = (19 : Fin 27)
    · subst h19; simp [wlBRetainStkNoRs, Function.update]
    · by_cases h22 : k = (22 : Fin 27)
      · subst h22; simp [wlBRetainStkNoRs, Function.update]
      · simp [wlBRetainStkNoRs, Function.update, h19, h22]
  have hfg : Function.update
      (Function.update S (19 : Fin 27) (false :: S 19))
      (22 : Fin 27) (false :: S 22) = wlBRetainStkNoRs false S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (118 : Fin 168), (none, v.2.1, none, v.2.2.2.1, v.2.2.2.2), S⟩ =
      some ⟨some (119 : Fin 168), (none, v.2.1, none, v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update S (19 : Fin 27) (false :: S 19))
          (22 : Fin 27) (false :: S 22)⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (119 : Fin 168), (none, v.2.1, none, v.2.2.2.1, v.2.2.2.2), stk⟩ :
          walkPhaseTM.Cfg)) hfg)

-- ============ COMPUTE_B(119) + FIN_C(120) ============

/-- **B COMPUTE (label 119)**: the arithmetic body of the region-B compute loop — reduced cluster,
    §9.33.C: push the advance sum digit `faSumO` into SumC@21 ONLY (no SumS push, no lenS marker —
    the sym clause is constant in B), then `load` carryS := false (dead) and carryC := `faCarryO`
    of the advance operands back into reg slots D/E (A/B/C pass through), and self-loop to
    FUSED_B(117). No branching — a single deterministic transition. -/
theorem wl_bcompute_step (v : CCReg) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (119 : Fin 168), v, S⟩ =
    some ⟨some (117 : Fin 168),
      (v.1, v.2.1, v.2.2.1, false, faCarryO v.1 v.2.2.1 v.2.2.2.2),
      Function.update S (21 : Fin 27) (faSumO v.1 v.2.2.1 v.2.2.2.2 :: S 21)⟩ := by rfl

/-- **B FIN_C carry-out set (label 120, E = true)**: from label 120 with reg slot E = s.2.2.2.2 =
    true, FIN_C pushes a true digit into SumC@21, then advances to RESTORE_S(121) — region B skips
    RESTORE_C (Rc is never written in B). Register unchanged. -/
theorem wl_bfin_c_true (A B C : Option Bool) (D : Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (120 : Fin 168), (A, B, C, D, true), S⟩ =
    some ⟨some (121 : Fin 168), (A, B, C, D, true),
      Function.update S (21 : Fin 27) (true :: S 21)⟩ := by rfl

/-- **B FIN_C carry-out clear (label 120, E = false)**: with reg slot E = false the branch takes
    the goto path: no push, register and stack unchanged, advance to RESTORE_S(121). -/
theorem wl_bfin_c_false (A B C : Option Bool) (D : Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (120 : Fin 168), (A, B, C, D, false), S⟩ =
    some ⟨some (121 : Fin 168), (A, B, C, D, false), S⟩ := by rfl

-- ============================================================================
-- inc 5g — rMat step facts (blocker item 2, seventh leg: the LAST region)
-- ============================================================================
-- Five labels, eleven lemmas + five shaped families. δ WalkPhase.lean :1271-1318.
-- Hand-crafted (no L twin has raw step facts — MAT_L_BRANCH(36) is uncovered too):
--   MAT_R_BRANCH(132): halt / false→PF(133) / true→PT(135) dispatch on BLANK @26
--     (pop/push-back idiom; raw tower is the double update at 26).
--   PF2_A(133) / PT2_A(135): drain buffers PF@12 / PT@13 into SCR@11, self-loop.
--   PF2_B(134) / PT2_B(136): dual-push materialization CONST@16 + PF@12 / PT@13,
--     exhaustion → R_DRIVER(155) (§E retarget; P6 had halt here).
-- Halt fact follows wl_drain_none's shape (mathlib `halt` yields label `none`).
-- All eleven green first-try; axiom-clean [propext, Classical.choice, Quot.sound].

-- ============ rMat shaped families (label-independent slot assignments) ============

/-- **rMat SEL stack shape**: BLANK selector @26 (MAT_R_BRANCH pop/push-back idiom). -/
def wlRMatSelStk (sel : List Bool) (S : Fin 27 → List Bool) : Fin 27 → List Bool :=
  fun k => if k = (26 : Fin 27) then sel else S k

/-- **rMat PF2_A stack shape**: PF@12 (drain source) + SCR@11 (drain target). -/
def wlRMatPfAStk (pf scr : List Bool) (S : Fin 27 → List Bool) : Fin 27 → List Bool :=
  fun k => if k = (12 : Fin 27) then pf else if k = (11 : Fin 27) then scr else S k

/-- **rMat PF2_B stack shape**: SCR@11 (drain source) + CONST@16 + PF@12 (dual-push targets). -/
def wlRMatPfBStk (scr c pf : List Bool) (S : Fin 27 → List Bool) : Fin 27 → List Bool :=
  fun k => if k = (11 : Fin 27) then scr else if k = (16 : Fin 27) then c
           else if k = (12 : Fin 27) then pf else S k

/-- **rMat PT2_A stack shape**: PT@13 (drain source) + SCR@11 (drain target). -/
def wlRMatPtAStk (pt scr : List Bool) (S : Fin 27 → List Bool) : Fin 27 → List Bool :=
  fun k => if k = (13 : Fin 27) then pt else if k = (11 : Fin 27) then scr else S k

/-- **rMat PT2_B stack shape**: SCR@11 (drain source) + CONST@16 + PT@13 (dual-push targets). -/
def wlRMatPtBStk (scr c pt : List Bool) (S : Fin 27 → List Bool) : Fin 27 → List Bool :=
  fun k => if k = (11 : Fin 27) then scr else if k = (16 : Fin 27) then c
           else if k = (13 : Fin 27) then pt else S k

/-- **rMat MAT_R_BRANCH (none → halt).** Label 132 with SEL@26 = []: the pop returns none, the branch takes its `halt` arm — the step result is a HALTED config (`some ⟨none, ...⟩`; mathlib `halt` yields label `none`, never a Fin index). First rMat fact; mirrors wl_drain_none. δ WalkPhase.lean:1271-1280. -/
theorem wl_rmat_branch_none (v : CCReg) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (132 : Fin 168), v, wlRMatSelStk [] S⟩ =
    some ⟨none, (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      wlRMatSelStk [] S⟩ := by
  have hpt : ∀ k, Function.update
        (wlRMatSelStk [] S)
        (26 : Fin 27) [] k = wlRMatSelStk [] S k := by
    intro k
    by_cases h26 : k = (26 : Fin 27)
    · subst h26; simp [wlRMatSelStk, Function.update]
    · simp [wlRMatSelStk, Function.update, h26]
  have hfg : Function.update
        (wlRMatSelStk [] S)
        (26 : Fin 27) [] = wlRMatSelStk [] S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (132 : Fin 168), v, wlRMatSelStk [] S⟩ =
      some ⟨none, (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update
          (wlRMatSelStk [] S)
          (26 : Fin 27) []⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨none, (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

/-- **rMat MAT_R_BRANCH (false → PF drain).** Label 132 with SEL@26 = `false :: rest`: pop returns some false into reg.1, the push-back restores @26 (net stack identity; raw tower is the double update), and the value branch takes its false arm → MAT_PF2_A(133). The BLANK bit survives for R-MAT's re-read (SKEL_G idiom). δ WalkPhase.lean:1271-1280. -/
theorem wl_rmat_branch_false (v : CCReg) (rest : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (132 : Fin 168), v, wlRMatSelStk (false :: rest) S⟩ =
    some ⟨some (133 : Fin 168), (some false, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      wlRMatSelStk (false :: rest) S⟩ := by
  have hpt : ∀ k, Function.update
        (Function.update
          (wlRMatSelStk (false :: rest) S)
          (26 : Fin 27) rest)
        (26 : Fin 27) (false :: rest) k = wlRMatSelStk (false :: rest) S k := by
    intro k
    by_cases h26 : k = (26 : Fin 27)
    · subst h26; simp [wlRMatSelStk, Function.update]
    · simp [wlRMatSelStk, Function.update, h26]
  have hfg : Function.update
        (Function.update
          (wlRMatSelStk (false :: rest) S)
          (26 : Fin 27) rest)
        (26 : Fin 27) (false :: rest) = wlRMatSelStk (false :: rest) S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (132 : Fin 168), v, wlRMatSelStk (false :: rest) S⟩ =
      some ⟨some (133 : Fin 168), (some false, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update
            (wlRMatSelStk (false :: rest) S)
            (26 : Fin 27) rest)
          (26 : Fin 27) (false :: rest)⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (133 : Fin 168), (some false, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

/-- **rMat MAT_R_BRANCH (true → PT drain).** Label 132 with SEL@26 = `true :: rest`: pop returns some true into reg.1, the push-back restores @26, and the value branch takes its true arm → MAT_PT2_A(135). δ WalkPhase.lean:1271-1280. -/
theorem wl_rmat_branch_true (v : CCReg) (rest : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (132 : Fin 168), v, wlRMatSelStk (true :: rest) S⟩ =
    some ⟨some (135 : Fin 168), (some true, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      wlRMatSelStk (true :: rest) S⟩ := by
  have hpt : ∀ k, Function.update
        (Function.update
          (wlRMatSelStk (true :: rest) S)
          (26 : Fin 27) rest)
        (26 : Fin 27) (true :: rest) k = wlRMatSelStk (true :: rest) S k := by
    intro k
    by_cases h26 : k = (26 : Fin 27)
    · subst h26; simp [wlRMatSelStk, Function.update]
    · simp [wlRMatSelStk, Function.update, h26]
  have hfg : Function.update
        (Function.update
          (wlRMatSelStk (true :: rest) S)
          (26 : Fin 27) rest)
        (26 : Fin 27) (true :: rest) = wlRMatSelStk (true :: rest) S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (132 : Fin 168), v, wlRMatSelStk (true :: rest) S⟩ =
      some ⟨some (135 : Fin 168), (some true, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update
            (wlRMatSelStk (true :: rest) S)
            (26 : Fin 27) rest)
          (26 : Fin 27) (true :: rest)⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (135 : Fin 168), (some true, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

/-- **rMat PF2_A (some).** Label 133, PF@12 = `b :: rest`: pop `b` → reg.1, push `b` → SCR@11, self-loop 133. Drain of the PF materialization buffer into the scratch slot. δ WalkPhase.lean:1281-1288. Mirrors wl_r_restore_s_some — two-slot drain family. -/
theorem wl_rmat_pf2_a_some (v : CCReg) (b : Bool) (rest scr : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (133 : Fin 168), v, wlRMatPfAStk (b :: rest) scr S⟩ =
    some ⟨some (133 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      wlRMatPfAStk rest (b :: scr) S⟩ := by
  have hpt : ∀ k, Function.update
        (Function.update
          (wlRMatPfAStk (b :: rest) scr S)
          (12 : Fin 27) rest)
        (11 : Fin 27) (b :: scr) k = wlRMatPfAStk rest (b :: scr) S k := by
    intro k
    by_cases h12 : k = (12 : Fin 27)
    · subst h12; simp [wlRMatPfAStk, Function.update]
    · by_cases h11 : k = (11 : Fin 27)
      · subst h11; simp [wlRMatPfAStk, Function.update]
      · simp [wlRMatPfAStk, Function.update, h12, h11]
  have hfg : Function.update
        (Function.update
          (wlRMatPfAStk (b :: rest) scr S)
          (12 : Fin 27) rest)
        (11 : Fin 27) (b :: scr) = wlRMatPfAStk rest (b :: scr) S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (133 : Fin 168), v, wlRMatPfAStk (b :: rest) scr S⟩ =
      some ⟨some (133 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update
            (wlRMatPfAStk (b :: rest) scr S)
            (12 : Fin 27) rest)
          (11 : Fin 27) (b :: scr)⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (133 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

/-- **rMat PF2_A (none).** Label 133, PF@12 empty: exhaust → MAT_PF2_B(134), reg.1 := none, stack unchanged. δ WalkPhase.lean:1281-1288. -/
theorem wl_rmat_pf2_a_none (v : CCReg) (scr : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (133 : Fin 168), v, wlRMatPfAStk [] scr S⟩ =
    some ⟨some (134 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      wlRMatPfAStk [] scr S⟩ := by
  have hpt : ∀ k, Function.update
        (wlRMatPfAStk [] scr S)
        (12 : Fin 27) [] k = wlRMatPfAStk [] scr S k := by
    intro k
    by_cases h12 : k = (12 : Fin 27)
    · subst h12; simp [wlRMatPfAStk, Function.update]
    · simp [wlRMatPfAStk, Function.update, h12]
  have hfg : Function.update
        (wlRMatPfAStk [] scr S)
        (12 : Fin 27) [] = wlRMatPfAStk [] scr S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (133 : Fin 168), v, wlRMatPfAStk [] scr S⟩ =
      some ⟨some (134 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update
          (wlRMatPfAStk [] scr S)
          (12 : Fin 27) []⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (134 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

/-- **rMat PF2_B (some).** Label 134, SCR@11 = `b :: rest`: pop `b` → reg.1, DUAL-push `b` → CONST@16 and PF@12 (the materialization handoff: the drained bit is re-materialized into both the constant and PF slots), self-loop 134. δ WalkPhase.lean:1289-1299. -/
theorem wl_rmat_pf2_b_some (v : CCReg) (b : Bool) (rest c pf : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (134 : Fin 168), v, wlRMatPfBStk (b :: rest) c pf S⟩ =
    some ⟨some (134 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      wlRMatPfBStk rest (b :: c) (b :: pf) S⟩ := by
  have hpt : ∀ k, Function.update
        (Function.update
          (Function.update
            (wlRMatPfBStk (b :: rest) c pf S)
            (11 : Fin 27) rest)
          (16 : Fin 27) (b :: c))
        (12 : Fin 27) (b :: pf) k = wlRMatPfBStk rest (b :: c) (b :: pf) S k := by
    intro k
    by_cases h11 : k = (11 : Fin 27)
    · subst h11; simp [wlRMatPfBStk, Function.update]
    · by_cases h16 : k = (16 : Fin 27)
      · subst h16; simp [wlRMatPfBStk, Function.update]
      · by_cases h12 : k = (12 : Fin 27)
        · subst h12; simp [wlRMatPfBStk, Function.update]
        · simp [wlRMatPfBStk, Function.update, h11, h16, h12]
  have hfg : Function.update
        (Function.update
          (Function.update
            (wlRMatPfBStk (b :: rest) c pf S)
            (11 : Fin 27) rest)
          (16 : Fin 27) (b :: c))
        (12 : Fin 27) (b :: pf) = wlRMatPfBStk rest (b :: c) (b :: pf) S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (134 : Fin 168), v, wlRMatPfBStk (b :: rest) c pf S⟩ =
      some ⟨some (134 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update
            (Function.update
              (wlRMatPfBStk (b :: rest) c pf S)
              (11 : Fin 27) rest)
            (16 : Fin 27) (b :: c))
          (12 : Fin 27) (b :: pf)⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (134 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

/-- **rMat PF2_B (none → R_DRIVER).** Label 134, SCR@11 empty: exhaust → R_DRIVER(155) (§E retarget; P6 had halt here), reg.1 := none, stack unchanged. δ WalkPhase.lean:1289-1299. -/
theorem wl_rmat_pf2_b_none (v : CCReg) (c pf : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (134 : Fin 168), v, wlRMatPfBStk [] c pf S⟩ =
    some ⟨some (155 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      wlRMatPfBStk [] c pf S⟩ := by
  have hpt : ∀ k, Function.update
        (wlRMatPfBStk [] c pf S)
        (11 : Fin 27) [] k = wlRMatPfBStk [] c pf S k := by
    intro k
    by_cases h11 : k = (11 : Fin 27)
    · subst h11; simp [wlRMatPfBStk, Function.update]
    · simp [wlRMatPfBStk, Function.update, h11]
  have hfg : Function.update
        (wlRMatPfBStk [] c pf S)
        (11 : Fin 27) [] = wlRMatPfBStk [] c pf S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (134 : Fin 168), v, wlRMatPfBStk [] c pf S⟩ =
      some ⟨some (155 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update
          (wlRMatPfBStk [] c pf S)
          (11 : Fin 27) []⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (155 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

/-- **rMat PT2_A (some).** Label 135, PT@13 = `b :: rest`: pop `b` → reg.1, push `b` → SCR@11, self-loop 135. δ WalkPhase.lean:1300-1307. -/
theorem wl_rmat_pt2_a_some (v : CCReg) (b : Bool) (rest scr : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (135 : Fin 168), v, wlRMatPtAStk (b :: rest) scr S⟩ =
    some ⟨some (135 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      wlRMatPtAStk rest (b :: scr) S⟩ := by
  have hpt : ∀ k, Function.update
        (Function.update
          (wlRMatPtAStk (b :: rest) scr S)
          (13 : Fin 27) rest)
        (11 : Fin 27) (b :: scr) k = wlRMatPtAStk rest (b :: scr) S k := by
    intro k
    by_cases h13 : k = (13 : Fin 27)
    · subst h13; simp [wlRMatPtAStk, Function.update]
    · by_cases h11 : k = (11 : Fin 27)
      · subst h11; simp [wlRMatPtAStk, Function.update]
      · simp [wlRMatPtAStk, Function.update, h13, h11]
  have hfg : Function.update
        (Function.update
          (wlRMatPtAStk (b :: rest) scr S)
          (13 : Fin 27) rest)
        (11 : Fin 27) (b :: scr) = wlRMatPtAStk rest (b :: scr) S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (135 : Fin 168), v, wlRMatPtAStk (b :: rest) scr S⟩ =
      some ⟨some (135 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update
            (wlRMatPtAStk (b :: rest) scr S)
            (13 : Fin 27) rest)
          (11 : Fin 27) (b :: scr)⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (135 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

/-- **rMat PT2_A (none).** Label 135, PT@13 empty: exhaust → MAT_PT2_B(136), reg.1 := none, stack unchanged. δ WalkPhase.lean:1300-1307. -/
theorem wl_rmat_pt2_a_none (v : CCReg) (scr : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (135 : Fin 168), v, wlRMatPtAStk [] scr S⟩ =
    some ⟨some (136 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      wlRMatPtAStk [] scr S⟩ := by
  have hpt : ∀ k, Function.update
        (wlRMatPtAStk [] scr S)
        (13 : Fin 27) [] k = wlRMatPtAStk [] scr S k := by
    intro k
    by_cases h13 : k = (13 : Fin 27)
    · subst h13; simp [wlRMatPtAStk, Function.update]
    · simp [wlRMatPtAStk, Function.update, h13]
  have hfg : Function.update
        (wlRMatPtAStk [] scr S)
        (13 : Fin 27) [] = wlRMatPtAStk [] scr S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (135 : Fin 168), v, wlRMatPtAStk [] scr S⟩ =
      some ⟨some (136 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update
          (wlRMatPtAStk [] scr S)
          (13 : Fin 27) []⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (136 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

/-- **rMat PT2_B (some).** Label 136, SCR@11 = `b :: rest`: pop `b` → reg.1, DUAL-push `b` → CONST@16 and PT@13, self-loop 136. δ WalkPhase.lean:1308-1318. -/
theorem wl_rmat_pt2_b_some (v : CCReg) (b : Bool) (rest c pt : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (136 : Fin 168), v, wlRMatPtBStk (b :: rest) c pt S⟩ =
    some ⟨some (136 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      wlRMatPtBStk rest (b :: c) (b :: pt) S⟩ := by
  have hpt : ∀ k, Function.update
        (Function.update
          (Function.update
            (wlRMatPtBStk (b :: rest) c pt S)
            (11 : Fin 27) rest)
          (16 : Fin 27) (b :: c))
        (13 : Fin 27) (b :: pt) k = wlRMatPtBStk rest (b :: c) (b :: pt) S k := by
    intro k
    by_cases h11 : k = (11 : Fin 27)
    · subst h11; simp [wlRMatPtBStk, Function.update]
    · by_cases h16 : k = (16 : Fin 27)
      · subst h16; simp [wlRMatPtBStk, Function.update]
      · by_cases h13 : k = (13 : Fin 27)
        · subst h13; simp [wlRMatPtBStk, Function.update]
        · simp [wlRMatPtBStk, Function.update, h11, h16, h13]
  have hfg : Function.update
        (Function.update
          (Function.update
            (wlRMatPtBStk (b :: rest) c pt S)
            (11 : Fin 27) rest)
          (16 : Fin 27) (b :: c))
        (13 : Fin 27) (b :: pt) = wlRMatPtBStk rest (b :: c) (b :: pt) S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (136 : Fin 168), v, wlRMatPtBStk (b :: rest) c pt S⟩ =
      some ⟨some (136 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update
            (Function.update
              (wlRMatPtBStk (b :: rest) c pt S)
              (11 : Fin 27) rest)
            (16 : Fin 27) (b :: c))
          (13 : Fin 27) (b :: pt)⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (136 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

/-- **rMat PT2_B (none → R_DRIVER).** Label 136, SCR@11 empty: exhaust → R_DRIVER(155) (§E retarget; P6 had halt here), reg.1 := none, stack unchanged. δ WalkPhase.lean:1308-1318. -/
theorem wl_rmat_pt2_b_none (v : CCReg) (c pt : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (136 : Fin 168), v, wlRMatPtBStk [] c pt S⟩ =
    some ⟨some (155 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      wlRMatPtBStk [] c pt S⟩ := by
  have hpt : ∀ k, Function.update
        (wlRMatPtBStk [] c pt S)
        (11 : Fin 27) [] k = wlRMatPtBStk [] c pt S k := by
    intro k
    by_cases h11 : k = (11 : Fin 27)
    · subst h11; simp [wlRMatPtBStk, Function.update]
    · simp [wlRMatPtBStk, Function.update, h11]
  have hfg : Function.update
        (wlRMatPtBStk [] c pt S)
        (11 : Fin 27) [] = wlRMatPtBStk [] c pt S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (136 : Fin 168), v, wlRMatPtBStk [] c pt S⟩ =
      some ⟨some (155 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update
          (wlRMatPtBStk [] c pt S)
          (11 : Fin 27) []⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (155 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), stk⟩ : walkPhaseTM.Cfg)) hfg)

#print axioms wl_bfused_allnone
#print axioms wl_bfused_bsome
#print axioms wl_bfused_ctr_only
#print axioms wl_bfused_str_only
#print axioms wl_bfused_ctr_str
#print axioms wl_bretain_step_some_none
#print axioms wl_bretain_step_none_some
#print axioms wl_bretain_step_some_some
#print axioms wl_bretain_step_none_none
#print axioms wl_bcompute_step
#print axioms wl_bfin_c_true
#print axioms wl_bfin_c_false
#print axioms wl_rmat_branch_none
#print axioms wl_rmat_branch_false
#print axioms wl_rmat_branch_true
#print axioms wl_rmat_pf2_a_some
#print axioms wl_rmat_pf2_a_none
#print axioms wl_rmat_pf2_b_some
#print axioms wl_rmat_pf2_b_none
#print axioms wl_rmat_pt2_a_some
#print axioms wl_rmat_pt2_a_none
#print axioms wl_rmat_pt2_b_some
#print axioms wl_rmat_pt2_b_none

-- ================= B.2 inc 6a — TMARK2 slot-4 invariance over rMat (Spec 2, item 1) =================
-- **What this increment lands.** First phase of the owner weave (2 → 4 → partial 1 → 3 → rest of 1;
-- see docs/state/walkledger-spec-tmark2.md): the TMARK2@4 fuel survives the rMat pass-through.
--   1. Five eta bridges for the rMat shaped families (wlRMatSelStk_eta etc.) — any stack is
--      shape-shaped at its pinned slots, the wlE3Stk_eta idiom.
--   2. Five slot-4 invariance batteries (labels 132–136): step cfg = some cfg' → cfg'.stk 4 =
--      cfg.stk 4, mirroring wl_tmark_inv_restore_c mechanics exactly: rcases → subst label →
--      eta bridge into hstep → generalize pinned slot → cases → ride shaped fact via
--      Option.some.inj (Eq.trans hstep.symm hf) → subst → rfl.
-- **δ audit (verified against code, not family defs):** WalkPhase.lean:1271–1318 writes
-- @11/@12/@13/@16/@26 only — no rMat label touches @4.
-- **Successor labels verified against the landed 5g facts:** all four A/B "some" cases are
-- SELF-LOOPS (drain iterations: pf2_a_some → 133, pf2_b_some → 134, pt2_a_some → 135,
-- pt2_b_some → 136); only the none cases advance (branch_none → halt, branch_false → 133,
-- branch_true → 135, pf2_a_none → 134, pf2_b_none → 155, pt2_a_none → 136, pt2_b_none → 155).
-- **What is gated:** the unified rMat dispatch + orbit-level TMARK2 preservation ride the fuel
-- iteration (Spec 2 item 3) together with the descent spec's rDrain cycle-return composition.

-- ===== eta bridges =====

theorem wlRMatSelStk_eta (S : Fin 27 → List Bool) : wlRMatSelStk (S 26) S = S := by
  funext k
  simp only [wlRMatSelStk]
  by_cases h26 : k = (26 : Fin 27) <;> simp [h26]

theorem wlRMatPfAStk_eta (S : Fin 27 → List Bool) : wlRMatPfAStk (S 12) (S 11) S = S := by
  funext k
  simp only [wlRMatPfAStk]
  by_cases h12 : k = (12 : Fin 27) <;> by_cases h11 : k = (11 : Fin 27) <;> simp [h12, h11]

theorem wlRMatPfBStk_eta (S : Fin 27 → List Bool) :
    wlRMatPfBStk (S 11) (S 16) (S 12) S = S := by
  funext k
  simp only [wlRMatPfBStk]
  by_cases h11 : k = (11 : Fin 27) <;> by_cases h16 : k = (16 : Fin 27) <;>
    by_cases h12 : k = (12 : Fin 27) <;> simp [h11, h16, h12]

theorem wlRMatPtAStk_eta (S : Fin 27 → List Bool) : wlRMatPtAStk (S 13) (S 11) S = S := by
  funext k
  simp only [wlRMatPtAStk]
  by_cases h13 : k = (13 : Fin 27) <;> by_cases h11 : k = (11 : Fin 27) <;> simp [h13, h11]

theorem wlRMatPtBStk_eta (S : Fin 27 → List Bool) :
    wlRMatPtBStk (S 11) (S 16) (S 13) S = S := by
  funext k
  simp only [wlRMatPtBStk]
  by_cases h11 : k = (11 : Fin 27) <;> by_cases h16 : k = (16 : Fin 27) <;>
    by_cases h13 : k = (13 : Fin 27) <;> simp [h11, h16, h13]

-- ===== MAT_R_BRANCH (132): pop @26 → reg.1, three-way split; @4 untouched =====

theorem wl_tmark2_inv_rmat_branch {cfg cfg' : walkPhaseTM.Cfg}
    (h132 : cfg.l = some (132 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (132 : Fin 168) := by simpa using h132
  subst hl0
  have heta : wlRMatSelStk (S (26 : Fin 27)) S = S := wlRMatSelStk_eta S
  rw [← heta] at hstep
  generalize hs : S (26 : Fin 27) = src at hstep
  cases src with
  | nil =>
    have hf := wl_rmat_branch_none v S
    have hc' : cfg' = (⟨none, (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlRMatSelStk [] S⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl
  | cons b rest =>
    cases b with
    | false =>
      have hf := wl_rmat_branch_false v rest S
      have hc' : cfg' = (⟨some (133 : Fin 168), (some false, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
          wlRMatSelStk (false :: rest) S⟩ : walkPhaseTM.Cfg) :=
        Option.some.inj (Eq.trans hstep.symm hf)
      subst hc'
      rfl
    | true =>
      have hf := wl_rmat_branch_true v rest S
      have hc' : cfg' = (⟨some (135 : Fin 168), (some true, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
          wlRMatSelStk (true :: rest) S⟩ : walkPhaseTM.Cfg) :=
        Option.some.inj (Eq.trans hstep.symm hf)
      subst hc'
      rfl

-- ===== PF2_A (133): pop @12 → reg.1 + push to @11; some → self-loop @133, nil → 134 =====

theorem wl_tmark2_inv_rmat_pf2_a {cfg cfg' : walkPhaseTM.Cfg}
    (h133 : cfg.l = some (133 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (133 : Fin 168) := by simpa using h133
  subst hl0
  have heta : wlRMatPfAStk (S (12 : Fin 27)) (S (11 : Fin 27)) S = S := wlRMatPfAStk_eta S
  rw [← heta] at hstep
  generalize hs : S (12 : Fin 27) = src at hstep
  cases src with
  | nil =>
    have hf := wl_rmat_pf2_a_none v (S (11 : Fin 27)) S
    have hc' : cfg' = (⟨some (134 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlRMatPfAStk [] (S (11 : Fin 27)) S⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl
  | cons b rest =>
    have hf := wl_rmat_pf2_a_some v b rest (S (11 : Fin 27)) S
    have hc' : cfg' = (⟨some (133 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlRMatPfAStk rest (b :: S (11 : Fin 27)) S⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl

-- ===== PF2_B (134): pop @11 → reg.1, push back to @16/@12; some → self-loop @134, nil → 155 =====

theorem wl_tmark2_inv_rmat_pf2_b {cfg cfg' : walkPhaseTM.Cfg}
    (h134 : cfg.l = some (134 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (134 : Fin 168) := by simpa using h134
  subst hl0
  have heta : wlRMatPfBStk (S (11 : Fin 27)) (S (16 : Fin 27)) (S (12 : Fin 27)) S = S :=
    wlRMatPfBStk_eta S
  rw [← heta] at hstep
  generalize hs : S (11 : Fin 27) = src at hstep
  cases src with
  | nil =>
    have hf := wl_rmat_pf2_b_none v (S (16 : Fin 27)) (S (12 : Fin 27)) S
    have hc' : cfg' = (⟨some (155 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlRMatPfBStk [] (S (16 : Fin 27)) (S (12 : Fin 27)) S⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl
  | cons b rest =>
    have hf := wl_rmat_pf2_b_some v b rest (S (16 : Fin 27)) (S (12 : Fin 27)) S
    have hc' : cfg' = (⟨some (134 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlRMatPfBStk rest (b :: S (16 : Fin 27)) (b :: S (12 : Fin 27)) S⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl

-- ===== PT2_A (135): pop @13 → reg.1 + push to @11; some → self-loop @135, nil → 136 =====

theorem wl_tmark2_inv_rmat_pt2_a {cfg cfg' : walkPhaseTM.Cfg}
    (h135 : cfg.l = some (135 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (135 : Fin 168) := by simpa using h135
  subst hl0
  have heta : wlRMatPtAStk (S (13 : Fin 27)) (S (11 : Fin 27)) S = S := wlRMatPtAStk_eta S
  rw [← heta] at hstep
  generalize hs : S (13 : Fin 27) = src at hstep
  cases src with
  | nil =>
    have hf := wl_rmat_pt2_a_none v (S (11 : Fin 27)) S
    have hc' : cfg' = (⟨some (136 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlRMatPtAStk [] (S (11 : Fin 27)) S⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl
  | cons b rest =>
    have hf := wl_rmat_pt2_a_some v b rest (S (11 : Fin 27)) S
    have hc' : cfg' = (⟨some (135 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlRMatPtAStk rest (b :: S (11 : Fin 27)) S⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl

-- ===== PT2_B (136): pop @11 → reg.1, push back to @16/@13; some → self-loop @136, nil → 155 =====

theorem wl_tmark2_inv_rmat_pt2_b {cfg cfg' : walkPhaseTM.Cfg}
    (h136 : cfg.l = some (136 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (136 : Fin 168) := by simpa using h136
  subst hl0
  have heta : wlRMatPtBStk (S (11 : Fin 27)) (S (16 : Fin 27)) (S (13 : Fin 27)) S = S :=
    wlRMatPtBStk_eta S
  rw [← heta] at hstep
  generalize hs : S (11 : Fin 27) = src at hstep
  cases src with
  | nil =>
    have hf := wl_rmat_pt2_b_none v (S (16 : Fin 27)) (S (13 : Fin 27)) S
    have hc' : cfg' = (⟨some (155 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlRMatPtBStk [] (S (16 : Fin 27)) (S (13 : Fin 27)) S⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl
  | cons b rest =>
    have hf := wl_rmat_pt2_b_some v b rest (S (16 : Fin 27)) (S (13 : Fin 27)) S
    have hc' : cfg' = (⟨some (136 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlRMatPtBStk rest (b :: S (16 : Fin 27)) (b :: S (13 : Fin 27)) S⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl

#print axioms wlRMatSelStk_eta
#print axioms wlRMatPfAStk_eta
#print axioms wlRMatPfBStk_eta
#print axioms wlRMatPtAStk_eta
#print axioms wlRMatPtBStk_eta
#print axioms wl_tmark2_inv_rmat_branch
#print axioms wl_tmark2_inv_rmat_pf2_a
#print axioms wl_tmark2_inv_rmat_pf2_b
#print axioms wl_tmark2_inv_rmat_pt2_a
#print axioms wl_tmark2_inv_rmat_pt2_b

-- ================= B.2 inc 6b — generalized R-driver facts, opaque stacks (Spec 2, item 2) =================
-- **What this increment lands.** The R driver's opaque-stack step facts: fuel iteration needs
-- step facts for OPAQUE reached configs (reached configs aren't `wlRDrvStk`-shaped), and these
-- are the visit-consume + exit-detection primitives for cells(R).
--   1. `wl_rdriver_some_gen` — from any stack with TMARK2@4 = marker :: tRest, one step to
--      SKEL_R(157) with reg.1 := marker and @4 := tRest (update-tower rewrite, goal-side only).
--   2. `wl_rdriver_none_step` — from ANY config at R_DRIVER(155) with @4 = [], one step exists to
--      BASE_TT(156) with reg.1 := none (rcases + update-shaped δ rfl + explicit-lambda congrArg).
-- Direct mirrors of `wl_ldriver_some_gen` / `wl_ldriver_none_step` — twin derivation, green
-- first-try (δ-structurally identical across regions; only label/slot tokens swapped).
-- **What is gated:** the R visit-consume composition + fuel iteration (Spec 2 item 3) ride the
-- descent spec's rDrain cycle-return; the BASE_TT→DRAIN→halt exit-chain attachment is Spec 2
-- item 4.

theorem wl_rdriver_some_gen (v : CCReg) (marker : Bool) (tRest : List Bool)
    (stk : Fin 27 → List Bool) (h4 : stk (4 : Fin 27) = marker :: tRest) :
    walkPhaseTM.step ⟨some (155 : Fin 168), v, stk⟩ =
    some ⟨some (157 : Fin 168), (some marker, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update stk (4 : Fin 27) tRest⟩ := by
  -- Rewrite the goal's stack into update-tower form (slot-4 read reduces to the cons form),
  -- then δ evaluates by rfl. Rewriting INTO a hypothesis hits the Λ/Fin 168 implicit-transparency
  -- boundary, so the rewrite goes goal-side only.
  have hupd : Function.update stk (4 : Fin 27) (marker :: tRest) = stk := by
    funext k
    by_cases hk : k = (4 : Fin 27) <;> simp [Function.update, hk, h4]
  rw [← hupd]
  rfl

theorem wl_rdriver_none_step {cfg : walkPhaseTM.Cfg} (h155 : cfg.l = some (155 : Fin 168))
    (h4 : cfg.stk (4 : Fin 27) = []) :
    ∃ c', walkPhaseTM.step cfg = some c' ∧ c'.l = some (156 : Fin 168) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (155 : Fin 168) := by simpa using h155
  subst hl0
  -- rcases leaves h4 at the unreduced projection form; reduce it once for simp/exact use
  have h4' : S (4 : Fin 27) = [] := h4
  -- δ on the update-shaped stack: slot-4 read reduces to nil form → goto BASE_TT(156), register.1 := none
  have hstep : walkPhaseTM.step ⟨some (155 : Fin 168), v, Function.update S (4 : Fin 27) []⟩ =
      some ⟨some (156 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update (Function.update S (4 : Fin 27) []) (4 : Fin 27) []⟩ := rfl
  -- connect goal-side: step C S = step C (update S 4 []) via an EXPLICIT lambda — the `_`
  -- placeholder mis-elaborates congrArg's function argument here
  have hcong : walkPhaseTM.step ⟨some (155 : Fin 168), v, S⟩ =
      walkPhaseTM.step ⟨some (155 : Fin 168), v, Function.update S (4 : Fin 27) []⟩ := by
    have hupd : Function.update S (4 : Fin 27) [] = S := by
      funext k
      by_cases hk : k = (4 : Fin 27)
      · subst hk; exact h4'.symm
      · simp [Function.update, hk]
    exact congrArg (fun I => walkPhaseTM.step ⟨some (155 : Fin 168), v, I⟩) hupd.symm
  refine ⟨⟨some (156 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
    Function.update (Function.update S (4 : Fin 27) []) (4 : Fin 27) []⟩, ?_, rfl⟩
  exact Eq.trans hcong hstep

#print axioms wl_rdriver_some_gen
#print axioms wl_rdriver_none_step

-- ================= B.2 inc 6c — rDrain exit chain: BASE_TT → DRAIN → halt (Spec 2, item 4) =================
-- **What this increment lands.** The conditional R-region exit: from ANY config at R_DRIVER(155)
-- with TMARK2@4 = [], some orbit reaches a HALTED config. Chain: none-step → BASE_TT(156) (pushes
-- the foldr base case [f,f,t] onto O@18) → DRAIN(158) iteration (drain |O@18| steps) → halt.
--   1. `wl_drain_some_gen` — opaque-stack drain step (mirror of wl_rdriver_some_gen).
--   2. `wl_drain_none_step` — opaque drain-none step to a halted config (mirror of wl_rdriver_none_step).
--   3. `wl_drain_reaches_halt` — induction on O@18: nil = one none-step; cons = one generalized
--      drain step + IH, composed via iterate_add + comp_apply (generic patterns — no rw on
--      literal-config LHS against the abstract K/Γ target).
--   4. `wl_R_exit_reaches_halt` — the full chain composition (2 steps + k drain steps = k+2).
-- The unconditional version ("from any R_DRIVER config") rides the fuel iteration consuming TMARK2
-- down to [] — Spec 2 item 3, deferred to partial 1 per the owner weave. Existence-only per AC-5d.

/-- **Drain step, generalized to arbitrary stacks.** From any stack with O@18 = b :: rest, one step
    at DRAIN(158) pops b → reg.1, pushes b onto SCRATCH@10, @18 := rest, self-loop. Mirror of
    wl_rdriver_some_gen: update-tower rewrite goal-side only, then δ evaluates by rfl. -/
theorem wl_drain_some_gen (v : CCReg) (b : Bool) (rest : List Bool)
    (stk : Fin 27 → List Bool) (h18 : stk (18 : Fin 27) = b :: rest) :
    walkPhaseTM.step ⟨some (158 : Fin 168), v, stk⟩ =
    some ⟨some (158 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update (Function.update stk (18 : Fin 27) rest)
        (10 : Fin 27) (b :: stk (10 : Fin 27))⟩ := by
  have hupd : Function.update stk (18 : Fin 27) (b :: rest) = stk := by
    funext k
    by_cases hk : k = (18 : Fin 27) <;> simp [Function.update, hk, h18]
  rw [← hupd]
  rfl

/-- **Drain-none step, arbitrary stacks.** From ANY config at DRAIN(158) with O@18 = [], one step
    exists to a HALTED config (the `halt` statement — label `none`). Mirror of wl_rdriver_none_step:
    rcases + update-shaped δ rfl + explicit-lambda congrArg. -/
theorem wl_drain_none_step {cfg : walkPhaseTM.Cfg} (h158 : cfg.l = some (158 : Fin 168))
    (h18 : cfg.stk (18 : Fin 27) = []) :
    ∃ c', walkPhaseTM.step cfg = some c' ∧ wlHalted c' := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (158 : Fin 168) := by simpa using h158
  subst hl0
  -- rcases leaves h18 at the unreduced projection form; reduce it once for simp/exact use
  have h18' : S (18 : Fin 27) = [] := h18
  -- δ on the update-shaped stack: @18 read reduces to nil form → pop none → HALT statement
  have hstep : walkPhaseTM.step ⟨some (158 : Fin 168), v, Function.update S (18 : Fin 27) []⟩ =
      some ⟨none, (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update (Function.update S (18 : Fin 27) []) (18 : Fin 27) []⟩ := rfl
  -- connect goal-side via an EXPLICIT lambda congrArg (the `_` placeholder mis-elaborates)
  have hcong : walkPhaseTM.step ⟨some (158 : Fin 168), v, S⟩ =
      walkPhaseTM.step ⟨some (158 : Fin 168), v, Function.update S (18 : Fin 27) []⟩ := by
    have hupd : Function.update S (18 : Fin 27) [] = S := by
      funext k
      by_cases hk : k = (18 : Fin 27)
      · subst hk; exact h18'.symm
      · simp [Function.update, hk]
    exact congrArg (fun I => walkPhaseTM.step ⟨some (158 : Fin 168), v, I⟩) hupd.symm
  refine ⟨⟨none, (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
    Function.update (Function.update S (18 : Fin 27) []) (18 : Fin 27) []⟩, ?_, rfl⟩
  exact Eq.trans hcong hstep

/-- **Drain-to-halt iteration.** From any config at DRAIN(158) with O@18 = o, some orbit reaches a
    HALTED config. Induction on `o`: nil case is one wl_drain_none_step; cons case runs one
    generalized drain step (wl_drain_some_gen) and applies the IH at the reached config. Orbit
    composition via iterate_add + comp_apply (generic patterns — safe); NO rw on hypotheses whose
    LHS carries a literal config against the abstract walkPhaseTM.K/Γ target. -/
theorem wl_drain_reaches_halt : ∀ (o : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (158 : Fin 168) → cfg.stk (18 : Fin 27) = o →
      ∃ (k : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit k cfg = some c' ∧ wlHalted c' := by
  intro o
  induction o with
  | nil =>
    intro cfg h158 hstk
    obtain ⟨c', hstep, hhalt⟩ := wl_drain_none_step h158 hstk
    refine ⟨1, c', ?_, hhalt⟩
    have hpeel : (flip bind walkPhaseTM.step)^[1] (some cfg) = walkPhaseTM.step cfg := rfl
    show (flip bind walkPhaseTM.step)^[1] (some cfg) = some c'
    rw [hpeel, hstep]
  | cons b rest ih =>
    intro cfg h158 hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (158 : Fin 168) := by simpa using h158
    subst hl0
    -- rcases leaves hstk at the unreduced projection form; reduce it once
    have h18' : S (18 : Fin 27) = b :: rest := hstk
    have hstep₀ := wl_drain_some_gen v b rest S h18'
    let cfg₁ : walkPhaseTM.Cfg := ⟨some (158 : Fin 168),
      (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update (Function.update S (18 : Fin 27) rest)
        (10 : Fin 27) (b :: S (10 : Fin 27))⟩
    have hc₁l : cfg₁.l = some (158 : Fin 168) := rfl
    have hc₁stk : cfg₁.stk (18 : Fin 27) = rest := rfl
    obtain ⟨k, c', horbit, hhalt⟩ := ih cfg₁ hc₁l hc₁stk
    -- Orbit composition: k drain steps after the first one. Type-directed Eq.trans/congrArg chain
    -- (defeq at default transparency); iterate_add + comp_apply rws are safe (generic patterns).
    have hcomp : wlOrbit (k + 1) ⟨some (158 : Fin 168), v, S⟩ = some c' := by
      have h2 : (flip bind walkPhaseTM.step)^[1]
          (some ⟨some (158 : Fin 168), v, S⟩) = some cfg₁ := hstep₀
      have h3 : (flip bind walkPhaseTM.step)^[k] (some cfg₁) = some c' := horbit
      have h4 : (flip bind walkPhaseTM.step)^[k]
          ((flip bind walkPhaseTM.step)^[1]
            (some ⟨some (158 : Fin 168), v, S⟩)) = some c' :=
        Eq.trans (congrArg _ h2) h3
      have h1 : (flip bind walkPhaseTM.step)^[k + 1]
          (some ⟨some (158 : Fin 168), v, S⟩) =
        (flip bind walkPhaseTM.step)^[k]
          ((flip bind walkPhaseTM.step)^[1]
            (some ⟨some (158 : Fin 168), v, S⟩)) := by
        rw [Function.iterate_add, Function.comp_apply]
      exact Eq.trans h1 h4
    refine ⟨k + 1, c', hcomp, hhalt⟩

/-- **R-region exit chain (conditional, existence-only).** From ANY config at R_DRIVER(155) with
    TMARK2@4 = [], some orbit reaches a HALTED config: none-step → BASE_TT(156) (pushes the foldr
    base case [f,f,t] onto O@18) → DRAIN(158) iteration (wl_drain_reaches_halt). The unconditional
    version ("from any R_DRIVER config") rides the fuel iteration consuming TMARK2 down to [] —
    Spec 2 item 3, deferred to partial 1. Existence-only per AC-5d: no numeric bound. -/
theorem wl_R_exit_reaches_halt {cfg : walkPhaseTM.Cfg} (h155 : cfg.l = some (155 : Fin 168))
    (h4 : cfg.stk (4 : Fin 27) = []) :
    ∃ N c', wlOrbit N cfg = some c' ∧ wlHalted c' := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (155 : Fin 168) := by simpa using h155
  subst hl0
  -- rcases leaves h4 at the unreduced projection form; reduce it once
  have h4' : S (4 : Fin 27) = [] := h4
  -- step 1: R_DRIVER none → BASE_TT(156), on the update-shaped stack
  have hstep₁ : walkPhaseTM.step ⟨some (155 : Fin 168), v, Function.update S (4 : Fin 27) []⟩ =
      some ⟨some (156 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update (Function.update S (4 : Fin 27) []) (4 : Fin 27) []⟩ := rfl
  have hcong₁ : walkPhaseTM.step ⟨some (155 : Fin 168), v, S⟩ =
      walkPhaseTM.step ⟨some (155 : Fin 168), v, Function.update S (4 : Fin 27) []⟩ := by
    have hupd : Function.update S (4 : Fin 27) [] = S := by
      funext k
      by_cases hk : k = (4 : Fin 27)
      · subst hk; exact h4'.symm
      · simp [Function.update, hk]
    exact congrArg (fun I => walkPhaseTM.step ⟨some (155 : Fin 168), v, I⟩) hupd.symm
  -- steps 1+2 composed: cfg → BASE_TT(156) config → DRAIN(158) config
  let v₁ : CCReg := (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2)
  let T : Fin 27 → List Bool := Function.update (Function.update S (4 : Fin 27) []) (4 : Fin 27) []
  have hs1 : walkPhaseTM.step ⟨some (155 : Fin 168), v, S⟩ = some ⟨some (156 : Fin 168), v₁, T⟩ :=
    Eq.trans hcong₁ hstep₁
  let cfg₂ : walkPhaseTM.Cfg := ⟨some (156 : Fin 168), v₁, T⟩
  have hs2 : walkPhaseTM.step cfg₂ = some ⟨some (158 : Fin 168), v₁,
      Function.update T (18 : Fin 27) (false :: false :: true :: T (18 : Fin 27))⟩ :=
    wl_base_tt_step v₁ T
  -- step 3: DRAIN iteration from the explicit config at 158
  let cfg₃ : walkPhaseTM.Cfg := ⟨some (158 : Fin 168), v₁,
      Function.update T (18 : Fin 27) (false :: false :: true :: T (18 : Fin 27))⟩
  obtain ⟨k, c', horbit, hhalt⟩ :=
    wl_drain_reaches_halt (false :: false :: true :: T (18 : Fin 27)) cfg₃ rfl rfl
  -- compose: 2 steps + k drain steps = k + 2 total
  have hcomp : wlOrbit (k + 2) ⟨some (155 : Fin 168), v, S⟩ = some c' := by
    have h2 : (flip bind walkPhaseTM.step)^[2]
        (some ⟨some (155 : Fin 168), v, S⟩) = some cfg₃ := by
      have e1 : (flip bind walkPhaseTM.step)^[2]
          (some ⟨some (155 : Fin 168), v, S⟩) =
        (flip bind walkPhaseTM.step)^[1]
          ((flip bind walkPhaseTM.step)^[1]
            (some ⟨some (155 : Fin 168), v, S⟩)) := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_add, Function.comp_apply]
      rw [e1]
      have i1 : (flip bind walkPhaseTM.step)^[1]
          (some ⟨some (155 : Fin 168), v, S⟩) = some cfg₂ := hs1
      rw [i1]
      exact hs2
    have h3 : (flip bind walkPhaseTM.step)^[k] (some cfg₃) = some c' := horbit
    have h4 : (flip bind walkPhaseTM.step)^[k]
        ((flip bind walkPhaseTM.step)^[2]
          (some ⟨some (155 : Fin 168), v, S⟩)) = some c' :=
      Eq.trans (congrArg _ h2) h3
    have h1 : (flip bind walkPhaseTM.step)^[k + 2]
        (some ⟨some (155 : Fin 168), v, S⟩) =
      (flip bind walkPhaseTM.step)^[k]
        ((flip bind walkPhaseTM.step)^[2]
          (some ⟨some (155 : Fin 168), v, S⟩)) := by
      rw [Function.iterate_add, Function.comp_apply]
    exact Eq.trans h1 h4
  refine ⟨k + 2, c', hcomp, hhalt⟩

#print axioms wl_drain_some_gen
#print axioms wl_drain_none_step
#print axioms wl_drain_reaches_halt
#print axioms wl_R_exit_reaches_halt

-- ================= B.2 inc 6d — MAT_SEL(116) δ coverage: A→B edge + GEN-chain entries (Spec 4 survey follow-through) =================
-- The Spec 4 survey pinned the execution order: ... → L-DRIVER(59) none → CONST_DRAIN_A(161) →
-- A-ENTRY(79) → [A per-cell loop] → MAT_SEL(116): bit some → GEN chain (false→GEN_MT_A 164,
-- true→GEN_MF_A 162) → GEN_SKEL(166) → FUSED(61); bit none → B DRIVER(130) = the A→B edge.
-- MAT_SEL had NO landed step facts (grep-verified at survey time); these three generalized facts
-- give it full δ coverage. Mirror of the 6b/6c generalized pattern: update-tower rewrite
-- goal-side only, δ evaluates by rfl. The two stale WalkPhase comments the survey resolved
-- (:623 L-DRIVER none target, :1085 MAT_SEL "halt" claim) were fixed in the same pass.

/-- **MAT_SEL none → B DRIVER(130)** — the A→B edge as a machine fact. From any stack with
    GENFUEL@10 = [], one step at MAT_SEL(116) routes to B DRIVER(130); reg.1 := none, @10 written
    back empty. This is the region-A exit edge that Spec 1 (descent WF) and Spec 3 (A dual-fuel)
    consume. -/
theorem wl_mat_sel_exit_bdriver_gen (v : CCReg) (stk : Fin 27 → List Bool)
    (h10 : stk (10 : Fin 27) = []) :
    walkPhaseTM.step ⟨some (116 : Fin 168), v, stk⟩ =
    some ⟨some (130 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update stk (10 : Fin 27) []⟩ := by
  have hupd : Function.update stk (10 : Fin 27) [] = stk := by
    funext k
    by_cases hk : k = (10 : Fin 27) <;> simp [Function.update, hk, h10]
  rw [← hupd]
  rfl

/-- **MAT_SEL bit=true → GEN_MT_A(164)** — generic-context PT materialization entry. From any
    stack with GENFUEL@10 = true :: rest, one step routes to GEN_MT_A(164); reg.1 := some true,
    @10 := rest (the consumed bit). -/
theorem wl_mat_sel_gen_mt_gen (v : CCReg) (rest : List Bool)
    (stk : Fin 27 → List Bool) (h10 : stk (10 : Fin 27) = true :: rest) :
    walkPhaseTM.step ⟨some (116 : Fin 168), v, stk⟩ =
    some ⟨some (164 : Fin 168), (some true, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update stk (10 : Fin 27) rest⟩ := by
  have hupd : Function.update stk (10 : Fin 27) (true :: rest) = stk := by
    funext k
    by_cases hk : k = (10 : Fin 27) <;> simp [Function.update, hk, h10]
  rw [← hupd]
  rfl

/-- **MAT_SEL bit=false → GEN_MF_A(162)** — generic-context PF materialization entry. From any
    stack with GENFUEL@10 = false :: rest, one step routes to GEN_MF_A(162); reg.1 := some false,
    @10 := rest (the consumed bit). -/
theorem wl_mat_sel_gen_mf_gen (v : CCReg) (rest : List Bool)
    (stk : Fin 27 → List Bool) (h10 : stk (10 : Fin 27) = false :: rest) :
    walkPhaseTM.step ⟨some (116 : Fin 168), v, stk⟩ =
    some ⟨some (162 : Fin 168), (some false, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update stk (10 : Fin 27) rest⟩ := by
  have hupd : Function.update stk (10 : Fin 27) (false :: rest) = stk := by
    funext k
    by_cases hk : k = (10 : Fin 27) <;> simp [Function.update, hk, h10]
  rw [← hupd]
  rfl

#print axioms wl_mat_sel_exit_bdriver_gen
#print axioms wl_mat_sel_gen_mt_gen
#print axioms wl_mat_sel_gen_mf_gen

-- ================= B.2 inc 6e — L→A transition reachability via CONST_DRAIN_A (Spec 4, item 2) =================
-- The Spec 4 survey pinned the leg: L-DRIVER(59) none → CONST_DRAIN_A(161) [pop-discard CONST@16
-- self-loop] → A-ENTRY(79). This increment lands the cluster label's δ coverage + the drain-to-79
-- induction + the composed orbit-level exit: from ANY config at L DRIVER(59) with TMARK@5 = [],
-- some orbit reaches a config at A-ENTRY(79). CONST_DRAIN_A is the ACC_DRAIN idiom verbatim —
-- discard-only twin of the DRAIN loop (no push target; @16 tail written back, value dropped).
-- The unconditional version ("from any L-region config") rides wl_L_fuel_iterate consuming TMARK
-- down to [] — composition shape is wl_L_exit_reaches_161's with the cluster leg extended.

/-- **CONST_DRAIN_A discard step, generalized to arbitrary stacks.** From any stack with
    CONST@16 = b :: rest, one step at label 161 pops b (reg.1 := some b), DROPS it (no push —
    the region-L selection residue must not leak into region A's materialization), writes @16 :=
    rest, self-loops. Mirror of the 6b/6c generalized pattern: update-tower rewrite goal-side only,
    δ evaluates by rfl. -/
theorem wl_const_drain_a_some_gen (v : CCReg) (b : Bool) (rest : List Bool)
    (stk : Fin 27 → List Bool) (h16 : stk (16 : Fin 27) = b :: rest) :
    walkPhaseTM.step ⟨some (161 : Fin 168), v, stk⟩ =
    some ⟨some (161 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update stk (16 : Fin 27) rest⟩ := by
  have hupd : Function.update stk (16 : Fin 27) (b :: rest) = stk := by
    funext k
    by_cases hk : k = (16 : Fin 27) <;> simp [Function.update, hk, h16]
  rw [← hupd]
  rfl

/-- **CONST_DRAIN_A none step, generalized to arbitrary stacks.** From any stack with CONST@16 = [],
    one step at label 161 routes to A-ENTRY(79); reg.1 := none, @16 written back empty. -/
theorem wl_const_drain_a_none_gen (v : CCReg) (stk : Fin 27 → List Bool)
    (h16 : stk (16 : Fin 27) = []) :
    walkPhaseTM.step ⟨some (161 : Fin 168), v, stk⟩ =
    some ⟨some (79 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update stk (16 : Fin 27) []⟩ := by
  have hupd : Function.update stk (16 : Fin 27) [] = stk := by
    funext k
    by_cases hk : k = (16 : Fin 27) <;> simp [Function.update, hk, h16]
  rw [← hupd]
  rfl

/-- **CONST_DRAIN_A drain-to-79 iteration.** From any config at label 161 with CONST@16 = o, some
    orbit reaches a config at A-ENTRY(79). Induction on `o`: nil case is one wl_const_drain_a_none_gen
    step; cons case runs one discard step (wl_const_drain_a_some_gen) and applies the IH at the
    reached config. Orbit composition via iterate_add + comp_apply (generic patterns — safe); NO rw
    on hypotheses whose LHS carries a literal config against the abstract walkPhaseTM.K/Γ target. -/
theorem wl_const_drain_a_reaches_79 : ∀ (o : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (161 : Fin 168) → cfg.stk (16 : Fin 27) = o →
      ∃ (k : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit k cfg = some c' ∧ c'.l = some (79 : Fin 168) := by
  intro o
  induction o with
  | nil =>
    intro cfg h161 hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (161 : Fin 168) := by simpa using h161
    subst hl0
    -- rcases leaves hstk at the unreduced projection form; reduce it once
    have h16' : S (16 : Fin 27) = [] := hstk
    have hstep := wl_const_drain_a_none_gen v S h16'
    refine ⟨1, ⟨some (79 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update S (16 : Fin 27) []⟩, ?_, rfl⟩
    have hpeel : (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (161 : Fin 168), v, S⟩) =
      walkPhaseTM.step ⟨some (161 : Fin 168), v, S⟩ := rfl
    show (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (161 : Fin 168), v, S⟩) = _
    rw [hpeel, hstep]
  | cons b rest ih =>
    intro cfg h161 hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (161 : Fin 168) := by simpa using h161
    subst hl0
    -- rcases leaves hstk at the unreduced projection form; reduce it once
    have h16' : S (16 : Fin 27) = b :: rest := hstk
    have hstep₀ := wl_const_drain_a_some_gen v b rest S h16'
    let cfg₁ : walkPhaseTM.Cfg := ⟨some (161 : Fin 168),
      (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update S (16 : Fin 27) rest⟩
    have hc₁l : cfg₁.l = some (161 : Fin 168) := rfl
    have hc₁stk : cfg₁.stk (16 : Fin 27) = rest := rfl
    obtain ⟨k, c', horbit, hc'l⟩ := ih cfg₁ hc₁l hc₁stk
    -- Orbit composition: k discard steps after the first one. Type-directed Eq.trans/congrArg chain;
    -- iterate_add + comp_apply rws are safe (generic patterns).
    have hcomp : wlOrbit (k + 1) ⟨some (161 : Fin 168), v, S⟩ = some c' := by
      have h2 : (flip bind walkPhaseTM.step)^[1]
          (some ⟨some (161 : Fin 168), v, S⟩) = some cfg₁ := hstep₀
      have h3 : (flip bind walkPhaseTM.step)^[k] (some cfg₁) = some c' := horbit
      have h4 : (flip bind walkPhaseTM.step)^[k]
          ((flip bind walkPhaseTM.step)^[1]
            (some ⟨some (161 : Fin 168), v, S⟩)) = some c' :=
        Eq.trans (congrArg _ h2) h3
      have h1 : (flip bind walkPhaseTM.step)^[k + 1]
          (some ⟨some (161 : Fin 168), v, S⟩) =
        (flip bind walkPhaseTM.step)^[k]
          ((flip bind walkPhaseTM.step)^[1]
            (some ⟨some (161 : Fin 168), v, S⟩)) := by
        rw [Function.iterate_add, Function.comp_apply]
      exact Eq.trans h1 h4
    refine ⟨k + 1, c', hcomp, hc'l⟩

/-- **L→A transition reachability (conditional, existence-only).** From ANY config at L DRIVER(59)
    with TMARK@5 = [], some orbit reaches a config at A-ENTRY(79): one driver-none step →
    CONST_DRAIN_A(161), then the drain-to-79 induction (|CONST@16| discard steps). The unconditional
    version ("from any L-region config") rides wl_L_fuel_iterate consuming TMARK down to [] — the
    composition shape is `wl_L_exit_reaches_161`'s with the cluster leg extended. Existence-only per
    AC-5d: no numeric bound. -/
theorem wl_L_exit_reaches_79 {cfg : walkPhaseTM.Cfg} (h59 : cfg.l = some (59 : Fin 168))
    (h5 : cfg.stk (5 : Fin 27) = []) :
    ∃ N c', wlOrbit N cfg = some c' ∧ c'.l = some (79 : Fin 168) := by
  obtain ⟨c₁, hstep₁, hc₁l⟩ := wl_ldriver_none_step h59 h5
  -- one step: wlOrbit 1 cfg = some c₁
  have hpeel : (flip bind walkPhaseTM.step)^[1] (some cfg) = walkPhaseTM.step cfg := rfl
  have h1 : wlOrbit 1 cfg = some c₁ := by
    show (flip bind walkPhaseTM.step)^[1] (some cfg) = some c₁
    rw [hpeel, hstep₁]
  -- drain induction at the (opaque) successor: the lemma is fully general over stack content
  obtain ⟨j, c₂, horbit₂, hc₂l⟩ :=
    wl_const_drain_a_reaches_79 (c₁.stk (16 : Fin 27)) c₁ hc₁l rfl
  -- compose via wl_orbit_add: 1 + j steps total
  have hcomp : wlOrbit (1 + j) cfg = some c₂ := by
    rw [wl_orbit_add h1]
    exact horbit₂
  exact ⟨1 + j, c₂, hcomp, hc₂l⟩

#print axioms wl_const_drain_a_some_gen
#print axioms wl_const_drain_a_none_gen
#print axioms wl_const_drain_a_reaches_79
#print axioms wl_L_exit_reaches_79

-- ================= B.2 inc 6f — B chain advance-label descent (Spec 1, item 1 first leg) =================
-- The B cell path (surveyed): SKELETON_B(131) → FUSED_B(117) [compute loop 117→118→119→117] →
-- FIN_C(120) → RESTORE_S(121, drain Rs@25) → NEWCTR(122, drain SumC@21 + carry reset) → B1(123) →
-- B2(124) → E6(125) → E7(126) → E8(127, drain lenH@22) → E9(128) → E10(129, drain H@19) →
-- DRIVER_B(130). This increment lands the chain predicate + the ADVANCE-label descent battery
-- (mirror of wl_chain_advance_descent): FIN_C(120), B1(123), B2(124), E6(125), E7(126), E9(128).
-- Drain labels (121/122/127/129) ride the next increment (they need wlDrainSlot extension +
-- drain descent lemmas); the dispatch + WF fix rides after.
-- Machinery check: wlRegionChainMax .B = 10 already covers the reduced cluster, so
-- wlStagesRemaining resolves B labels natively (120→9 … 129→0) — no new measure needed.

/-- cfg sits at a B chain-cycle label (FIN_C..E10 = 120..129; reduced-B cluster). -/
def wlBChainLabel (cfg : walkPhaseTM.Cfg) : Prop :=
  ∃ l : Fin 168, cfg.l = some l ∧ 120 ≤ l.val ∧ l.val ≤ 129

/-- **B chain advance/branch-label descent.** The six B chain labels whose every step advances
    within the chain with a `wlStagesRemaining` drop: FIN_C(120), B1(123), B2(124), E6(125),
    E7(126), E9(128). Each step lands at another B chain label with strictly smaller
    `wlChainMeasure` (first-component drop; wlRegionChainMax .B = 10 already covers the reduced
    cluster). Mirror of wl_chain_advance_descent: FIN_C branches on the register carry-out digit
    (rcases + cases), the five push labels are unconditional constant-push advances proved by rfl
    on arbitrary stacks. No drain self-loops occur here, so no stack massaging is needed — contrast
    the drain labels (RESTORE_S/NEWCTR/E8/E10), deferred. -/
theorem wl_b_chain_advance_descent (l : Fin 168) (v : CCReg) (S : Fin 27 → List Bool)
    (hl : l = (120 : Fin 168) ∨ l = (123 : Fin 168) ∨ l = (124 : Fin 168) ∨ l = (125 : Fin 168) ∨
          l = (126 : Fin 168) ∨ l = (128 : Fin 168)) :
    ∃ cfg' : walkPhaseTM.Cfg,
      walkPhaseTM.step ⟨some l, v, S⟩ = some cfg' ∧
      wlBChainLabel cfg' ∧
      Prod.Lex (· < ·) (· < ·) (wlChainMeasure cfg') (wlChainMeasure ⟨some l, v, S⟩) := by
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl
  · -- 120 FIN_C: branch on the register carry-out digit (5th component).
    rcases v with ⟨r1, r2, r3, r4, D⟩
    cases D
    · -- false: no push, goto RESTORE_S(121)
      refine ⟨⟨some (121 : Fin 168), (r1, r2, r3, r4, false), S⟩, rfl,
        ⟨121, rfl, by decide, by decide⟩, ?_⟩
      simp only [wlChainMeasure, Prod.lex_iff]
      exact Or.inl (by decide)
    · -- true: push true onto SumC@21, goto RESTORE_S(121)
      refine ⟨⟨some (121 : Fin 168), (r1, r2, r3, r4, true),
        Function.update S (21 : Fin 27) (true :: S (21 : Fin 27))⟩, rfl,
        ⟨121, rfl, by decide, by decide⟩, ?_⟩
      simp only [wlChainMeasure, Prod.lex_iff]
      exact Or.inl (by decide)
  · -- 123 B1: cell-and tag [f,t,f] → O@18; goto B2(124). Unconditional constant push.
    refine ⟨⟨some (124 : Fin 168), v,
      Function.update
        (Function.update
          (Function.update S (18 : Fin 27) (false :: S (18 : Fin 27)))
          (18 : Fin 27) (true :: false :: S (18 : Fin 27)))
        (18 : Fin 27) (false :: true :: false :: S (18 : Fin 27))⟩, rfl,
      ⟨124, rfl, by decide, by decide⟩, ?_⟩
    simp only [wlChainMeasure, Prod.lex_iff]
    exact Or.inl (by decide)
  · -- 124 B2: tt literal [t,f,f] → O@18; goto E6(125). Unconditional constant push.
    refine ⟨⟨some (125 : Fin 168), v,
      Function.update
        (Function.update
          (Function.update S (18 : Fin 27) (true :: S (18 : Fin 27)))
          (18 : Fin 27) (false :: true :: S (18 : Fin 27)))
        (18 : Fin 27) (false :: false :: true :: S (18 : Fin 27))⟩, rfl,
      ⟨125, rfl, by decide, by decide⟩, ?_⟩
    simp only [wlChainMeasure, Prod.lex_iff]
    exact Or.inl (by decide)
  · -- 125 E6: not tag [f,f,t] → O@18; goto E7(126). Unconditional constant push.
    refine ⟨⟨some (126 : Fin 168), v,
      Function.update
        (Function.update
          (Function.update S (18 : Fin 27) (false :: S (18 : Fin 27)))
          (18 : Fin 27) (false :: false :: S (18 : Fin 27)))
        (18 : Fin 27) (true :: false :: false :: S (18 : Fin 27))⟩, rfl,
      ⟨126, rfl, by decide, by decide⟩, ?_⟩
    simp only [wlChainMeasure, Prod.lex_iff]
    exact Or.inl (by decide)
  · -- 126 E7: head var tag [f,f,f] → O@18; goto E8(127). Unconditional constant push.
    refine ⟨⟨some (127 : Fin 168), v,
      Function.update
        (Function.update
          (Function.update S (18 : Fin 27) (false :: S (18 : Fin 27)))
          (18 : Fin 27) (false :: false :: S (18 : Fin 27)))
        (18 : Fin 27) (false :: false :: false :: S (18 : Fin 27))⟩, rfl,
      ⟨127, rfl, by decide, by decide⟩, ?_⟩
    simp only [wlChainMeasure, Prod.lex_iff]
    exact Or.inl (by decide)
  · -- 128 E9: lenPref terminator t → O@18; goto E10(129). Unconditional constant push.
    refine ⟨⟨some (129 : Fin 168), v,
      Function.update S (18 : Fin 27) (true :: S (18 : Fin 27))⟩, rfl,
      ⟨129, rfl, by decide, by decide⟩, ?_⟩
    simp only [wlChainMeasure, Prod.lex_iff]
    exact Or.inl (by decide)

#print axioms wlBChainLabel
#print axioms wl_b_chain_advance_descent

-- ================= B.2 inc 6g — B drain-label descent battery (Spec 1, item 1 second leg) =================
-- The four B chain DRAIN labels: RESTORE_S(121, Rs@25→STR@14), NEWCTR(122, SumC@21→Ctr@17 + carry
-- reset), E8(127, lenH@22→O@18 falses), E10(129, H@19→O@18 head digits; exhaustion EXITS to
-- DRIVER_B(130)). Mirror of the L drain battery (wl_restore_s/newctr/e8/e10 descent + ties):
-- raw δ facts already landed for B (wl_b_*_some/none, 5e/5f); shape defs (wlRSStk/wlNCStk/
-- wlE8Stk/wlE10Stk) and eta bridges transfer as-is — same slots in both regions. wlDrainSlot
-- already carries the B entries (:1087-1090), so wlChainMeasure resolves B drain components
-- natively. Exit disjunct for all four: some 130 (uniform shape; only E10_B actually exits).

-- ---------- B drain some-case step-ties ----------

theorem wl_b_restore_s_some_step_tie (v : CCReg) (b : Bool) (rest o : List Bool) (S : Fin 27 → List Bool) :
    (walkPhaseTM.step ⟨some (121 : Fin 168), v, wlRSStk (b :: rest) o S⟩ =
      some ⟨some (121 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlRSStk rest (b :: o) S⟩) ∧
    (wlActiveDrainRemainder ⟨121, by decide⟩ (wlRSStk rest (b :: o) S)
      < wlActiveDrainRemainder ⟨121, by decide⟩ (wlRSStk (b :: rest) o S)) :=
  ⟨wl_b_restore_s_some v b rest o S, by
    simp [wlActiveDrainRemainder, wlDrainSlot, wlDrainSlotAux, wlRSStk]⟩

theorem wl_b_newctr_some_step_tie (v : CCReg) (b : Bool) (rest o : List Bool) (S : Fin 27 → List Bool) :
    (walkPhaseTM.step ⟨some (122 : Fin 168), v, wlNCStk (b :: rest) o S⟩ =
      some ⟨some (122 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlNCStk rest (b :: o) S⟩) ∧
    (wlActiveDrainRemainder ⟨122, by decide⟩ (wlNCStk rest (b :: o) S)
      < wlActiveDrainRemainder ⟨122, by decide⟩ (wlNCStk (b :: rest) o S)) :=
  ⟨wl_b_newctr_some v b rest o S, by
    simp [wlActiveDrainRemainder, wlDrainSlot, wlDrainSlotAux, wlNCStk]⟩

theorem wl_b_e8_some_step_tie (v : CCReg) (b : Bool) (rest o : List Bool) (S : Fin 27 → List Bool) :
    (walkPhaseTM.step ⟨some (127 : Fin 168), v, wlE8Stk (b :: rest) o S⟩ =
      some ⟨some (127 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlE8Stk rest (false :: o) S⟩) ∧
    (wlActiveDrainRemainder ⟨127, by decide⟩ (wlE8Stk rest (false :: o) S)
      < wlActiveDrainRemainder ⟨127, by decide⟩ (wlE8Stk (b :: rest) o S)) :=
  ⟨wl_b_e8_some v b rest o S, by
    simp [wlActiveDrainRemainder, wlDrainSlot, wlDrainSlotAux, wlE8Stk]⟩

theorem wl_b_e10_some_step_tie (v : CCReg) (b : Bool) (rest o : List Bool) (S : Fin 27 → List Bool) :
    (walkPhaseTM.step ⟨some (129 : Fin 168), v, wlE10Stk (b :: rest) o S⟩ =
      some ⟨some (129 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlE10Stk rest (b :: o) S⟩) ∧
    (wlActiveDrainRemainder ⟨129, by decide⟩ (wlE10Stk rest (b :: o) S)
      < wlActiveDrainRemainder ⟨129, by decide⟩ (wlE10Stk (b :: rest) o S)) :=
  ⟨wl_b_e10_some v b rest o S, by
    simp [wlActiveDrainRemainder, wlDrainSlot, wlDrainSlotAux, wlE10Stk]⟩

-- ---------- B drain shaped descents ----------

theorem wl_b_restore_s_descent_shaped (v : CCReg) (src dst : List Bool) (S : Fin 27 → List Bool) :
    ∃ cfg' : walkPhaseTM.Cfg,
      walkPhaseTM.step ⟨some (121 : Fin 168), v, wlRSStk src dst S⟩ = some cfg' ∧
      (cfg'.l = some (130 : Fin 168) ∨
       (wlBChainLabel cfg' ∧
        Prod.Lex (· < ·) (· < ·) (wlChainMeasure cfg')
          (wlChainMeasure ⟨some (121 : Fin 168), v, wlRSStk src dst S⟩))) := by
  cases src with
  | nil =>
    -- source empty → NEWCTR(122), still a B chain label; first-component drop.
    refine ⟨_, wl_b_restore_s_none v dst S, Or.inr ⟨⟨122, rfl, by decide, by decide⟩, ?_⟩⟩
    simp only [wlChainMeasure, Prod.lex_iff]
    exact Or.inl (by decide)
  | cons b rest =>
    have htie := wl_b_restore_s_some_step_tie v b rest dst S
    refine ⟨_, htie.1, Or.inr ⟨⟨121, rfl, by decide, by decide⟩, ?_⟩⟩
    simp only [wlChainMeasure, Prod.lex_iff]
    exact Or.inr ⟨trivial, htie.2⟩

theorem wl_b_newctr_descent_shaped (v : CCReg) (src dst : List Bool) (S : Fin 27 → List Bool) :
    ∃ cfg' : walkPhaseTM.Cfg,
      walkPhaseTM.step ⟨some (122 : Fin 168), v, wlNCStk src dst S⟩ = some cfg' ∧
      (cfg'.l = some (130 : Fin 168) ∨
       (wlBChainLabel cfg' ∧
        Prod.Lex (· < ·) (· < ·) (wlChainMeasure cfg')
          (wlChainMeasure ⟨some (122 : Fin 168), v, wlNCStk src dst S⟩))) := by
  cases src with
  | nil =>
    -- source empty → carry reset + B1(123), still a B chain label; first-component drop.
    refine ⟨_, wl_b_newctr_none v dst S, Or.inr ⟨⟨123, rfl, by decide, by decide⟩, ?_⟩⟩
    simp only [wlChainMeasure, Prod.lex_iff]
    exact Or.inl (by decide)
  | cons b rest =>
    have htie := wl_b_newctr_some_step_tie v b rest dst S
    refine ⟨_, htie.1, Or.inr ⟨⟨122, rfl, by decide, by decide⟩, ?_⟩⟩
    simp only [wlChainMeasure, Prod.lex_iff]
    exact Or.inr ⟨trivial, htie.2⟩

theorem wl_b_e8_descent_shaped (v : CCReg) (src dst : List Bool) (S : Fin 27 → List Bool) :
    ∃ cfg' : walkPhaseTM.Cfg,
      walkPhaseTM.step ⟨some (127 : Fin 168), v, wlE8Stk src dst S⟩ = some cfg' ∧
      (cfg'.l = some (130 : Fin 168) ∨
       (wlBChainLabel cfg' ∧
        Prod.Lex (· < ·) (· < ·) (wlChainMeasure cfg')
          (wlChainMeasure ⟨some (127 : Fin 168), v, wlE8Stk src dst S⟩))) := by
  cases src with
  | nil =>
    -- source empty → E9(128), still a B chain label; first-component drop.
    refine ⟨_, wl_b_e8_none v dst S, Or.inr ⟨⟨128, rfl, by decide, by decide⟩, ?_⟩⟩
    simp only [wlChainMeasure, Prod.lex_iff]
    exact Or.inl (by decide)
  | cons b rest =>
    have htie := wl_b_e8_some_step_tie v b rest dst S
    refine ⟨_, htie.1, Or.inr ⟨⟨127, rfl, by decide, by decide⟩, ?_⟩⟩
    simp only [wlChainMeasure, Prod.lex_iff]
    exact Or.inr ⟨trivial, htie.2⟩

theorem wl_b_e10_descent_shaped (v : CCReg) (src dst : List Bool) (S : Fin 27 → List Bool) :
    ∃ cfg' : walkPhaseTM.Cfg,
      walkPhaseTM.step ⟨some (129 : Fin 168), v, wlE10Stk src dst S⟩ = some cfg' ∧
      (cfg'.l = some (130 : Fin 168) ∨
       (wlBChainLabel cfg' ∧
        Prod.Lex (· < ·) (· < ·) (wlChainMeasure cfg')
          (wlChainMeasure ⟨some (129 : Fin 168), v, wlE10Stk src dst S⟩))) := by
  cases src with
  | nil =>
    -- source empty → EXITS the chain to DRIVER_B(130). Mode transition, no lex descent.
    refine ⟨_, wl_b_e10_none v dst S, Or.inl rfl⟩
  | cons b rest =>
    have htie := wl_b_e10_some_step_tie v b rest dst S
    refine ⟨_, htie.1, Or.inr ⟨⟨129, rfl, by decide, by decide⟩, ?_⟩⟩
    simp only [wlChainMeasure, Prod.lex_iff]
    exact Or.inr ⟨trivial, htie.2⟩

-- ---------- B drain arbitrary-stack wrappers (eta bridges transfer as-is) ----------

theorem wl_b_restore_s_descent (v : CCReg) (S : Fin 27 → List Bool) :
    ∃ cfg' : walkPhaseTM.Cfg,
      walkPhaseTM.step ⟨some (121 : Fin 168), v, S⟩ = some cfg' ∧
      (cfg'.l = some (130 : Fin 168) ∨
       (wlBChainLabel cfg' ∧
        Prod.Lex (· < ·) (· < ·) (wlChainMeasure cfg')
          (wlChainMeasure ⟨some (121 : Fin 168), v, S⟩))) := by
  have hshaped := wl_b_restore_s_descent_shaped v (S 25) (S 14) S
  have heta : wlRSStk (S 25) (S 14) S = S := wlRSStk_eta S
  obtain ⟨cfg', hstep, hdesc⟩ := hshaped
  refine ⟨cfg', ?_, ?_⟩
  · rw [heta] at hstep; exact hstep
  · rw [heta] at hdesc; exact hdesc

theorem wl_b_newctr_descent (v : CCReg) (S : Fin 27 → List Bool) :
    ∃ cfg' : walkPhaseTM.Cfg,
      walkPhaseTM.step ⟨some (122 : Fin 168), v, S⟩ = some cfg' ∧
      (cfg'.l = some (130 : Fin 168) ∨
       (wlBChainLabel cfg' ∧
        Prod.Lex (· < ·) (· < ·) (wlChainMeasure cfg')
          (wlChainMeasure ⟨some (122 : Fin 168), v, S⟩))) := by
  have hshaped := wl_b_newctr_descent_shaped v (S 21) (S 17) S
  have heta : wlNCStk (S 21) (S 17) S = S := wlNCStk_eta S
  obtain ⟨cfg', hstep, hdesc⟩ := hshaped
  refine ⟨cfg', ?_, ?_⟩
  · rw [heta] at hstep; exact hstep
  · rw [heta] at hdesc; exact hdesc

theorem wl_b_e8_descent (v : CCReg) (S : Fin 27 → List Bool) :
    ∃ cfg' : walkPhaseTM.Cfg,
      walkPhaseTM.step ⟨some (127 : Fin 168), v, S⟩ = some cfg' ∧
      (cfg'.l = some (130 : Fin 168) ∨
       (wlBChainLabel cfg' ∧
        Prod.Lex (· < ·) (· < ·) (wlChainMeasure cfg')
          (wlChainMeasure ⟨some (127 : Fin 168), v, S⟩))) := by
  have hshaped := wl_b_e8_descent_shaped v (S 22) (S 18) S
  have heta : wlE8Stk (S 22) (S 18) S = S := wlE8Stk_eta S
  obtain ⟨cfg', hstep, hdesc⟩ := hshaped
  refine ⟨cfg', ?_, ?_⟩
  · rw [heta] at hstep; exact hstep
  · rw [heta] at hdesc; exact hdesc

theorem wl_b_e10_descent (v : CCReg) (S : Fin 27 → List Bool) :
    ∃ cfg' : walkPhaseTM.Cfg,
      walkPhaseTM.step ⟨some (129 : Fin 168), v, S⟩ = some cfg' ∧
      (cfg'.l = some (130 : Fin 168) ∨
       (wlBChainLabel cfg' ∧
        Prod.Lex (· < ·) (· < ·) (wlChainMeasure cfg')
          (wlChainMeasure ⟨some (129 : Fin 168), v, S⟩))) := by
  have hshaped := wl_b_e10_descent_shaped v (S 19) (S 18) S
  have heta : wlE10Stk (S 19) (S 18) S = S := wlE10Stk_eta S
  obtain ⟨cfg', hstep, hdesc⟩ := hshaped
  refine ⟨cfg', ?_, ?_⟩
  · rw [heta] at hstep; exact hstep
  · rw [heta] at hdesc; exact hdesc

#print axioms wl_b_restore_s_some_step_tie
#print axioms wl_b_newctr_some_step_tie
#print axioms wl_b_e8_some_step_tie
#print axioms wl_b_e10_some_step_tie
#print axioms wl_b_restore_s_descent_shaped
#print axioms wl_b_newctr_descent_shaped
#print axioms wl_b_e8_descent_shaped
#print axioms wl_b_e10_descent_shaped
#print axioms wl_b_restore_s_descent
#print axioms wl_b_newctr_descent
#print axioms wl_b_e8_descent
#print axioms wl_b_e10_descent

-- ================= B.2 inc 6h — B chain dispatch + WF fix (Spec 1, item 1 third leg) =================
-- Mirror of the L pair (wl_chain_step_descent + wl_chain_reaches_driver): dispatch over the ten
-- B chain labels (120..129) routing advance cases to wl_b_chain_advance_descent (inc 6f) and
-- drain cases to the inc 6g arbitrary wrappers; then WellFounded.fix assembly over the lex order
-- on wlChainMeasure — every B chain config reaches DRIVER_B(130) in finitely many orbit steps.
-- Exit bridge: wl_reaches_of_exit (label-generalized, landed inc 4p-C) fires at some 130.

set_option maxRecDepth 40000 in
/-- Exhaustive case split over the ten B chain labels (FIN_C..E10). Kernel decide + maxRecDepth
bump — sanctioned pattern (mirrors wl_chain_label_cases_all). -/
theorem wl_b_chain_label_cases_all : ∀ (l : Fin 168), 120 ≤ l.val → l.val ≤ 129 →
    l = (120 : Fin 168) ∨ l = 121 ∨ l = 122 ∨ l = 123 ∨ l = 124 ∨ l = 125 ∨
    l = 126 ∨ l = 127 ∨ l = 128 ∨ l = 129 := by
  decide

/-- **B chain step-descent dispatch.** Every B chain config (wlBChainLabel: 120..129) either steps
    into DRIVER_B(130) or steps into another B chain config with strictly smaller wlChainMeasure.
    Advance labels (120/123/124/125/126/128) route to inc 6f; drain labels (121/122/127/129) route
    to the inc 6g arbitrary wrappers. Mirror of wl_chain_step_descent. -/
theorem wl_b_chain_step_descent (cfg : walkPhaseTM.Cfg) (hchain : wlBChainLabel cfg) :
    ∃ cfg' : walkPhaseTM.Cfg,
      walkPhaseTM.step cfg = some cfg' ∧
      (cfg'.l = some (130 : Fin 168) ∨
       (wlBChainLabel cfg' ∧ Prod.Lex (· < ·) (· < ·) (wlChainMeasure cfg') (wlChainMeasure cfg))) := by
  rcases cfg with ⟨l0, v, S⟩
  obtain ⟨l, hl, hlo, hhi⟩ := hchain
  have hl' : l0 = some l := by simpa using hl
  subst hl'
  have hcases := wl_b_chain_label_cases_all l hlo hhi
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- 120 FIN_C (advance)
    obtain ⟨cfg', hstep, hc, hlex⟩ := wl_b_chain_advance_descent (120 : Fin 168) v S (by decide)
    exact ⟨cfg', hstep, Or.inr ⟨hc, hlex⟩⟩
  · -- 121 RESTORE_S (drain)
    exact wl_b_restore_s_descent v S
  · -- 122 NEWCTR (drain)
    exact wl_b_newctr_descent v S
  · -- 123 B1 (advance)
    obtain ⟨cfg', hstep, hc, hlex⟩ := wl_b_chain_advance_descent (123 : Fin 168) v S (by decide)
    exact ⟨cfg', hstep, Or.inr ⟨hc, hlex⟩⟩
  · -- 124 B2 (advance)
    obtain ⟨cfg', hstep, hc, hlex⟩ := wl_b_chain_advance_descent (124 : Fin 168) v S (by decide)
    exact ⟨cfg', hstep, Or.inr ⟨hc, hlex⟩⟩
  · -- 125 E6 (advance)
    obtain ⟨cfg', hstep, hc, hlex⟩ := wl_b_chain_advance_descent (125 : Fin 168) v S (by decide)
    exact ⟨cfg', hstep, Or.inr ⟨hc, hlex⟩⟩
  · -- 126 E7 (advance)
    obtain ⟨cfg', hstep, hc, hlex⟩ := wl_b_chain_advance_descent (126 : Fin 168) v S (by decide)
    exact ⟨cfg', hstep, Or.inr ⟨hc, hlex⟩⟩
  · -- 127 E8 (drain)
    exact wl_b_e8_descent v S
  · -- 128 E9 (advance)
    obtain ⟨cfg', hstep, hc, hlex⟩ := wl_b_chain_advance_descent (128 : Fin 168) v S (by decide)
    exact ⟨cfg', hstep, Or.inr ⟨hc, hlex⟩⟩
  · -- 129 E10 (drain; none-case exits to DRIVER_B 130)
    exact wl_b_e10_descent v S

/-- **B chain reachability (WF assembly).** Every B chain config reaches DRIVER_B(130) in finitely
    many orbit steps. WellFounded.fix over the lex order on wlChainMeasure: each step either exits
    to 130 (one-step bridge) or descends and stays in the chain (IH re-applies). Mirror of
    wl_chain_reaches_driver — the B region's E-chain leg of item 1. -/
theorem wl_b_chain_reaches_driver : ∀ (cfg : walkPhaseTM.Cfg), wlBChainLabel cfg →
    wlReachesLabel (130 : Fin 168) cfg := by
  intro cfg
  have hwf : WellFounded (fun c1 c2 : walkPhaseTM.Cfg =>
      Prod.Lex (· < ·) (· < ·) (wlChainMeasure c1) (wlChainMeasure c2)) := by infer_instance
  exact hwf.fix (C := fun cfg => wlBChainLabel cfg → wlReachesLabel (130 : Fin 168) cfg)
    (fun cfg ih hchain => by
      obtain ⟨cfg', hstep, hdesc⟩ := wl_b_chain_step_descent cfg hchain
      cases hdesc with
      | inl hexit => exact wl_reaches_of_exit hstep hexit
      | inr hdesc' =>
        obtain ⟨hchain', hlex⟩ := hdesc'
        exact wl_reaches_of_step hstep (ih cfg' hlex hchain'))
    cfg

#print axioms wl_b_chain_label_cases_all
#print axioms wl_b_chain_step_descent
#print axioms wl_b_chain_reaches_driver

-- Note: no wlDrainSlot extension was needed — the unified map already carries the B entries
-- (:1087-1090), and the L shape defs (wlRSStk/wlNCStk/wlE8Stk/wlE10Stk) + eta bridges transfer
-- as-is because both regions drain the same slots (Rs@25→STR@14, SumC@21→Ctr@17, lenH@22→O@18,
-- H@19→O@18). The B exit disjunct is some 130 (DRIVER_B); only E10_B actually fires it.

open Turing StateTransition TM2 Stmt

-- ================= inc 6i probe — B compute leg: wlDepletionB + nested WF (Spec 1, item 1 fourth leg) =================
-- The §5.1 compute-loop argument for region B, mirror of inc 4p-C over the reduced pop set.
-- FUSED_B(117) pops Ctr@17 → d? and STR@14 → s? (two operands — region B has no CONST); each
-- visit either exits to FIN_C(120) (all-none) or routes RETAIN_B(118) → COMPUTE_B(119) → back to
-- FUSED_B(117) with strictly smaller |STR@14| + |Ctr@17|.
--
-- PHANTOM-OPERAND CAVEAT (the one structural difference vs L): allNone reads THREE register
-- positions (s.1, s.2.1, s.2.2.1 — WalkPhase.lean:36), but region B pops only two stacks into
-- reg.A/reg.C; reg.B is never written in B (δ audit: 5f battery comment). With reg.B ≠ none and
-- both operand stacks empty, FUSED_B routes to RETAIN_B with NO depletion drop — a genuine
-- divergence pattern. The region invariant says reg.B ≡ none in B (nothing writes it before 117;
-- L's compute exit overwrites all three positions with none), so the compute-leg lemmas carry an
-- explicit `var.2.1 = none` precondition; closing it at region entry is global-assembly work
-- (item 6/7, §7 honest gating — mirrors the A-fork option (iii) discipline).
--
-- Battery transfer note: δ erases reg.A/reg.C at label 117 (the pop continuations overwrite both
-- positions before allNone branches), so the concrete-register battery facts (wl_bfused_allnone,
-- wl_bfused_str_only) apply to arbitrary-register goals by defeq — no inline re-derivation needed.

/-- **B compute-loop depletion witness**: |STR@14| + |Ctr@17| — two operands (region B has no
CONST; FUSED_B pops Ctr@17 and STR@14 each visit). Mirror of wlDepletionL over the reduced pop set. -/
def wlDepletionB (S : Fin 27 → List Bool) : ℕ :=
  (S (14 : Fin 27)).length + (S (17 : Fin 27)).length

/-- Depletion is 0 on empty working stacks (base of the nested well-founded argument). -/
theorem wlDepletionB_empty : wlDepletionB (fun _ => []) = 0 := rfl

/-- Shaped depletion: wlBFusedStk a b S depletes to b.length + a.length (@14 := b, @17 := a). -/
theorem wlDepletionB_fusedStk (a b : List Bool) (S : Fin 27 → List Bool) :
    wlDepletionB (wlBFusedStk a b S) = b.length + a.length := by
  simp [wlDepletionB, wlBFusedStk]

-- ---------- μ-routing ties (RETAIN_B → COMPUTE_B → FUSED_B; depletion- and reg.B-invariant) ----------

/-- **RETAIN_B routing tie** (118 → 119): every RETAIN_B step lands at COMPUTE_B with wlDepletionB
invariant (pushes touch H@19/lenH@22/Rs@25 — no operands) and reg.B preserved (no register writes).
μ-neutral pair member, mirror of wl_retain_routes_compute. -/
theorem wl_b_retain_routes_compute (v : CCReg) (S : Fin 27 → List Bool) :
    ∃ (reg' : CCReg) (stk' : Fin 27 → List Bool),
      walkPhaseTM.step ⟨some (118 : Fin 168), v, S⟩ = some ⟨some (119 : Fin 168), reg', stk'⟩ ∧
      wlDepletionB stk' = wlDepletionB S ∧
      reg'.2.1 = v.2.1 := by
  rcases v with ⟨oa, ob, oc, cS, cC⟩
  rcases oa with _ | x <;> rcases oc with _ | z
  · -- A=none, C=none: pushes @19 ← false, @22 ← false; no Rs push
    refine ⟨(none, ob, none, cS, cC),
      Function.update (Function.update S (19 : Fin 27) (false :: S (19 : Fin 27)))
        (22 : Fin 27) (false :: S (22 : Fin 27)), ?_, ?_, rfl⟩
    · rfl
    · simp [wlDepletionB, Function.update]
  · -- A=none, C=some z: + Rs@25 ← z push
    refine ⟨(none, ob, some z, cS, cC),
      Function.update (Function.update (Function.update S (19 : Fin 27) (false :: S (19 : Fin 27)))
          (22 : Fin 27) (false :: S (22 : Fin 27)))
        (25 : Fin 27) (z :: S (25 : Fin 27)), ?_, ?_, rfl⟩
    · rfl
    · simp [wlDepletionB, Function.update]
  · -- A=some x, C=none: H ← x
    refine ⟨(some x, ob, none, cS, cC),
      Function.update (Function.update S (19 : Fin 27) (x :: S (19 : Fin 27)))
        (22 : Fin 27) (false :: S (22 : Fin 27)), ?_, ?_, rfl⟩
    · rfl
    · simp [wlDepletionB, Function.update]
  · -- A=some x, C=some z: H ← x, Rs@25 ← z
    refine ⟨(some x, ob, some z, cS, cC),
      Function.update (Function.update (Function.update S (19 : Fin 27) (x :: S (19 : Fin 27)))
          (22 : Fin 27) (false :: S (22 : Fin 27)))
        (25 : Fin 27) (z :: S (25 : Fin 27)), ?_, ?_, rfl⟩
    · rfl
    · simp [wlDepletionB, Function.update]

/-- **COMPUTE_B routing tie** (119 → 117): every COMPUTE_B step self-loops to FUSED_B with
wlDepletionB invariant (push touches SumC@21 — no operand) and reg.B preserved (load writes c4/c5
only). No register branch in δ, so the step equation is a single rfl on symbolic v. Mirror of
wl_compute_routes_fused. -/
theorem wl_b_compute_routes_fused (v : CCReg) (S : Fin 27 → List Bool) :
    ∃ (reg' : CCReg) (stk' : Fin 27 → List Bool),
      walkPhaseTM.step ⟨some (119 : Fin 168), v, S⟩ = some ⟨some (117 : Fin 168), reg', stk'⟩ ∧
      wlDepletionB stk' = wlDepletionB S ∧
      reg'.2.1 = v.2.1 := by
  refine ⟨(v.1, v.2.1, v.2.2.1, false, faCarryO v.1 v.2.2.1 v.2.2.2.2),
    Function.update S (21 : Fin 27) (faSumO v.1 v.2.2.1 v.2.2.2.2 :: S (21 : Fin 27)), ?_, ?_, rfl⟩
  · rfl
  · simp [wlDepletionB, Function.update]

-- ---------- FUSED_B step-case lemma (four-pattern coverage over the two-operand pop set) ----------

/-- **FUSED_B step-case lemma (label 117, four-pattern coverage, reg.B = none precondition).** From
ANY FUSED_B config with reg.B = none — arbitrary stacks via mirror-shape rewrite + emptiness
case-split: both operands empty → exit to FIN_C(120); otherwise RETAIN_B(118) with strict
wlDepletionB drop and reg.B preserved. Mirror of wl_fused_step_cases over the reduced pop set;
the hb precondition discharges the phantom-operand caveat (allNone reads reg.B, which region B
never writes). Case order follows rcases: (nil,nil), (nil,cons), (cons,nil), (cons,cons). -/
theorem wl_b_fused_step_cases (v : CCReg) (S : Fin 27 → List Bool) (hb : v.2.1 = none) :
    ∃ (l' : Fin 168) (reg' : CCReg) (stk' : Fin 27 → List Bool),
      walkPhaseTM.step ⟨some (117 : Fin 168), v, S⟩ = some ⟨some l', reg', stk'⟩ ∧
      (l' = (120 : Fin 168) ∨
       (l' = (118 : Fin 168) ∧ reg'.2.1 = v.2.1 ∧ wlDepletionB stk' < wlDepletionB S)) := by
  rcases v with ⟨oa, ob, oc, cS, cC⟩
  simp at hb       -- hb : ob = none (projection reduces)
  subst hb         -- ob eliminated; δ can now reduce allNone
  have hshape : S = wlBFusedStk (S (17 : Fin 27)) (S (14 : Fin 27)) S := by
    funext k
    by_cases h17 : k = (17 : Fin 27)
    · subst h17; simp [wlBFusedStk]
    · by_cases h14 : k = (14 : Fin 27)
      · subst h14; simp [wlBFusedStk, h17]
      · simp [wlBFusedStk, h17, h14]
  rw [hshape]
  generalize ha17 : S (17 : Fin 27) = A17
  generalize ha14 : S (14 : Fin 27) = A14
  rcases A17 with _ | ⟨x, a⟩ <;> rcases A14 with _ | ⟨z, c⟩
  · -- (nil, nil): all-none (reg.B = none via hb) → FIN_C(120). δ erases reg.A/reg.C on empty pops,
    -- so the concrete-register battery fact applies by defeq.
    refine ⟨(120 : Fin 168), (none, none, none, cS, cC), wlBFusedStk [] [] S, ?_, Or.inl rfl⟩
    exact wl_bfused_allnone cS cC S
  · -- (nil, z::c): STR only → RETAIN_B(118), strict drop. Battery str_only is concrete-register;
    -- δ erases reg.A/reg.C so it applies by defeq to the arbitrary oa/oc goal.
    refine ⟨(118 : Fin 168), (none, none, some z, cS, cC), wlBFusedStk [] c S, ?_,
      Or.inr ⟨rfl, rfl, ?_⟩⟩
    · exact wl_bfused_str_only cS cC z c S
    · simp [wlDepletionB_fusedStk]
  · -- (x::a, nil): Ctr only → RETAIN_B(118), strict drop (battery fact, arbitrary registers)
    refine ⟨(118 : Fin 168), (some x, none, none, cS, cC), wlBFusedStk a [] S, ?_,
      Or.inr ⟨rfl, rfl, ?_⟩⟩
    · exact wl_bfused_ctr_only (oa, none, oc, cS, cC) x a S
    · simp [wlDepletionB_fusedStk]
  · -- (x::a, z::c): both nonempty → RETAIN_B(118), strict drop (battery fact, arbitrary registers)
    refine ⟨(118 : Fin 168), (some x, none, some z, cS, cC), wlBFusedStk a c S, ?_,
      Or.inr ⟨rfl, rfl, ?_⟩⟩
    · exact wl_bfused_ctr_str (oa, none, oc, cS, cC) x z a c S
    · simp [wlDepletionB_fusedStk]; omega

-- ---------- nested depletion WF assembly ----------

/-- **FUSED_B nested-depletion WF** — the §5.1 argument for region B. Every FUSED_B config with
reg.B = none reaches FIN_C(120). Strong induction on a bound above wlDepletionB: each FUSED step
either exits (one-step bridge) or drops the measure and routes back through the μ-neutral
RETAIN_B→COMPUTE_B pair to a FUSED config with strictly smaller depletion and reg.B still none —
the IH re-applies at the bound tied to the original stack. Mirror of wl_fused_reaches_fin with the
reg.B precondition threaded through the routing ties' preservation conjuncts. -/
theorem wl_b_fused_reaches_fin {cfg : walkPhaseTM.Cfg}
    (h41 : cfg.l = some (117 : Fin 168)) (hb : cfg.var.2.1 = none) :
    wlReachesLabel (120 : Fin 168) cfg := by
  have key : ∀ (d : ℕ), ∀ (cfg' : walkPhaseTM.Cfg), cfg'.l = some (117 : Fin 168) →
      cfg'.var.2.1 = none → wlDepletionB cfg'.stk < d → wlReachesLabel (120 : Fin 168) cfg' := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro cfg' h41' hb' hdep'
      rcases cfg' with ⟨l0, v, S⟩
      have hl0 : l0 = some (117 : Fin 168) := by simpa using h41'
      subst hl0
      obtain ⟨l', reg', stk', hstep, hdesc⟩ := wl_b_fused_step_cases v S hb'
      cases hdesc with
      | inl hexit =>
        subst hexit
        exact wl_reaches_of_exit hstep rfl
      | inr hcont =>
        obtain ⟨h42', hbpres, hdec⟩ := hcont
        subst h42'
        obtain ⟨reg₂, stk₂, hr1, hdep1, hb2'⟩ := wl_b_retain_routes_compute reg' stk'
        obtain ⟨reg₃, stk₃, hr2, hdep2, hb3'⟩ := wl_b_compute_routes_fused reg₂ stk₂
        have hlt : wlDepletionB stk₃ < wlDepletionB S := by rw [hdep2, hdep1]; exact hdec
        have hbnone : reg₃.2.1 = none := by rw [hb3', hb2', hbpres, hb']
        have hreach : wlReachesLabel (120 : Fin 168) ⟨some (117 : Fin 168), reg₃, stk₃⟩ :=
          ih (wlDepletionB S) hdep' ⟨some (117 : Fin 168), reg₃, stk₃⟩ rfl hbnone hlt
        exact wl_reaches_of_step hstep
          (wl_reaches_of_step hr1 (wl_reaches_of_step hr2 hreach))
  exact key (wlDepletionB cfg.stk + 1) cfg h41 hb (Nat.lt_succ_self _)

-- ---------- compute-phase headline ----------

/-- Compute-phase label membership for region B (FUSED_B 117 / RETAIN_B 118 / COMPUTE_B 119) —
rides wlDepletionB rather than the chain lex order. Mirror of wlComputeLabel. -/
def wlBComputeLabel (cfg : walkPhaseTM.Cfg) : Prop :=
  ∃ l : Fin 168, cfg.l = some l ∧ (l.val = 117 ∨ l.val = 118 ∨ l.val = 119)

/-- **B compute-phase headline.** Every B compute-phase config with reg.B = none reaches FIN_C(120).
RETAIN_B/COMPUTE_B entry routes first (defeq-bridged application of the μ-routing ties), then the
FUSED_B nested-depletion assembly applies. REACHABILITY only — not a termination claim, not a
step-count bound; the reg.B = none precondition is the phantom-operand gate (see inc 6i header). -/
theorem wl_b_compute_reaches_fin {cfg : walkPhaseTM.Cfg} (hcomp : wlBComputeLabel cfg)
    (hb : cfg.var.2.1 = none) : wlReachesLabel (120 : Fin 168) cfg := by
  obtain ⟨l, hl, hrng⟩ := hcomp
  have hcases : l = (117 : Fin 168) ∨ l = (118 : Fin 168) ∨ l = (119 : Fin 168) := by
    rcases hrng with h | h | h
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))
  rcases hcases with rfl | rfl | rfl
  · -- FUSED_B(117)
    exact wl_b_fused_reaches_fin hl hb
  · -- RETAIN_B(118): route ×2 then FUSED assembly
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (118 : Fin 168) := by simpa using hl
    subst hl0
    obtain ⟨reg₂, stk₂, hr1, _, hbp1⟩ := wl_b_retain_routes_compute v S
    obtain ⟨reg₃, stk₃, hr2, _, hbp2⟩ := wl_b_compute_routes_fused reg₂ stk₂
    have hbnone : reg₃.2.1 = none := by rw [hbp2, hbp1, hb]
    exact wl_reaches_of_step hr1
      (wl_reaches_of_step hr2
        (wl_b_fused_reaches_fin (cfg := ⟨some (117 : Fin 168), reg₃, stk₃⟩) rfl hbnone))
  · -- COMPUTE_B(119): route ×1 then FUSED assembly
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (119 : Fin 168) := by simpa using hl
    subst hl0
    obtain ⟨reg₃, stk₃, hr2, _, hbp2⟩ := wl_b_compute_routes_fused v S
    have hbnone : reg₃.2.1 = none := by rw [hbp2, hb]
    exact wl_reaches_of_step hr2
      (wl_b_fused_reaches_fin (cfg := ⟨some (117 : Fin 168), reg₃, stk₃⟩) rfl hbnone)

#print axioms wlDepletionB_empty
#print axioms wlDepletionB_fusedStk
#print axioms wl_b_retain_routes_compute
#print axioms wl_b_compute_routes_fused
#print axioms wl_b_fused_step_cases
#print axioms wl_b_fused_reaches_fin
#print axioms wl_b_compute_reaches_fin

-- ================= inc 6j probe — B cell-path reachability: wl_b_cell_reaches_driver (Spec 1, item 1 CLOSE) =================
-- **What this increment lands.** The B-region narrative closes at the config level — mirror of
-- inc 4u's L pair:
--   * `wlBCellPathLabel` — the B cell-path label predicate: compute phase (117–119) ∨ chain cycle
--     (120–129) ∨ SKELETON_B(131), exactly the labels surveyed in inc 6f.
--   * `wl_b_fin_reaches_driver` — FIN_C(120) → DRIVER_B(130) bridge: extract the intermediate
--     config at step N (wl_orbit_label_eq_some), apply the chain WF leg, glue through wl_orbit_add
--     (the second-phase composition shape of wl_cell_exit_reaches_161).
--   * `wl_b_cell_reaches_driver` — every B cell config with reg.B = none reaches DRIVER_B(130):
--     compute phase → inc 6i leg + bridge; chain cycle → inc 6h WF direct; SKELETON_B(131) →
--     wl_skel_b_step (registers untouched — the successor carries the same v, so reg.B = none
--     transfers by defeq) then the compute leg.
--
-- **Why this is assembly, not new machinery.** The descent tree was already standing: inc 6f's
-- advance battery + inc 6g's drain battery + inc 6h's WF fix (chain leg), inc 6i's wlDepletionB
-- nested WF (compute leg), and the orbit-additivity glue. This increment connects them at the
-- wlBCellPathLabel level and closes Spec 1 item 1.
--
-- **Evidence gates respected (U-7 / §7).** Existence-only: "some orbit reaches DRIVER_B(130)" —
-- no numeric step bound, no termination claim. The reg.B = none precondition is the phantom-operand
-- gate (inc 6i); closing it at region entry is global-assembly work (items 6/7). Fuel-slot (BRUN@7)
-- invariance along the cell path is item 4's battery, not claimed here.

/-- **B cell-path label predicate** (mirror of `wlCellPathLabel`, L/inc 4u): compute phase
    (FUSED_B/RETAIN_B/COMPUTE_B = 117–119) ∨ chain cycle (FIN_C..E10 = 120–129) ∨ SKELETON_B(131) —
    exactly the B-region cell labels surveyed in inc 6f. Fuel-slot (BRUN@7) invariance along this
    path is Spec 1 item 4's battery, not claimed here. -/
def wlBCellPathLabel (cfg : walkPhaseTM.Cfg) : Prop :=
  wlBComputeLabel cfg ∨ wlBChainLabel cfg ∨ cfg.l = some (131 : Fin 168)

/-- **FIN_C → DRIVER_B bridge**: any config that reaches FIN_C(120) also reaches DRIVER_B(130).
    120 is a B chain label, so the inc 6h chain WF leg goes straight to 130 from the intermediate
    config. Composition: extract the intermediate config at step N (`wl_orbit_label_eq_some`),
    apply `wl_b_chain_reaches_driver`, glue through `wl_orbit_add`. Mirror of the second phase of
    `wl_cell_exit_reaches_161` (L, inc 4u). -/
theorem wl_b_fin_reaches_driver {cfg : walkPhaseTM.Cfg}
    (hfin : wlReachesLabel (120 : Fin 168) cfg) : wlReachesLabel (130 : Fin 168) cfg := by
  obtain ⟨N, hN⟩ := hfin
  obtain ⟨cN, horbitN, hcNl⟩ := wl_orbit_label_eq_some hN
  have hchainN : wlBChainLabel cN := ⟨(120 : Fin 168), hcNl, by decide⟩
  obtain ⟨M, hM⟩ := wl_b_chain_reaches_driver cN hchainN
  refine ⟨N + M, ?_⟩
  show (wlOrbit (N + M) cfg).bind (fun x => x.l) = some (130 : Fin 168)
  rw [wl_orbit_add horbitN]
  exact hM

/-- **B cell-path reachability (closes Spec 1 item 1).** Every B cell config with reg.B = none
    reaches DRIVER_B(130). Case analysis over `wlBCellPathLabel`, mirror of `wl_cell_reaches_driver`
    (L, inc 4u): the compute phase (117–119) rides the inc 6i compute leg to FIN_C(120), then the
    FIN_C→DRIVER bridge; the chain cycle (120–129) rides the inc 6h chain WF directly; SKELETON_B(131)
    steps into FUSED_B(117) with registers untouched (`wl_skel_b_step`, inc 5a — successor carries
    the same `v`, so reg.B = none transfers by defeq) and rides the compute leg. The reg.B = none
    precondition is the phantom-operand gate (inc 6i); closing it at region entry is global-assembly
    work (items 6/7). REACHABILITY only — no numeric step bound (AC-5d). -/
theorem wl_b_cell_reaches_driver {cfg : walkPhaseTM.Cfg}
    (hcell : wlBCellPathLabel cfg) (hb : cfg.var.2.1 = none) :
    wlReachesLabel (130 : Fin 168) cfg := by
  rcases hcell with hcomp | hchain | h131
  · -- compute phase (117–119): inc 6i leg to FIN_C(120), then chain bridge
    exact wl_b_fin_reaches_driver (wl_b_compute_reaches_fin hcomp hb)
  · -- chain cycle (120–129): inc 6h WF straight to DRIVER_B(130)
    exact wl_b_chain_reaches_driver cfg hchain
  · -- SKELETON_B(131): step into FUSED_B(117), registers untouched, then compute leg
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (131 : Fin 168) := by simpa using h131
    subst hl0
    have hbv : v.2.1 = none := hb
    have hstep := wl_skel_b_step v S
    exact wl_reaches_of_step hstep
      (wl_b_fin_reaches_driver
        (wl_b_compute_reaches_fin
          (cfg := ⟨some (117 : Fin 168), v,
            Function.update S (18 : Fin 27) (false :: true :: false :: S (18 : Fin 27))⟩)
          ⟨(117 : Fin 168), rfl, Or.inl rfl⟩ hbv))

#print axioms wlBCellPathLabel
#print axioms wl_b_fin_reaches_driver
#print axioms wl_b_cell_reaches_driver

-- ================= inc 7a probe — rDrain chain predicate + advance descent battery (Spec 1, item 2 first leg) =================
-- **What this increment lands.** The first leg of Spec 1 item 2 (rDrain cycle-return composition),
-- mirror of inc 6f over the full 15-label L-style chain:
--   * `wlRChainLabel` — rDrain chain-cycle label predicate (FIN_R..E10_R = 140..154).
--   * `wl_r_chain_advance_descent` — the eight advance/branch labels: FIN_R(140)/FIN_C_R(141)
--     carry-out register branches (rcases + cases on D/E, riding wl_r_fin_true/false and
--     wl_r_fin_c_true/false from inc 5e), E1(145)/E2(146)/E4(148)/E6(150)/E7(151)/E9(153)
--     unconditional constant-push advances (riding the inc 5e step facts). Each lands at another
--     chain label with a wlStagesRemaining drop; wlRegionChainMax .rDrain = 15 resolves R labels
--     natively (stage map :1029–1035), no new measure needed.
--
-- **Ride-don't-reconstruct.** Every case rides a landed raw step fact (inc 5e) — successor config
-- literals copied verbatim from the fact statements; no hand-typed update towers.
--
-- **What is deliberately NOT landed.** The seven drain labels (RESTORE_C_R(142)/RESTORE_S_R(143)/
-- NEWCTR_R(144)/E3(147)/E5(149)/E8(152)/E10_R(154) — some/none pairs landed in inc 5c) need the
-- shaped drain descent battery (mirror of inc 6g); dispatch + WF fix after. Then the compute leg
-- (FUSED_R three-operand battery → FIN_R via wlDepletionR — no phantom-operand gate: all three
-- register positions are pop-written, unlike B) and the cell case analysis.
--
-- **Evidence gates respected (U-7 / §7).** Step-tie + measure-descent facts only — no reachability,
-- no termination claim, no step bound.

/-- cfg sits at an rDrain chain-cycle label (FIN_R..E10_R = 140..154; full mirror of the L chain). -/
def wlRChainLabel (cfg : walkPhaseTM.Cfg) : Prop :=
  ∃ l : Fin 168, cfg.l = some l ∧ 140 ≤ l.val ∧ l.val ≤ 154

/-- **rDrain chain advance/branch-label descent.** The eight rDrain chain labels whose every step
    advances within the chain with a `wlStagesRemaining` drop: FIN_R(140), FIN_C_R(141) (carry-out
    register branches — rcases + cases on D/E, riding wl_r_fin_true/false and wl_r_fin_c_true/false),
    E1(145), E2(146), E4(148), E6(150), E7(151), E9(153) (unconditional constant-push advances,
    riding the inc 5e step facts). Each step lands at another rDrain chain label with strictly
    smaller `wlChainMeasure` (first-component drop; wlRegionChainMax .rDrain = 15 resolves R labels
    natively). Mirror of wl_b_chain_advance_descent (inc 6f). No drain self-loops occur here — the
    seven drain labels (RESTORE_C_R/RESTORE_S_R/NEWCTR_R/E3/E5/E8/E10_R) ride the next increment. -/
theorem wl_r_chain_advance_descent (l : Fin 168) (v : CCReg) (S : Fin 27 → List Bool)
    (hl : l = (140 : Fin 168) ∨ l = (141 : Fin 168) ∨ l = (145 : Fin 168) ∨ l = (146 : Fin 168) ∨
          l = (148 : Fin 168) ∨ l = (150 : Fin 168) ∨ l = (151 : Fin 168) ∨ l = (153 : Fin 168)) :
    ∃ cfg' : walkPhaseTM.Cfg,
      walkPhaseTM.step ⟨some l, v, S⟩ = some cfg' ∧
      wlRChainLabel cfg' ∧
      Prod.Lex (· < ·) (· < ·) (wlChainMeasure cfg') (wlChainMeasure ⟨some l, v, S⟩) := by
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- 140 FIN_R: branch on the register carry-out digit D (4th component).
    rcases v with ⟨r1, r2, r3, D, E⟩
    cases D
    · -- false: no push, goto FIN_C_R(141)
      obtain hstep := wl_r_fin_false r1 r2 r3 E S
      refine ⟨⟨some (141 : Fin 168), (r1, r2, r3, false, E), S⟩, hstep,
        ⟨141, rfl, by decide, by decide⟩, ?_⟩
      simp only [wlChainMeasure, Prod.lex_iff]
      exact Or.inl (by decide)
    · -- true: push SumS@20 + lenS@23 (wlFinStk), goto FIN_C_R(141)
      obtain hstep := wl_r_fin_true r1 r2 r3 E S
      refine ⟨⟨some (141 : Fin 168), (r1, r2, r3, true, E), wlFinStk S⟩, hstep,
        ⟨141, rfl, by decide, by decide⟩, ?_⟩
      simp only [wlChainMeasure, Prod.lex_iff]
      exact Or.inl (by decide)
  · -- 141 FIN_C_R: branch on the register carry-out digit E (5th component).
    rcases v with ⟨r1, r2, r3, D, E⟩
    cases E
    · -- false: no push, goto RESTORE_C_R(142)
      obtain hstep := wl_r_fin_c_false r1 r2 r3 D S
      refine ⟨⟨some (142 : Fin 168), (r1, r2, r3, D, false), S⟩, hstep,
        ⟨142, rfl, by decide, by decide⟩, ?_⟩
      simp only [wlChainMeasure, Prod.lex_iff]
      exact Or.inl (by decide)
    · -- true: push SumC@21, goto RESTORE_C_R(142)
      obtain hstep := wl_r_fin_c_true r1 r2 r3 D S
      refine ⟨⟨some (142 : Fin 168), (r1, r2, r3, D, true),
        Function.update S (21 : Fin 27) (true :: S (21 : Fin 27))⟩, hstep,
        ⟨142, rfl, by decide, by decide⟩, ?_⟩
      simp only [wlChainMeasure, Prod.lex_iff]
      exact Or.inl (by decide)
  · -- 145 E1: cell-and tag → O@18; goto E2(146). Unconditional constant push.
    obtain hstep := wl_r_e1_step v S
    refine ⟨⟨some (146 : Fin 168), v,
      Function.update S (18 : Fin 27) (false :: true :: false :: S (18 : Fin 27))⟩, hstep,
      ⟨146, rfl, by decide, by decide⟩, ?_⟩
    simp only [wlChainMeasure, Prod.lex_iff]
    exact Or.inl (by decide)
  · -- 146 E2: tt literal → O@18; goto E3(147). Unconditional constant push.
    obtain hstep := wl_r_e2_step v S
    refine ⟨⟨some (147 : Fin 168), v,
      Function.update S (18 : Fin 27) (false :: false :: false :: S (18 : Fin 27))⟩, hstep,
      ⟨147, rfl, by decide, by decide⟩, ?_⟩
    simp only [wlChainMeasure, Prod.lex_iff]
    exact Or.inl (by decide)
  · -- 148 E4: → O@18; goto E5(149). Unconditional constant push.
    obtain hstep := wl_r_e4_step v S
    refine ⟨⟨some (149 : Fin 168), v,
      Function.update S (18 : Fin 27) (true :: S (18 : Fin 27))⟩, hstep,
      ⟨149, rfl, by decide, by decide⟩, ?_⟩
    simp only [wlChainMeasure, Prod.lex_iff]
    exact Or.inl (by decide)
  · -- 150 E6: not tag → O@18; goto E7(151). Unconditional constant push.
    obtain hstep := wl_r_e6_step v S
    refine ⟨⟨some (151 : Fin 168), v,
      Function.update S (18 : Fin 27) (true :: false :: false :: S (18 : Fin 27))⟩, hstep,
      ⟨151, rfl, by decide, by decide⟩, ?_⟩
    simp only [wlChainMeasure, Prod.lex_iff]
    exact Or.inl (by decide)
  · -- 151 E7: head var tag → O@18; goto E8(152). Unconditional constant push.
    obtain hstep := wl_r_e7_step v S
    refine ⟨⟨some (152 : Fin 168), v,
      Function.update S (18 : Fin 27) (false :: false :: false :: S (18 : Fin 27))⟩, hstep,
      ⟨152, rfl, by decide, by decide⟩, ?_⟩
    simp only [wlChainMeasure, Prod.lex_iff]
    exact Or.inl (by decide)
  · -- 153 E9: lenPref terminator t → O@18; goto E10_R(154). Unconditional constant push.
    obtain hstep := wl_r_e9_step v S
    refine ⟨⟨some (154 : Fin 168), v,
      Function.update S (18 : Fin 27) (true :: S (18 : Fin 27))⟩, hstep,
      ⟨154, rfl, by decide, by decide⟩, ?_⟩
    simp only [wlChainMeasure, Prod.lex_iff]
    exact Or.inl (by decide)

#print axioms wlRChainLabel
#print axioms wl_r_chain_advance_descent


-- ================= B.2 inc 7b probe — rDrain drain-label descent battery (Spec 1, item 2 second leg) =================
-- The seven rDrain chain DRAIN labels: RESTORE_C(142, Rc@24→CONST@16), RESTORE_S(143, Rs@25→STR@14),
-- NEWCTR(144, SumC@21→Ctr@17 + carry reset on exhaustion), E3(147, lenS@23→O@18 falses),
-- E5(149, SumS@20→O@18 head digits), E8(152, lenH@22→O@18 falses), E10_R(154, H@19→O@18 head
-- digits; exhaustion EXITS to R_DRIVER(155)). Mirror of the B drain battery (inc 6g) and the L
-- drain battery it mirrors: raw δ facts already landed for rDrain (wl_r_*_some/none, inc 5c);
-- shape defs (wlRCStk/wlRSStk/wlNCStk/wlE3Stk/wlE5Stk/wlE8Stk/wlE10Stk) and eta bridges transfer
-- as-is — same slots in both regions. wlDrainSlot already carries the rDrain entries (:1063-1069),
-- so wlChainMeasure resolves rDrain drain components natively. Exit disjunct for all seven: some 155
-- (uniform shape; only E10_R actually exits).

-- ---------- rDrain drain some-case step-ties ----------

theorem wl_r_restore_c_some_step_tie (v : CCReg) (b : Bool) (rest o : List Bool) (S : Fin 27 → List Bool) :
    (walkPhaseTM.step ⟨some (142 : Fin 168), v, wlRCStk (b :: rest) o S⟩ =
      some ⟨some (142 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlRCStk rest (b :: o) S⟩) ∧
    (wlActiveDrainRemainder ⟨142, by decide⟩ (wlRCStk rest (b :: o) S)
      < wlActiveDrainRemainder ⟨142, by decide⟩ (wlRCStk (b :: rest) o S)) :=
  ⟨wl_r_restore_c_some v b rest o S, by
    simp [wlActiveDrainRemainder, wlDrainSlot, wlDrainSlotAux, wlRCStk]⟩

theorem wl_r_restore_s_some_step_tie (v : CCReg) (b : Bool) (rest o : List Bool) (S : Fin 27 → List Bool) :
    (walkPhaseTM.step ⟨some (143 : Fin 168), v, wlRSStk (b :: rest) o S⟩ =
      some ⟨some (143 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlRSStk rest (b :: o) S⟩) ∧
    (wlActiveDrainRemainder ⟨143, by decide⟩ (wlRSStk rest (b :: o) S)
      < wlActiveDrainRemainder ⟨143, by decide⟩ (wlRSStk (b :: rest) o S)) :=
  ⟨wl_r_restore_s_some v b rest o S, by
    simp [wlActiveDrainRemainder, wlDrainSlot, wlDrainSlotAux, wlRSStk]⟩

theorem wl_r_newctr_some_step_tie (v : CCReg) (b : Bool) (rest o : List Bool) (S : Fin 27 → List Bool) :
    (walkPhaseTM.step ⟨some (144 : Fin 168), v, wlNCStk (b :: rest) o S⟩ =
      some ⟨some (144 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlNCStk rest (b :: o) S⟩) ∧
    (wlActiveDrainRemainder ⟨144, by decide⟩ (wlNCStk rest (b :: o) S)
      < wlActiveDrainRemainder ⟨144, by decide⟩ (wlNCStk (b :: rest) o S)) :=
  ⟨wl_r_newctr_some v b rest o S, by
    simp [wlActiveDrainRemainder, wlDrainSlot, wlDrainSlotAux, wlNCStk]⟩

theorem wl_r_e3_some_step_tie (v : CCReg) (b : Bool) (rest o : List Bool) (S : Fin 27 → List Bool) :
    (walkPhaseTM.step ⟨some (147 : Fin 168), v, wlE3Stk (b :: rest) o S⟩ =
      some ⟨some (147 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlE3Stk rest (false :: o) S⟩) ∧
    (wlActiveDrainRemainder ⟨147, by decide⟩ (wlE3Stk rest (false :: o) S)
      < wlActiveDrainRemainder ⟨147, by decide⟩ (wlE3Stk (b :: rest) o S)) :=
  ⟨wl_r_e3_some v b rest o S, by
    simp [wlActiveDrainRemainder, wlDrainSlot, wlDrainSlotAux, wlE3Stk]⟩

theorem wl_r_e5_some_step_tie (v : CCReg) (b : Bool) (rest o : List Bool) (S : Fin 27 → List Bool) :
    (walkPhaseTM.step ⟨some (149 : Fin 168), v, wlE5Stk (b :: rest) o S⟩ =
      some ⟨some (149 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlE5Stk rest (b :: o) S⟩) ∧
    (wlActiveDrainRemainder ⟨149, by decide⟩ (wlE5Stk rest (b :: o) S)
      < wlActiveDrainRemainder ⟨149, by decide⟩ (wlE5Stk (b :: rest) o S)) :=
  ⟨wl_r_e5_some v b rest o S, by
    simp [wlActiveDrainRemainder, wlDrainSlot, wlDrainSlotAux, wlE5Stk]⟩

theorem wl_r_e8_some_step_tie (v : CCReg) (b : Bool) (rest o : List Bool) (S : Fin 27 → List Bool) :
    (walkPhaseTM.step ⟨some (152 : Fin 168), v, wlE8Stk (b :: rest) o S⟩ =
      some ⟨some (152 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlE8Stk rest (false :: o) S⟩) ∧
    (wlActiveDrainRemainder ⟨152, by decide⟩ (wlE8Stk rest (false :: o) S)
      < wlActiveDrainRemainder ⟨152, by decide⟩ (wlE8Stk (b :: rest) o S)) :=
  ⟨wl_r_e8_some v b rest o S, by
    simp [wlActiveDrainRemainder, wlDrainSlot, wlDrainSlotAux, wlE8Stk]⟩

theorem wl_r_e10_some_step_tie (v : CCReg) (b : Bool) (rest o : List Bool) (S : Fin 27 → List Bool) :
    (walkPhaseTM.step ⟨some (154 : Fin 168), v, wlE10Stk (b :: rest) o S⟩ =
      some ⟨some (154 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlE10Stk rest (b :: o) S⟩) ∧
    (wlActiveDrainRemainder ⟨154, by decide⟩ (wlE10Stk rest (b :: o) S)
      < wlActiveDrainRemainder ⟨154, by decide⟩ (wlE10Stk (b :: rest) o S)) :=
  ⟨wl_r_e10_some v b rest o S, by
    simp [wlActiveDrainRemainder, wlDrainSlot, wlDrainSlotAux, wlE10Stk]⟩

-- ---------- rDrain drain shaped descents ----------

theorem wl_r_restore_c_descent_shaped (v : CCReg) (src dst : List Bool) (S : Fin 27 → List Bool) :
    ∃ cfg' : walkPhaseTM.Cfg,
      walkPhaseTM.step ⟨some (142 : Fin 168), v, wlRCStk src dst S⟩ = some cfg' ∧
      (cfg'.l = some (155 : Fin 168) ∨
       (wlRChainLabel cfg' ∧
        Prod.Lex (· < ·) (· < ·) (wlChainMeasure cfg')
          (wlChainMeasure ⟨some (142 : Fin 168), v, wlRCStk src dst S⟩))) := by
  cases src with
  | nil =>
    -- source empty → RESTORE_S(143), still an rDrain chain label; first-component drop.
    refine ⟨_, wl_r_restore_c_none v dst S, Or.inr ⟨⟨143, rfl, by decide, by decide⟩, ?_⟩⟩
    simp only [wlChainMeasure, Prod.lex_iff]
    exact Or.inl (by decide)
  | cons b rest =>
    have htie := wl_r_restore_c_some_step_tie v b rest dst S
    refine ⟨_, htie.1, Or.inr ⟨⟨142, rfl, by decide, by decide⟩, ?_⟩⟩
    simp only [wlChainMeasure, Prod.lex_iff]
    exact Or.inr ⟨trivial, htie.2⟩

theorem wl_r_restore_s_descent_shaped (v : CCReg) (src dst : List Bool) (S : Fin 27 → List Bool) :
    ∃ cfg' : walkPhaseTM.Cfg,
      walkPhaseTM.step ⟨some (143 : Fin 168), v, wlRSStk src dst S⟩ = some cfg' ∧
      (cfg'.l = some (155 : Fin 168) ∨
       (wlRChainLabel cfg' ∧
        Prod.Lex (· < ·) (· < ·) (wlChainMeasure cfg')
          (wlChainMeasure ⟨some (143 : Fin 168), v, wlRSStk src dst S⟩))) := by
  cases src with
  | nil =>
    -- source empty → NEWCTR(144), still an rDrain chain label; first-component drop.
    refine ⟨_, wl_r_restore_s_none v dst S, Or.inr ⟨⟨144, rfl, by decide, by decide⟩, ?_⟩⟩
    simp only [wlChainMeasure, Prod.lex_iff]
    exact Or.inl (by decide)
  | cons b rest =>
    have htie := wl_r_restore_s_some_step_tie v b rest dst S
    refine ⟨_, htie.1, Or.inr ⟨⟨143, rfl, by decide, by decide⟩, ?_⟩⟩
    simp only [wlChainMeasure, Prod.lex_iff]
    exact Or.inr ⟨trivial, htie.2⟩

theorem wl_r_newctr_descent_shaped (v : CCReg) (src dst : List Bool) (S : Fin 27 → List Bool) :
    ∃ cfg' : walkPhaseTM.Cfg,
      walkPhaseTM.step ⟨some (144 : Fin 168), v, wlNCStk src dst S⟩ = some cfg' ∧
      (cfg'.l = some (155 : Fin 168) ∨
       (wlRChainLabel cfg' ∧
        Prod.Lex (· < ·) (· < ·) (wlChainMeasure cfg')
          (wlChainMeasure ⟨some (144 : Fin 168), v, wlNCStk src dst S⟩))) := by
  cases src with
  | nil =>
    -- source empty → carry reset + E1(145), still an rDrain chain label; first-component drop.
    refine ⟨_, wl_r_newctr_none v dst S, Or.inr ⟨⟨145, rfl, by decide, by decide⟩, ?_⟩⟩
    simp only [wlChainMeasure, Prod.lex_iff]
    exact Or.inl (by decide)
  | cons b rest =>
    have htie := wl_r_newctr_some_step_tie v b rest dst S
    refine ⟨_, htie.1, Or.inr ⟨⟨144, rfl, by decide, by decide⟩, ?_⟩⟩
    simp only [wlChainMeasure, Prod.lex_iff]
    exact Or.inr ⟨trivial, htie.2⟩

theorem wl_r_e3_descent_shaped (v : CCReg) (src dst : List Bool) (S : Fin 27 → List Bool) :
    ∃ cfg' : walkPhaseTM.Cfg,
      walkPhaseTM.step ⟨some (147 : Fin 168), v, wlE3Stk src dst S⟩ = some cfg' ∧
      (cfg'.l = some (155 : Fin 168) ∨
       (wlRChainLabel cfg' ∧
        Prod.Lex (· < ·) (· < ·) (wlChainMeasure cfg')
          (wlChainMeasure ⟨some (147 : Fin 168), v, wlE3Stk src dst S⟩))) := by
  cases src with
  | nil =>
    -- source empty → E4(148), still an rDrain chain label; first-component drop.
    refine ⟨_, wl_r_e3_none v dst S, Or.inr ⟨⟨148, rfl, by decide, by decide⟩, ?_⟩⟩
    simp only [wlChainMeasure, Prod.lex_iff]
    exact Or.inl (by decide)
  | cons b rest =>
    have htie := wl_r_e3_some_step_tie v b rest dst S
    refine ⟨_, htie.1, Or.inr ⟨⟨147, rfl, by decide, by decide⟩, ?_⟩⟩
    simp only [wlChainMeasure, Prod.lex_iff]
    exact Or.inr ⟨trivial, htie.2⟩

theorem wl_r_e5_descent_shaped (v : CCReg) (src dst : List Bool) (S : Fin 27 → List Bool) :
    ∃ cfg' : walkPhaseTM.Cfg,
      walkPhaseTM.step ⟨some (149 : Fin 168), v, wlE5Stk src dst S⟩ = some cfg' ∧
      (cfg'.l = some (155 : Fin 168) ∨
       (wlRChainLabel cfg' ∧
        Prod.Lex (· < ·) (· < ·) (wlChainMeasure cfg')
          (wlChainMeasure ⟨some (149 : Fin 168), v, wlE5Stk src dst S⟩))) := by
  cases src with
  | nil =>
    -- source empty → E6(150), still an rDrain chain label; first-component drop.
    refine ⟨_, wl_r_e5_none v dst S, Or.inr ⟨⟨150, rfl, by decide, by decide⟩, ?_⟩⟩
    simp only [wlChainMeasure, Prod.lex_iff]
    exact Or.inl (by decide)
  | cons b rest =>
    have htie := wl_r_e5_some_step_tie v b rest dst S
    refine ⟨_, htie.1, Or.inr ⟨⟨149, rfl, by decide, by decide⟩, ?_⟩⟩
    simp only [wlChainMeasure, Prod.lex_iff]
    exact Or.inr ⟨trivial, htie.2⟩

theorem wl_r_e8_descent_shaped (v : CCReg) (src dst : List Bool) (S : Fin 27 → List Bool) :
    ∃ cfg' : walkPhaseTM.Cfg,
      walkPhaseTM.step ⟨some (152 : Fin 168), v, wlE8Stk src dst S⟩ = some cfg' ∧
      (cfg'.l = some (155 : Fin 168) ∨
       (wlRChainLabel cfg' ∧
        Prod.Lex (· < ·) (· < ·) (wlChainMeasure cfg')
          (wlChainMeasure ⟨some (152 : Fin 168), v, wlE8Stk src dst S⟩))) := by
  cases src with
  | nil =>
    -- source empty → E9(153), still an rDrain chain label; first-component drop.
    refine ⟨_, wl_r_e8_none v dst S, Or.inr ⟨⟨153, rfl, by decide, by decide⟩, ?_⟩⟩
    simp only [wlChainMeasure, Prod.lex_iff]
    exact Or.inl (by decide)
  | cons b rest =>
    have htie := wl_r_e8_some_step_tie v b rest dst S
    refine ⟨_, htie.1, Or.inr ⟨⟨152, rfl, by decide, by decide⟩, ?_⟩⟩
    simp only [wlChainMeasure, Prod.lex_iff]
    exact Or.inr ⟨trivial, htie.2⟩

theorem wl_r_e10_descent_shaped (v : CCReg) (src dst : List Bool) (S : Fin 27 → List Bool) :
    ∃ cfg' : walkPhaseTM.Cfg,
      walkPhaseTM.step ⟨some (154 : Fin 168), v, wlE10Stk src dst S⟩ = some cfg' ∧
      (cfg'.l = some (155 : Fin 168) ∨
       (wlRChainLabel cfg' ∧
        Prod.Lex (· < ·) (· < ·) (wlChainMeasure cfg')
          (wlChainMeasure ⟨some (154 : Fin 168), v, wlE10Stk src dst S⟩))) := by
  cases src with
  | nil =>
    -- source empty → EXITS the chain to R_DRIVER(155). Mode transition, no lex descent.
    refine ⟨_, wl_r_e10_none v dst S, Or.inl rfl⟩
  | cons b rest =>
    have htie := wl_r_e10_some_step_tie v b rest dst S
    refine ⟨_, htie.1, Or.inr ⟨⟨154, rfl, by decide, by decide⟩, ?_⟩⟩
    simp only [wlChainMeasure, Prod.lex_iff]
    exact Or.inr ⟨trivial, htie.2⟩

-- ---------- rDrain drain arbitrary-stack wrappers (eta bridges transfer as-is) ----------

theorem wl_r_restore_c_descent (v : CCReg) (S : Fin 27 → List Bool) :
    ∃ cfg' : walkPhaseTM.Cfg,
      walkPhaseTM.step ⟨some (142 : Fin 168), v, S⟩ = some cfg' ∧
      (cfg'.l = some (155 : Fin 168) ∨
       (wlRChainLabel cfg' ∧
        Prod.Lex (· < ·) (· < ·) (wlChainMeasure cfg')
          (wlChainMeasure ⟨some (142 : Fin 168), v, S⟩))) := by
  have hshaped := wl_r_restore_c_descent_shaped v (S 24) (S 16) S
  have heta : wlRCStk (S 24) (S 16) S = S := wlRCStk_eta S
  obtain ⟨cfg', hstep, hdesc⟩ := hshaped
  refine ⟨cfg', ?_, ?_⟩
  · rw [heta] at hstep; exact hstep
  · rw [heta] at hdesc; exact hdesc

theorem wl_r_restore_s_descent (v : CCReg) (S : Fin 27 → List Bool) :
    ∃ cfg' : walkPhaseTM.Cfg,
      walkPhaseTM.step ⟨some (143 : Fin 168), v, S⟩ = some cfg' ∧
      (cfg'.l = some (155 : Fin 168) ∨
       (wlRChainLabel cfg' ∧
        Prod.Lex (· < ·) (· < ·) (wlChainMeasure cfg')
          (wlChainMeasure ⟨some (143 : Fin 168), v, S⟩))) := by
  have hshaped := wl_r_restore_s_descent_shaped v (S 25) (S 14) S
  have heta : wlRSStk (S 25) (S 14) S = S := wlRSStk_eta S
  obtain ⟨cfg', hstep, hdesc⟩ := hshaped
  refine ⟨cfg', ?_, ?_⟩
  · rw [heta] at hstep; exact hstep
  · rw [heta] at hdesc; exact hdesc

theorem wl_r_newctr_descent (v : CCReg) (S : Fin 27 → List Bool) :
    ∃ cfg' : walkPhaseTM.Cfg,
      walkPhaseTM.step ⟨some (144 : Fin 168), v, S⟩ = some cfg' ∧
      (cfg'.l = some (155 : Fin 168) ∨
       (wlRChainLabel cfg' ∧
        Prod.Lex (· < ·) (· < ·) (wlChainMeasure cfg')
          (wlChainMeasure ⟨some (144 : Fin 168), v, S⟩))) := by
  have hshaped := wl_r_newctr_descent_shaped v (S 21) (S 17) S
  have heta : wlNCStk (S 21) (S 17) S = S := wlNCStk_eta S
  obtain ⟨cfg', hstep, hdesc⟩ := hshaped
  refine ⟨cfg', ?_, ?_⟩
  · rw [heta] at hstep; exact hstep
  · rw [heta] at hdesc; exact hdesc

theorem wl_r_e3_descent (v : CCReg) (S : Fin 27 → List Bool) :
    ∃ cfg' : walkPhaseTM.Cfg,
      walkPhaseTM.step ⟨some (147 : Fin 168), v, S⟩ = some cfg' ∧
      (cfg'.l = some (155 : Fin 168) ∨
       (wlRChainLabel cfg' ∧
        Prod.Lex (· < ·) (· < ·) (wlChainMeasure cfg')
          (wlChainMeasure ⟨some (147 : Fin 168), v, S⟩))) := by
  have hshaped := wl_r_e3_descent_shaped v (S 23) (S 18) S
  have heta : wlE3Stk (S 23) (S 18) S = S := wlE3Stk_eta S
  obtain ⟨cfg', hstep, hdesc⟩ := hshaped
  refine ⟨cfg', ?_, ?_⟩
  · rw [heta] at hstep; exact hstep
  · rw [heta] at hdesc; exact hdesc

theorem wl_r_e5_descent (v : CCReg) (S : Fin 27 → List Bool) :
    ∃ cfg' : walkPhaseTM.Cfg,
      walkPhaseTM.step ⟨some (149 : Fin 168), v, S⟩ = some cfg' ∧
      (cfg'.l = some (155 : Fin 168) ∨
       (wlRChainLabel cfg' ∧
        Prod.Lex (· < ·) (· < ·) (wlChainMeasure cfg')
          (wlChainMeasure ⟨some (149 : Fin 168), v, S⟩))) := by
  have hshaped := wl_r_e5_descent_shaped v (S 20) (S 18) S
  have heta : wlE5Stk (S 20) (S 18) S = S := wlE5Stk_eta S
  obtain ⟨cfg', hstep, hdesc⟩ := hshaped
  refine ⟨cfg', ?_, ?_⟩
  · rw [heta] at hstep; exact hstep
  · rw [heta] at hdesc; exact hdesc

theorem wl_r_e8_descent (v : CCReg) (S : Fin 27 → List Bool) :
    ∃ cfg' : walkPhaseTM.Cfg,
      walkPhaseTM.step ⟨some (152 : Fin 168), v, S⟩ = some cfg' ∧
      (cfg'.l = some (155 : Fin 168) ∨
       (wlRChainLabel cfg' ∧
        Prod.Lex (· < ·) (· < ·) (wlChainMeasure cfg')
          (wlChainMeasure ⟨some (152 : Fin 168), v, S⟩))) := by
  have hshaped := wl_r_e8_descent_shaped v (S 22) (S 18) S
  have heta : wlE8Stk (S 22) (S 18) S = S := wlE8Stk_eta S
  obtain ⟨cfg', hstep, hdesc⟩ := hshaped
  refine ⟨cfg', ?_, ?_⟩
  · rw [heta] at hstep; exact hstep
  · rw [heta] at hdesc; exact hdesc

theorem wl_r_e10_descent (v : CCReg) (S : Fin 27 → List Bool) :
    ∃ cfg' : walkPhaseTM.Cfg,
      walkPhaseTM.step ⟨some (154 : Fin 168), v, S⟩ = some cfg' ∧
      (cfg'.l = some (155 : Fin 168) ∨
       (wlRChainLabel cfg' ∧
        Prod.Lex (· < ·) (· < ·) (wlChainMeasure cfg')
          (wlChainMeasure ⟨some (154 : Fin 168), v, S⟩))) := by
  have hshaped := wl_r_e10_descent_shaped v (S 19) (S 18) S
  have heta : wlE10Stk (S 19) (S 18) S = S := wlE10Stk_eta S
  obtain ⟨cfg', hstep, hdesc⟩ := hshaped
  refine ⟨cfg', ?_, ?_⟩
  · rw [heta] at hstep; exact hstep
  · rw [heta] at hdesc; exact hdesc

#print axioms wl_r_restore_c_some_step_tie
#print axioms wl_r_restore_s_some_step_tie
#print axioms wl_r_newctr_some_step_tie
#print axioms wl_r_e3_some_step_tie
#print axioms wl_r_e5_some_step_tie
#print axioms wl_r_e8_some_step_tie
#print axioms wl_r_e10_some_step_tie
#print axioms wl_r_restore_c_descent_shaped
#print axioms wl_r_restore_s_descent_shaped
#print axioms wl_r_newctr_descent_shaped
#print axioms wl_r_e3_descent_shaped
#print axioms wl_r_e5_descent_shaped
#print axioms wl_r_e8_descent_shaped
#print axioms wl_r_e10_descent_shaped
#print axioms wl_r_restore_c_descent
#print axioms wl_r_restore_s_descent
#print axioms wl_r_newctr_descent
#print axioms wl_r_e3_descent
#print axioms wl_r_e5_descent
#print axioms wl_r_e8_descent
#print axioms wl_r_e10_descent
-- ================= B.2 inc 7c probe — rDrain chain dispatch + WF fix (Spec 1, item 2 third leg) =================
-- Mirror of inc 6h over the fifteen rDrain chain labels (140..154): dispatch routes advance cases
-- to wl_r_chain_advance_descent (inc 7a: FIN_R/FIN_C_R branches + E1/E2/E4/E6/E7/E9 constant-push
-- advances) and drain cases to the inc 7b arbitrary wrappers (RESTORE_C/RESTORE_S/NEWCTR/E3/E5/E8/
-- E10_R); then WellFounded.fix assembly over the lex order on wlChainMeasure — every rDrain chain
-- config reaches R_DRIVER(155) in finitely many orbit steps. Exit bridge: wl_reaches_of_exit
-- (label-generalized, landed inc 4p-C) fires at some 155. No wlDrainSlot extension needed — the
-- unified map already carries the rDrain entries (:1063-1069).

set_option maxRecDepth 40000 in
/-- Exhaustive case split over the fifteen rDrain chain labels (FIN_R..E10_R). Kernel decide +
maxRecDepth bump — sanctioned pattern (mirrors wl_chain_label_cases_all / wl_b_chain_label_cases_all). -/
theorem wl_r_chain_label_cases_all : ∀ (l : Fin 168), 140 ≤ l.val → l.val ≤ 154 →
    l = (140 : Fin 168) ∨ l = 141 ∨ l = 142 ∨ l = 143 ∨ l = 144 ∨ l = 145 ∨ l = 146 ∨
    l = 147 ∨ l = 148 ∨ l = 149 ∨ l = 150 ∨ l = 151 ∨ l = 152 ∨ l = 153 ∨ l = 154 := by
  decide

/-- **rDrain chain step-descent dispatch.** Every rDrain chain config (wlRChainLabel: 140..154)
    either steps into R_DRIVER(155) or steps into another rDrain chain config with strictly smaller
    wlChainMeasure. Advance labels (140/141/145/146/148/150/151/153) route to inc 7a; drain labels
    (142/143/144/147/149/152/154) route to the inc 7b arbitrary wrappers. Mirror of
    wl_b_chain_step_descent. -/
theorem wl_r_chain_step_descent (cfg : walkPhaseTM.Cfg) (hchain : wlRChainLabel cfg) :
    ∃ cfg' : walkPhaseTM.Cfg,
      walkPhaseTM.step cfg = some cfg' ∧
      (cfg'.l = some (155 : Fin 168) ∨
       (wlRChainLabel cfg' ∧ Prod.Lex (· < ·) (· < ·) (wlChainMeasure cfg') (wlChainMeasure cfg))) := by
  rcases cfg with ⟨l0, v, S⟩
  obtain ⟨l, hl, hlo, hhi⟩ := hchain
  have hl' : l0 = some l := by simpa using hl
  subst hl'
  have hcases := wl_r_chain_label_cases_all l hlo hhi
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- 140 FIN_R (advance)
    obtain ⟨cfg', hstep, hc, hlex⟩ := wl_r_chain_advance_descent (140 : Fin 168) v S (by decide)
    exact ⟨cfg', hstep, Or.inr ⟨hc, hlex⟩⟩
  · -- 141 FIN_C_R (advance)
    obtain ⟨cfg', hstep, hc, hlex⟩ := wl_r_chain_advance_descent (141 : Fin 168) v S (by decide)
    exact ⟨cfg', hstep, Or.inr ⟨hc, hlex⟩⟩
  · -- 142 RESTORE_C (drain)
    exact wl_r_restore_c_descent v S
  · -- 143 RESTORE_S (drain)
    exact wl_r_restore_s_descent v S
  · -- 144 NEWCTR (drain)
    exact wl_r_newctr_descent v S
  · -- 145 E1 (advance)
    obtain ⟨cfg', hstep, hc, hlex⟩ := wl_r_chain_advance_descent (145 : Fin 168) v S (by decide)
    exact ⟨cfg', hstep, Or.inr ⟨hc, hlex⟩⟩
  · -- 146 E2 (advance)
    obtain ⟨cfg', hstep, hc, hlex⟩ := wl_r_chain_advance_descent (146 : Fin 168) v S (by decide)
    exact ⟨cfg', hstep, Or.inr ⟨hc, hlex⟩⟩
  · -- 147 E3 (drain)
    exact wl_r_e3_descent v S
  · -- 148 E4 (advance)
    obtain ⟨cfg', hstep, hc, hlex⟩ := wl_r_chain_advance_descent (148 : Fin 168) v S (by decide)
    exact ⟨cfg', hstep, Or.inr ⟨hc, hlex⟩⟩
  · -- 149 E5 (drain)
    exact wl_r_e5_descent v S
  · -- 150 E6 (advance)
    obtain ⟨cfg', hstep, hc, hlex⟩ := wl_r_chain_advance_descent (150 : Fin 168) v S (by decide)
    exact ⟨cfg', hstep, Or.inr ⟨hc, hlex⟩⟩
  · -- 151 E7 (advance)
    obtain ⟨cfg', hstep, hc, hlex⟩ := wl_r_chain_advance_descent (151 : Fin 168) v S (by decide)
    exact ⟨cfg', hstep, Or.inr ⟨hc, hlex⟩⟩
  · -- 152 E8 (drain)
    exact wl_r_e8_descent v S
  · -- 153 E9 (advance)
    obtain ⟨cfg', hstep, hc, hlex⟩ := wl_r_chain_advance_descent (153 : Fin 168) v S (by decide)
    exact ⟨cfg', hstep, Or.inr ⟨hc, hlex⟩⟩
  · -- 154 E10_R (drain; none-case exits to R_DRIVER 155)
    exact wl_r_e10_descent v S

/-- **rDrain chain reachability (WF assembly).** Every rDrain chain config reaches R_DRIVER(155) in
    finitely many orbit steps. WellFounded.fix over the lex order on wlChainMeasure: each step
    either exits to 155 (one-step bridge) or descends and stays in the chain (IH re-applies).
    Mirror of wl_b_chain_reaches_driver — the rDrain region's E-chain leg of item 2. -/
theorem wl_r_chain_reaches_driver : ∀ (cfg : walkPhaseTM.Cfg), wlRChainLabel cfg →
    wlReachesLabel (155 : Fin 168) cfg := by
  intro cfg
  have hwf : WellFounded (fun c1 c2 : walkPhaseTM.Cfg =>
      Prod.Lex (· < ·) (· < ·) (wlChainMeasure c1) (wlChainMeasure c2)) := by infer_instance
  exact hwf.fix (C := fun cfg => wlRChainLabel cfg → wlReachesLabel (155 : Fin 168) cfg)
    (fun cfg ih hchain => by
      obtain ⟨cfg', hstep, hdesc⟩ := wl_r_chain_step_descent cfg hchain
      cases hdesc with
      | inl hexit => exact wl_reaches_of_exit hstep hexit
      | inr hdesc' =>
        obtain ⟨hchain', hlex⟩ := hdesc'
        exact wl_reaches_of_step hstep (ih cfg' hlex hchain'))
    cfg

#print axioms wl_r_chain_label_cases_all
#print axioms wl_r_chain_step_descent
#print axioms wl_r_chain_reaches_driver
-- ================= B.2 inc 7d probe — rDrain compute leg: wlDepletionR + nested WF (Spec 1, item 2 fourth leg) =================
-- The §5.1 compute-loop argument for region rDrain, mirror of inc 6i over the FULL three-operand
-- pop set. FUSED_R(137) pops Ctr@17 → d?, CONST@16 → y?, STR@14 → s?; each visit either exits to
-- FIN_R(140) (all-none) or routes RETAIN_R(138) → COMPUTE_R(139) → back to FUSED_R(137) with
-- strictly smaller |STR@14| + |CONST@16| + |Ctr@17|.
--
-- NO PHANTOM-OPERAND GATE (the structural difference vs B, verified against δ — not notes):
-- allNone reads THREE register positions (s.1, s.2.1, s.2.2.1 — WalkPhase.lean:36-40), and FUSED_R's
-- δ pops ALL THREE operand stacks into those positions BEFORE the allNone branch (WalkPhase.lean:
-- 1320-1327: pop 17 → position 1, pop 16 → position 2, pop 14 → position 3, then branch). No stale
-- register read is possible: allNone true ⟺ all three stacks empty → FIN_R. B needed the explicit
-- `var.2.1 = none` precondition because region B pops only two stacks (reg.B never written at 117);
-- rDrain has no such gap, so wl_r_fused_step_cases carries NO register precondition.
--
-- INC 5d BATTERY GAP FOUND + FIXED: inc 5d's header claimed "every none/some combination of the
-- three operand pops" but landed only SEVEN of EIGHT facts — `wl_r_fused_passthrough_ctr` (Ctr-only:
-- Ctr@17 = x::a, CONST@16/STR@14 empty) was missing. L's twin wl_fused_passthrough_ctr exists and
-- documents why the pattern is real ("per the width invariant the counter outlasts its operands";
-- allNone's catch-all arm fires on reg A = some → RETAIN). Twin-derived here by label-token swap
-- (41→137, 42→138); no landed increment is retroactively affected (7a-7c touch only chain labels
-- 140-154, never FUSED_R(137)).
--
-- RETAIN_R(138) δ audit (WalkPhase.lean:1328-1341): H@19 ← d? (false when none) + lenH@22 ← false
-- unconditionally; Rc@24 ← y? / Rs@25 ← s? on some-pops only; ALWAYS goto 139; registers never
-- written. Pushes touch slots 19/22/24/25 — no operands — so wlDepletionR is invariant across all
-- EIGHT register shapes (B's tie needed four cases + a reg.B preservation conjunct for the gate;
-- rDrain needs eight cases and NO preservation conjunct). COMPUTE_R(139) δ (:1342-1351): pushes
-- SumS@20/lenS@23/SumC@21 (no operands), loads D/E, self-loops to 137 — depletion-invariant.

-- ---------- inc 5d gap fix: the missing Ctr-only battery fact ----------

/-- **R FUSED pass-through (Ctr-only) — inc 5d gap fix.** From label 137 with Ctr@17 = `x :: a`
non-empty and CONST@16 / STR@14 empty, pop 17 returns `some x` into reg A, pops 16/14 return none,
`allNone` is false via its catch-all arm, and the step advances to RETAIN_R(138). Ctr shrinks by one
head; CONST/STR stay empty; carries (D/E) unchanged. δ WalkPhase.lean:1320-1327. Twin of
wl_fused_passthrough_ctr by label-token swap (41→137, 42→138); wlFusedStk transfers as-is. -/
theorem wl_r_fused_passthrough_ctr (v : CCReg) (x : Bool) (a : List Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (137 : Fin 168), v, wlFusedStk (x :: a) [] [] S⟩ =
    some ⟨some (138 : Fin 168), (some x, none, none, v.2.2.2.1, v.2.2.2.2),
      wlFusedStk a [] [] S⟩ := by
  have hpt : ∀ k, Function.update
      (Function.update (Function.update (wlFusedStk (x :: a) [] [] S) (17 : Fin 27) a)
        (16 : Fin 27) [])
      (14 : Fin 27) [] k = wlFusedStk a [] [] S k := by
    intro k
    by_cases h17 : k = (17 : Fin 27)
    · subst h17; simp [wlFusedStk, Function.update]
    · by_cases h16 : k = (16 : Fin 27)
      · subst h16; simp [wlFusedStk, Function.update, h17]
      · by_cases h14 : k = (14 : Fin 27)
        · subst h14; simp [wlFusedStk, Function.update, h17, h16]
        · simp [wlFusedStk, Function.update, h17, h16, h14]
  have hfg : Function.update
      (Function.update (Function.update (wlFusedStk (x :: a) [] [] S) (17 : Fin 27) a)
        (16 : Fin 27) [])
      (14 : Fin 27) [] = wlFusedStk a [] [] S := funext hpt
  exact Eq.trans
    (rfl : walkPhaseTM.step ⟨some (137 : Fin 168), v, wlFusedStk (x :: a) [] [] S⟩ =
      some ⟨some (138 : Fin 168), (some x, none, none, v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (Function.update (wlFusedStk (x :: a) [] [] S) (17 : Fin 27) a)
            (16 : Fin 27) [])
          (14 : Fin 27) []⟩)
    (congrArg (fun (stk : Fin 27 → List Bool) =>
        some (⟨some (138 : Fin 168), (some x, none, none, v.2.2.2.1, v.2.2.2.2), stk⟩ :
          walkPhaseTM.Cfg)) hfg)

-- ---------- depletion measure ----------

/-- **rDrain compute-loop depletion witness**: |STR@14| + |CONST@16| + |Ctr@17| — three operands
(region rDrain pops all three; mirror of wlDepletionL over the same slot set). -/
def wlDepletionR (S : Fin 27 → List Bool) : ℕ :=
  (S (14 : Fin 27)).length + (S (16 : Fin 27)).length + (S (17 : Fin 27)).length

/-- Depletion is 0 on empty working stacks (base of the nested well-founded argument). -/
theorem wlDepletionR_empty : wlDepletionR (fun _ => []) = 0 := rfl

/-- Shaped depletion: wlFusedStk a b c S depletes to c.length + b.length + a.length (@14 := c,
@16 := b, @17 := a). -/
theorem wlDepletionR_fusedStk (a b c : List Bool) (S : Fin 27 → List Bool) :
    wlDepletionR (wlFusedStk a b c S) = c.length + b.length + a.length := by
  simp [wlDepletionR, wlFusedStk]

-- ---------- μ-routing ties (RETAIN_R → COMPUTE_R → FUSED_R; depletion-invariant, no gate) ----------

/-- **RETAIN_R routing tie** (138 → 139): every RETAIN_R step lands at COMPUTE_R with wlDepletionR
invariant (pushes touch H@19/lenH@22/Rc@24/Rs@25 — no operands) across all EIGHT register shapes.
μ-neutral pair member, mirror of wl_b_retain_routes_compute WITHOUT the reg.B preservation conjunct
(rDrain has no phantom operand — δ audit in the inc 7d header). -/
theorem wl_r_retain_routes_compute (v : CCReg) (S : Fin 27 → List Bool) :
    ∃ (reg' : CCReg) (stk' : Fin 27 → List Bool),
      walkPhaseTM.step ⟨some (138 : Fin 168), v, S⟩ = some ⟨some (139 : Fin 168), reg', stk'⟩ ∧
      wlDepletionR stk' = wlDepletionR S := by
  rcases v with ⟨oa, ob, oc, cS, cC⟩
  rcases oa with _ | x <;> rcases ob with _ | y <;> rcases oc with _ | z
  · -- (none, none, none): H ← false, lenH ← false; no Rc/Rs push
    refine ⟨(none, none, none, cS, cC),
      Function.update (Function.update S (19 : Fin 27) (false :: S (19 : Fin 27)))
        (22 : Fin 27) (false :: S (22 : Fin 27)), ?_, ?_⟩
    · rfl
    · simp [wlDepletionR, Function.update]
  · -- (none, none, some z): + Rs@25 ← z push
    refine ⟨(none, none, some z, cS, cC),
      Function.update (Function.update (Function.update S (19 : Fin 27) (false :: S (19 : Fin 27)))
          (22 : Fin 27) (false :: S (22 : Fin 27)))
        (25 : Fin 27) (z :: S (25 : Fin 27)), ?_, ?_⟩
    · rfl
    · simp [wlDepletionR, Function.update]
  · -- (none, some y, none): + Rc@24 ← y push
    refine ⟨(none, some y, none, cS, cC),
      Function.update (Function.update (Function.update S (19 : Fin 27) (false :: S (19 : Fin 27)))
          (22 : Fin 27) (false :: S (22 : Fin 27)))
        (24 : Fin 27) (y :: S (24 : Fin 27)), ?_, ?_⟩
    · rfl
    · simp [wlDepletionR, Function.update]
  · -- (none, some y, some z): + Rc@24 ← y, Rs@25 ← z
    refine ⟨(none, some y, some z, cS, cC),
      Function.update (Function.update (Function.update (Function.update S (19 : Fin 27) (false :: S (19 : Fin 27)))
          (22 : Fin 27) (false :: S (22 : Fin 27)))
          (24 : Fin 27) (y :: S (24 : Fin 27)))
        (25 : Fin 27) (z :: S (25 : Fin 27)), ?_, ?_⟩
    · rfl
    · simp [wlDepletionR, Function.update]
  · -- (some x, none, none): H ← x; no Rc/Rs push
    refine ⟨(some x, none, none, cS, cC),
      Function.update (Function.update S (19 : Fin 27) (x :: S (19 : Fin 27)))
        (22 : Fin 27) (false :: S (22 : Fin 27)), ?_, ?_⟩
    · rfl
    · simp [wlDepletionR, Function.update]
  · -- (some x, none, some z): H ← x; + Rs@25 ← z
    refine ⟨(some x, none, some z, cS, cC),
      Function.update (Function.update (Function.update S (19 : Fin 27) (x :: S (19 : Fin 27)))
          (22 : Fin 27) (false :: S (22 : Fin 27)))
        (25 : Fin 27) (z :: S (25 : Fin 27)), ?_, ?_⟩
    · rfl
    · simp [wlDepletionR, Function.update]
  · -- (some x, some y, none): H ← x; + Rc@24 ← y
    refine ⟨(some x, some y, none, cS, cC),
      Function.update (Function.update (Function.update S (19 : Fin 27) (x :: S (19 : Fin 27)))
          (22 : Fin 27) (false :: S (22 : Fin 27)))
        (24 : Fin 27) (y :: S (24 : Fin 27)), ?_, ?_⟩
    · rfl
    · simp [wlDepletionR, Function.update]
  · -- (some x, some y, some z): H ← x; Rc@24 ← y; Rs@25 ← z (wl_r_retain_step shape)
    refine ⟨(some x, some y, some z, cS, cC),
      Function.update (Function.update (Function.update (Function.update S (19 : Fin 27) (x :: S (19 : Fin 27)))
          (22 : Fin 27) (false :: S (22 : Fin 27)))
          (24 : Fin 27) (y :: S (24 : Fin 27)))
        (25 : Fin 27) (z :: S (25 : Fin 27)), ?_, ?_⟩
    · rfl
    · simp [wlDepletionR, Function.update]

/-- **COMPUTE_R routing tie** (139 → 137): every COMPUTE_R step self-loops to FUSED_R with
wlDepletionR invariant (pushes touch SumS@20/lenS@23/SumC@21 — no operands) and D/E loaded from the
carry-out bits. No register branch in δ, so the step equation is a single rfl on symbolic v. Mirror
of wl_b_compute_routes_fused without the preservation conjunct. -/
theorem wl_r_compute_routes_fused (v : CCReg) (S : Fin 27 → List Bool) :
    ∃ (reg' : CCReg) (stk' : Fin 27 → List Bool),
      walkPhaseTM.step ⟨some (139 : Fin 168), v, S⟩ = some ⟨some (137 : Fin 168), reg', stk'⟩ ∧
      wlDepletionR stk' = wlDepletionR S := by
  refine ⟨(v.1, v.2.1, v.2.2.1, faCarryO v.1 v.2.1 v.2.2.2.1, faCarryO v.1 v.2.2.1 v.2.2.2.2),
    Function.update (Function.update (Function.update S (20 : Fin 27) (faSumO v.1 v.2.1 v.2.2.2.1 :: S (20 : Fin 27)))
        (23 : Fin 27) (false :: S (23 : Fin 27)))
      (21 : Fin 27) (faSumO v.1 v.2.2.1 v.2.2.2.2 :: S (21 : Fin 27)), ?_, ?_⟩
  · rfl
  · simp [wlDepletionR, Function.update]

-- ---------- FUSED_R step-case lemma (eight-pattern coverage over the three-operand pop set) ----------

/-- **FUSED_R step-case lemma (label 137, eight-pattern coverage, NO register precondition).** From
ANY FUSED_R config — arbitrary stacks via mirror-shape rewrite + emptiness case-split: all operands
empty → exit to FIN_R(140); otherwise RETAIN_R(138) with strict wlDepletionR drop. Mirror of
wl_fused_step_cases over the full three-operand pop set; unlike B's version there is NO reg.B gate —
FUSED_R's δ pops all three stacks into the register positions allNone reads (δ audit in the inc 7d
header), so no stale-register divergence pattern exists. Case order follows rcases: (nil,nil,nil),
(nil,nil,cons), (nil,cons,nil), (nil,cons,cons), (cons,nil,nil), (cons,nil,cons), (cons,cons,nil),
(cons,cons,cons). -/
theorem wl_r_fused_step_cases (v : CCReg) (S : Fin 27 → List Bool) :
    ∃ (l' : Fin 168) (reg' : CCReg) (stk' : Fin 27 → List Bool),
      walkPhaseTM.step ⟨some (137 : Fin 168), v, S⟩ = some ⟨some l', reg', stk'⟩ ∧
      (l' = (140 : Fin 168) ∨
       (l' = (138 : Fin 168) ∧ wlDepletionR stk' < wlDepletionR S)) := by
  have hshape : S = wlFusedStk (S (17 : Fin 27)) (S (16 : Fin 27)) (S (14 : Fin 27)) S := by
    funext k
    by_cases h17 : k = (17 : Fin 27)
    · subst h17; simp [wlFusedStk]
    · by_cases h16 : k = (16 : Fin 27)
      · subst h16; simp [wlFusedStk, h17]
      · by_cases h14 : k = (14 : Fin 27)
        · subst h14; simp [wlFusedStk, h17, h16]
        · simp [wlFusedStk, h17, h16, h14]
  rw [hshape]
  generalize ha17 : S (17 : Fin 27) = A17
  generalize ha16 : S (16 : Fin 27) = A16
  generalize ha14 : S (14 : Fin 27) = A14
  rcases A17 with _ | ⟨x, a⟩ <;> rcases A16 with _ | ⟨y, b⟩ <;> rcases A14 with _ | ⟨z, c⟩
  · -- (nil, nil, nil): all-none → FIN_R(140). δ erases reg.A/B/C on empty pops, so the
    -- concrete-register battery fact applies by defeq.
    refine ⟨(140 : Fin 168), (none, none, none, v.2.2.2.1, v.2.2.2.2),
      wlFusedStk [] [] [] S, ?_, Or.inl rfl⟩
    exact wl_r_fused_allnone v S
  · -- (nil, nil, z::c): STR only → RETAIN_R(138), strict drop
    refine ⟨(138 : Fin 168), (none, none, some z, v.2.2.2.1, v.2.2.2.2),
      wlFusedStk [] [] c S, ?_, Or.inr ⟨rfl, ?_⟩⟩
    · exact wl_r_fused_str_only v z c S
    · simp [wlDepletionR_fusedStk]
  · -- (nil, y::b, nil): CONST only → RETAIN_R(138), strict drop
    refine ⟨(138 : Fin 168), (none, some y, none, v.2.2.2.1, v.2.2.2.2),
      wlFusedStk [] b [] S, ?_, Or.inr ⟨rfl, ?_⟩⟩
    · exact wl_r_fused_const_only v y b S
    · simp [wlDepletionR_fusedStk]
  · -- (nil, y::b, z::c): CONST+STR → RETAIN_R(138), strict drop
    refine ⟨(138 : Fin 168), (none, some y, some z, v.2.2.2.1, v.2.2.2.2),
      wlFusedStk [] b c S, ?_, Or.inr ⟨rfl, ?_⟩⟩
    · exact wl_r_fused_const_str v y z b c S
    · simp [wlDepletionR_fusedStk]; omega
  · -- (x::a, nil, nil): Ctr only → RETAIN_R(138), strict drop (inc 5d gap-fix fact)
    refine ⟨(138 : Fin 168), (some x, none, none, v.2.2.2.1, v.2.2.2.2),
      wlFusedStk a [] [] S, ?_, Or.inr ⟨rfl, ?_⟩⟩
    · exact wl_r_fused_passthrough_ctr v x a S
    · simp [wlDepletionR_fusedStk]
  · -- (x::a, nil, z::c): Ctr+STR → RETAIN_R(138), strict drop
    refine ⟨(138 : Fin 168), (some x, none, some z, v.2.2.2.1, v.2.2.2.2),
      wlFusedStk a [] c S, ?_, Or.inr ⟨rfl, ?_⟩⟩
    · exact wl_r_fused_ctr_str v x z a c S
    · simp [wlDepletionR_fusedStk]; omega
  · -- (x::a, y::b, nil): Ctr+CONST → RETAIN_R(138), strict drop
    refine ⟨(138 : Fin 168), (some x, some y, none, v.2.2.2.1, v.2.2.2.2),
      wlFusedStk a b [] S, ?_, Or.inr ⟨rfl, ?_⟩⟩
    · exact wl_r_fused_ctr_const v x y a b S
    · simp [wlDepletionR_fusedStk]; omega
  · -- (x::a, y::b, z::c): all nonempty → RETAIN_R(138), strict drop
    refine ⟨(138 : Fin 168), (some x, some y, some z, v.2.2.2.1, v.2.2.2.2),
      wlFusedStk a b c S, ?_, Or.inr ⟨rfl, ?_⟩⟩
    · exact wl_r_fused_some v x y z a b c S
    · simp [wlDepletionR_fusedStk]; omega

-- ---------- nested depletion WF assembly ----------

/-- **FUSED_R nested-depletion WF** — the §5.1 argument for region rDrain. Every FUSED_R config
reaches FIN_R(140). Strong induction on a bound above wlDepletionR: each FUSED step either exits
(one-step bridge) or drops the measure and routes back through the μ-neutral RETAIN_R→COMPUTE_R pair
to a FUSED config with strictly smaller depletion — the IH re-applies at the bound tied to the
original stack. Mirror of wl_b_fused_reaches_fin WITHOUT the reg.B threading (no phantom operand —
the routing ties carry no preservation conjunct). -/
theorem wl_r_fused_reaches_fin {cfg : walkPhaseTM.Cfg}
    (h41 : cfg.l = some (137 : Fin 168)) :
    wlReachesLabel (140 : Fin 168) cfg := by
  have key : ∀ (d : ℕ), ∀ (cfg' : walkPhaseTM.Cfg), cfg'.l = some (137 : Fin 168) →
      wlDepletionR cfg'.stk < d → wlReachesLabel (140 : Fin 168) cfg' := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro cfg' h41' hdep'
      rcases cfg' with ⟨l0, v, S⟩
      have hl0 : l0 = some (137 : Fin 168) := by simpa using h41'
      subst hl0
      obtain ⟨l', reg', stk', hstep, hdesc⟩ := wl_r_fused_step_cases v S
      cases hdesc with
      | inl hexit =>
        subst hexit
        exact wl_reaches_of_exit hstep rfl
      | inr hcont =>
        obtain ⟨h42', hdec⟩ := hcont
        subst h42'
        obtain ⟨reg₂, stk₂, hr1, hdep1⟩ := wl_r_retain_routes_compute reg' stk'
        obtain ⟨reg₃, stk₃, hr2, hdep2⟩ := wl_r_compute_routes_fused reg₂ stk₂
        have hlt : wlDepletionR stk₃ < wlDepletionR S := by rw [hdep2, hdep1]; exact hdec
        have hreach : wlReachesLabel (140 : Fin 168) ⟨some (137 : Fin 168), reg₃, stk₃⟩ :=
          ih (wlDepletionR S) hdep' ⟨some (137 : Fin 168), reg₃, stk₃⟩ rfl hlt
        exact wl_reaches_of_step hstep
          (wl_reaches_of_step hr1 (wl_reaches_of_step hr2 hreach))
  exact key (wlDepletionR cfg.stk + 1) cfg h41 (Nat.lt_succ_self _)

-- ---------- compute-phase headline ----------

/-- Compute-phase label membership for region rDrain (FUSED_R 137 / RETAIN_R 138 / COMPUTE_R 139) —
rides wlDepletionR rather than the chain lex order. Mirror of wlBComputeLabel. -/
def wlRComputeLabel (cfg : walkPhaseTM.Cfg) : Prop :=
  ∃ l : Fin 168, cfg.l = some l ∧ (l.val = 137 ∨ l.val = 138 ∨ l.val = 139)

/-- **rDrain compute-phase headline.** Every rDrain compute-phase config reaches FIN_R(140).
RETAIN_R/COMPUTE_R entry routes first (defeq-bridged application of the μ-routing ties), then the
FUSED_R nested-depletion assembly applies. REACHABILITY only — not a termination claim, not a
step-count bound (AC-5d); NO register precondition (unlike B's reg.B = none gate — FUSED_R pops all
three operand stacks into the positions allNone reads, δ audit in the inc 7d header). -/
theorem wl_r_compute_reaches_fin {cfg : walkPhaseTM.Cfg} (hcomp : wlRComputeLabel cfg) :
    wlReachesLabel (140 : Fin 168) cfg := by
  obtain ⟨l, hl, hrng⟩ := hcomp
  have hcases : l = (137 : Fin 168) ∨ l = (138 : Fin 168) ∨ l = (139 : Fin 168) := by
    rcases hrng with h | h | h
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))
  rcases hcases with rfl | rfl | rfl
  · -- FUSED_R(137)
    exact wl_r_fused_reaches_fin hl
  · -- RETAIN_R(138): route ×2 then FUSED assembly
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (138 : Fin 168) := by simpa using hl
    subst hl0
    obtain ⟨reg₂, stk₂, hr1, _⟩ := wl_r_retain_routes_compute v S
    obtain ⟨reg₃, stk₃, hr2, _⟩ := wl_r_compute_routes_fused reg₂ stk₂
    exact wl_reaches_of_step hr1
      (wl_reaches_of_step hr2
        (wl_r_fused_reaches_fin (cfg := ⟨some (137 : Fin 168), reg₃, stk₃⟩) rfl))
  · -- COMPUTE_R(139): route ×1 then FUSED assembly
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (139 : Fin 168) := by simpa using hl
    subst hl0
    obtain ⟨reg₃, stk₃, hr2, _⟩ := wl_r_compute_routes_fused v S
    exact wl_reaches_of_step hr2
      (wl_r_fused_reaches_fin (cfg := ⟨some (137 : Fin 168), reg₃, stk₃⟩) rfl)

#print axioms wl_r_fused_passthrough_ctr
#print axioms wlDepletionR_empty
#print axioms wlDepletionR_fusedStk
#print axioms wl_r_retain_routes_compute
#print axioms wl_r_compute_routes_fused
#print axioms wl_r_fused_step_cases
#print axioms wl_r_fused_reaches_fin
#print axioms wl_r_compute_reaches_fin
-- ================= B.2 inc 7e probe — rDrain cell-path reachability (Spec 1, item 2 CLOSE) =================
-- Mirror of inc 6j over the rDrain label layout: `wlRCellPathLabel` (compute 137–139 ∨ chain
-- 140–154 ∨ SKEL_R(157)) + the FIN_R→R_DRIVER bridge + the three-way cell dispatch. Closes Spec 1
-- item 2: every rDrain cell-path config reaches R_DRIVER(155).
--
-- Label layout (WalkPhase.lean δ audit): R_DRIVER(155) pops TMARK2@4 — some → SKEL_R(157) (next
-- cell), none → BASE_TT(156) (region end); SKEL_R(157) pushes the foldr skeleton and-tag [f,t,f]
-- onto O@18 and advances to FUSED_R(137) — the exact mirror of SKELETON_B(131) → FUSED_B(117).
--
-- NO register precondition (the structural difference vs B): wl_r_compute_reaches_fin (inc 7d) and
-- wl_r_chain_reaches_driver (inc 7c) both landed gate-free — FUSED_R pops all three operand stacks
-- into the positions allNone reads before branching, so no stale-register divergence pattern exists.
-- B's `var.2.1 = none` phantom-operand gate has no rDrain counterpart.
--
-- **Evidence gates respected (U-7 / §7).** REACHABILITY only — existence of an orbit landing at the
-- driver label; no numeric step bound (AC-5d), no termination claim.

/-- Cell-path label membership for region rDrain: compute phase (FUSED_R 137 / RETAIN_R 138 /
COMPUTE_R 139) ∨ chain cycle (FIN_R..E10_R = 140..154) ∨ SKEL_R(157). Mirror of wlBCellPathLabel. -/
def wlRCellPathLabel (cfg : walkPhaseTM.Cfg) : Prop :=
  wlRComputeLabel cfg ∨ wlRChainLabel cfg ∨ cfg.l = some (157 : Fin 168)

/-- **FIN_R → R_DRIVER bridge**: any config that reaches FIN_R(140) also reaches R_DRIVER(155).
    140 is an rDrain chain label, so the inc 7c chain WF leg goes straight to 155 from the
    intermediate config. Composition: extract the intermediate config at step N
    (`wl_orbit_label_eq_some`), apply `wl_r_chain_reaches_driver`, glue through `wl_orbit_add`.
    Mirror of wl_b_fin_reaches_driver (inc 6j). -/
theorem wl_r_fin_reaches_driver {cfg : walkPhaseTM.Cfg}
    (hfin : wlReachesLabel (140 : Fin 168) cfg) : wlReachesLabel (155 : Fin 168) cfg := by
  obtain ⟨N, hN⟩ := hfin
  obtain ⟨cN, horbitN, hcNl⟩ := wl_orbit_label_eq_some hN
  have hchainN : wlRChainLabel cN := ⟨(140 : Fin 168), hcNl, by decide⟩
  obtain ⟨M, hM⟩ := wl_r_chain_reaches_driver cN hchainN
  refine ⟨N + M, ?_⟩
  show (wlOrbit (N + M) cfg).bind (fun x => x.l) = some (155 : Fin 168)
  rw [wl_orbit_add horbitN]
  exact hM

/-- **rDrain cell-path reachability (closes Spec 1 item 2).** Every rDrain cell config reaches
    R_DRIVER(155). Case analysis over `wlRCellPathLabel`, mirror of `wl_b_cell_reaches_driver`
    (inc 6j): the compute phase (137–139) rides the inc 7d compute leg to FIN_R(140), then the
    FIN_R→R_DRIVER bridge; the chain cycle (140–154) rides the inc 7c chain WF directly; SKEL_R(157)
    steps into FUSED_R(137) with registers untouched (`wl_skel_r_step`, inc 5b — successor carries
    the same `v`) and rides the compute leg. NO register precondition — unlike B's reg.B = none
    phantom-operand gate (inc 6i), rDrain's FUSED_R pops all three operand stacks before allNone
    branches (δ audit, inc 7d header), so no gate exists to close at region entry. REACHABILITY
    only — no numeric step bound (AC-5d). -/
theorem wl_r_cell_reaches_driver {cfg : walkPhaseTM.Cfg}
    (hcell : wlRCellPathLabel cfg) :
    wlReachesLabel (155 : Fin 168) cfg := by
  rcases hcell with hcomp | hchain | h157
  · -- compute phase (137–139): inc 7d leg to FIN_R(140), then chain bridge
    exact wl_r_fin_reaches_driver (wl_r_compute_reaches_fin hcomp)
  · -- chain cycle (140–154): inc 7c WF straight to R_DRIVER(155)
    exact wl_r_chain_reaches_driver cfg hchain
  · -- SKEL_R(157): step into FUSED_R(137), registers untouched, then compute leg
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (157 : Fin 168) := by simpa using h157
    subst hl0
    have hstep := wl_skel_r_step v S
    exact wl_reaches_of_step hstep
      (wl_r_fin_reaches_driver
        (wl_r_compute_reaches_fin
          (cfg := ⟨some (137 : Fin 168), v,
            Function.update S (18 : Fin 27) (false :: true :: false :: S (18 : Fin 27))⟩)
          ⟨(137 : Fin 168), rfl, Or.inl rfl⟩))

#print axioms wlRCellPathLabel
#print axioms wl_r_fin_reaches_driver
#print axioms wl_r_cell_reaches_driver

-- ================= B.2 inc 8a — B fuel-slot invariance battery + generalized driver pops (Spec 1, item 4 first leg) =================
-- **What this increment lands.** The B-side of Spec 1 item 4 (fuel-slot invariance batteries),
-- mirror of the L slot-5 battery (inc 4s):
--   * `wl_bdriver_some_gen` / `wl_bdriver_none_step` — generalized driver pops for DRIVER_B(130)
--     on OPAQUE stacks: some → pop BRUN@7 into reg.1, advance SKELETON_B(131); none → push true
--     onto TMARK2@4 (the cells(R) = T+1 handoff marker), advance R-BRANCH(132). Direct mirrors of
--     wl_rdriver_some_gen / wl_rdriver_none_step (update-tower rewrite goal-side only, then δ by
--     rfl; explicit-lambda congrArg for the none-case goal-side connection).
--   * `wl_brun_inv_*` × 14 — per-step BRUN@7 invariance for EVERY B cell-path label: compute
--     cluster (FUSED_B 117, RETAIN_B 118, COMPUTE_B 119), chain advance (FIN_C 120, B1 123, B2
--     124, E6 125, E7 126, E9 128), chain drain (RESTORE_S 121, NEWCTR 122, E8 127, E10 129),
--     SKELETON_B 131. Each: any step from a label-N config preserves slot 7 — the fuel slot is
--     written ONLY by DRIVER_B(130)'s pop (δ audit: zero `push (7` / `pop (7` in the B section
--     outside the driver). With this battery, every cell-cycle step except the driver pop leaves
--     BRUN@7 untouched — the prerequisite for per-region fuel iteration (item 5): cells(B) = |BRUN|
--     visits, one marker consumed per cycle.
--
-- **Ride-don't-reconstruct.** Drain lemmas ride the inc 5f shaped facts (wl_b_restore_s/newctr/
-- e8/e10_some/none) via eta bridges + generalize/cases-src; E6/E7/E9 ride wl_b_e6_step/wl_b_e7_
-- step/wl_b_e9_step; SKELETON_B rides wl_skel_b_step; FUSED_B rides the inc 6i battery facts
-- (wl_bfused_allnone/str_only — concrete reg.B = none, so an ob case-split covers the phantom —
-- and wl_bfused_ctr_only/ctr_str — arbitrary v, reg.B carried through v.2.1); RETAIN_B/COMPUTE_B/
-- FIN_C/B1/B2 use fresh rfl step equations with towers copied verbatim from wl_b_retain_routes_
-- compute / wl_b_compute_routes_fused / inc 6f's advance battery (δ reduces on concrete registers).
--
-- **FUSED_B phantom note.** The allNone branch reads reg.B (not popped in region B). For the
-- (nil,nil) and (nil,cons) patterns with ob ≠ none the successor diverges from the concrete-reg.B
-- facts; those branches land inline rfl equations (δ erases reg.A/reg.C on empty pops, carries
-- reg.B, no push at label 117 — slot 7 untouched either way). The battery is gate-free: it holds
-- for ALL configs at label 117, unlike wl_b_fused_step_cases which needs the hb precondition for
-- its depletion-drop conjunct.
--
-- **Evidence gates respected (U-7 / §7).** Step-tie + invariance facts only — no reachability, no
-- termination claim, no step bound. Existence-only per AC-5d.

-- ---------- generalized driver pops (opaque stacks) ----------

/-- **B-driver fuel consumption, generalized to arbitrary stacks.** From ANY stack with BRUN@7 =
    marker :: bRest, one step at DRIVER_B(130) pops exactly that marker into reg.1, leaves TMARK2@4
    and all other slots/σ components untouched, and advances to SKELETON_B(131). Mirror of
    wl_rdriver_some_gen: update-tower rewrite goal-side only (rewriting INTO a hypothesis hits the
    Λ/Fin 168 implicit-transparency boundary), then δ evaluates by rfl. -/
theorem wl_bdriver_some_gen (v : CCReg) (marker : Bool) (bRest : List Bool)
    (stk : Fin 27 → List Bool) (h7 : stk (7 : Fin 27) = marker :: bRest) :
    walkPhaseTM.step ⟨some (130 : Fin 168), v, stk⟩ =
    some ⟨some (131 : Fin 168), (some marker, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update stk (7 : Fin 27) bRest⟩ := by
  have hupd : Function.update stk (7 : Fin 27) (marker :: bRest) = stk := by
    funext k
    by_cases hk : k = (7 : Fin 27) <;> simp [Function.update, hk, h7]
  rw [← hupd]
  rfl

/-- **B-driver exhaustion, generalized to arbitrary stacks.** From ANY config at DRIVER_B(130)
    with BRUN@7 = [], one step exists to R-BRANCH(132): reg.1 := none, BRUN@7 stays [], and a
    machine `true` marker is pushed onto TMARK2@4 — the cells(R) = T+1 handoff (wl_bdriver_none's
    region-specific "+1"). Unlike wl_rdriver_none_step the opaque-stack rfl route mis-elaborates
    here (δ's raw push reads the post-pop @4 through an update tower), so ride the shaped
    exhaustion fact wl_bdriver_none via pointwise shape equality instead. -/
theorem wl_bdriver_none_step {cfg : walkPhaseTM.Cfg} (h130 : cfg.l = some (130 : Fin 168))
    (h7 : cfg.stk (7 : Fin 27) = []) :
    ∃ c', walkPhaseTM.step cfg = some c' ∧ c'.l = some (132 : Fin 168) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (130 : Fin 168) := by simpa using h130
  subst hl0
  -- pointwise: S = wlBDrvStk [] (S 4) S (@7 reads [] via h7; @4 reads S 4; rest identical).
  -- The opaque-stack rfl route mis-elaborates here (δ's raw push reads the post-pop @4 through
  -- an update tower), so ride the shaped exhaustion fact wl_bdriver_none instead. Proof script:
  -- wlRSStk_eta idiom (simp only [def] first, then by_cases <;> chain); rcases leaves h7 at the
  -- unreduced projection form, hence h7'.
  have h7' : S (7 : Fin 27) = [] := h7
  have hshape : S = wlBDrvStk [] (S (4 : Fin 27)) S := by
    -- plain-binder key lemma: rcased S lives at walkPhaseTM.K, where simp cannot discharge the
    -- def-unfolded slot ifs; transport to S by defeq (wlRSStk_eta application pattern)
    have key : ∀ (T : Fin 27 → List Bool), T (7 : Fin 27) = [] →
        T = wlBDrvStk [] (T (4 : Fin 27)) T := by
      intro T hT
      funext k
      by_cases hk7 : k = (7 : Fin 27)
      · subst hk7; simp [wlBDrvStk, hT]
      · by_cases hk4 : k = (4 : Fin 27)
        · subst hk4; simp [wlBDrvStk, hk7]
        · simp [wlBDrvStk, hk7, hk4]
    exact key S h7'
  rw [hshape]
  -- shaped exhaustion fact: push true @4, goto R-BRANCH(132), reg.1 := none
  refine ⟨⟨some (132 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
    wlBDrvStk [] (true :: S (4 : Fin 27)) S⟩, ?_, rfl⟩
  exact wl_bdriver_none v (S (4 : Fin 27)) S

-- ---------- BRUN@7 invariance battery: compute cluster ----------

/-- **BRUN@7 invariance — FUSED_B(117).** Any step from a label-117 config preserves slot 7 (BRUN):
    δ at 117 is pop/pop/branch/goto with NO push combinator — every successor stack is a
    wlBFusedStk form (slots 17/14 only) or S itself. GATE-FREE: unlike wl_b_fused_step_cases (which
    needs reg.B = none for its depletion-drop conjunct), the allNone branch's reg.B read affects
    only the successor LABEL/register, never slot 7 — the (nil,nil)/(nil,cons) patterns with ob ≠
    none land inline rfl equations. Proof: mirror-shape rewrite + generalize + emptiness rcases
    (wl_b_fused_step_cases mechanics), facts from the inc 6i battery where applicable. -/
theorem wl_brun_inv_fused {cfg cfg' : walkPhaseTM.Cfg} (h117 : cfg.l = some (117 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.stk (7 : Fin 27) = cfg.stk (7 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (117 : Fin 168) := by simpa using h117
  subst hl0
  rcases v with ⟨oa, ob, oc, cS, cC⟩
  -- mirror-shape rewrite (wl_b_fused_step_cases mechanics): shape at actual slot values = S.
  -- Plain-binder key lemma + defeq transport: rcased S lives at walkPhaseTM.K, where simp cannot
  -- discharge the def-unfolded slot ifs (step_cases proves this at a bare Fin-27 binder).
  have hshape : S = wlBFusedStk (S (17 : Fin 27)) (S (14 : Fin 27)) S := by
    have key : ∀ (T : Fin 27 → List Bool),
        T = wlBFusedStk (T (17 : Fin 27)) (T (14 : Fin 27)) T := by
      intro T
      funext k
      by_cases h17 : k = (17 : Fin 27)
      · subst h17; simp [wlBFusedStk]
      · by_cases h14 : k = (14 : Fin 27)
        · subst h14; simp [wlBFusedStk, h17]
        · simp [wlBFusedStk, h17, h14]
    exact key S
  rw [hshape] at hstep
  generalize ha17 : S (17 : Fin 27) = A17 at hstep
  generalize ha14 : S (14 : Fin 27) = A14 at hstep
  rcases A17 with _ | ⟨x, a⟩ <;> rcases A14 with _ | ⟨z, c⟩
  · -- (nil, nil): allNone reads reg.B — case-split on ob (the phantom)
    cases ob with
    | none =>
      have hf := wl_bfused_allnone cS cC S
      have hc' : cfg' = (⟨some (120 : Fin 168), (none, none, none, cS, cC),
          wlBFusedStk [] [] S⟩ : walkPhaseTM.Cfg) := Option.some.inj (Eq.trans hstep.symm hf)
      subst hc'
      rfl
    | some b =>
      -- reg.B ≠ none: allNone's reg.B arm fails → RETAIN_B(118); δ erases reg.A/reg.C on empty
      -- pops, carries reg.B; raw successor stack = update-tower write-backs (wl_bfused_allnone's
      -- proof shape); the slot-7 read reduces through the towers by rfl (7 ∉ {14, 17})
      have hred : walkPhaseTM.step (⟨some (117 : Fin 168), (oa, some b, oc, cS, cC),
          wlBFusedStk [] [] S⟩ : walkPhaseTM.Cfg) =
          some ⟨some (118 : Fin 168), (none, some b, none, cS, cC),
            Function.update (Function.update (wlBFusedStk [] [] S) (17 : Fin 27) [])
              (14 : Fin 27) []⟩ := rfl
      have hc' : cfg' = (⟨some (118 : Fin 168), (none, some b, none, cS, cC),
          Function.update (Function.update (wlBFusedStk [] [] S) (17 : Fin 27) [])
            (14 : Fin 27) []⟩ : walkPhaseTM.Cfg) := Option.some.inj (Eq.trans hstep.symm hred)
      subst hc'
      rfl
  · -- (nil, cons): STR only → RETAIN_B(118); str_only is concrete reg.B = none — case-split on ob
    cases ob with
    | none =>
      have hf := wl_bfused_str_only cS cC z c S
      have hc' : cfg' = (⟨some (118 : Fin 168), (none, none, some z, cS, cC),
          wlBFusedStk [] c S⟩ : walkPhaseTM.Cfg) := Option.some.inj (Eq.trans hstep.symm hf)
      subst hc'
      rfl
    | some b =>
      -- STR pop nonempty → reg.C := some z regardless of ob; allNone false (C' arm) → RETAIN_B(118);
      -- raw successor stack = update-tower write-backs (wl_bfused_str_only's proof shape)
      have hred : walkPhaseTM.step (⟨some (117 : Fin 168), (oa, some b, oc, cS, cC),
          wlBFusedStk [] (z :: c) S⟩ : walkPhaseTM.Cfg) =
          some ⟨some (118 : Fin 168), (none, some b, some z, cS, cC),
            Function.update (Function.update (wlBFusedStk [] (z :: c) S) (17 : Fin 27) [])
              (14 : Fin 27) c⟩ := rfl
      have hc' : cfg' = (⟨some (118 : Fin 168), (none, some b, some z, cS, cC),
          Function.update (Function.update (wlBFusedStk [] (z :: c) S) (17 : Fin 27) [])
            (14 : Fin 27) c⟩ : walkPhaseTM.Cfg) := Option.some.inj (Eq.trans hstep.symm hred)
      subst hc'
      rfl
  · -- (cons, nil): Ctr only → RETAIN_B(118); ctr_only takes arbitrary v (reg.B carried through)
    have hf := wl_bfused_ctr_only (oa, ob, oc, cS, cC) x a S
    have hc' : cfg' = (⟨some (118 : Fin 168), (some x, ob, none, cS, cC),
        wlBFusedStk a [] S⟩ : walkPhaseTM.Cfg) := Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl
  · -- (cons, cons): both nonempty → RETAIN_B(118); ctr_str takes arbitrary v
    have hf := wl_bfused_ctr_str (oa, ob, oc, cS, cC) x z a c S
    have hc' : cfg' = (⟨some (118 : Fin 168), (some x, ob, some z, cS, cC),
        wlBFusedStk a c S⟩ : walkPhaseTM.Cfg) := Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl

/-- **BRUN@7 invariance — RETAIN_B(118).** Any step from a label-118 config preserves slot 7: pushes
    at 19/22 always, plus 25 when reg.C is some; register preserved; → COMPUTE_B(119). Proof: 4-way
    register split (rcases on the A/C Option components), per-branch successor tower by rfl (same
    towers as wl_b_retain_routes_compute's branches), slot 7 by rfl. -/
theorem wl_brun_inv_retain {cfg cfg' : walkPhaseTM.Cfg} (h118 : cfg.l = some (118 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.stk (7 : Fin 27) = cfg.stk (7 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (118 : Fin 168) := by simpa using h118
  subst hl0
  rcases v with ⟨oa, ob, oc, cS, cC⟩
  rcases oa with _ | x <;> rcases oc with _ | z
  · -- A=none, C=none: pushes @19 ← false, @22 ← false; no Rs push → COMPUTE_B(119)
    have hred : walkPhaseTM.step (⟨some (118 : Fin 168), (none, ob, none, cS, cC), S⟩ : walkPhaseTM.Cfg) =
        some ⟨some (119 : Fin 168), (none, ob, none, cS, cC),
          Function.update (Function.update S (19 : Fin 27) (false :: S (19 : Fin 27)))
            (22 : Fin 27) (false :: S (22 : Fin 27))⟩ := rfl
    have hc' : cfg' = (⟨some (119 : Fin 168), (none, ob, none, cS, cC),
        Function.update (Function.update S (19 : Fin 27) (false :: S (19 : Fin 27)))
          (22 : Fin 27) (false :: S (22 : Fin 27))⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hred)
    subst hc'
    rfl
  · -- A=none, C=some z: + Rs@25 ← z push
    have hred : walkPhaseTM.step (⟨some (118 : Fin 168), (none, ob, some z, cS, cC), S⟩ : walkPhaseTM.Cfg) =
        some ⟨some (119 : Fin 168), (none, ob, some z, cS, cC),
          Function.update (Function.update (Function.update S (19 : Fin 27) (false :: S (19 : Fin 27)))
              (22 : Fin 27) (false :: S (22 : Fin 27)))
            (25 : Fin 27) (z :: S (25 : Fin 27))⟩ := rfl
    have hc' : cfg' = (⟨some (119 : Fin 168), (none, ob, some z, cS, cC),
        Function.update (Function.update (Function.update S (19 : Fin 27) (false :: S (19 : Fin 27)))
            (22 : Fin 27) (false :: S (22 : Fin 27)))
          (25 : Fin 27) (z :: S (25 : Fin 27))⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hred)
    subst hc'
    rfl
  · -- A=some x, C=none: H ← x
    have hred : walkPhaseTM.step (⟨some (118 : Fin 168), (some x, ob, none, cS, cC), S⟩ : walkPhaseTM.Cfg) =
        some ⟨some (119 : Fin 168), (some x, ob, none, cS, cC),
          Function.update (Function.update S (19 : Fin 27) (x :: S (19 : Fin 27)))
            (22 : Fin 27) (false :: S (22 : Fin 27))⟩ := rfl
    have hc' : cfg' = (⟨some (119 : Fin 168), (some x, ob, none, cS, cC),
        Function.update (Function.update S (19 : Fin 27) (x :: S (19 : Fin 27)))
          (22 : Fin 27) (false :: S (22 : Fin 27))⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hred)
    subst hc'
    rfl
  · -- A=some x, C=some z: H ← x, Rs@25 ← z
    have hred : walkPhaseTM.step (⟨some (118 : Fin 168), (some x, ob, some z, cS, cC), S⟩ : walkPhaseTM.Cfg) =
        some ⟨some (119 : Fin 168), (some x, ob, some z, cS, cC),
          Function.update (Function.update (Function.update S (19 : Fin 27) (x :: S (19 : Fin 27)))
              (22 : Fin 27) (false :: S (22 : Fin 27)))
            (25 : Fin 27) (z :: S (25 : Fin 27))⟩ := rfl
    have hc' : cfg' = (⟨some (119 : Fin 168), (some x, ob, some z, cS, cC),
        Function.update (Function.update (Function.update S (19 : Fin 27) (x :: S (19 : Fin 27)))
            (22 : Fin 27) (false :: S (22 : Fin 27)))
          (25 : Fin 27) (z :: S (25 : Fin 27))⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hred)
    subst hc'
    rfl

/-- **BRUN@7 invariance — COMPUTE_B(119).** Any step from a label-119 config preserves slot 7: the
    push touches SumC@21 only; registers loaded (c4/c5 written); → FUSED_B(117). No register branch
    in δ, so the step equation is a single rfl on symbolic v with the wl_b_compute_routes_fused
    witness copied verbatim. -/
theorem wl_brun_inv_compute {cfg cfg' : walkPhaseTM.Cfg} (h119 : cfg.l = some (119 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.stk (7 : Fin 27) = cfg.stk (7 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (119 : Fin 168) := by simpa using h119
  subst hl0
  have hred : walkPhaseTM.step (⟨some (119 : Fin 168), v, S⟩ : walkPhaseTM.Cfg) =
      some ⟨some (117 : Fin 168), (v.1, v.2.1, v.2.2.1, false, faCarryO v.1 v.2.2.1 v.2.2.2.2),
        Function.update S (21 : Fin 27) (faSumO v.1 v.2.2.1 v.2.2.2.2 :: S (21 : Fin 27))⟩ := rfl
  have hc' : cfg' = (⟨some (117 : Fin 168), (v.1, v.2.1, v.2.2.1, false, faCarryO v.1 v.2.2.1 v.2.2.2.2),
      Function.update S (21 : Fin 27) (faSumO v.1 v.2.2.1 v.2.2.2.2 :: S (21 : Fin 27))⟩ :
      walkPhaseTM.Cfg) := Option.some.inj (Eq.trans hstep.symm hred)
  subst hc'
  rfl

-- ---------- BRUN@7 invariance battery: chain advance labels ----------

/-- **BRUN@7 invariance — FIN_C(120).** Any step from a label-120 config preserves slot 7: the
    D-branch pushes true→SumC@21 at most. Proof: rcases + cases on the D carry, per-branch rfl
    successor (inc 6f advance battery literals), slot 7 by rfl. -/
theorem wl_brun_inv_fin_c {cfg cfg' : walkPhaseTM.Cfg} (h120 : cfg.l = some (120 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.stk (7 : Fin 27) = cfg.stk (7 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (120 : Fin 168) := by simpa using h120
  subst hl0
  rcases v with ⟨A, B, C, D4, E⟩
  cases E with
  | false =>
    have hred : walkPhaseTM.step (⟨some (120 : Fin 168), (A, B, C, D4, false), S⟩ : walkPhaseTM.Cfg) =
        some ⟨some (121 : Fin 168), (A, B, C, D4, false), S⟩ := rfl
    have hc' : cfg' = (⟨some (121 : Fin 168), (A, B, C, D4, false), S⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hred)
    subst hc'
    rfl
  | true =>
    have hred : walkPhaseTM.step (⟨some (120 : Fin 168), (A, B, C, D4, true), S⟩ : walkPhaseTM.Cfg) =
        some ⟨some (121 : Fin 168), (A, B, C, D4, true),
          Function.update S (21 : Fin 27) (true :: S (21 : Fin 27))⟩ := rfl
    have hc' : cfg' = (⟨some (121 : Fin 168), (A, B, C, D4, true),
        Function.update S (21 : Fin 27) (true :: S (21 : Fin 27))⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hred)
    subst hc'
    rfl

/-- **BRUN@7 invariance — B1(123).** Cell-and tag [f,t,f] → O@18; goto B2(124). Unconditional
    constant push — single rfl step equation (inc 6f advance battery literal), slot 7 by rfl. -/
theorem wl_brun_inv_b1 {cfg cfg' : walkPhaseTM.Cfg} (h123 : cfg.l = some (123 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.stk (7 : Fin 27) = cfg.stk (7 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (123 : Fin 168) := by simpa using h123
  subst hl0
  have hred : walkPhaseTM.step (⟨some (123 : Fin 168), v, S⟩ : walkPhaseTM.Cfg) =
      some ⟨some (124 : Fin 168), v,
        Function.update
          (Function.update
            (Function.update S (18 : Fin 27) (false :: S (18 : Fin 27)))
            (18 : Fin 27) (true :: false :: S (18 : Fin 27)))
          (18 : Fin 27) (false :: true :: false :: S (18 : Fin 27))⟩ := rfl
  have hc' : cfg' = (⟨some (124 : Fin 168), v,
      Function.update
        (Function.update
          (Function.update S (18 : Fin 27) (false :: S (18 : Fin 27)))
          (18 : Fin 27) (true :: false :: S (18 : Fin 27)))
        (18 : Fin 27) (false :: true :: false :: S (18 : Fin 27))⟩ : walkPhaseTM.Cfg) :=
    Option.some.inj (Eq.trans hstep.symm hred)
  subst hc'
  rfl

/-- **BRUN@7 invariance — B2(124).** tt literal [t,f,f] → O@18; goto E6(125). Unconditional constant
    push — single rfl step equation, slot 7 by rfl. -/
theorem wl_brun_inv_b2 {cfg cfg' : walkPhaseTM.Cfg} (h124 : cfg.l = some (124 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.stk (7 : Fin 27) = cfg.stk (7 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (124 : Fin 168) := by simpa using h124
  subst hl0
  have hred : walkPhaseTM.step (⟨some (124 : Fin 168), v, S⟩ : walkPhaseTM.Cfg) =
      some ⟨some (125 : Fin 168), v,
        Function.update
          (Function.update
            (Function.update S (18 : Fin 27) (true :: S (18 : Fin 27)))
            (18 : Fin 27) (false :: true :: S (18 : Fin 27)))
          (18 : Fin 27) (false :: false :: true :: S (18 : Fin 27))⟩ := rfl
  have hc' : cfg' = (⟨some (125 : Fin 168), v,
      Function.update
        (Function.update
          (Function.update S (18 : Fin 27) (true :: S (18 : Fin 27)))
          (18 : Fin 27) (false :: true :: S (18 : Fin 27)))
        (18 : Fin 27) (false :: false :: true :: S (18 : Fin 27))⟩ : walkPhaseTM.Cfg) :=
    Option.some.inj (Eq.trans hstep.symm hred)
  subst hc'
  rfl

/-- **BRUN@7 invariance — E6(125).** not tag [f,f,t] → O@18; goto E7(126). Rides wl_b_e6_step
    (inc 5b), slot 7 by rfl. -/
theorem wl_brun_inv_e6 {cfg cfg' : walkPhaseTM.Cfg} (h125 : cfg.l = some (125 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.stk (7 : Fin 27) = cfg.stk (7 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (125 : Fin 168) := by simpa using h125
  subst hl0
  have hf := wl_b_e6_step v S
  have hc' : cfg' = (⟨some (126 : Fin 168), v,
      Function.update S (18 : Fin 27) (true :: false :: false :: S (18 : Fin 27))⟩ :
      walkPhaseTM.Cfg) := Option.some.inj (Eq.trans hstep.symm hf)
  subst hc'
  rfl

/-- **BRUN@7 invariance — E7(126).** head var tag [f,f,f] → O@18; goto E8(127). Rides wl_b_e7_step
    (inc 5b), slot 7 by rfl. -/
theorem wl_brun_inv_e7 {cfg cfg' : walkPhaseTM.Cfg} (h126 : cfg.l = some (126 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.stk (7 : Fin 27) = cfg.stk (7 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (126 : Fin 168) := by simpa using h126
  subst hl0
  have hf := wl_b_e7_step v S
  have hc' : cfg' = (⟨some (127 : Fin 168), v,
      Function.update S (18 : Fin 27) (false :: false :: false :: S (18 : Fin 27))⟩ :
      walkPhaseTM.Cfg) := Option.some.inj (Eq.trans hstep.symm hf)
  subst hc'
  rfl

/-- **BRUN@7 invariance — E9(128).** lenPref terminator t → O@18; goto E10(129). Rides wl_b_e9_step
    (inc 5b), slot 7 by rfl. -/
theorem wl_brun_inv_e9 {cfg cfg' : walkPhaseTM.Cfg} (h128 : cfg.l = some (128 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.stk (7 : Fin 27) = cfg.stk (7 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (128 : Fin 168) := by simpa using h128
  subst hl0
  have hf := wl_b_e9_step v S
  have hc' : cfg' = (⟨some (129 : Fin 168), v,
      Function.update S (18 : Fin 27) (true :: S (18 : Fin 27))⟩ : walkPhaseTM.Cfg) :=
    Option.some.inj (Eq.trans hstep.symm hf)
  subst hc'
  rfl

-- ---------- BRUN@7 invariance battery: chain drain labels ----------

/-- **BRUN@7 invariance — RESTORE_S(121).** Drain pops Rs@25 → pushes b onto STR@14 (self-loop) or
    advances to NEWCTR(122); slot 7 untouched. Rides the inc 5f shaped facts via wlRSStk_eta +
    generalize/cases-src (inc 4s chunk-2 mechanics). -/
theorem wl_brun_inv_restore_s {cfg cfg' : walkPhaseTM.Cfg} (h121 : cfg.l = some (121 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.stk (7 : Fin 27) = cfg.stk (7 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (121 : Fin 168) := by simpa using h121
  subst hl0
  have heta : wlRSStk (S (25 : Fin 27)) (S (14 : Fin 27)) S = S := wlRSStk_eta S
  rw [← heta] at hstep
  generalize hs : S (25 : Fin 27) = src at hstep
  cases src with
  | nil =>
    have hf := wl_b_restore_s_none v (S (14 : Fin 27)) S
    have hc' : cfg' = (⟨some (122 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlRSStk [] (S (14 : Fin 27)) S⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl
  | cons b rest =>
    have hf := wl_b_restore_s_some v b rest (S (14 : Fin 27)) S
    have hc' : cfg' = (⟨some (121 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlRSStk rest (b :: S (14 : Fin 27)) S⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl

/-- **BRUN@7 invariance — NEWCTR(122).** Drain pops SumC@21 → pushes b onto Ctr@17 (self-loop, carry
    reset on some) or advances to B1(123) with carries false/false; slot 7 untouched. Rides the inc
    5f shaped facts via wlNCStk_eta + generalize/cases-src. -/
theorem wl_brun_inv_newctr {cfg cfg' : walkPhaseTM.Cfg} (h122 : cfg.l = some (122 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.stk (7 : Fin 27) = cfg.stk (7 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (122 : Fin 168) := by simpa using h122
  subst hl0
  have heta : wlNCStk (S (21 : Fin 27)) (S (17 : Fin 27)) S = S := wlNCStk_eta S
  rw [← heta] at hstep
  generalize hs : S (21 : Fin 27) = src at hstep
  cases src with
  | nil =>
    have hf := wl_b_newctr_none v (S (17 : Fin 27)) S
    have hc' : cfg' = (⟨some (123 : Fin 168), (none, v.2.1, v.2.2.1, false, false),
        wlNCStk [] (S (17 : Fin 27)) S⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl
  | cons b rest =>
    have hf := wl_b_newctr_some v b rest (S (17 : Fin 27)) S
    have hc' : cfg' = (⟨some (122 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlNCStk rest (b :: S (17 : Fin 27)) S⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl

/-- **BRUN@7 invariance — E8(127).** Drain pops lenH@22 → pushes constant false onto O@18 (self-loop)
    or advances to E9(128); slot 7 untouched. Rides the inc 5f shaped facts via wlE8Stk_eta +
    generalize/cases-src. -/
theorem wl_brun_inv_e8 {cfg cfg' : walkPhaseTM.Cfg} (h127 : cfg.l = some (127 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.stk (7 : Fin 27) = cfg.stk (7 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (127 : Fin 168) := by simpa using h127
  subst hl0
  have heta : wlE8Stk (S (22 : Fin 27)) (S (18 : Fin 27)) S = S := wlE8Stk_eta S
  rw [← heta] at hstep
  generalize hs : S (22 : Fin 27) = src at hstep
  cases src with
  | nil =>
    have hf := wl_b_e8_none v (S (18 : Fin 27)) S
    have hc' : cfg' = (⟨some (128 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlE8Stk [] (S (18 : Fin 27)) S⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl
  | cons b rest =>
    have hf := wl_b_e8_some v b rest (S (18 : Fin 27)) S
    have hc' : cfg' = (⟨some (127 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlE8Stk rest (false :: S (18 : Fin 27)) S⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl

/-- **BRUN@7 invariance — E10(129).** Drain pops head@19 → pushes popped digit onto O@18 (self-loop)
    or EXITS to DRIVER_B(130) on exhaustion; slot 7 untouched either way. Rides the inc 5f shaped
    facts via wlE10Stk_eta + generalize/cases-src. -/
theorem wl_brun_inv_e10 {cfg cfg' : walkPhaseTM.Cfg} (h129 : cfg.l = some (129 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.stk (7 : Fin 27) = cfg.stk (7 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (129 : Fin 168) := by simpa using h129
  subst hl0
  have heta : wlE10Stk (S (19 : Fin 27)) (S (18 : Fin 27)) S = S := wlE10Stk_eta S
  rw [← heta] at hstep
  generalize hs : S (19 : Fin 27) = src at hstep
  cases src with
  | nil =>
    have hf := wl_b_e10_none v (S (18 : Fin 27)) S
    have hc' : cfg' = (⟨some (130 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlE10Stk [] (S (18 : Fin 27)) S⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl
  | cons b rest =>
    have hf := wl_b_e10_some v b rest (S (18 : Fin 27)) S
    have hc' : cfg' = (⟨some (129 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlE10Stk rest (b :: S (18 : Fin 27)) S⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl

-- ---------- BRUN@7 invariance battery: skeleton ----------

/-- **BRUN@7 invariance — SKELETON_B(131).** Any step from a label-131 config preserves slot 7: folds
    the [f,t,f] and-tag onto O@18; → FUSED_B(117). Arbitrary-stack fact — rides wl_skel_b_step
    (inc 5a), slot 7 by rfl. With this lemma, EVERY B cell-path label (117–129, 131) has per-step
    BRUN@7 invariance — the battery's coverage goal; the unified orbit-level lift and the rDrain
    @4 mirror are follow-up legs (item 4 second inc / item 5). -/
theorem wl_brun_inv_skeleton {cfg cfg' : walkPhaseTM.Cfg} (h131 : cfg.l = some (131 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.stk (7 : Fin 27) = cfg.stk (7 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (131 : Fin 168) := by simpa using h131
  subst hl0
  have hf := wl_skel_b_step v S
  have hc' : cfg' = (⟨some (117 : Fin 168), v,
      Function.update S (18 : Fin 27) (false :: true :: false :: S (18 : Fin 27))⟩ :
      walkPhaseTM.Cfg) := Option.some.inj (Eq.trans hstep.symm hf)
  subst hc'
  rfl

#print axioms wl_bdriver_some_gen
#print axioms wl_bdriver_none_step
#print axioms wl_brun_inv_fused
#print axioms wl_brun_inv_retain
#print axioms wl_brun_inv_compute
#print axioms wl_brun_inv_fin_c
#print axioms wl_brun_inv_b1
#print axioms wl_brun_inv_b2
#print axioms wl_brun_inv_e6
#print axioms wl_brun_inv_e7
#print axioms wl_brun_inv_e9
#print axioms wl_brun_inv_restore_s
#print axioms wl_brun_inv_newctr
#print axioms wl_brun_inv_e8
#print axioms wl_brun_inv_e10
#print axioms wl_brun_inv_skeleton

-- ================= B.2 inc 8b — rDrain TMARK2@4 fuel-slot invariance battery (Spec 1, item 4 second leg) =================
-- **What this increment lands.** The rDrain side of Spec 1 item 4 (fuel-slot invariance batteries),
-- mirror of inc 8a's BRUN@7 battery over the rDrain cell path: `wl_tmark2_inv_*` × 19 — per-step
-- TMARK2@4 invariance for EVERY rDrain cell-path label: compute cluster (FUSED_R 137, RETAIN_R 138,
-- COMPUTE_R 139), chain advance (FIN_R 140, FIN_C_R 141, E1 145, E2 146, E4 148, E6 150, E7 151,
-- E9 153), chain drain (RESTORE_C_R 142, RESTORE_S_R 143, NEWCTR_R 144, E3 147, E5 149, E8 152,
-- E10_R 154), SKEL_R 157. Each: any step from a label-N config preserves slot 4 — the fuel slot is
-- written ONLY by R_DRIVER(155)'s pop (δ audit: the other slot-4 ops live at labels 26/28/130 —
-- regions A/prelude/B-boundary, outside the rDrain cell path). With this battery, every cell-cycle
-- step except the driver pop leaves TMARK2@4 untouched — the prerequisite for per-region fuel
-- iteration (item 5): cells(R) = |TMARK2| visits, one marker consumed per cycle. The generalized
-- driver pops already landed (wl_rdriver_some_gen / wl_rdriver_none_step, inc 6b).
--
-- **Ride-don't-reconstruct.** FUSED_R rides the inc 5d shaped battery facts (wl_r_fused_allnone/
-- str_only/const_only/const_str/passthrough_ctr/ctr_str/ctr_const/some) via mirror-shape rewrite +
-- generalize ×3 + rcases emptiness; RETAIN_R uses fresh rfl step equations with the eight branch
-- towers copied verbatim from wl_r_retain_routes_compute; COMPUTE_R rides a single rfl with the
-- wl_r_compute_routes_fused witness; FIN_R/FIN_C_R ride wl_r_fin_true/false and wl_r_fin_c_true/
-- false on register branches; E1/E2/E4/E6/E7/E9/SKEL_R ride the inc 5e arbitrary-stack step facts;
-- the seven drain labels ride the inc 5c shaped facts via eta bridges + generalize/cases-src.
--
-- **No phantom-operand complication (the structural difference vs B).** B's FUSED_B battery needed
-- reg.B side-branches because allNone reads a register region B never pops into; rDrain's FUSED_R
-- δ pops all three operands (Ctr@17/CONST@16/STR@14) into the positions allNone reads before
-- branching, so the eight emptiness patterns land gate-free with no register side-branches.
--
-- **Evidence gates respected (U-7 / §7).** Step-tie + invariance facts only — no reachability, no
-- termination claim, no step bound. Existence-only per AC-5d.

/-- **TMARK2@4 invariance — FUSED_R(137).** Any step from a label-137 config preserves slot 4 (TMARK2): δ at 137 is pop/pop/pop/branch/goto with NO push combinator — every successor stack is a wlFusedStk form (slots 17/16/14 only) or S itself. GATE-FREE and phantom-free (unlike B's FUSED_B): rDrain's δ pops all three operands into the positions allNone reads before branching (δ audit, inc 7d header), so the eight emptiness patterns ride the inc 5d battery facts directly — no reg.B side-branches. Proof: mirror-shape rewrite + plain-binder key lemma + defeq transport (inc 8a K-domain trap), generalize ×3 + rcases emptiness, facts via Option.some.inj; slot 4 by rfl (4 ∉ {17,16,14}). -/

theorem wl_tmark2_inv_fused {cfg cfg' : walkPhaseTM.Cfg} (h137 : cfg.l = some (137 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (137 : Fin 168) := by simpa using h137
  subst hl0
  -- mirror-shape rewrite (wl_r_fused_step_cases mechanics): shape at actual slot values = S.
  -- Plain-binder key lemma + defeq transport: rcased S lives at walkPhaseTM.K, where simp cannot
  -- discharge the def-unfolded slot ifs (inc 8a K-domain trap).
  have hshape : S = wlFusedStk (S (17 : Fin 27)) (S (16 : Fin 27)) (S (14 : Fin 27)) S := by
    have key : ∀ (T : Fin 27 → List Bool),
        T = wlFusedStk (T (17 : Fin 27)) (T (16 : Fin 27)) (T (14 : Fin 27)) T := by
      intro T
      funext k
      by_cases h17 : k = (17 : Fin 27)
      · subst h17; simp [wlFusedStk]
      · by_cases h16 : k = (16 : Fin 27)
        · subst h16; simp [wlFusedStk, h17]
        · by_cases h14 : k = (14 : Fin 27)
          · subst h14; simp [wlFusedStk, h17, h16]
          · simp [wlFusedStk, h17, h16, h14]
    exact key S
  rw [hshape] at hstep
  generalize ha17 : S (17 : Fin 27) = A17 at hstep
  generalize ha16 : S (16 : Fin 27) = A16 at hstep
  generalize ha14 : S (14 : Fin 27) = A14 at hstep
  rcases A17 with _ | ⟨x, a⟩ <;> rcases A16 with _ | ⟨y, b⟩ <;> rcases A14 with _ | ⟨z, c⟩
  · -- (nil, nil, nil): allNone → FIN_R(140); stack wlFusedStk [] [] [] S — slot 4 by rfl
    have hf := wl_r_fused_allnone v S
    have hc' : cfg' = (⟨some (140 : Fin 168), (none, none, none, v.2.2.2.1, v.2.2.2.2),
        wlFusedStk [] [] [] S⟩ : walkPhaseTM.Cfg) := Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl
  · -- (nil, nil, z::c): STR only → RETAIN_R(138)
    have hf := wl_r_fused_str_only v z c S
    have hc' : cfg' = (⟨some (138 : Fin 168), (none, none, some z, v.2.2.2.1, v.2.2.2.2),
        wlFusedStk [] [] c S⟩ : walkPhaseTM.Cfg) := Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl
  · -- (nil, y::b, nil): CONST only → RETAIN_R(138)
    have hf := wl_r_fused_const_only v y b S
    have hc' : cfg' = (⟨some (138 : Fin 168), (none, some y, none, v.2.2.2.1, v.2.2.2.2),
        wlFusedStk [] b [] S⟩ : walkPhaseTM.Cfg) := Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl
  · -- (nil, y::b, z::c): CONST+STR → RETAIN_R(138)
    have hf := wl_r_fused_const_str v y z b c S
    have hc' : cfg' = (⟨some (138 : Fin 168), (none, some y, some z, v.2.2.2.1, v.2.2.2.2),
        wlFusedStk [] b c S⟩ : walkPhaseTM.Cfg) := Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl
  · -- (x::a, nil, nil): Ctr only → RETAIN_R(138); inc 5d gap-fix fact
    have hf := wl_r_fused_passthrough_ctr v x a S
    have hc' : cfg' = (⟨some (138 : Fin 168), (some x, none, none, v.2.2.2.1, v.2.2.2.2),
        wlFusedStk a [] [] S⟩ : walkPhaseTM.Cfg) := Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl
  · -- (x::a, nil, z::c): Ctr+STR → RETAIN_R(138)
    have hf := wl_r_fused_ctr_str v x z a c S
    have hc' : cfg' = (⟨some (138 : Fin 168), (some x, none, some z, v.2.2.2.1, v.2.2.2.2),
        wlFusedStk a [] c S⟩ : walkPhaseTM.Cfg) := Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl
  · -- (x::a, y::b, nil): Ctr+CONST → RETAIN_R(138)
    have hf := wl_r_fused_ctr_const v x y a b S
    have hc' : cfg' = (⟨some (138 : Fin 168), (some x, some y, none, v.2.2.2.1, v.2.2.2.2),
        wlFusedStk a b [] S⟩ : walkPhaseTM.Cfg) := Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl
  · -- (x::a, y::b, z::c): all nonempty → RETAIN_R(138)
    have hf := wl_r_fused_some v x y z a b c S
    have hc' : cfg' = (⟨some (138 : Fin 168), (some x, some y, some z, v.2.2.2.1, v.2.2.2.2),
        wlFusedStk a b c S⟩ : walkPhaseTM.Cfg) := Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl


/-- **TMARK2@4 invariance — RETAIN_R(138).** Any step from a label-138 config preserves slot 4: pushes at 19/22 always, plus 24 when reg.B is some, plus 25 when reg.C is some; registers preserved; → COMPUTE_R(139). Proof: 8-way register split (rcases on the A/B/C Option components), per-branch successor tower by rfl (same towers as wl_r_retain_routes_compute's branches), slot 4 by rfl. -/

theorem wl_tmark2_inv_retain {cfg cfg' : walkPhaseTM.Cfg} (h138 : cfg.l = some (138 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (138 : Fin 168) := by simpa using h138
  subst hl0
  rcases v with ⟨oa, ob, oc, cS, cC⟩
  rcases oa with _ | x <;> rcases ob with _ | y <;> rcases oc with _ | z
  · -- (none, none, none): H ← false, lenH ← false; no Rc/Rs push → COMPUTE_R(139)
    have hred : walkPhaseTM.step (⟨some (138 : Fin 168), (none, none, none, cS, cC), S⟩ : walkPhaseTM.Cfg) =
        some ⟨some (139 : Fin 168), (none, none, none, cS, cC),
          Function.update (Function.update S (19 : Fin 27) (false :: S (19 : Fin 27)))
            (22 : Fin 27) (false :: S (22 : Fin 27))⟩ := rfl
    have hc' : cfg' = (⟨some (139 : Fin 168), (none, none, none, cS, cC),
        Function.update (Function.update S (19 : Fin 27) (false :: S (19 : Fin 27)))
          (22 : Fin 27) (false :: S (22 : Fin 27))⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hred)
    subst hc'
    rfl
  · -- (none, none, some z): + Rs@25 ← z push
    have hred : walkPhaseTM.step (⟨some (138 : Fin 168), (none, none, some z, cS, cC), S⟩ : walkPhaseTM.Cfg) =
        some ⟨some (139 : Fin 168), (none, none, some z, cS, cC),
          Function.update (Function.update (Function.update S (19 : Fin 27) (false :: S (19 : Fin 27)))
              (22 : Fin 27) (false :: S (22 : Fin 27)))
            (25 : Fin 27) (z :: S (25 : Fin 27))⟩ := rfl
    have hc' : cfg' = (⟨some (139 : Fin 168), (none, none, some z, cS, cC),
        Function.update (Function.update (Function.update S (19 : Fin 27) (false :: S (19 : Fin 27)))
            (22 : Fin 27) (false :: S (22 : Fin 27)))
          (25 : Fin 27) (z :: S (25 : Fin 27))⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hred)
    subst hc'
    rfl
  · -- (none, some y, none): + Rc@24 ← y push
    have hred : walkPhaseTM.step (⟨some (138 : Fin 168), (none, some y, none, cS, cC), S⟩ : walkPhaseTM.Cfg) =
        some ⟨some (139 : Fin 168), (none, some y, none, cS, cC),
          Function.update (Function.update (Function.update S (19 : Fin 27) (false :: S (19 : Fin 27)))
              (22 : Fin 27) (false :: S (22 : Fin 27)))
            (24 : Fin 27) (y :: S (24 : Fin 27))⟩ := rfl
    have hc' : cfg' = (⟨some (139 : Fin 168), (none, some y, none, cS, cC),
        Function.update (Function.update (Function.update S (19 : Fin 27) (false :: S (19 : Fin 27)))
            (22 : Fin 27) (false :: S (22 : Fin 27)))
          (24 : Fin 27) (y :: S (24 : Fin 27))⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hred)
    subst hc'
    rfl
  · -- (none, some y, some z): + Rc@24 ← y, Rs@25 ← z
    have hred : walkPhaseTM.step (⟨some (138 : Fin 168), (none, some y, some z, cS, cC), S⟩ : walkPhaseTM.Cfg) =
        some ⟨some (139 : Fin 168), (none, some y, some z, cS, cC),
          Function.update (Function.update (Function.update (Function.update S (19 : Fin 27) (false :: S (19 : Fin 27)))
              (22 : Fin 27) (false :: S (22 : Fin 27)))
              (24 : Fin 27) (y :: S (24 : Fin 27)))
            (25 : Fin 27) (z :: S (25 : Fin 27))⟩ := rfl
    have hc' : cfg' = (⟨some (139 : Fin 168), (none, some y, some z, cS, cC),
        Function.update (Function.update (Function.update (Function.update S (19 : Fin 27) (false :: S (19 : Fin 27)))
            (22 : Fin 27) (false :: S (22 : Fin 27)))
            (24 : Fin 27) (y :: S (24 : Fin 27)))
          (25 : Fin 27) (z :: S (25 : Fin 27))⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hred)
    subst hc'
    rfl
  · -- (some x, none, none): H ← x; no Rc/Rs push
    have hred : walkPhaseTM.step (⟨some (138 : Fin 168), (some x, none, none, cS, cC), S⟩ : walkPhaseTM.Cfg) =
        some ⟨some (139 : Fin 168), (some x, none, none, cS, cC),
          Function.update (Function.update S (19 : Fin 27) (x :: S (19 : Fin 27)))
            (22 : Fin 27) (false :: S (22 : Fin 27))⟩ := rfl
    have hc' : cfg' = (⟨some (139 : Fin 168), (some x, none, none, cS, cC),
        Function.update (Function.update S (19 : Fin 27) (x :: S (19 : Fin 27)))
          (22 : Fin 27) (false :: S (22 : Fin 27))⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hred)
    subst hc'
    rfl
  · -- (some x, none, some z): H ← x; + Rs@25 ← z
    have hred : walkPhaseTM.step (⟨some (138 : Fin 168), (some x, none, some z, cS, cC), S⟩ : walkPhaseTM.Cfg) =
        some ⟨some (139 : Fin 168), (some x, none, some z, cS, cC),
          Function.update (Function.update (Function.update S (19 : Fin 27) (x :: S (19 : Fin 27)))
              (22 : Fin 27) (false :: S (22 : Fin 27)))
            (25 : Fin 27) (z :: S (25 : Fin 27))⟩ := rfl
    have hc' : cfg' = (⟨some (139 : Fin 168), (some x, none, some z, cS, cC),
        Function.update (Function.update (Function.update S (19 : Fin 27) (x :: S (19 : Fin 27)))
            (22 : Fin 27) (false :: S (22 : Fin 27)))
          (25 : Fin 27) (z :: S (25 : Fin 27))⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hred)
    subst hc'
    rfl
  · -- (some x, some y, none): H ← x; + Rc@24 ← y
    have hred : walkPhaseTM.step (⟨some (138 : Fin 168), (some x, some y, none, cS, cC), S⟩ : walkPhaseTM.Cfg) =
        some ⟨some (139 : Fin 168), (some x, some y, none, cS, cC),
          Function.update (Function.update (Function.update S (19 : Fin 27) (x :: S (19 : Fin 27)))
              (22 : Fin 27) (false :: S (22 : Fin 27)))
            (24 : Fin 27) (y :: S (24 : Fin 27))⟩ := rfl
    have hc' : cfg' = (⟨some (139 : Fin 168), (some x, some y, none, cS, cC),
        Function.update (Function.update (Function.update S (19 : Fin 27) (x :: S (19 : Fin 27)))
            (22 : Fin 27) (false :: S (22 : Fin 27)))
          (24 : Fin 27) (y :: S (24 : Fin 27))⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hred)
    subst hc'
    rfl
  · -- (some x, some y, some z): H ← x; Rc@24 ← y; Rs@25 ← z
    have hred : walkPhaseTM.step (⟨some (138 : Fin 168), (some x, some y, some z, cS, cC), S⟩ : walkPhaseTM.Cfg) =
        some ⟨some (139 : Fin 168), (some x, some y, some z, cS, cC),
          Function.update (Function.update (Function.update (Function.update S (19 : Fin 27) (x :: S (19 : Fin 27)))
              (22 : Fin 27) (false :: S (22 : Fin 27)))
              (24 : Fin 27) (y :: S (24 : Fin 27)))
            (25 : Fin 27) (z :: S (25 : Fin 27))⟩ := rfl
    have hc' : cfg' = (⟨some (139 : Fin 168), (some x, some y, some z, cS, cC),
        Function.update (Function.update (Function.update (Function.update S (19 : Fin 27) (x :: S (19 : Fin 27)))
            (22 : Fin 27) (false :: S (22 : Fin 27)))
            (24 : Fin 27) (y :: S (24 : Fin 27)))
          (25 : Fin 27) (z :: S (25 : Fin 27))⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hred)
    subst hc'
    rfl


/-- **TMARK2@4 invariance — COMPUTE_R(139).** Any step from a label-139 config preserves slot 4: the pushes touch SumS@20/lenS@23/SumC@21 only; D/E loaded from the carry-out bits; → FUSED_R(137). No register branch in δ, so the step equation is a single rfl on symbolic v with the wl_r_compute_routes_fused witness copied verbatim. -/

theorem wl_tmark2_inv_compute {cfg cfg' : walkPhaseTM.Cfg} (h139 : cfg.l = some (139 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (139 : Fin 168) := by simpa using h139
  subst hl0
  -- no register branch in δ; witness copied verbatim from wl_r_compute_routes_fused
  have hred : walkPhaseTM.step (⟨some (139 : Fin 168), v, S⟩ : walkPhaseTM.Cfg) =
      some ⟨some (137 : Fin 168),
        (v.1, v.2.1, v.2.2.1, faCarryO v.1 v.2.1 v.2.2.2.1, faCarryO v.1 v.2.2.1 v.2.2.2.2),
        Function.update (Function.update (Function.update S (20 : Fin 27) (faSumO v.1 v.2.1 v.2.2.2.1 :: S (20 : Fin 27)))
            (23 : Fin 27) (false :: S (23 : Fin 27)))
          (21 : Fin 27) (faSumO v.1 v.2.2.1 v.2.2.2.2 :: S (21 : Fin 27))⟩ := rfl
  have hc' : cfg' = (⟨some (137 : Fin 168),
      (v.1, v.2.1, v.2.2.1, faCarryO v.1 v.2.1 v.2.2.2.1, faCarryO v.1 v.2.2.1 v.2.2.2.2),
      Function.update (Function.update (Function.update S (20 : Fin 27) (faSumO v.1 v.2.1 v.2.2.2.1 :: S (20 : Fin 27)))
          (23 : Fin 27) (false :: S (23 : Fin 27)))
        (21 : Fin 27) (faSumO v.1 v.2.2.1 v.2.2.2.2 :: S (21 : Fin 27))⟩ : walkPhaseTM.Cfg) :=
    Option.some.inj (Eq.trans hstep.symm hred)
  subst hc'
  rfl


/-- **TMARK2@4 invariance — FIN_R(140).** Any step from a label-140 config preserves slot 4: the D-branch pushes true→SumS@20 + false→lenS@23 (wlFinStk) at most; → FIN_C_R(141). Proof: rcases + cases on the D carry, ride wl_r_fin_true/false (inc 5e), slot 4 by rfl. -/

theorem wl_tmark2_inv_fin_r {cfg cfg' : walkPhaseTM.Cfg} (h140 : cfg.l = some (140 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (140 : Fin 168) := by simpa using h140
  subst hl0
  rcases v with ⟨A, B, C, D4, E⟩
  cases D4 with
  | false =>
    -- no push → FIN_C_R(141), stack unchanged
    have hf := wl_r_fin_false A B C E S
    have hc' : cfg' = (⟨some (141 : Fin 168), (A, B, C, false, E), S⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl
  | true =>
    -- push SumS@20 + lenS@23 (wlFinStk) → FIN_C_R(141); slot 4 untouched by the shape
    have hf := wl_r_fin_true A B C E S
    have hc' : cfg' = (⟨some (141 : Fin 168), (A, B, C, true, E), wlFinStk S⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl


/-- **TMARK2@4 invariance — FIN_C_R(141).** Any step from a label-141 config preserves slot 4: the E-branch pushes true→SumC@21 at most; → RESTORE_C_R(142). Proof: rcases + cases on the E carry, ride wl_r_fin_c_true/false (inc 5e), slot 4 by rfl. -/

theorem wl_tmark2_inv_fin_c_r {cfg cfg' : walkPhaseTM.Cfg} (h141 : cfg.l = some (141 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (141 : Fin 168) := by simpa using h141
  subst hl0
  rcases v with ⟨A, B, C, D4, E⟩
  cases E with
  | false =>
    -- no push → RESTORE_C_R(142), stack unchanged
    have hf := wl_r_fin_c_false A B C D4 S
    have hc' : cfg' = (⟨some (142 : Fin 168), (A, B, C, D4, false), S⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl
  | true =>
    -- push SumC@21 → RESTORE_C_R(142); slot 4 untouched
    have hf := wl_r_fin_c_true A B C D4 S
    have hc' : cfg' = (⟨some (142 : Fin 168), (A, B, C, D4, true),
        Function.update S (21 : Fin 27) (true :: S (21 : Fin 27))⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl


/-- **TMARK2@4 invariance — E1(145).** Cell-and tag [f,t,f] → O@18; goto E2(146). Unconditional constant push — rides wl_r_e1_step (inc 5e), slot 4 by rfl. -/

theorem wl_tmark2_inv_e1 {cfg cfg' : walkPhaseTM.Cfg} (h145 : cfg.l = some (145 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (145 : Fin 168) := by simpa using h145
  subst hl0
  have hf := wl_r_e1_step v S
  have hc' : cfg' = (⟨some (146 : Fin 168), v,
      Function.update S (18 : Fin 27) (false :: true :: false :: S (18 : Fin 27))⟩ :
      walkPhaseTM.Cfg) := Option.some.inj (Eq.trans hstep.symm hf)
  subst hc'
  rfl


/-- **TMARK2@4 invariance — E2(146).** tt literal [f,f,f] → O@18; goto E3(147). Unconditional constant push — rides wl_r_e2_step (inc 5e), slot 4 by rfl. -/

theorem wl_tmark2_inv_e2 {cfg cfg' : walkPhaseTM.Cfg} (h146 : cfg.l = some (146 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (146 : Fin 168) := by simpa using h146
  subst hl0
  have hf := wl_r_e2_step v S
  have hc' : cfg' = (⟨some (147 : Fin 168), v,
      Function.update S (18 : Fin 27) (false :: false :: false :: S (18 : Fin 27))⟩ :
      walkPhaseTM.Cfg) := Option.some.inj (Eq.trans hstep.symm hf)
  subst hc'
  rfl


/-- **TMARK2@4 invariance — E4(148).** → O@18; goto E5(149). Unconditional constant push — rides wl_r_e4_step (inc 5e), slot 4 by rfl. -/

theorem wl_tmark2_inv_e4 {cfg cfg' : walkPhaseTM.Cfg} (h148 : cfg.l = some (148 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (148 : Fin 168) := by simpa using h148
  subst hl0
  have hf := wl_r_e4_step v S
  have hc' : cfg' = (⟨some (149 : Fin 168), v,
      Function.update S (18 : Fin 27) (true :: S (18 : Fin 27))⟩ : walkPhaseTM.Cfg) :=
    Option.some.inj (Eq.trans hstep.symm hf)
  subst hc'
  rfl


/-- **TMARK2@4 invariance — E6(150).** Not tag → O@18; goto E7(151). Unconditional constant push — rides wl_r_e6_step (inc 5e), slot 4 by rfl. -/

theorem wl_tmark2_inv_e6 {cfg cfg' : walkPhaseTM.Cfg} (h150 : cfg.l = some (150 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (150 : Fin 168) := by simpa using h150
  subst hl0
  have hf := wl_r_e6_step v S
  have hc' : cfg' = (⟨some (151 : Fin 168), v,
      Function.update S (18 : Fin 27) (true :: false :: false :: S (18 : Fin 27))⟩ :
      walkPhaseTM.Cfg) := Option.some.inj (Eq.trans hstep.symm hf)
  subst hc'
  rfl


/-- **TMARK2@4 invariance — E7(151).** Head var tag → O@18; goto E8(152). Unconditional constant push — rides wl_r_e7_step (inc 5e), slot 4 by rfl. -/

theorem wl_tmark2_inv_e7 {cfg cfg' : walkPhaseTM.Cfg} (h151 : cfg.l = some (151 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (151 : Fin 168) := by simpa using h151
  subst hl0
  have hf := wl_r_e7_step v S
  have hc' : cfg' = (⟨some (152 : Fin 168), v,
      Function.update S (18 : Fin 27) (false :: false :: false :: S (18 : Fin 27))⟩ :
      walkPhaseTM.Cfg) := Option.some.inj (Eq.trans hstep.symm hf)
  subst hc'
  rfl


/-- **TMARK2@4 invariance — E9(153).** lenPref terminator t → O@18; goto E10_R(154). Unconditional constant push — rides wl_r_e9_step (inc 5e), slot 4 by rfl. -/

theorem wl_tmark2_inv_e9 {cfg cfg' : walkPhaseTM.Cfg} (h153 : cfg.l = some (153 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (153 : Fin 168) := by simpa using h153
  subst hl0
  have hf := wl_r_e9_step v S
  have hc' : cfg' = (⟨some (154 : Fin 168), v,
      Function.update S (18 : Fin 27) (true :: S (18 : Fin 27))⟩ : walkPhaseTM.Cfg) :=
    Option.some.inj (Eq.trans hstep.symm hf)
  subst hc'
  rfl


/-- **TMARK2@4 invariance — RESTORE_C_R(142).** Drain pops Rc@24 → pushes b onto CONST@16 (self-loop) or advances to RESTORE_S(143); slot 4 untouched. Rides the inc 5c shaped facts via wlRCStk_eta + generalize/cases-src (inc 4s chunk-2 mechanics). -/

theorem wl_tmark2_inv_restore_c {cfg cfg' : walkPhaseTM.Cfg} (h142 : cfg.l = some (142 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (142 : Fin 168) := by simpa using h142
  subst hl0
  have heta : wlRCStk (S (24 : Fin 27)) (S (16 : Fin 27)) S = S := wlRCStk_eta S
  rw [← heta] at hstep
  generalize hs : S (24 : Fin 27) = src at hstep
  cases src with
  | nil =>
    -- exhaust → RESTORE_S(143), reg.1 := none, stack wlRCStk [] o S
    have hf := wl_r_restore_c_none v (S (16 : Fin 27)) S
    have hc' : cfg' = (⟨some (143 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlRCStk [] (S (16 : Fin 27)) S⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl
  | cons b rest =>
    -- self-loop at RESTORE_C(142): Rc shrinks, b → CONST@16
    have hf := wl_r_restore_c_some v b rest (S (16 : Fin 27)) S
    have hc' : cfg' = (⟨some (142 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlRCStk rest (b :: S (16 : Fin 27)) S⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl


/-- **TMARK2@4 invariance — RESTORE_S_R(143).** Drain pops Rs@25 → pushes b onto STR@14 (self-loop) or advances to NEWCTR(144); slot 4 untouched. Rides the inc 5c shaped facts via wlRSStk_eta + generalize/cases-src. -/

theorem wl_tmark2_inv_restore_s {cfg cfg' : walkPhaseTM.Cfg} (h143 : cfg.l = some (143 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (143 : Fin 168) := by simpa using h143
  subst hl0
  have heta : wlRSStk (S (25 : Fin 27)) (S (14 : Fin 27)) S = S := wlRSStk_eta S
  rw [← heta] at hstep
  generalize hs : S (25 : Fin 27) = src at hstep
  cases src with
  | nil =>
    -- exhaust → NEWCTR(144), reg.1 := none, stack wlRSStk [] o S
    have hf := wl_r_restore_s_none v (S (14 : Fin 27)) S
    have hc' : cfg' = (⟨some (144 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlRSStk [] (S (14 : Fin 27)) S⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl
  | cons b rest =>
    -- self-loop at RESTORE_S(143): Rs shrinks, b → STR@14
    have hf := wl_r_restore_s_some v b rest (S (14 : Fin 27)) S
    have hc' : cfg' = (⟨some (143 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlRSStk rest (b :: S (14 : Fin 27)) S⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl


/-- **TMARK2@4 invariance — NEWCTR_R(144).** Drain pops SumC@21 → pushes b onto Ctr@17 (self-loop, carry reset on exhaustion) or advances to E1(145); slot 4 untouched. Rides the inc 5c shaped facts via wlNCStk_eta + generalize/cases-src. -/

theorem wl_tmark2_inv_newctr {cfg cfg' : walkPhaseTM.Cfg} (h144 : cfg.l = some (144 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (144 : Fin 168) := by simpa using h144
  subst hl0
  have heta : wlNCStk (S (21 : Fin 27)) (S (17 : Fin 27)) S = S := wlNCStk_eta S
  rw [← heta] at hstep
  generalize hs : S (21 : Fin 27) = src at hstep
  cases src with
  | nil =>
    -- exhaust → E1(145), carries reset false/false, stack wlNCStk [] o S
    have hf := wl_r_newctr_none v (S (17 : Fin 27)) S
    have hc' : cfg' = (⟨some (145 : Fin 168), (none, v.2.1, v.2.2.1, false, false),
        wlNCStk [] (S (17 : Fin 27)) S⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl
  | cons b rest =>
    -- self-loop at NEWCTR(144): SumC shrinks, b → Ctr@17
    have hf := wl_r_newctr_some v b rest (S (17 : Fin 27)) S
    have hc' : cfg' = (⟨some (144 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlNCStk rest (b :: S (17 : Fin 27)) S⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl


/-- **TMARK2@4 invariance — E3(147).** Drain pops lenS@23 → pushes constant false onto O@18 (self-loop) or advances to E4(148); slot 4 untouched. Rides the inc 5c shaped facts via wlE3Stk_eta + generalize/cases-src. -/

theorem wl_tmark2_inv_e3 {cfg cfg' : walkPhaseTM.Cfg} (h147 : cfg.l = some (147 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (147 : Fin 168) := by simpa using h147
  subst hl0
  have heta : wlE3Stk (S (23 : Fin 27)) (S (18 : Fin 27)) S = S := wlE3Stk_eta S
  rw [← heta] at hstep
  generalize hs : S (23 : Fin 27) = src at hstep
  cases src with
  | nil =>
    -- exhaust → E4(148), stack wlE3Stk [] o S
    have hf := wl_r_e3_none v (S (18 : Fin 27)) S
    have hc' : cfg' = (⟨some (148 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlE3Stk [] (S (18 : Fin 27)) S⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl
  | cons b rest =>
    -- self-loop at E3(147): lenS shrinks, constant false → O@18
    have hf := wl_r_e3_some v b rest (S (18 : Fin 27)) S
    have hc' : cfg' = (⟨some (147 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlE3Stk rest (false :: S (18 : Fin 27)) S⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl


/-- **TMARK2@4 invariance — E5(149).** Drain pops SumS@20 → pushes popped digit onto O@18 (self-loop) or advances to E6(150); slot 4 untouched. Rides the inc 5c shaped facts via wlE5Stk_eta + generalize/cases-src. -/

theorem wl_tmark2_inv_e5 {cfg cfg' : walkPhaseTM.Cfg} (h149 : cfg.l = some (149 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (149 : Fin 168) := by simpa using h149
  subst hl0
  have heta : wlE5Stk (S (20 : Fin 27)) (S (18 : Fin 27)) S = S := wlE5Stk_eta S
  rw [← heta] at hstep
  generalize hs : S (20 : Fin 27) = src at hstep
  cases src with
  | nil =>
    -- exhaust → E6(150), stack wlE5Stk [] o S
    have hf := wl_r_e5_none v (S (18 : Fin 27)) S
    have hc' : cfg' = (⟨some (150 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlE5Stk [] (S (18 : Fin 27)) S⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl
  | cons b rest =>
    -- self-loop at E5(149): SumS shrinks, popped digit → O@18
    have hf := wl_r_e5_some v b rest (S (18 : Fin 27)) S
    have hc' : cfg' = (⟨some (149 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlE5Stk rest (b :: S (18 : Fin 27)) S⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl


/-- **TMARK2@4 invariance — E8(152).** Drain pops lenH@22 → pushes constant false onto O@18 (self-loop) or advances to E9(153); slot 4 untouched. Rides the inc 5c shaped facts via wlE8Stk_eta + generalize/cases-src. -/

theorem wl_tmark2_inv_e8 {cfg cfg' : walkPhaseTM.Cfg} (h152 : cfg.l = some (152 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (152 : Fin 168) := by simpa using h152
  subst hl0
  have heta : wlE8Stk (S (22 : Fin 27)) (S (18 : Fin 27)) S = S := wlE8Stk_eta S
  rw [← heta] at hstep
  generalize hs : S (22 : Fin 27) = src at hstep
  cases src with
  | nil =>
    -- exhaust → E9(153), stack wlE8Stk [] o S
    have hf := wl_r_e8_none v (S (18 : Fin 27)) S
    have hc' : cfg' = (⟨some (153 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlE8Stk [] (S (18 : Fin 27)) S⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl
  | cons b rest =>
    -- self-loop at E8(152): lenH shrinks, constant false → O@18
    have hf := wl_r_e8_some v b rest (S (18 : Fin 27)) S
    have hc' : cfg' = (⟨some (152 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlE8Stk rest (false :: S (18 : Fin 27)) S⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl


/-- **TMARK2@4 invariance — E10_R(154).** Drain pops head@19 → pushes popped digit onto O@18 (self-loop) or EXITS to R_DRIVER(155) on exhaustion; slot 4 untouched either way. Rides the inc 5c shaped facts via wlE10Stk_eta + generalize/cases-src. -/

theorem wl_tmark2_inv_e10 {cfg cfg' : walkPhaseTM.Cfg} (h154 : cfg.l = some (154 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (154 : Fin 168) := by simpa using h154
  subst hl0
  have heta : wlE10Stk (S (19 : Fin 27)) (S (18 : Fin 27)) S = S := wlE10Stk_eta S
  rw [← heta] at hstep
  generalize hs : S (19 : Fin 27) = src at hstep
  cases src with
  | nil =>
    -- exhaust → R_DRIVER(155) — the region exit; slot 4 still preserved
    have hf := wl_r_e10_none v (S (18 : Fin 27)) S
    have hc' : cfg' = (⟨some (155 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlE10Stk [] (S (18 : Fin 27)) S⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl
  | cons b rest =>
    -- self-loop at E10_R(154): head shrinks, popped digit → O@18
    have hf := wl_r_e10_some v b rest (S (18 : Fin 27)) S
    have hc' : cfg' = (⟨some (154 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlE10Stk rest (b :: S (18 : Fin 27)) S⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl


/-- **TMARK2@4 invariance — SKEL_R(157).** Any step from a label-157 config preserves slot 4: folds the [f,t,f] and-tag onto O@18; → FUSED_R(137). Arbitrary-stack fact — rides wl_skel_r_step (inc 5a), slot 4 by rfl. With this lemma, EVERY rDrain cell-path label (137–154, 157) has per-step TMARK2@4 invariance — the battery's coverage goal; the orbit-level lift is the follow-up leg (item 4 close, inc 8c). -/

theorem wl_tmark2_inv_skel_r {cfg cfg' : walkPhaseTM.Cfg} (h157 : cfg.l = some (157 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (157 : Fin 168) := by simpa using h157
  subst hl0
  have hf := wl_skel_r_step v S
  have hc' : cfg' = (⟨some (137 : Fin 168), v,
      Function.update S (18 : Fin 27) (false :: true :: false :: S (18 : Fin 27))⟩ :
      walkPhaseTM.Cfg) := Option.some.inj (Eq.trans hstep.symm hf)
  subst hc'
  rfl


#print axioms wl_tmark2_inv_fused
#print axioms wl_tmark2_inv_retain
#print axioms wl_tmark2_inv_compute
#print axioms wl_tmark2_inv_fin_r
#print axioms wl_tmark2_inv_fin_c_r
#print axioms wl_tmark2_inv_e1
#print axioms wl_tmark2_inv_e2
#print axioms wl_tmark2_inv_e4
#print axioms wl_tmark2_inv_e6
#print axioms wl_tmark2_inv_e7
#print axioms wl_tmark2_inv_e9
#print axioms wl_tmark2_inv_restore_c
#print axioms wl_tmark2_inv_restore_s
#print axioms wl_tmark2_inv_newctr
#print axioms wl_tmark2_inv_e3
#print axioms wl_tmark2_inv_e5
#print axioms wl_tmark2_inv_e8
#print axioms wl_tmark2_inv_e10
#print axioms wl_tmark2_inv_skel_r

-- ================= B.2 inc 8c — orbit-level lift + range closure, both regions (Spec 1, item 4 remainder) =================
-- **What this increment lands.** The L-side lift stack (inc 4s-4: unified per-step invariance +
-- Lemma A closure + orbit lift; inc 5a: successor existence + range closure) mirrored over BOTH
-- region cell paths — the remainder of Spec 1 item 4 after the 8a/8b batteries. Nine declarations:
--   * rDrain (full five-lemma stack, NO gate): `wl_r_step_tmark2_inv` (unified TMARK2@4 invariance
--     over wlRCellPathLabel, dispatching the 19 inc 8b battery lemmas), `wl_r_cell_succ_label`
--     (Lemma A: successors stay in cell range ∨ exit to R_DRIVER(155) via E10_R's exhaustion),
--     `wl_r_cell_succ_exists`, `wl_r_orbit_tmark2_const` (orbit lift), and
--     `wl_r_orbit_cell_upto_first_driver` (range closure via first-reach minimality). With these,
--     rDrain has the complete prerequisite set for item 5's visit-consume assembly.
--   * B: `wl_b_step_brun_inv` (unified BRUN@7 invariance over wlBCellPathLabel, dispatching the 14
--     inc 8a battery lemmas — gate-free), `wl_b_orbit_brun_const` (orbit lift — also gate-free, a
--     pure slot-7 fact under the range hypothesis), plus GATED `wl_b_cell_succ_label` /
--     `wl_b_cell_succ_exists` (the reg.B = none phantom gate at FUSED_B(117), mirroring
--     wl_b_cell_reaches_driver).
--
-- **What is deliberately NOT landed: B's range closure.** `wl_b_orbit_cell_upto_first_driver` needs
-- reg.B = none at EVERY orbit index below the first DRIVER_B visit — which needs a B
-- register-preservation battery (no cell-path step writes reg.B) that does not exist yet. That is
-- items 6/7 global-assembly territory (the same deferral inc 6j recorded for the region-entry
-- gate). rDrain needs no such battery — its cell path is gate-free (δ audit, inc 7d header).
--
-- **Ride-don't-reconstruct.** Every branch rides landed facts: compute via wl_r_fused_step_cases /
-- wl_b_fused_step_cases + the routing ties; chain advance via wl_r/wl_b_chain_advance_descent
-- (membership by `decide`); chain drain via the 7 rDrain + 4 B descent wrappers; skeleton via
-- wl_skel_r/wl_b_step; orbit lifts and range closure are verbatim inductions over wl_orbit_succ_bind.
-- Probe: two errors on first run (missing l0-subst in both existence lemmas' skel branches — the
-- fact's LHS carries `some 157`/`some 131`, the goal still had abstract l0), fixed by adding the
-- Lemma A hl'/subst lines; second run green, baseline axiom profile on all 9.
--
-- **Evidence gates respected (U-7 / §7).** Per-step + orbit-range facts only — no reachability
-- claim beyond what items 1–2 landed, no termination claim, no step bound. Existence-only per AC-5d.

/-- **Unified per-step TMARK2@4 invariance over the rDrain cell path.** One case-split on
`wlRCellPathLabel` (compute 137–139 via Fin.eq_of_val_eq, chain 140–154 via
wl_r_chain_label_cases_all, SKEL_R 157) dispatching to the 19 inc 8b battery lemmas — the
battery's coverage goal, packaged (mirror of `wl_step_tmark_inv`, L/inc 4s-4). -/

theorem wl_r_step_tmark2_inv {cfg cfg' : walkPhaseTM.Cfg}
    (hcell : wlRCellPathLabel cfg) (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) := by
  rcases hcell with hcomp | hchain | h157
  · obtain ⟨l, hl, hlo⟩ := hcomp
    have hcases : l = (137 : Fin 168) ∨ l = 138 ∨ l = 139 := by
      rcases hlo with h | h | h
      · exact Or.inl (Fin.eq_of_val_eq h)
      · exact Or.inr (Or.inl (Fin.eq_of_val_eq h))
      · exact Or.inr (Or.inr (Fin.eq_of_val_eq h))
    rcases hcases with rfl | rfl | rfl
    · exact wl_tmark2_inv_fused hl hstep
    · exact wl_tmark2_inv_retain hl hstep
    · exact wl_tmark2_inv_compute hl hstep
  · obtain ⟨l, hl, hlo, hhi⟩ := hchain
    have hcases := wl_r_chain_label_cases_all l hlo hhi
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact wl_tmark2_inv_fin_r hl hstep
    · exact wl_tmark2_inv_fin_c_r hl hstep
    · exact wl_tmark2_inv_restore_c hl hstep
    · exact wl_tmark2_inv_restore_s hl hstep
    · exact wl_tmark2_inv_newctr hl hstep
    · exact wl_tmark2_inv_e1 hl hstep
    · exact wl_tmark2_inv_e2 hl hstep
    · exact wl_tmark2_inv_e3 hl hstep
    · exact wl_tmark2_inv_e4 hl hstep
    · exact wl_tmark2_inv_e5 hl hstep
    · exact wl_tmark2_inv_e6 hl hstep
    · exact wl_tmark2_inv_e7 hl hstep
    · exact wl_tmark2_inv_e8 hl hstep
    · exact wl_tmark2_inv_e9 hl hstep
    · exact wl_tmark2_inv_e10 hl hstep
  · exact wl_tmark2_inv_skel_r h157 hstep

-- ---------- rDrain Lemma A: cell-path closure ----------


/-- **rDrain cell-path closure (Lemma A).** Any step from an rDrain cell config lands in the cell
range again or exits to R_DRIVER(155) — the only exit is E10_R(154)'s exhaustion branch. Assembled
from wl_r_fused_step_cases / wl_r_retain_routes_compute / wl_r_compute_routes_fused (compute),
wl_r_chain_advance_descent (8 advance labels), the 7 drain descents, and wl_skel_r_step. Mirror of
`wl_cell_succ_label` (L). This is the fact that lets rDrain fuel iteration prove "the orbit stays in
cell labels until the first R_DRIVER visit". -/

theorem wl_r_cell_succ_label {cfg cfg' : walkPhaseTM.Cfg}
    (hcell : wlRCellPathLabel cfg) (hstep : walkPhaseTM.step cfg = some cfg') :
    wlRCellPathLabel cfg' ∨ cfg'.l = some (155 : Fin 168) := by
  rcases cfg with ⟨l0, v, S⟩
  rcases hcell with hcomp | hchain | h157
  · obtain ⟨l, hl, hlo⟩ := hcomp
    have hl' : l0 = some l := by simpa using hl
    subst hl'
    have hcases : l = (137 : Fin 168) ∨ l = 138 ∨ l = 139 := by
      rcases hlo with h | h | h
      · exact Or.inl (Fin.eq_of_val_eq h)
      · exact Or.inr (Or.inl (Fin.eq_of_val_eq h))
      · exact Or.inr (Or.inr (Fin.eq_of_val_eq h))
    rcases hcases with rfl | rfl | rfl
    · -- FUSED_R(137): successor is FIN_R(140) or RETAIN_R(138)
      obtain ⟨l', reg', stk', hseq, hlcases⟩ := wl_r_fused_step_cases v S
      have hc'l : cfg'.l = some l' := by
        rw [Option.some.inj (Eq.trans hstep.symm hseq)]
        rfl
      rcases hlcases with h140 | ⟨h138, _⟩
      · exact Or.inl (Or.inr (Or.inl ⟨(140 : Fin 168), by rw [hc'l, h140], by decide, by decide⟩))
      · exact Or.inl (Or.inl ⟨(138 : Fin 168), by rw [hc'l, h138], Or.inr (Or.inl rfl)⟩)
    · -- RETAIN_R(138): successor is COMPUTE_R(139)
      obtain ⟨reg', stk', hseq, _⟩ := wl_r_retain_routes_compute v S
      have hc'l : cfg'.l = some (139 : Fin 168) := by
        rw [Option.some.inj (Eq.trans hstep.symm hseq)]
        rfl
      exact Or.inl (Or.inl ⟨(139 : Fin 168), hc'l, Or.inr (Or.inr rfl)⟩)
    · -- COMPUTE_R(139): successor is FUSED_R(137)
      obtain ⟨reg', stk', hseq, _⟩ := wl_r_compute_routes_fused v S
      have hc'l : cfg'.l = some (137 : Fin 168) := by
        rw [Option.some.inj (Eq.trans hstep.symm hseq)]
        rfl
      exact Or.inl (Or.inl ⟨(137 : Fin 168), hc'l, Or.inl rfl⟩)
  · obtain ⟨l, hl, hlo, hhi⟩ := hchain
    have hl' : l0 = some l := by simpa using hl
    subst hl'
    have hcases := wl_r_chain_label_cases_all l hlo hhi
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- FIN_R(140): advance-descent (successor stays in chain)
      obtain ⟨c', hseq, hchain_c', _⟩ := wl_r_chain_advance_descent (140 : Fin 168) v S (by decide)
      have hc' : cfg' = c' := Option.some.inj (Eq.trans hstep.symm hseq)
      subst hc'
      exact Or.inl (Or.inr (Or.inl hchain_c'))
    · -- FIN_C_R(141): advance-descent
      obtain ⟨c', hseq, hchain_c', _⟩ := wl_r_chain_advance_descent (141 : Fin 168) v S (by decide)
      have hc' : cfg' = c' := Option.some.inj (Eq.trans hstep.symm hseq)
      subst hc'
      exact Or.inl (Or.inr (Or.inl hchain_c'))
    · -- RESTORE_C_R(142): drain descent (successor is 155 or still in chain)
      obtain ⟨c', hseq, hlcases⟩ := wl_r_restore_c_descent v S
      have hc' : cfg' = c' := Option.some.inj (Eq.trans hstep.symm hseq)
      subst hc'
      rcases hlcases with h155 | ⟨hchain_c', _⟩
      · exact Or.inr h155
      · exact Or.inl (Or.inr (Or.inl hchain_c'))
    · -- RESTORE_S_R(143): drain descent
      obtain ⟨c', hseq, hlcases⟩ := wl_r_restore_s_descent v S
      have hc' : cfg' = c' := Option.some.inj (Eq.trans hstep.symm hseq)
      subst hc'
      rcases hlcases with h155 | ⟨hchain_c', _⟩
      · exact Or.inr h155
      · exact Or.inl (Or.inr (Or.inl hchain_c'))
    · -- NEWCTR_R(144): drain descent
      obtain ⟨c', hseq, hlcases⟩ := wl_r_newctr_descent v S
      have hc' : cfg' = c' := Option.some.inj (Eq.trans hstep.symm hseq)
      subst hc'
      rcases hlcases with h155 | ⟨hchain_c', _⟩
      · exact Or.inr h155
      · exact Or.inl (Or.inr (Or.inl hchain_c'))
    · -- E1(145): advance-descent
      obtain ⟨c', hseq, hchain_c', _⟩ := wl_r_chain_advance_descent (145 : Fin 168) v S (by decide)
      have hc' : cfg' = c' := Option.some.inj (Eq.trans hstep.symm hseq)
      subst hc'
      exact Or.inl (Or.inr (Or.inl hchain_c'))
    · -- E2(146): advance-descent
      obtain ⟨c', hseq, hchain_c', _⟩ := wl_r_chain_advance_descent (146 : Fin 168) v S (by decide)
      have hc' : cfg' = c' := Option.some.inj (Eq.trans hstep.symm hseq)
      subst hc'
      exact Or.inl (Or.inr (Or.inl hchain_c'))
    · -- E3(147): drain descent
      obtain ⟨c', hseq, hlcases⟩ := wl_r_e3_descent v S
      have hc' : cfg' = c' := Option.some.inj (Eq.trans hstep.symm hseq)
      subst hc'
      rcases hlcases with h155 | ⟨hchain_c', _⟩
      · exact Or.inr h155
      · exact Or.inl (Or.inr (Or.inl hchain_c'))
    · -- E4(148): advance-descent
      obtain ⟨c', hseq, hchain_c', _⟩ := wl_r_chain_advance_descent (148 : Fin 168) v S (by decide)
      have hc' : cfg' = c' := Option.some.inj (Eq.trans hstep.symm hseq)
      subst hc'
      exact Or.inl (Or.inr (Or.inl hchain_c'))
    · -- E5(149): drain descent
      obtain ⟨c', hseq, hlcases⟩ := wl_r_e5_descent v S
      have hc' : cfg' = c' := Option.some.inj (Eq.trans hstep.symm hseq)
      subst hc'
      rcases hlcases with h155 | ⟨hchain_c', _⟩
      · exact Or.inr h155
      · exact Or.inl (Or.inr (Or.inl hchain_c'))
    · -- E6(150): advance-descent
      obtain ⟨c', hseq, hchain_c', _⟩ := wl_r_chain_advance_descent (150 : Fin 168) v S (by decide)
      have hc' : cfg' = c' := Option.some.inj (Eq.trans hstep.symm hseq)
      subst hc'
      exact Or.inl (Or.inr (Or.inl hchain_c'))
    · -- E7(151): advance-descent
      obtain ⟨c', hseq, hchain_c', _⟩ := wl_r_chain_advance_descent (151 : Fin 168) v S (by decide)
      have hc' : cfg' = c' := Option.some.inj (Eq.trans hstep.symm hseq)
      subst hc'
      exact Or.inl (Or.inr (Or.inl hchain_c'))
    · -- E8(152): drain descent
      obtain ⟨c', hseq, hlcases⟩ := wl_r_e8_descent v S
      have hc' : cfg' = c' := Option.some.inj (Eq.trans hstep.symm hseq)
      subst hc'
      rcases hlcases with h155 | ⟨hchain_c', _⟩
      · exact Or.inr h155
      · exact Or.inl (Or.inr (Or.inl hchain_c'))
    · -- E9(153): advance-descent
      obtain ⟨c', hseq, hchain_c', _⟩ := wl_r_chain_advance_descent (153 : Fin 168) v S (by decide)
      have hc' : cfg' = c' := Option.some.inj (Eq.trans hstep.symm hseq)
      subst hc'
      exact Or.inl (Or.inr (Or.inl hchain_c'))
    · -- E10_R(154): drain descent (none-case exits to R_DRIVER 155)
      obtain ⟨c', hseq, hlcases⟩ := wl_r_e10_descent v S
      have hc' : cfg' = c' := Option.some.inj (Eq.trans hstep.symm hseq)
      subst hc'
      rcases hlcases with h155 | ⟨hchain_c', _⟩
      · exact Or.inr h155
      · exact Or.inl (Or.inr (Or.inl hchain_c'))
  · -- SKEL_R(157): successor is FUSED_R(137)
    have hl' : l0 = some (157 : Fin 168) := by simpa using h157
    subst hl'
    have hc'l : cfg'.l = some (137 : Fin 168) := by
      rw [Option.some.inj (Eq.trans hstep.symm (wl_skel_r_step v S))]
      rfl
    exact Or.inl (Or.inl ⟨(137 : Fin 168), hc'l, Or.inl rfl⟩)

-- ---------- rDrain successor existence ----------


/-- **rDrain cell configs never halt.** Every wlRCellPathLabel config has an explicit some-successor —
assembled from the same routing/descent facts as Lemma A. The existence half that the range-closure
induction needs to keep the orbit alive at every index. Mirror of `wl_cell_succ_exists` (L). -/

theorem wl_r_cell_succ_exists {cfg : walkPhaseTM.Cfg} (hcell : wlRCellPathLabel cfg) :
    ∃ cfg', walkPhaseTM.step cfg = some cfg' := by
  rcases cfg with ⟨l0, v, S⟩
  rcases hcell with hcomp | hchain | h157
  · obtain ⟨l, hl, hlo⟩ := hcomp
    have hl' : l0 = some l := by simpa using hl
    subst hl'
    have hcases : l = (137 : Fin 168) ∨ l = 138 ∨ l = 139 := by
      rcases hlo with h | h | h
      · exact Or.inl (Fin.eq_of_val_eq h)
      · exact Or.inr (Or.inl (Fin.eq_of_val_eq h))
      · exact Or.inr (Or.inr (Fin.eq_of_val_eq h))
    rcases hcases with rfl | rfl | rfl
    · obtain ⟨l', reg', stk', hseq, _⟩ := wl_r_fused_step_cases v S
      exact ⟨_, hseq⟩
    · obtain ⟨reg', stk', hseq, _⟩ := wl_r_retain_routes_compute v S
      exact ⟨_, hseq⟩
    · obtain ⟨reg', stk', hseq, _⟩ := wl_r_compute_routes_fused v S
      exact ⟨_, hseq⟩
  · obtain ⟨l, hl, hlo, hhi⟩ := hchain
    have hl' : l0 = some l := by simpa using hl
    subst hl'
    have hcases := wl_r_chain_label_cases_all l hlo hhi
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨c', hseq, _, _⟩ := wl_r_chain_advance_descent (140 : Fin 168) v S (by decide)
      exact ⟨c', hseq⟩
    · obtain ⟨c', hseq, _, _⟩ := wl_r_chain_advance_descent (141 : Fin 168) v S (by decide)
      exact ⟨c', hseq⟩
    · obtain ⟨c', hseq, _⟩ := wl_r_restore_c_descent v S
      exact ⟨c', hseq⟩
    · obtain ⟨c', hseq, _⟩ := wl_r_restore_s_descent v S
      exact ⟨c', hseq⟩
    · obtain ⟨c', hseq, _⟩ := wl_r_newctr_descent v S
      exact ⟨c', hseq⟩
    · obtain ⟨c', hseq, _, _⟩ := wl_r_chain_advance_descent (145 : Fin 168) v S (by decide)
      exact ⟨c', hseq⟩
    · obtain ⟨c', hseq, _, _⟩ := wl_r_chain_advance_descent (146 : Fin 168) v S (by decide)
      exact ⟨c', hseq⟩
    · obtain ⟨c', hseq, _⟩ := wl_r_e3_descent v S
      exact ⟨c', hseq⟩
    · obtain ⟨c', hseq, _, _⟩ := wl_r_chain_advance_descent (148 : Fin 168) v S (by decide)
      exact ⟨c', hseq⟩
    · obtain ⟨c', hseq, _⟩ := wl_r_e5_descent v S
      exact ⟨c', hseq⟩
    · obtain ⟨c', hseq, _, _⟩ := wl_r_chain_advance_descent (150 : Fin 168) v S (by decide)
      exact ⟨c', hseq⟩
    · obtain ⟨c', hseq, _, _⟩ := wl_r_chain_advance_descent (151 : Fin 168) v S (by decide)
      exact ⟨c', hseq⟩
    · obtain ⟨c', hseq, _⟩ := wl_r_e8_descent v S
      exact ⟨c', hseq⟩
    · obtain ⟨c', hseq, _, _⟩ := wl_r_chain_advance_descent (153 : Fin 168) v S (by decide)
      exact ⟨c', hseq⟩
    · obtain ⟨c', hseq, _⟩ := wl_r_e10_descent v S
      exact ⟨c', hseq⟩
  · have hl' : l0 = some (157 : Fin 168) := by simpa using h157
    subst hl'
    exact ⟨_, wl_skel_r_step v S⟩

-- ---------- rDrain orbit lift ----------


/-- **rDrain orbit-level TMARK2@4 preservation.** Along any orbit whose predecessors (indices < N)
are all rDrain cell-path configs, the config at index N has the same slot 4 as the orbit's start —
including the step INTO R_DRIVER(155), because the battery's hypothesis sits on the SOURCE label
(only steps from 155 pop TMARK2). Induction on N via wl_orbit_succ_bind + Option-bind reduction,
dispatching through wl_r_step_tmark2_inv. Verbatim twin of `wl_orbit_tmark_const` (L/inc 4s-4). -/

theorem wl_r_orbit_tmark2_const {cfg : walkPhaseTM.Cfg} :
    ∀ N, (∀ j < N, ∃ c, wlOrbit j cfg = some c ∧ wlRCellPathLabel c) →
      ∀ cN, wlOrbit N cfg = some cN → cN.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) := by
  intro N
  induction N with
  | zero =>
    intro _ cN horbit
    have h0 : wlOrbit 0 cfg = some cfg := rfl
    rw [h0] at horbit
    have hcN : cN = cfg := Option.some.inj horbit.symm
    subst hcN
    rfl
  | succ k ih =>
    intro hrange cN horbit
    obtain ⟨c, horbit_k, hcell_c⟩ := hrange k (Nat.lt_succ_self k)
    have htmark_k : c.stk (4 : Fin 27) = cfg.stk (4 : Fin 27) :=
      ih (fun j hj => hrange j (by omega)) c horbit_k
    have hseq : walkPhaseTM.step c = some cN := by
      have h1 := wl_orbit_succ_bind k cfg
      rw [horbit_k] at h1
      have h2 : (some c) >>= walkPhaseTM.step = walkPhaseTM.step c := rfl
      rw [h2] at h1
      rw [horbit] at h1
      exact h1.symm
    have htmark := wl_r_step_tmark2_inv hcell_c hseq
    exact htmark.trans htmark_k

-- ---------- rDrain range closure up to first R_DRIVER ----------


/-- **rDrain range closure up to first R_DRIVER.** If N is a first-reach index for R_DRIVER(155)
from an rDrain cell config, every j ≤ N has an orbit config that is a cell-path config or carries
label 155. Induction on j: wl_r_cell_succ_exists keeps the orbit alive, wl_r_cell_succ_label keeps
successors in range, and a label-155 config below N contradicts minimality. Mirror of
`wl_orbit_cell_upto_first_driver` (L/inc 4s-5a). -/

theorem wl_r_orbit_cell_upto_first_driver {cfg : walkPhaseTM.Cfg} (hcell0 : wlRCellPathLabel cfg)
    {N : ℕ} (hmin : ∀ m < N, wlOrbitLabel m cfg ≠ some (155 : Fin 168)) :
    ∀ j ≤ N, ∃ c, wlOrbit j cfg = some c ∧
      (wlRCellPathLabel c ∨ c.l = some (155 : Fin 168)) := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨cfg, rfl, Or.inl hcell0⟩
  | succ k ih =>
    intro hk1
    obtain ⟨c, horbit_k, hrange_k⟩ := ih (by omega)
    rcases hrange_k with hcell_c | h155_c
    · -- c is a cell config: successor exists, Lemma A keeps it in range
      obtain ⟨c', hseq⟩ := wl_r_cell_succ_exists hcell_c
      have horbit_k1 : wlOrbit k.succ cfg = some c' := by
        have h1 := wl_orbit_succ_bind k cfg
        rw [horbit_k] at h1
        have h2 : (some c) >>= walkPhaseTM.step = walkPhaseTM.step c := rfl
        rw [h2, hseq] at h1
        exact h1
      exact ⟨c', horbit_k1, wl_r_cell_succ_label hcell_c hseq⟩
    · -- c.l = some 155 with k < N contradicts first-reach minimality
      exfalso
      have hlabel : wlOrbitLabel k cfg = some (155 : Fin 168) := by
        show (wlOrbit k cfg).bind (fun x => x.l) = some (155 : Fin 168)
        rw [horbit_k]
        exact h155_c
      exact hmin k (by omega) hlabel

-- ---------- B unified per-step invariance (gate-free: battery lemmas carry no reg hypothesis) ----------


/-- **Unified per-step BRUN@7 invariance over the B cell path.** One case-split on `wlBCellPathLabel`
(compute 117–119 via Fin.eq_of_val_eq, chain 120–129 via wl_b_chain_label_cases_all, SKELETON_B 131)
dispatching to the 14 inc 8a battery lemmas — the battery's coverage goal, packaged. Gate-free: the
battery lemmas carry no reg hypothesis (the phantom-operand gate was internal to wl_brun_inv_fused's
proof). Mirror of `wl_r_step_tmark2_inv` / `wl_step_tmark_inv`. -/

theorem wl_b_step_brun_inv {cfg cfg' : walkPhaseTM.Cfg}
    (hcell : wlBCellPathLabel cfg) (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.stk (7 : Fin 27) = cfg.stk (7 : Fin 27) := by
  rcases hcell with hcomp | hchain | h131
  · obtain ⟨l, hl, hlo⟩ := hcomp
    have hcases : l = (117 : Fin 168) ∨ l = 118 ∨ l = 119 := by
      rcases hlo with h | h | h
      · exact Or.inl (Fin.eq_of_val_eq h)
      · exact Or.inr (Or.inl (Fin.eq_of_val_eq h))
      · exact Or.inr (Or.inr (Fin.eq_of_val_eq h))
    rcases hcases with rfl | rfl | rfl
    · exact wl_brun_inv_fused hl hstep
    · exact wl_brun_inv_retain hl hstep
    · exact wl_brun_inv_compute hl hstep
  · obtain ⟨l, hl, hlo, hhi⟩ := hchain
    have hcases := wl_b_chain_label_cases_all l hlo hhi
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact wl_brun_inv_fin_c hl hstep
    · exact wl_brun_inv_restore_s hl hstep
    · exact wl_brun_inv_newctr hl hstep
    · exact wl_brun_inv_b1 hl hstep
    · exact wl_brun_inv_b2 hl hstep
    · exact wl_brun_inv_e6 hl hstep
    · exact wl_brun_inv_e7 hl hstep
    · exact wl_brun_inv_e8 hl hstep
    · exact wl_brun_inv_e9 hl hstep
    · exact wl_brun_inv_e10 hl hstep
  · exact wl_brun_inv_skeleton h131 hstep

-- ---------- B Lemma A: cell-path closure (GATED on reg.B = none, mirroring wl_b_cell_reaches_driver) ----------


/-- **B cell-path closure (Lemma A), GATED on reg.B = none.** Any step from a B cell config with
reg.B = none lands in the cell range again or exits to DRIVER_B(130). The gate feeds
wl_b_fused_step_cases at FUSED_B(117) only (the phantom-operand fact, inc 6i); SKELETON_B(131) steps
into FUSED_B with registers untouched, so the gate transfers by defeq for the membership conclusion.
Mirror of `wl_r_cell_succ_label` / `wl_cell_succ_label`, gated exactly like wl_b_cell_reaches_driver. -/

theorem wl_b_cell_succ_label {cfg cfg' : walkPhaseTM.Cfg}
    (hcell : wlBCellPathLabel cfg) (hb : cfg.var.2.1 = none)
    (hstep : walkPhaseTM.step cfg = some cfg') :
    wlBCellPathLabel cfg' ∨ cfg'.l = some (130 : Fin 168) := by
  rcases cfg with ⟨l0, v, S⟩
  have hbv : v.2.1 = none := hb
  rcases hcell with hcomp | hchain | h131
  · obtain ⟨l, hl, hlo⟩ := hcomp
    have hl' : l0 = some l := by simpa using hl
    subst hl'
    have hcases : l = (117 : Fin 168) ∨ l = 118 ∨ l = 119 := by
      rcases hlo with h | h | h
      · exact Or.inl (Fin.eq_of_val_eq h)
      · exact Or.inr (Or.inl (Fin.eq_of_val_eq h))
      · exact Or.inr (Or.inr (Fin.eq_of_val_eq h))
    rcases hcases with rfl | rfl | rfl
    · -- FUSED_B(117): successor is FIN_C(120) or RETAIN_B(118); gate feeds the step-cases fact
      obtain ⟨l', reg', stk', hseq, hlcases⟩ := wl_b_fused_step_cases v S hbv
      have hc'l : cfg'.l = some l' := by
        rw [Option.some.inj (Eq.trans hstep.symm hseq)]
        rfl
      rcases hlcases with h120 | ⟨h118, _, _⟩
      · exact Or.inl (Or.inr (Or.inl ⟨(120 : Fin 168), by rw [hc'l, h120], by decide, by decide⟩))
      · exact Or.inl (Or.inl ⟨(118 : Fin 168), by rw [hc'l, h118], Or.inr (Or.inl rfl)⟩)
    · -- RETAIN_B(118): successor is COMPUTE_B(119)
      obtain ⟨reg', stk', hseq, _, _⟩ := wl_b_retain_routes_compute v S
      have hc'l : cfg'.l = some (119 : Fin 168) := by
        rw [Option.some.inj (Eq.trans hstep.symm hseq)]
        rfl
      exact Or.inl (Or.inl ⟨(119 : Fin 168), hc'l, Or.inr (Or.inr rfl)⟩)
    · -- COMPUTE_B(119): successor is FUSED_B(117)
      obtain ⟨reg', stk', hseq, _, _⟩ := wl_b_compute_routes_fused v S
      have hc'l : cfg'.l = some (117 : Fin 168) := by
        rw [Option.some.inj (Eq.trans hstep.symm hseq)]
        rfl
      exact Or.inl (Or.inl ⟨(117 : Fin 168), hc'l, Or.inl rfl⟩)
  · obtain ⟨l, hl, hlo, hhi⟩ := hchain
    have hl' : l0 = some l := by simpa using hl
    subst hl'
    have hcases := wl_b_chain_label_cases_all l hlo hhi
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- FIN_C(120): advance-descent (successor stays in chain)
      obtain ⟨c', hseq, hchain_c', _⟩ := wl_b_chain_advance_descent (120 : Fin 168) v S (by decide)
      have hc' : cfg' = c' := Option.some.inj (Eq.trans hstep.symm hseq)
      subst hc'
      exact Or.inl (Or.inr (Or.inl hchain_c'))
    · -- RESTORE_S(121): drain descent (successor is 130 or still in chain)
      obtain ⟨c', hseq, hlcases⟩ := wl_b_restore_s_descent v S
      have hc' : cfg' = c' := Option.some.inj (Eq.trans hstep.symm hseq)
      subst hc'
      rcases hlcases with h130 | ⟨hchain_c', _⟩
      · exact Or.inr h130
      · exact Or.inl (Or.inr (Or.inl hchain_c'))
    · -- NEWCTR(122): drain descent
      obtain ⟨c', hseq, hlcases⟩ := wl_b_newctr_descent v S
      have hc' : cfg' = c' := Option.some.inj (Eq.trans hstep.symm hseq)
      subst hc'
      rcases hlcases with h130 | ⟨hchain_c', _⟩
      · exact Or.inr h130
      · exact Or.inl (Or.inr (Or.inl hchain_c'))
    · -- B1(123): advance-descent
      obtain ⟨c', hseq, hchain_c', _⟩ := wl_b_chain_advance_descent (123 : Fin 168) v S (by decide)
      have hc' : cfg' = c' := Option.some.inj (Eq.trans hstep.symm hseq)
      subst hc'
      exact Or.inl (Or.inr (Or.inl hchain_c'))
    · -- B2(124): advance-descent
      obtain ⟨c', hseq, hchain_c', _⟩ := wl_b_chain_advance_descent (124 : Fin 168) v S (by decide)
      have hc' : cfg' = c' := Option.some.inj (Eq.trans hstep.symm hseq)
      subst hc'
      exact Or.inl (Or.inr (Or.inl hchain_c'))
    · -- E6(125): advance-descent
      obtain ⟨c', hseq, hchain_c', _⟩ := wl_b_chain_advance_descent (125 : Fin 168) v S (by decide)
      have hc' : cfg' = c' := Option.some.inj (Eq.trans hstep.symm hseq)
      subst hc'
      exact Or.inl (Or.inr (Or.inl hchain_c'))
    · -- E7(126): advance-descent
      obtain ⟨c', hseq, hchain_c', _⟩ := wl_b_chain_advance_descent (126 : Fin 168) v S (by decide)
      have hc' : cfg' = c' := Option.some.inj (Eq.trans hstep.symm hseq)
      subst hc'
      exact Or.inl (Or.inr (Or.inl hchain_c'))
    · -- E8(127): drain descent
      obtain ⟨c', hseq, hlcases⟩ := wl_b_e8_descent v S
      have hc' : cfg' = c' := Option.some.inj (Eq.trans hstep.symm hseq)
      subst hc'
      rcases hlcases with h130 | ⟨hchain_c', _⟩
      · exact Or.inr h130
      · exact Or.inl (Or.inr (Or.inl hchain_c'))
    · -- E9(128): advance-descent
      obtain ⟨c', hseq, hchain_c', _⟩ := wl_b_chain_advance_descent (128 : Fin 168) v S (by decide)
      have hc' : cfg' = c' := Option.some.inj (Eq.trans hstep.symm hseq)
      subst hc'
      exact Or.inl (Or.inr (Or.inl hchain_c'))
    · -- E10(129): drain descent (none-case exits to DRIVER_B 130)
      obtain ⟨c', hseq, hlcases⟩ := wl_b_e10_descent v S
      have hc' : cfg' = c' := Option.some.inj (Eq.trans hstep.symm hseq)
      subst hc'
      rcases hlcases with h130 | ⟨hchain_c', _⟩
      · exact Or.inr h130
      · exact Or.inl (Or.inr (Or.inl hchain_c'))
  · -- SKELETON_B(131): successor is FUSED_B(117) with registers untouched — gate not needed for
    -- the membership conclusion (it IS needed to continue past 117; that threading is item 5/6-7 work)
    have hl' : l0 = some (131 : Fin 168) := by simpa using h131
    subst hl'
    have hc'l : cfg'.l = some (117 : Fin 168) := by
      rw [Option.some.inj (Eq.trans hstep.symm (wl_skel_b_step v S))]
      rfl
    exact Or.inl (Or.inl ⟨(117 : Fin 168), hc'l, Or.inl rfl⟩)

-- ---------- B successor existence (GATED on reg.B = none) ----------


/-- **B cell configs never halt (gated).** Every wlBCellPathLabel config with reg.B = none has an
explicit some-successor — the gate feeds wl_b_fused_step_cases at FUSED_B(117) only. Mirror of
`wl_r_cell_succ_exists`, gated like wl_b_cell_reaches_driver. -/

theorem wl_b_cell_succ_exists {cfg : walkPhaseTM.Cfg}
    (hcell : wlBCellPathLabel cfg) (hb : cfg.var.2.1 = none) :
    ∃ cfg', walkPhaseTM.step cfg = some cfg' := by
  rcases cfg with ⟨l0, v, S⟩
  have hbv : v.2.1 = none := hb
  rcases hcell with hcomp | hchain | h131
  · obtain ⟨l, hl, hlo⟩ := hcomp
    have hl' : l0 = some l := by simpa using hl
    subst hl'
    have hcases : l = (117 : Fin 168) ∨ l = 118 ∨ l = 119 := by
      rcases hlo with h | h | h
      · exact Or.inl (Fin.eq_of_val_eq h)
      · exact Or.inr (Or.inl (Fin.eq_of_val_eq h))
      · exact Or.inr (Or.inr (Fin.eq_of_val_eq h))
    rcases hcases with rfl | rfl | rfl
    · obtain ⟨l', reg', stk', hseq, _⟩ := wl_b_fused_step_cases v S hbv
      exact ⟨_, hseq⟩
    · obtain ⟨reg', stk', hseq, _, _⟩ := wl_b_retain_routes_compute v S
      exact ⟨_, hseq⟩
    · obtain ⟨reg', stk', hseq, _, _⟩ := wl_b_compute_routes_fused v S
      exact ⟨_, hseq⟩
  · obtain ⟨l, hl, hlo, hhi⟩ := hchain
    have hl' : l0 = some l := by simpa using hl
    subst hl'
    have hcases := wl_b_chain_label_cases_all l hlo hhi
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨c', hseq, _, _⟩ := wl_b_chain_advance_descent (120 : Fin 168) v S (by decide)
      exact ⟨c', hseq⟩
    · obtain ⟨c', hseq, _⟩ := wl_b_restore_s_descent v S
      exact ⟨c', hseq⟩
    · obtain ⟨c', hseq, _⟩ := wl_b_newctr_descent v S
      exact ⟨c', hseq⟩
    · obtain ⟨c', hseq, _, _⟩ := wl_b_chain_advance_descent (123 : Fin 168) v S (by decide)
      exact ⟨c', hseq⟩
    · obtain ⟨c', hseq, _, _⟩ := wl_b_chain_advance_descent (124 : Fin 168) v S (by decide)
      exact ⟨c', hseq⟩
    · obtain ⟨c', hseq, _, _⟩ := wl_b_chain_advance_descent (125 : Fin 168) v S (by decide)
      exact ⟨c', hseq⟩
    · obtain ⟨c', hseq, _, _⟩ := wl_b_chain_advance_descent (126 : Fin 168) v S (by decide)
      exact ⟨c', hseq⟩
    · obtain ⟨c', hseq, _⟩ := wl_b_e8_descent v S
      exact ⟨c', hseq⟩
    · obtain ⟨c', hseq, _, _⟩ := wl_b_chain_advance_descent (128 : Fin 168) v S (by decide)
      exact ⟨c', hseq⟩
    · obtain ⟨c', hseq, _⟩ := wl_b_e10_descent v S
      exact ⟨c', hseq⟩
  · have hl' : l0 = some (131 : Fin 168) := by simpa using h131
    subst hl'
    exact ⟨_, wl_skel_b_step v S⟩

-- ---------- B orbit lift (gate-free: pure slot-7 fact under the range hypothesis) ----------


/-- **B orbit-level BRUN@7 preservation.** Along any orbit whose predecessors (indices < N) are all
B cell-path configs, the config at index N has the same slot 7 as the orbit's start — including the
step INTO DRIVER_B(130). Gate-free: a pure slot-7 fact under the range hypothesis, dispatching
through wl_b_step_brun_inv. Verbatim twin of `wl_r_orbit_tmark2_const` / `wl_orbit_tmark_const`. -/

theorem wl_b_orbit_brun_const {cfg : walkPhaseTM.Cfg} :
    ∀ N, (∀ j < N, ∃ c, wlOrbit j cfg = some c ∧ wlBCellPathLabel c) →
      ∀ cN, wlOrbit N cfg = some cN → cN.stk (7 : Fin 27) = cfg.stk (7 : Fin 27) := by
  intro N
  induction N with
  | zero =>
    intro _ cN horbit
    have h0 : wlOrbit 0 cfg = some cfg := rfl
    rw [h0] at horbit
    have hcN : cN = cfg := Option.some.inj horbit.symm
    subst hcN
    rfl
  | succ k ih =>
    intro hrange cN horbit
    obtain ⟨c, horbit_k, hcell_c⟩ := hrange k (Nat.lt_succ_self k)
    have hbrun_k : c.stk (7 : Fin 27) = cfg.stk (7 : Fin 27) :=
      ih (fun j hj => hrange j (by omega)) c horbit_k
    have hseq : walkPhaseTM.step c = some cN := by
      have h1 := wl_orbit_succ_bind k cfg
      rw [horbit_k] at h1
      have h2 : (some c) >>= walkPhaseTM.step = walkPhaseTM.step c := rfl
      rw [h2] at h1
      rw [horbit] at h1
      exact h1.symm
    have hbrun := wl_b_step_brun_inv hcell_c hseq
    exact hbrun.trans hbrun_k


#print axioms wl_r_step_tmark2_inv
#print axioms wl_r_cell_succ_label
#print axioms wl_r_cell_succ_exists
#print axioms wl_r_orbit_tmark2_const
#print axioms wl_r_orbit_cell_upto_first_driver
#print axioms wl_b_step_brun_inv
#print axioms wl_b_cell_succ_label
#print axioms wl_b_cell_succ_exists
#print axioms wl_b_orbit_brun_const

-- ================= B.2 inc 8d — rMat pass-through composition (Spec 1, item 3 close) =================


/-!
# inc 8d probe — rMat pass-through composition (Spec 1, item 3)

Tie the rMat handoff region (labels 132–136) to R_DRIVER(155):

- `wl_reaches_label_of_step`: generalized one-step label reachability
  (the `wl_reaches_driver_of_exit` pattern with the exit label arbitrary).
- `wlRMatLabel`: region predicate, mirrors the chain predicates.
- Four atomic legs by list induction over the drain stacks:
  PF2_A(133) → MAT_PF2_B(134) over PF@12; MAT_PF2_B(134) → R_DRIVER(155)
  over SCR@11; PT2_A(135) → MAT_PT2_B(136) over PT@13; MAT_PT2_B(136) →
  R_DRIVER(155) over SCR@11. Each rides the inc 5g shaped step facts with
  the eta-bridge idiom (by_cases + subst + simp on the shaped stack defs).
- Two compositions (PF and PT chains) via orbit extraction + `wl_orbit_add`,
  mirroring `wl_b_fin_reaches_driver`.
- Headline `wl_rmat_reaches_driver`: every rMat config reaches R_DRIVER(155),
  gated on the sole halt arm — MAT_R_BRANCH(132) with SEL@26 = [] halts;
  the gate is discharged at region entry by the global assembly (item 6).
-/

open walkPhaseTM

/-- One-step label reachability, generalized from `wl_reaches_driver_of_exit`
(the exit label is arbitrary): a step tie plus the successor's label gives
reachability of that label from the source config. -/
theorem wl_reaches_label_of_step {l : Fin 168} {cfg cfg' : walkPhaseTM.Cfg}
    (hstep : walkPhaseTM.step cfg = some cfg') (hl : cfg'.l = some l) :
    wlReachesLabel l cfg := by
  refine ⟨1, ?_⟩
  simp only [wlOrbitLabel]
  have h1 : wlOrbit 1 cfg = some cfg' := by
    have hp := wl_orbit_succ hstep 0
    simpa [wlOrbit] using hp
  rw [h1]
  exact hl

/-- rMat handoff region predicate: labels 132–136 (MAT_R_BRANCH, the PF
chain 133→134, and the PT chain 135→136). Mirrors the chain predicates. -/
def wlRMatLabel (cfg : walkPhaseTM.Cfg) : Prop :=
  ∃ l : Fin 168, cfg.l = some l ∧ 132 ≤ l.val ∧ l.val ≤ 136

section Legs

/-- PF2_A(133) reaches MAT_PF2_B(134): induction on the PF@12 stack — each
some-step moves one element to SCR@11 and self-loops; exhaustion exits. -/
theorem wl_rmat_pf_a_reaches_b {cfg : walkPhaseTM.Cfg} (h133 : cfg.l = some (133 : Fin 168)) :
    wlReachesLabel (134 : Fin 168) cfg := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (133 : Fin 168) := by simpa using h133
  subst hl0
  have aux : ∀ (pf : List Bool) (v : CCReg) (S : Fin 27 → List Bool),
      S (12 : Fin 27) = pf →
      wlReachesLabel (134 : Fin 168) ⟨some (133 : Fin 168), v, S⟩ := by
    intro pf
    induction pf with
    | nil =>
      intro v S hS
      have hf := wl_rmat_pf2_a_none v (S (11 : Fin 27)) S
      have hsh : wlRMatPfAStk [] (S (11 : Fin 27)) S = S := by
        funext k
        by_cases h12 : k = (12 : Fin 27)
        · subst h12; simp [wlRMatPfAStk, hS]
        · by_cases h11 : k = (11 : Fin 27)
          · subst h11; simp [wlRMatPfAStk]
          · simp [wlRMatPfAStk, h12, h11]
      rw [hsh] at hf
      exact wl_reaches_label_of_step hf rfl
    | cons b rest ih =>
      intro v S hS
      have hseq := wl_rmat_pf2_a_some v b rest (S (11 : Fin 27)) S
      have heta : wlRMatPfAStk (S (12 : Fin 27)) (S (11 : Fin 27)) S = S := by
        funext k
        by_cases h12 : k = (12 : Fin 27)
        · subst h12; simp [wlRMatPfAStk]
        · by_cases h11 : k = (11 : Fin 27)
          · subst h11; simp [wlRMatPfAStk]
          · simp [wlRMatPfAStk, h12, h11]
      have hgoal : wlReachesLabel (134 : Fin 168)
          ⟨some (133 : Fin 168), v, wlRMatPfAStk (b :: rest) (S (11 : Fin 27)) S⟩ := by
        refine wl_reaches_of_step hseq ?_
        exact ih (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2)
          (wlRMatPfAStk rest (b :: S (11 : Fin 27)) S)
          (by simp [wlRMatPfAStk])
      rw [← heta, hS]
      exact hgoal
  exact aux (S (12 : Fin 27)) v S rfl

/-- MAT_PF2_B(134) reaches R_DRIVER(155): induction on the SCR@11 stack —
each some-step dual-pushes to CONST@16 and PF@12 and self-loops; exhaustion
exits to the driver. -/
theorem wl_rmat_pf_b_reaches_driver {cfg : walkPhaseTM.Cfg} (h134 : cfg.l = some (134 : Fin 168)) :
    wlReachesLabel (155 : Fin 168) cfg := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (134 : Fin 168) := by simpa using h134
  subst hl0
  have aux : ∀ (scr : List Bool) (v : CCReg) (S : Fin 27 → List Bool),
      S (11 : Fin 27) = scr →
      wlReachesLabel (155 : Fin 168) ⟨some (134 : Fin 168), v, S⟩ := by
    intro scr
    induction scr with
    | nil =>
      intro v S hS
      have hf := wl_rmat_pf2_b_none v (S (16 : Fin 27)) (S (12 : Fin 27)) S
      have hsh : wlRMatPfBStk [] (S (16 : Fin 27)) (S (12 : Fin 27)) S = S := by
        funext k
        by_cases h11 : k = (11 : Fin 27)
        · subst h11; simp [wlRMatPfBStk, hS]
        · by_cases h16 : k = (16 : Fin 27)
          · subst h16; simp [wlRMatPfBStk]
          · by_cases h12 : k = (12 : Fin 27)
            · subst h12; simp [wlRMatPfBStk]
            · simp [wlRMatPfBStk, h11, h16, h12]
      rw [hsh] at hf
      exact wl_reaches_label_of_step hf rfl
    | cons b rest ih =>
      intro v S hS
      have hseq := wl_rmat_pf2_b_some v b rest (S (16 : Fin 27)) (S (12 : Fin 27)) S
      have heta : wlRMatPfBStk (S (11 : Fin 27)) (S (16 : Fin 27)) (S (12 : Fin 27)) S = S := by
        funext k
        by_cases h11 : k = (11 : Fin 27)
        · subst h11; simp [wlRMatPfBStk]
        · by_cases h16 : k = (16 : Fin 27)
          · subst h16; simp [wlRMatPfBStk]
          · by_cases h12 : k = (12 : Fin 27)
            · subst h12; simp [wlRMatPfBStk]
            · simp [wlRMatPfBStk, h11, h16, h12]
      have hgoal : wlReachesLabel (155 : Fin 168)
          ⟨some (134 : Fin 168), v,
            wlRMatPfBStk (b :: rest) (S (16 : Fin 27)) (S (12 : Fin 27)) S⟩ := by
        refine wl_reaches_of_step hseq ?_
        exact ih (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2)
          (wlRMatPfBStk rest (b :: S (16 : Fin 27)) (b :: S (12 : Fin 27)) S)
          (by simp [wlRMatPfBStk])
      rw [← heta, hS]
      exact hgoal
  exact aux (S (11 : Fin 27)) v S rfl

/-- PT2_A(135) reaches MAT_PT2_B(136): induction on the PT@13 stack. -/
theorem wl_rmat_pt_a_reaches_b {cfg : walkPhaseTM.Cfg} (h135 : cfg.l = some (135 : Fin 168)) :
    wlReachesLabel (136 : Fin 168) cfg := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (135 : Fin 168) := by simpa using h135
  subst hl0
  have aux : ∀ (pt : List Bool) (v : CCReg) (S : Fin 27 → List Bool),
      S (13 : Fin 27) = pt →
      wlReachesLabel (136 : Fin 168) ⟨some (135 : Fin 168), v, S⟩ := by
    intro pt
    induction pt with
    | nil =>
      intro v S hS
      have hf := wl_rmat_pt2_a_none v (S (11 : Fin 27)) S
      have hsh : wlRMatPtAStk [] (S (11 : Fin 27)) S = S := by
        funext k
        by_cases h13 : k = (13 : Fin 27)
        · subst h13; simp [wlRMatPtAStk, hS]
        · by_cases h11 : k = (11 : Fin 27)
          · subst h11; simp [wlRMatPtAStk]
          · simp [wlRMatPtAStk, h13, h11]
      rw [hsh] at hf
      exact wl_reaches_label_of_step hf rfl
    | cons b rest ih =>
      intro v S hS
      have hseq := wl_rmat_pt2_a_some v b rest (S (11 : Fin 27)) S
      have heta : wlRMatPtAStk (S (13 : Fin 27)) (S (11 : Fin 27)) S = S := by
        funext k
        by_cases h13 : k = (13 : Fin 27)
        · subst h13; simp [wlRMatPtAStk]
        · by_cases h11 : k = (11 : Fin 27)
          · subst h11; simp [wlRMatPtAStk]
          · simp [wlRMatPtAStk, h13, h11]
      have hgoal : wlReachesLabel (136 : Fin 168)
          ⟨some (135 : Fin 168), v, wlRMatPtAStk (b :: rest) (S (11 : Fin 27)) S⟩ := by
        refine wl_reaches_of_step hseq ?_
        exact ih (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2)
          (wlRMatPtAStk rest (b :: S (11 : Fin 27)) S)
          (by simp [wlRMatPtAStk])
      rw [← heta, hS]
      exact hgoal
  exact aux (S (13 : Fin 27)) v S rfl

/-- MAT_PT2_B(136) reaches R_DRIVER(155): induction on the SCR@11 stack. -/
theorem wl_rmat_pt_b_reaches_driver {cfg : walkPhaseTM.Cfg} (h136 : cfg.l = some (136 : Fin 168)) :
    wlReachesLabel (155 : Fin 168) cfg := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (136 : Fin 168) := by simpa using h136
  subst hl0
  have aux : ∀ (scr : List Bool) (v : CCReg) (S : Fin 27 → List Bool),
      S (11 : Fin 27) = scr →
      wlReachesLabel (155 : Fin 168) ⟨some (136 : Fin 168), v, S⟩ := by
    intro scr
    induction scr with
    | nil =>
      intro v S hS
      have hf := wl_rmat_pt2_b_none v (S (16 : Fin 27)) (S (13 : Fin 27)) S
      have hsh : wlRMatPtBStk [] (S (16 : Fin 27)) (S (13 : Fin 27)) S = S := by
        funext k
        by_cases h11 : k = (11 : Fin 27)
        · subst h11; simp [wlRMatPtBStk, hS]
        · by_cases h16 : k = (16 : Fin 27)
          · subst h16; simp [wlRMatPtBStk]
          · by_cases h13 : k = (13 : Fin 27)
            · subst h13; simp [wlRMatPtBStk]
            · simp [wlRMatPtBStk, h11, h16, h13]
      rw [hsh] at hf
      exact wl_reaches_label_of_step hf rfl
    | cons b rest ih =>
      intro v S hS
      have hseq := wl_rmat_pt2_b_some v b rest (S (16 : Fin 27)) (S (13 : Fin 27)) S
      have heta : wlRMatPtBStk (S (11 : Fin 27)) (S (16 : Fin 27)) (S (13 : Fin 27)) S = S := by
        funext k
        by_cases h11 : k = (11 : Fin 27)
        · subst h11; simp [wlRMatPtBStk]
        · by_cases h16 : k = (16 : Fin 27)
          · subst h16; simp [wlRMatPtBStk]
          · by_cases h13 : k = (13 : Fin 27)
            · subst h13; simp [wlRMatPtBStk]
            · simp [wlRMatPtBStk, h11, h16, h13]
      have hgoal : wlReachesLabel (155 : Fin 168)
          ⟨some (136 : Fin 168), v,
            wlRMatPtBStk (b :: rest) (S (16 : Fin 27)) (S (13 : Fin 27)) S⟩ := by
        refine wl_reaches_of_step hseq ?_
        exact ih (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2)
          (wlRMatPtBStk rest (b :: S (16 : Fin 27)) (b :: S (13 : Fin 27)) S)
          (by simp [wlRMatPtBStk])
      rw [← heta, hS]
      exact hgoal
  exact aux (S (11 : Fin 27)) v S rfl

end Legs

section Chains

/-- PF chain composition: PF2_A(133) reaches R_DRIVER(155) — the A-leg
extracts an intermediate config at label 134, the B-leg finishes. Mirrors
`wl_b_fin_reaches_driver`. -/
theorem wl_rmat_pf_reaches_driver {cfg : walkPhaseTM.Cfg} (h133 : cfg.l = some (133 : Fin 168)) :
    wlReachesLabel (155 : Fin 168) cfg := by
  obtain ⟨N, hN⟩ := wl_rmat_pf_a_reaches_b h133
  obtain ⟨cN, horbitN, hcNl⟩ := wl_orbit_label_eq_some hN
  obtain ⟨M, hM⟩ := wl_rmat_pf_b_reaches_driver (cfg := cN) hcNl
  refine ⟨N + M, ?_⟩
  show (wlOrbit (N + M) cfg).bind (fun x => x.l) = some (155 : Fin 168)
  rw [wl_orbit_add horbitN]
  exact hM

/-- PT chain composition: PT2_A(135) reaches R_DRIVER(155). -/
theorem wl_rmat_pt_reaches_driver {cfg : walkPhaseTM.Cfg} (h135 : cfg.l = some (135 : Fin 168)) :
    wlReachesLabel (155 : Fin 168) cfg := by
  obtain ⟨N, hN⟩ := wl_rmat_pt_a_reaches_b h135
  obtain ⟨cN, horbitN, hcNl⟩ := wl_orbit_label_eq_some hN
  obtain ⟨M, hM⟩ := wl_rmat_pt_b_reaches_driver (cfg := cN) hcNl
  refine ⟨N + M, ?_⟩
  show (wlOrbit (N + M) cfg).bind (fun x => x.l) = some (155 : Fin 168)
  rw [wl_orbit_add horbitN]
  exact hM

end Chains

/-- **rMat pass-through composition (Spec 1, item 3).** Every rMat config
(labels 132–136) reaches R_DRIVER(155), gated on the sole halt arm:
MAT_R_BRANCH(132) with SEL@26 = [] halts instead. The gate is a real
precondition — at region entry the global assembly (item 6) must establish
SEL@26 ≠ [] (the census-native blank-selection materialization). -/
theorem wl_rmat_reaches_driver {cfg : walkPhaseTM.Cfg} (hmat : wlRMatLabel cfg)
    (hgate : cfg.l = some (132 : Fin 168) → cfg.stk (26 : Fin 27) ≠ []) :
    wlReachesLabel (155 : Fin 168) cfg := by
  rcases cfg with ⟨l0, v, S⟩
  obtain ⟨l, hl, hlo, hhi⟩ := hmat
  have hl' : l0 = some l := by simpa using hl
  subst hl'
  have hcases : l = (132 : Fin 168) ∨ l = 133 ∨ l = 134 ∨ l = 135 ∨ l = 136 := by
    have hnat : l.val = 132 ∨ l.val = 133 ∨ l.val = 134 ∨ l.val = 135 ∨ l.val = 136 := by omega
    rcases hnat with h | h | h | h | h
    · exact Or.inl (Fin.eq_of_val_eq h)
    · exact Or.inr (Or.inl (Fin.eq_of_val_eq h))
    · exact Or.inr (Or.inr (Or.inl (Fin.eq_of_val_eq h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.eq_of_val_eq h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Fin.eq_of_val_eq h))))
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · -- MAT_R_BRANCH(132): the gate excludes the halt arm; branch into PF or PT chain
    have hne : S (26 : Fin 27) ≠ [] := hgate rfl
    cases hS26 : S (26 : Fin 27) with
    | nil => exact (hne hS26).elim
    | cons b rest =>
      have heta : wlRMatSelStk (S (26 : Fin 27)) S = S := by
        funext k
        by_cases h26 : k = (26 : Fin 27)
        · subst h26; simp [wlRMatSelStk]; rfl
        · simp [wlRMatSelStk, h26]; rfl
      rw [← heta, hS26]
      cases b with
      | false =>
        have hseq := wl_rmat_branch_false v rest S
        refine wl_reaches_of_step hseq ?_
        exact wl_rmat_pf_reaches_driver rfl
      | true =>
        have hseq := wl_rmat_branch_true v rest S
        refine wl_reaches_of_step hseq ?_
        exact wl_rmat_pt_reaches_driver rfl
  · exact wl_rmat_pf_reaches_driver rfl
  · exact wl_rmat_pf_b_reaches_driver rfl
  · exact wl_rmat_pt_reaches_driver rfl
  · exact wl_rmat_pt_b_reaches_driver rfl

-- Verification: axiom baseline on every landed declaration.
#print axioms wl_reaches_label_of_step
#print axioms wlRMatLabel
#print axioms wl_rmat_pf_a_reaches_b
#print axioms wl_rmat_pf_b_reaches_driver
#print axioms wl_rmat_pt_a_reaches_b
#print axioms wl_rmat_pt_b_reaches_driver
#print axioms wl_rmat_pf_reaches_driver
#print axioms wl_rmat_pt_reaches_driver
#print axioms wl_rmat_reaches_driver

-- ================= B.2 inc 8e — rDrain fuel iteration + unconditional exit (Spec 1, item 5, R side) =================


/-!
# inc 8e probe — rDrain fuel iteration + unconditional exit (Spec 1, item 5, R side)

The cells(R) story: from any R_DRIVER(155) config, some orbit consumes ALL TMARK2@4 markers
(one cell visit per marker) and then exits to a HALTED config. Existence-only per AC-5d —
no numeric step bound (the B.4 ledger bound remains separate).

Verbatim twins of the L-side fuel-iteration stack (inc 4s-5c, :5553–5698) with labels/slots
swapped (59→155, 60→157, slot 5→slot 4), riding:

- `wl_rdriver_some_gen` / `wl_rdriver_none_step` (inc 6b — generalized driver pops, opaque stacks);
- `wl_r_cell_reaches_driver` (inc 7e — cell-path reachability of R_DRIVER);
- the inc 8c lift stack (`wl_r_orbit_tmark2_const`, `wl_r_orbit_cell_upto_first_driver`);
- `wl_R_exit_reaches_halt` (inc 6c — BASE_TT → DRAIN → halt exit chain, conditional on @4 = []).

The transparency trap is inherited: the fuel-iteration cons case composes orbits through the
type-directed Eq.trans/congrArg chain (NO rw on the visit equation against an rcased dependent
stack — Λ/Fin 168 implicit-transparency boundary), exactly as `wl_L_fuel_iterate_aux` does.
-/

/-- **rDrain visit-consume, generalized to arbitrary stacks.** One cell visit consumes exactly one
TMARK2: from R_DRIVER(155) with slot 4 = `marker :: tRest`, some orbit reaches a config at label
155 whose slot 4 is `tRest`. Composition mirrors `wl_ldriver_visit_consume_gen` (L/inc 4s-5b):
driver pop (`wl_rdriver_some_gen` → SKEL_R(157) with slot 4 = `tRest`, marker into register.1) +
first reach from SKEL_R (`wl_r_cell_reaches_driver` + `wl_orbit_least_label`) + range closure
(`wl_r_orbit_cell_upto_first_driver`, inc 8c) discharging the lift's hypothesis + orbit lift
(`wl_r_orbit_tmark2_const`, inc 8c) carrying slot 4 across the cell path + `wl_orbit_succ`
re-indexing. -/
theorem wl_rdriver_visit_consume_gen (v : CCReg) (marker : Bool) (tRest : List Bool)
    (stk : Fin 27 → List Bool) (h4 : stk (4 : Fin 27) = marker :: tRest) :
    ∃ (N : ℕ) (cfg₂ : walkPhaseTM.Cfg),
      wlOrbit N.succ ⟨some (155 : Fin 168), v, stk⟩ = some cfg₂ ∧
      cfg₂.l = some (155 : Fin 168) ∧
      cfg₂.stk (4 : Fin 27) = tRest := by
  have hstep₀ := wl_rdriver_some_gen v marker tRest stk h4
  let cfg₁ : walkPhaseTM.Cfg := ⟨some (157 : Fin 168),
    (some marker, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), Function.update stk (4 : Fin 27) tRest⟩
  have hcell₁ : wlRCellPathLabel cfg₁ := Or.inr (Or.inr rfl)
  have hreach : wlReachesLabel (155 : Fin 168) cfg₁ := wl_r_cell_reaches_driver hcell₁
  obtain ⟨N, hreach_N, hmin_N⟩ := wl_orbit_least_label hreach
  have hrangecfg₁ : ∀ j < N, ∃ c, wlOrbit j cfg₁ = some c ∧ wlRCellPathLabel c := by
    intro j hj
    obtain ⟨c, horbit_j, hrange_j⟩ := wl_r_orbit_cell_upto_first_driver hcell₁ hmin_N j (by omega)
    rcases hrange_j with hcell_c | h155_c
    · exact ⟨c, horbit_j, hcell_c⟩
    · exfalso
      have hlabel : wlOrbitLabel j cfg₁ = some (155 : Fin 168) := by
        show (wlOrbit j cfg₁).bind (fun x => x.l) = some (155 : Fin 168)
        rw [horbit_j]
        exact h155_c
      exact hmin_N j hj hlabel
  obtain ⟨c₂, horbit_N, hc₂l⟩ := wl_orbit_label_eq_some hreach_N
  have htmark : c₂.stk (4 : Fin 27) = cfg₁.stk (4 : Fin 27) :=
    wl_r_orbit_tmark2_const N hrangecfg₁ c₂ horbit_N
  have hc₁stk4 : cfg₁.stk (4 : Fin 27) = tRest := rfl
  refine ⟨N, c₂, ?_, hc₂l, htmark.trans hc₁stk4⟩
  have hcomp := wl_orbit_succ hstep₀ N
  rw [hcomp]
  exact horbit_N

/-- **rDrain fuel iteration, marker-list induction.** For every TMARK2 list `tmark`, any
R_DRIVER(155) config with slot 4 = `tmark` has an orbit reaching a R_DRIVER config whose slot 4
is `[]`. Plain structural induction on `tmark`: nil case is the config itself (k = 0); cons case
runs one visit (`wl_rdriver_visit_consume_gen`, marker consumed, slot 4 = `tRest`) and applies the
IH at the reached config. Orbit composition uses `Function.iterate_add` + `comp_apply` — NO rw on
the visit equation, because rcases leaves the stack at the abstract walkPhaseTM.K/Γ type and
rewriting against `some (155 : Fin 168)` there hits the Λ/Fin 168 implicit-transparency boundary;
the chain goes through type-directed `Eq.trans`/`congrArg` instead. Verbatim twin of
`wl_L_fuel_iterate_aux`. -/
theorem wl_R_fuel_iterate_aux : ∀ (tmark : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (155 : Fin 168) → cfg.stk (4 : Fin 27) = tmark →
      ∃ (k : ℕ) (cfg' : walkPhaseTM.Cfg),
        wlOrbit k cfg = some cfg' ∧ cfg'.l = some (155 : Fin 168) ∧
        cfg'.stk (4 : Fin 27) = [] := by
  intro tmark
  induction tmark with
  | nil =>
    intro cfg h155 hstk
    refine ⟨0, cfg, ?_, h155, hstk⟩
    show wlOrbit 0 cfg = some cfg
    rfl
  | cons marker tRest ih =>
    intro cfg h155 hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (155 : Fin 168) := by simpa using h155
    subst hl0
    obtain ⟨N, cfg₂, horbit, hc₂l, hc₂stk⟩ := wl_rdriver_visit_consume_gen v marker tRest S hstk
    obtain ⟨k', c'', horbit', hc''l, hc''stk⟩ := ih cfg₂ hc₂l hc₂stk
    -- Orbit composition WITHOUT rw on horbit: rcases left S at the abstract walkPhaseTM.K/Γ type,
    -- and rewriting with a hypothesis whose LHS carries `some (155 : Fin 168)` against that target
    -- hits the Λ/Fin 168 implicit-transparency boundary. Type-directed Eq.trans/congrArg chain
    -- instead (defeq checks at default transparency); the iterate_add + comp_apply rws are safe
    -- because their patterns are generic.
    have hcomp : wlOrbit (k' + N.succ) ⟨some (155 : Fin 168), v, S⟩ = some c'' := by
      have h2 : (flip bind walkPhaseTM.step)^[N.succ]
          (some ⟨some (155 : Fin 168), v, S⟩) = some cfg₂ := horbit
      have h3 : (flip bind walkPhaseTM.step)^[k'] (some cfg₂) = some c'' := horbit'
      have h4 : (flip bind walkPhaseTM.step)^[k']
          ((flip bind walkPhaseTM.step)^[N.succ]
            (some ⟨some (155 : Fin 168), v, S⟩)) = some c'' :=
        Eq.trans (congrArg _ h2) h3
      have h1 : (flip bind walkPhaseTM.step)^[k' + N.succ]
          (some ⟨some (155 : Fin 168), v, S⟩) =
        (flip bind walkPhaseTM.step)^[k']
          ((flip bind walkPhaseTM.step)^[N.succ]
            (some ⟨some (155 : Fin 168), v, S⟩)) := by
        rw [Function.iterate_add, Function.comp_apply]
      exact Eq.trans h1 h4
    refine ⟨k' + N.succ, c'', hcomp, hc''l, hc''stk⟩

/-- **rDrain fuel iteration (config form).** From any R_DRIVER(155) config, some orbit reaches a
R_DRIVER config with TMARK2@4 = [] — all markers consumed after finitely many visits. This is the
existence-only core of `cells(R) = |TMARK2|`; no numeric step bound (AC-5d). Verbatim twin of
`wl_L_fuel_iterate`. -/
theorem wl_R_fuel_iterate {cfg : walkPhaseTM.Cfg} (h155 : cfg.l = some (155 : Fin 168)) :
    ∃ (k : ℕ) (cfg' : walkPhaseTM.Cfg),
      wlOrbit k cfg = some cfg' ∧ cfg'.l = some (155 : Fin 168) ∧
      cfg'.stk (4 : Fin 27) = [] :=
  wl_R_fuel_iterate_aux (cfg.stk (4 : Fin 27)) cfg h155 rfl

/-- **rDrain unconditional exit.** From ANY R_DRIVER(155) config — no TMARK2 hypothesis — some
orbit reaches a HALTED config: the fuel iteration consumes all markers down to [] at a driver
config, then `wl_R_exit_reaches_halt` (inc 6c) runs BASE_TT → DRAIN → halt. This discharges the
deferral recorded in inc 6c's docstring ("the unconditional version rides the fuel iteration").
Existence-only per AC-5d: no numeric bound. -/
theorem wl_R_unconditional_exit {cfg : walkPhaseTM.Cfg} (h155 : cfg.l = some (155 : Fin 168)) :
    ∃ N c', wlOrbit N cfg = some c' ∧ wlHalted c' := by
  obtain ⟨k, cfg', horbit, hc'l, hc'4⟩ := wl_R_fuel_iterate h155
  obtain ⟨N', c'', horbit', hhalt⟩ := wl_R_exit_reaches_halt (cfg := cfg') hc'l hc'4
  refine ⟨k + N', c'', ?_, hhalt⟩
  rw [wl_orbit_add horbit]
  exact horbit'

-- Verification: axiom baseline on every landed declaration.
#print axioms wl_rdriver_visit_consume_gen
#print axioms wl_R_fuel_iterate_aux
#print axioms wl_R_fuel_iterate
#print axioms wl_R_unconditional_exit

-- ================= B.2 inc 8f — B register-preservation battery + gated range closure (Spec 1, item 5 B-side unblock) =================


/-!
# inc 8f probe — B register-preservation battery + gated range closure (Spec 1, item 5 B-side unblock)

The deferral inc 8c recorded: B's range closure (`wl_b_orbit_cell_upto_first_driver`) needs
reg.B = none at every orbit index below the first DRIVER_B(130) visit, which needs a battery
showing no B cell-path step writes reg.B (`var.2.1`). This increment lands it.

**Battery (14 per-label lemmas `wl_breg_inv_*` + unified dispatch).** Verbatim twins of the inc 8a
BRUN@7 battery with the readout swapped from slot 7 to register component `var.2.1`. δ audit
(WalkPhase.lean:1156–1269): no B cell-path label writes reg.B to a NEW value — 117 carries it or
erases to none only when already none (allNone branch), 119/122 loads preserve `s.2.1`, everything
else is push/pop/branch/goto with registers verbatim. Proof patterns (micro-probed first):
- Pattern A (inline-rfl labels 120/123/124): underscore-stack hred + congrArg .var extraction;
- Pattern B (shaped-fact labels 125/126/128/131): ride the inc 5a/5b step facts, registers verbatim;
- Pattern C (drain labels 121/122/127/129): eta/generalize/cases-src verbatim from the BRUN proofs —
  the shaped facts' successor tuples carry `v.2.1` in the B slot literally;
- 118/119 ride `wl_b_retain_routes_compute` / `wl_b_compute_routes_fused`, which ALREADY state
  `reg'.2.1 = v.2.1` as a conjunct (inc 6 series) — one-liners;
- 117 mirrors `wl_brun_inv_fused`'s skeleton (hshape/generalize/4-way emptiness rcases/ob splits),
  reading .2.1 off each branch's successor literal.

**Gated range closure.** `wl_b_orbit_cell_upto_first_driver` — mirror of the rDrain version with the
reg.B = none entry gate AND a strengthened conclusion carrying `c.var.2.1 = none` at every index
(the induction threads it forward via the battery; consumers needing only range membership drop the
conjunct). This is the last prerequisite for item 5's B side (cells(B) = |BRUN| visits): visit-
consume composes driver pop (`wl_bdriver_some_gen`) + gated first reach (`wl_b_cell_reaches_driver`)
+ this closure + the 8c orbit lift (`wl_b_orbit_brun_const`).
-/

-- ---------- reg.B preservation battery: compute labels ----------

/-- **reg.B preservation — FUSED_B(117).** Any step from a label-117 config preserves `var.2.1`:
the all-none branch erases reg.A/reg.C but lands reg.B := none (source ob = none in that branch);
every other branch carries reg.B through (ctr_only/ctr_str take arbitrary v; str_only/allNone's
reg.B arm). Verbatim twin of `wl_brun_inv_fused` with the .2.1 readout. -/
theorem wl_breg_inv_fused {cfg cfg' : walkPhaseTM.Cfg} (h117 : cfg.l = some (117 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.var.2.1 = cfg.var.2.1 := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (117 : Fin 168) := by simpa using h117
  subst hl0
  rcases v with ⟨oa, ob, oc, cS, cC⟩
  -- mirror-shape rewrite (wl_b_fused_step_cases mechanics): shape at actual slot values = S.
  have hshape : S = wlBFusedStk (S (17 : Fin 27)) (S (14 : Fin 27)) S := by
    have key : ∀ (T : Fin 27 → List Bool),
        T = wlBFusedStk (T (17 : Fin 27)) (T (14 : Fin 27)) T := by
      intro T
      funext k
      by_cases h17 : k = (17 : Fin 27)
      · subst h17; simp [wlBFusedStk]
      · by_cases h14 : k = (14 : Fin 27)
        · subst h14; simp [wlBFusedStk, h17]
        · simp [wlBFusedStk, h17, h14]
    exact key S
  rw [hshape] at hstep
  generalize ha17 : S (17 : Fin 27) = A17 at hstep
  generalize ha14 : S (14 : Fin 27) = A14 at hstep
  rcases A17 with _ | ⟨x, a⟩ <;> rcases A14 with _ | ⟨z, c⟩
  · -- (nil, nil): allNone reads reg.B — case-split on ob (the phantom)
    cases ob with
    | none =>
      have hf := wl_bfused_allnone cS cC S
      have hc' : cfg' = (⟨some (120 : Fin 168), (none, none, none, cS, cC),
          wlBFusedStk [] [] S⟩ : walkPhaseTM.Cfg) := Option.some.inj (Eq.trans hstep.symm hf)
      subst hc'
      rfl
    | some b =>
      have hred : walkPhaseTM.step (⟨some (117 : Fin 168), (oa, some b, oc, cS, cC),
          wlBFusedStk [] [] S⟩ : walkPhaseTM.Cfg) =
          some ⟨some (118 : Fin 168), (none, some b, none, cS, cC),
            Function.update (Function.update (wlBFusedStk [] [] S) (17 : Fin 27) [])
              (14 : Fin 27) []⟩ := rfl
      have hc' : cfg' = (⟨some (118 : Fin 168), (none, some b, none, cS, cC),
            Function.update (Function.update (wlBFusedStk [] [] S) (17 : Fin 27) [])
              (14 : Fin 27) []⟩ : walkPhaseTM.Cfg) := Option.some.inj (Eq.trans hstep.symm hred)
      subst hc'
      rfl
  · -- (nil, cons): STR only → RETAIN_B(118); case-split on ob
    cases ob with
    | none =>
      have hf := wl_bfused_str_only cS cC z c S
      have hc' : cfg' = (⟨some (118 : Fin 168), (none, none, some z, cS, cC),
          wlBFusedStk [] c S⟩ : walkPhaseTM.Cfg) := Option.some.inj (Eq.trans hstep.symm hf)
      subst hc'
      rfl
    | some b =>
      have hred : walkPhaseTM.step (⟨some (117 : Fin 168), (oa, some b, oc, cS, cC),
          wlBFusedStk [] (z :: c) S⟩ : walkPhaseTM.Cfg) =
          some ⟨some (118 : Fin 168), (none, some b, some z, cS, cC),
            Function.update (Function.update (wlBFusedStk [] (z :: c) S) (17 : Fin 27) [])
              (14 : Fin 27) c⟩ := rfl
      have hc' : cfg' = (⟨some (118 : Fin 168), (none, some b, some z, cS, cC),
            Function.update (Function.update (wlBFusedStk [] (z :: c) S) (17 : Fin 27) [])
              (14 : Fin 27) c⟩ : walkPhaseTM.Cfg) := Option.some.inj (Eq.trans hstep.symm hred)
      subst hc'
      rfl
  · -- (cons, nil): Ctr only → RETAIN_B(118); ctr_only takes arbitrary v (reg.B carried through)
    have hf := wl_bfused_ctr_only (oa, ob, oc, cS, cC) x a S
    have hc' : cfg' = (⟨some (118 : Fin 168), (some x, ob, none, cS, cC),
        wlBFusedStk a [] S⟩ : walkPhaseTM.Cfg) := Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl
  · -- (cons, cons): both nonempty → RETAIN_B(118); ctr_str takes arbitrary v
    have hf := wl_bfused_ctr_str (oa, ob, oc, cS, cC) x z a c S
    have hc' : cfg' = (⟨some (118 : Fin 168), (some x, ob, some z, cS, cC),
        wlBFusedStk a c S⟩ : walkPhaseTM.Cfg) := Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl

/-- **reg.B preservation — RETAIN_B(118).** Rides `wl_b_retain_routes_compute` (inc 6 series),
whose third conjunct IS the register fact: `reg'.2.1 = v.2.1`. -/
theorem wl_breg_inv_retain {cfg cfg' : walkPhaseTM.Cfg} (h118 : cfg.l = some (118 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.var.2.1 = cfg.var.2.1 := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (118 : Fin 168) := by simpa using h118
  subst hl0
  obtain ⟨reg', stk', hseq, _, hreg⟩ := wl_b_retain_routes_compute v S
  have hc'l : cfg'.var.2.1 = reg'.2.1 :=
    congrArg (fun c => c.var.2.1) (Option.some.inj (Eq.trans hstep.symm hseq))
  rw [hc'l, hreg]

/-- **reg.B preservation — COMPUTE_B(119).** Rides `wl_b_compute_routes_fused` (inc 6 series);
the load's register tuple preserves `s.2.1` and the fact states it as a conjunct. -/
theorem wl_breg_inv_compute {cfg cfg' : walkPhaseTM.Cfg} (h119 : cfg.l = some (119 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.var.2.1 = cfg.var.2.1 := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (119 : Fin 168) := by simpa using h119
  subst hl0
  obtain ⟨reg', stk', hseq, _, hreg⟩ := wl_b_compute_routes_fused v S
  have hc'l : cfg'.var.2.1 = reg'.2.1 :=
    congrArg (fun c => c.var.2.1) (Option.some.inj (Eq.trans hstep.symm hseq))
  rw [hc'l, hreg]

-- ---------- reg.B preservation battery: chain labels ----------

/-- **reg.B preservation — FIN_C(120).** Branch on the carry-out digit; both branches carry the
register tuple verbatim (δ is branch/push/goto). Pattern A per branch. -/
theorem wl_breg_inv_fin_c {cfg cfg' : walkPhaseTM.Cfg} (h120 : cfg.l = some (120 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.var.2.1 = cfg.var.2.1 := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (120 : Fin 168) := by simpa using h120
  subst hl0
  rcases v with ⟨A, B, C, D4, E⟩
  cases E with
  | false =>
    have hred : walkPhaseTM.step (⟨some (120 : Fin 168), (A, B, C, D4, false), S⟩ : walkPhaseTM.Cfg) =
        some ⟨some (121 : Fin 168), (A, B, C, D4, false), _⟩ := rfl
    have hc' : cfg'.var.2.1 = B :=
      congrArg (fun c => c.var.2.1) (Option.some.inj (Eq.trans hstep.symm hred))
    rw [hc']
  | true =>
    have hred : walkPhaseTM.step (⟨some (120 : Fin 168), (A, B, C, D4, true), S⟩ : walkPhaseTM.Cfg) =
        some ⟨some (121 : Fin 168), (A, B, C, D4, true), _⟩ := rfl
    have hc' : cfg'.var.2.1 = B :=
      congrArg (fun c => c.var.2.1) (Option.some.inj (Eq.trans hstep.symm hred))
    rw [hc']

/-- **reg.B preservation — RESTORE_S(121).** Drain pops Rs@25 → pushes onto STR@14 (self-loop) or
advances to NEWCTR(122); the shaped facts' successor tuples carry `v.2.1` in the B slot literally.
Pattern C verbatim from `wl_brun_inv_restore_s`. -/
theorem wl_breg_inv_restore_s {cfg cfg' : walkPhaseTM.Cfg} (h121 : cfg.l = some (121 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.var.2.1 = cfg.var.2.1 := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (121 : Fin 168) := by simpa using h121
  subst hl0
  have heta : wlRSStk (S (25 : Fin 27)) (S (14 : Fin 27)) S = S := wlRSStk_eta S
  rw [← heta] at hstep
  generalize hs : S (25 : Fin 27) = src at hstep
  cases src with
  | nil =>
    have hf := wl_b_restore_s_none v (S (14 : Fin 27)) S
    have hc' : cfg' = (⟨some (122 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlRSStk [] (S (14 : Fin 27)) S⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl
  | cons b rest =>
    have hf := wl_b_restore_s_some v b rest (S (14 : Fin 27)) S
    have hc' : cfg' = (⟨some (121 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlRSStk rest (b :: S (14 : Fin 27)) S⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl

/-- **reg.B preservation — NEWCTR(122).** Drain pops SumC@21 → pushes onto Ctr@17 (self-loop) or
advances to B1(123) with the carry reset load (`(s.1, s.2.1, s.2.2.1, false, false)` — B preserved).
Pattern C verbatim from `wl_brun_inv_newctr`. -/
theorem wl_breg_inv_newctr {cfg cfg' : walkPhaseTM.Cfg} (h122 : cfg.l = some (122 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.var.2.1 = cfg.var.2.1 := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (122 : Fin 168) := by simpa using h122
  subst hl0
  have heta : wlNCStk (S (21 : Fin 27)) (S (17 : Fin 27)) S = S := wlNCStk_eta S
  rw [← heta] at hstep
  generalize hs : S (21 : Fin 27) = src at hstep
  cases src with
  | nil =>
    have hf := wl_b_newctr_none v (S (17 : Fin 27)) S
    have hc' : cfg' = (⟨some (123 : Fin 168), (none, v.2.1, v.2.2.1, false, false),
        wlNCStk [] (S (17 : Fin 27)) S⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl
  | cons b rest =>
    have hf := wl_b_newctr_some v b rest (S (17 : Fin 27)) S
    have hc' : cfg' = (⟨some (122 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlNCStk rest (b :: S (17 : Fin 27)) S⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl

/-- **reg.B preservation — E6(125).** not tag → O@18; goto E7(126). Rides wl_b_e6_step (inc 5b),
registers verbatim. Pattern B. -/
theorem wl_breg_inv_e6 {cfg cfg' : walkPhaseTM.Cfg} (h125 : cfg.l = some (125 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.var.2.1 = cfg.var.2.1 := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (125 : Fin 168) := by simpa using h125
  subst hl0
  have hf := wl_b_e6_step v S
  have hc' : cfg'.var = v :=
    congrArg (fun c => c.var) (Option.some.inj (Eq.trans hstep.symm hf))
  rw [hc']

/-- **reg.B preservation — E7(126).** head var tag → O@18; goto E8(127). Rides wl_b_e7_step. -/
theorem wl_breg_inv_e7 {cfg cfg' : walkPhaseTM.Cfg} (h126 : cfg.l = some (126 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.var.2.1 = cfg.var.2.1 := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (126 : Fin 168) := by simpa using h126
  subst hl0
  have hf := wl_b_e7_step v S
  have hc' : cfg'.var = v :=
    congrArg (fun c => c.var) (Option.some.inj (Eq.trans hstep.symm hf))
  rw [hc']

/-- **reg.B preservation — E8(127).** Drain pops lenH@22 → pushes false onto O@18 (self-loop) or
advances to E9(128). Pattern C verbatim from `wl_brun_inv_e8`. -/
theorem wl_breg_inv_e8 {cfg cfg' : walkPhaseTM.Cfg} (h127 : cfg.l = some (127 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.var.2.1 = cfg.var.2.1 := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (127 : Fin 168) := by simpa using h127
  subst hl0
  have heta : wlE8Stk (S (22 : Fin 27)) (S (18 : Fin 27)) S = S := wlE8Stk_eta S
  rw [← heta] at hstep
  generalize hs : S (22 : Fin 27) = src at hstep
  cases src with
  | nil =>
    have hf := wl_b_e8_none v (S (18 : Fin 27)) S
    have hc' : cfg' = (⟨some (128 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlE8Stk [] (S (18 : Fin 27)) S⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl
  | cons b rest =>
    have hf := wl_b_e8_some v b rest (S (18 : Fin 27)) S
    have hc' : cfg' = (⟨some (127 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlE8Stk rest (false :: S (18 : Fin 27)) S⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl

/-- **reg.B preservation — B1(123).** Cell-and tag → O@18; goto B2(124). Pattern A. -/
theorem wl_breg_inv_b1 {cfg cfg' : walkPhaseTM.Cfg} (h123 : cfg.l = some (123 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.var.2.1 = cfg.var.2.1 := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (123 : Fin 168) := by simpa using h123
  subst hl0
  have hc' : cfg'.var = v := by
    have hred : walkPhaseTM.step (⟨some (123 : Fin 168), v, S⟩ : walkPhaseTM.Cfg) =
        some ⟨some (124 : Fin 168), v, _⟩ := rfl
    exact congrArg (fun c => c.var) (Option.some.inj (Eq.trans hstep.symm hred))
  rw [hc']

/-- **reg.B preservation — B2(124).** tt literal → O@18; goto E6(125). Pattern A. -/
theorem wl_breg_inv_b2 {cfg cfg' : walkPhaseTM.Cfg} (h124 : cfg.l = some (124 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.var.2.1 = cfg.var.2.1 := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (124 : Fin 168) := by simpa using h124
  subst hl0
  have hc' : cfg'.var = v := by
    have hred : walkPhaseTM.step (⟨some (124 : Fin 168), v, S⟩ : walkPhaseTM.Cfg) =
        some ⟨some (125 : Fin 168), v, _⟩ := rfl
    exact congrArg (fun c => c.var) (Option.some.inj (Eq.trans hstep.symm hred))
  rw [hc']

/-- **reg.B preservation — E9(128).** lenPref terminator t → O@18; goto E10(129). Rides wl_b_e9_step. -/
theorem wl_breg_inv_e9 {cfg cfg' : walkPhaseTM.Cfg} (h128 : cfg.l = some (128 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.var.2.1 = cfg.var.2.1 := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (128 : Fin 168) := by simpa using h128
  subst hl0
  have hf := wl_b_e9_step v S
  have hc' : cfg'.var = v :=
    congrArg (fun c => c.var) (Option.some.inj (Eq.trans hstep.symm hf))
  rw [hc']

/-- **reg.B preservation — E10(129).** Drain pops head@19 → pushes digit onto O@18 (self-loop) or
EXITS to DRIVER_B(130); registers preserved either way. Pattern C verbatim from `wl_brun_inv_e10`. -/
theorem wl_breg_inv_e10 {cfg cfg' : walkPhaseTM.Cfg} (h129 : cfg.l = some (129 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.var.2.1 = cfg.var.2.1 := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (129 : Fin 168) := by simpa using h129
  subst hl0
  have heta : wlE10Stk (S (19 : Fin 27)) (S (18 : Fin 27)) S = S := wlE10Stk_eta S
  rw [← heta] at hstep
  generalize hs : S (19 : Fin 27) = src at hstep
  cases src with
  | nil =>
    have hf := wl_b_e10_none v (S (18 : Fin 27)) S
    have hc' : cfg' = (⟨some (130 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlE10Stk [] (S (18 : Fin 27)) S⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl
  | cons b rest =>
    have hf := wl_b_e10_some v b rest (S (18 : Fin 27)) S
    have hc' : cfg' = (⟨some (129 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        wlE10Stk rest (b :: S (18 : Fin 27)) S⟩ : walkPhaseTM.Cfg) :=
      Option.some.inj (Eq.trans hstep.symm hf)
    subst hc'
    rfl

-- ---------- reg.B preservation battery: skeleton ----------

/-- **reg.B preservation — SKELETON_B(131).** Folds the [f,t,f] and-tag onto O@18; → FUSED_B(117).
Rides wl_skel_b_step (inc 5a), registers verbatim. With this lemma, EVERY B cell-path label
(117–129, 131) has per-step reg.B preservation — the battery's coverage goal. -/
theorem wl_breg_inv_skeleton {cfg cfg' : walkPhaseTM.Cfg} (h131 : cfg.l = some (131 : Fin 168))
    (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.var.2.1 = cfg.var.2.1 := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (131 : Fin 168) := by simpa using h131
  subst hl0
  have hf := wl_skel_b_step v S
  have hc' : cfg'.var = v :=
    congrArg (fun c => c.var) (Option.some.inj (Eq.trans hstep.symm hf))
  rw [hc']

-- ---------- unified per-step reg.B invariance ----------

/-- **Unified per-step reg.B invariance over the B cell path.** One case-split on `wlBCellPathLabel`
(compute 117–119 via Fin.eq_of_val_eq, chain 120–129 via wl_b_chain_label_cases_all, SKELETON_B 131)
dispatching to the 14 inc 8f battery lemmas. Gate-free: no cell-path step writes reg.B to a new
value (δ audit WalkPhase.lean:1156–1269). Mirror of `wl_b_step_brun_inv`. -/
theorem wl_b_step_breg_inv {cfg cfg' : walkPhaseTM.Cfg}
    (hcell : wlBCellPathLabel cfg) (hstep : walkPhaseTM.step cfg = some cfg') :
    cfg'.var.2.1 = cfg.var.2.1 := by
  rcases hcell with hcomp | hchain | h131
  · obtain ⟨l, hl, hlo⟩ := hcomp
    have hcases : l = (117 : Fin 168) ∨ l = 118 ∨ l = 119 := by
      rcases hlo with h | h | h
      · exact Or.inl (Fin.eq_of_val_eq h)
      · exact Or.inr (Or.inl (Fin.eq_of_val_eq h))
      · exact Or.inr (Or.inr (Fin.eq_of_val_eq h))
    rcases hcases with rfl | rfl | rfl
    · exact wl_breg_inv_fused hl hstep
    · exact wl_breg_inv_retain hl hstep
    · exact wl_breg_inv_compute hl hstep
  · obtain ⟨l, hl, hlo, hhi⟩ := hchain
    have hcases := wl_b_chain_label_cases_all l hlo hhi
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact wl_breg_inv_fin_c hl hstep
    · exact wl_breg_inv_restore_s hl hstep
    · exact wl_breg_inv_newctr hl hstep
    · exact wl_breg_inv_b1 hl hstep
    · exact wl_breg_inv_b2 hl hstep
    · exact wl_breg_inv_e6 hl hstep
    · exact wl_breg_inv_e7 hl hstep
    · exact wl_breg_inv_e8 hl hstep
    · exact wl_breg_inv_e9 hl hstep
    · exact wl_breg_inv_e10 hl hstep
  · exact wl_breg_inv_skeleton h131 hstep

-- ---------- gated B range closure (the inc 8c deferral, discharged) ----------

/-- **B range closure, GATED on reg.B = none.** Mirror of `wl_r_orbit_cell_upto_first_driver` with
two additions: the entry gate `hb0 : cfg.var.2.1 = none` (feeds gated Lemma A at every step), and a
strengthened conclusion carrying `c.var.2.1 = none` at every index — the induction threads it
forward via the inc 8f battery (`wl_b_step_breg_inv`). Consumers needing only range membership
(for the orbit lift / visit-consume composition) drop the conjunct. This discharges the deferral
recorded in inc 8c's "deliberately NOT landed" note; it is the last prerequisite for item 5's B side. -/
theorem wl_b_orbit_cell_upto_first_driver {cfg : walkPhaseTM.Cfg} (hcell0 : wlBCellPathLabel cfg)
    (hb0 : cfg.var.2.1 = none)
    {N : ℕ} (hmin : ∀ m < N, wlOrbitLabel m cfg ≠ some (130 : Fin 168)) :
    ∀ j ≤ N, ∃ c, wlOrbit j cfg = some c ∧
      (wlBCellPathLabel c ∨ c.l = some (130 : Fin 168)) ∧ c.var.2.1 = none := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨cfg, rfl, Or.inl hcell0, hb0⟩
  | succ k ih =>
    intro hk1
    obtain ⟨c, horbit_k, hrange_k, hbc_k⟩ := ih (by omega)
    rcases hrange_k with hcell_c | h130_c
    · -- c is a cell config with reg.B = none: gated Lemma A keeps the successor in range;
      -- the battery carries reg.B = none forward
      obtain ⟨c', hseq⟩ := wl_b_cell_succ_exists hcell_c hbc_k
      have horbit_k1 : wlOrbit k.succ cfg = some c' := by
        have h1 := wl_orbit_succ_bind k cfg
        rw [horbit_k] at h1
        have h2 : (some c) >>= walkPhaseTM.step = walkPhaseTM.step c := rfl
        rw [h2, hseq] at h1
        exact h1
      have hrange' := wl_b_cell_succ_label hcell_c hbc_k hseq
      have hbreg' : c'.var.2.1 = none := by
        have hinv := wl_b_step_breg_inv hcell_c hseq
        rw [hinv]
        exact hbc_k
      exact ⟨c', horbit_k1, hrange', hbreg'⟩
    · -- c.l = some 130 with k < N contradicts first-reach minimality
      exfalso
      have hlabel : wlOrbitLabel k cfg = some (130 : Fin 168) := by
        show (wlOrbit k cfg).bind (fun x => x.l) = some (130 : Fin 168)
        rw [horbit_k]
        exact h130_c
      exact hmin k (by omega) hlabel

-- Verification: axiom baseline on every landed declaration.
#print axioms wl_breg_inv_fused
#print axioms wl_breg_inv_retain
#print axioms wl_breg_inv_compute
#print axioms wl_breg_inv_fin_c
#print axioms wl_breg_inv_restore_s
#print axioms wl_breg_inv_newctr
#print axioms wl_breg_inv_e6
#print axioms wl_breg_inv_e7
#print axioms wl_breg_inv_e8
#print axioms wl_breg_inv_b1
#print axioms wl_breg_inv_b2
#print axioms wl_breg_inv_e9
#print axioms wl_breg_inv_e10
#print axioms wl_breg_inv_skeleton
#print axioms wl_b_step_breg_inv
#print axioms wl_b_orbit_cell_upto_first_driver

-- ================= B.2 inc 8g — B-side fuel iteration + rMat handoff (Spec 1, item 5 close) =================


/-!
# inc 8g probe — B-side fuel iteration + rMat handoff (Spec 1, item 5 close)

The cells(B) story: from any DRIVER_B(130) config with reg.B = none, some orbit consumes ALL
BRUN@7 markers (one cell visit per marker) and then hands off to R-BRANCH(132) — the D-E boundary
push + goto, mirroring `wl_R_unconditional_exit`'s exit-to-halt on the rDrain side. Existence-only
per AC-5d — no numeric step bound.

Verbatim twins of the 8e R-side stack (itself a twin of L's inc 4s-5c) with labels/slots swapped
(155→130, 157→131, slot 4→slot 7), plus the two B-specific structural additions:

- **The reg.B = none gate.** B's first reach (`wl_b_cell_reaches_driver`) and range closure
  (inc 8f) are gated on reg.B = none — the phantom-operand fact. The driver pop carries reg.B
  through verbatim (`wl_bdriver_some_gen`'s successor tuple has `v.2.1` in the B slot), so the gate
  transfers by iota at SKELETON_B(131). Visit-consume therefore takes `hb : v.2.1 = none` and
  CARRIES the conjunct `cfg₂.var.2.1 = none` in its conclusion — read off the range closure's
  index-N config (Option.some.inj against the label-extracted c₂) — which is exactly what the
  fuel-iteration induction needs to apply the IH at each reached config. The gate is a real
  precondition discharged by global assembly from the region invariant (nothing writes reg.B in B;
  cf. inc 8f's battery), same status as rMat's halt gate in inc 8d.
- **The handoff target.** B's exit is not halt: DRIVER_B(130) with BRUN@7 = [] pushes TMARK2@4 and
  goes to R-BRANCH(132) (`wl_bdriver_none_step`, inc 6b — the cells(R) = T+1 handoff). The
  composition lemma `wl_B_handoff_to_rmat` rides fuel iteration + that step.

The Λ/Fin 168 transparency trap is inherited: the cons case composes orbits through the
type-directed Eq.trans/congrArg chain (no rw on the visit equation against an rcased dependent
stack), exactly as 8e/L do.
-/

/-- **B visit-consume, generalized to arbitrary stacks, GATED on reg.B = none.** One cell visit
consumes exactly one BRUN marker: from DRIVER_B(130) with slot 7 = `marker :: bRest` and reg.B =
none, some orbit reaches a config at label 130 whose slot 7 is `bRest` AND whose reg.B is still
none (the conjunct feeds the fuel-iteration IH). Composition mirrors `wl_rdriver_visit_consume_gen`
(8e): driver pop (`wl_bdriver_some_gen` → SKELETON_B(131), marker into reg.A, reg.B carried) +
gated first reach (`wl_b_cell_reaches_driver` + `wl_orbit_least_label`) + range closure (inc 8f,
gated) discharging the lift's hypothesis + orbit lift (`wl_b_orbit_brun_const`, 8c — gate-free
slot-7 fact) carrying slot 7 across the cell path + `wl_orbit_succ` re-indexing. The reg.B conjunct
comes from the closure's index-N config, which IS c₂ by Option.some.inj. -/
theorem wl_bdriver_visit_consume_gen (v : CCReg) (marker : Bool) (bRest : List Bool)
    (stk : Fin 27 → List Bool) (h7 : stk (7 : Fin 27) = marker :: bRest)
    (hb : v.2.1 = none) :
    ∃ (N : ℕ) (cfg₂ : walkPhaseTM.Cfg),
      wlOrbit N.succ ⟨some (130 : Fin 168), v, stk⟩ = some cfg₂ ∧
      cfg₂.l = some (130 : Fin 168) ∧
      cfg₂.stk (7 : Fin 27) = bRest ∧
      cfg₂.var.2.1 = none := by
  have hstep₀ := wl_bdriver_some_gen v marker bRest stk h7
  let cfg₁ : walkPhaseTM.Cfg := ⟨some (131 : Fin 168),
    (some marker, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2), Function.update stk (7 : Fin 27) bRest⟩
  have hcell₁ : wlBCellPathLabel cfg₁ := Or.inr (Or.inr rfl)
  have hb₁ : cfg₁.var.2.1 = none := hb
  have hreach : wlReachesLabel (130 : Fin 168) cfg₁ := wl_b_cell_reaches_driver hcell₁ hb₁
  obtain ⟨N, hreach_N, hmin_N⟩ := wl_orbit_least_label hreach
  have hrangecfg₁ : ∀ j < N, ∃ c, wlOrbit j cfg₁ = some c ∧ wlBCellPathLabel c := by
    intro j hj
    obtain ⟨c, horbit_j, hrange_j, _⟩ :=
      wl_b_orbit_cell_upto_first_driver hcell₁ hb₁ hmin_N j (by omega)
    rcases hrange_j with hcell_c | h130_c
    · exact ⟨c, horbit_j, hcell_c⟩
    · exfalso
      have hlabel : wlOrbitLabel j cfg₁ = some (130 : Fin 168) := by
        show (wlOrbit j cfg₁).bind (fun x => x.l) = some (130 : Fin 168)
        rw [horbit_j]
        exact h130_c
      exact hmin_N j hj hlabel
  obtain ⟨c₂, horbit_N, hc₂l⟩ := wl_orbit_label_eq_some hreach_N
  have htmark : c₂.stk (7 : Fin 27) = cfg₁.stk (7 : Fin 27) :=
    wl_b_orbit_brun_const N hrangecfg₁ c₂ horbit_N
  have hc₁stk7 : cfg₁.stk (7 : Fin 27) = bRest := rfl
  -- reg.B conjunct: the closure's index-N config IS c₂ (same orbit equation), conjunct transfers
  obtain ⟨cN, horbitN', _, hbcN⟩ :=
    wl_b_orbit_cell_upto_first_driver hcell₁ hb₁ hmin_N N (by omega)
  have hcN : c₂ = cN := Option.some.inj (Eq.trans horbit_N.symm horbitN')
  have hbc₂ : c₂.var.2.1 = none := by rw [hcN]; exact hbcN
  refine ⟨N, c₂, ?_, hc₂l, htmark.trans hc₁stk7, hbc₂⟩
  have hcomp := wl_orbit_succ hstep₀ N
  rw [hcomp]
  exact horbit_N

/-- **B fuel iteration, marker-list induction, GATED on reg.B = none.** For every BRUN list
`brest`, any DRIVER_B(130) config with slot 7 = `brest` and reg.B = none has an orbit reaching a
label-130 config whose slot 7 is `[]` AND whose reg.B is still none. Plain structural induction on
`brest`: nil case is the config itself (k = 0); cons case runs one visit (`wl_bdriver_visit_consume_gen`,
marker consumed, slot 7 = `bRest`, reg.B conjunct carried) and applies the IH at the reached config.
Orbit composition uses `Function.iterate_add` + `comp_apply` — NO rw on the visit equation (Λ/Fin 168
transparency boundary); the chain goes through type-directed `Eq.trans`/`congrArg`. Verbatim twin of
`wl_R_fuel_iterate_aux` with the gate + conjunct threaded. -/
theorem wl_B_fuel_iterate_aux : ∀ (brest : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (130 : Fin 168) → cfg.stk (7 : Fin 27) = brest →
      cfg.var.2.1 = none →
      ∃ (k : ℕ) (cfg' : walkPhaseTM.Cfg),
        wlOrbit k cfg = some cfg' ∧ cfg'.l = some (130 : Fin 168) ∧
        cfg'.stk (7 : Fin 27) = [] ∧ cfg'.var.2.1 = none := by
  intro brest
  induction brest with
  | nil =>
    intro cfg h130 hstk hb
    refine ⟨0, cfg, ?_, h130, hstk, hb⟩
    show wlOrbit 0 cfg = some cfg
    rfl
  | cons marker bRest ih =>
    intro cfg h130 hstk hb
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (130 : Fin 168) := by simpa using h130
    subst hl0
    obtain ⟨N, cfg₂, horbit, hc₂l, hc₂stk, hc₂b⟩ :=
      wl_bdriver_visit_consume_gen v marker bRest S hstk hb
    obtain ⟨k', c'', horbit', hc''l, hc''stk, hc''b⟩ := ih cfg₂ hc₂l hc₂stk hc₂b
    -- Orbit composition WITHOUT rw on horbit: rcases left S at the abstract walkPhaseTM.K/Γ type,
    -- and rewriting with a hypothesis whose LHS carries `some (130 : Fin 168)` against that target
    -- hits the Λ/Fin 168 implicit-transparency boundary. Type-directed Eq.trans/congrArg chain
    -- instead (defeq checks at default transparency); the iterate_add + comp_apply rws are safe
    -- because their patterns are generic.
    have hcomp : wlOrbit (k' + N.succ) ⟨some (130 : Fin 168), v, S⟩ = some c'' := by
      have h2 : (flip bind walkPhaseTM.step)^[N.succ]
          (some ⟨some (130 : Fin 168), v, S⟩) = some cfg₂ := horbit
      have h3 : (flip bind walkPhaseTM.step)^[k'] (some cfg₂) = some c'' := horbit'
      have h4 : (flip bind walkPhaseTM.step)^[k']
          ((flip bind walkPhaseTM.step)^[N.succ]
            (some ⟨some (130 : Fin 168), v, S⟩)) = some c'' :=
        Eq.trans (congrArg _ h2) h3
      have h1 : (flip bind walkPhaseTM.step)^[k' + N.succ]
          (some ⟨some (130 : Fin 168), v, S⟩) =
        (flip bind walkPhaseTM.step)^[k']
          ((flip bind walkPhaseTM.step)^[N.succ]
            (some ⟨some (130 : Fin 168), v, S⟩)) := by
        rw [Function.iterate_add, Function.comp_apply]
      exact Eq.trans h1 h4
    refine ⟨k' + N.succ, c'', hcomp, hc''l, hc''stk, hc''b⟩

/-- **B fuel iteration (config form), GATED on reg.B = none.** From any DRIVER_B(130) config with
reg.B = none, some orbit reaches a label-130 config with BRUN@7 = [] — all markers consumed after
finitely many visits. This is the existence-only core of `cells(B) = |BRUN|`; no numeric step bound
(AC-5d). Verbatim twin of `wl_R_fuel_iterate`, gated. -/
theorem wl_B_fuel_iterate {cfg : walkPhaseTM.Cfg} (h130 : cfg.l = some (130 : Fin 168))
    (hb : cfg.var.2.1 = none) :
    ∃ (k : ℕ) (cfg' : walkPhaseTM.Cfg),
      wlOrbit k cfg = some cfg' ∧ cfg'.l = some (130 : Fin 168) ∧
      cfg'.stk (7 : Fin 27) = [] ∧ cfg'.var.2.1 = none :=
  wl_B_fuel_iterate_aux (cfg.stk (7 : Fin 27)) cfg h130 rfl hb

/-- **B unconditional handoff to rMat.** From ANY DRIVER_B(130) config with reg.B = none — no BRUN
hypothesis — some orbit reaches R-BRANCH(132): the fuel iteration consumes all markers down to [] at
a label-130 config, then `wl_bdriver_none_step` (inc 6b) pushes TMARK2@4 (+1 for cells(R)) and goes
to 132. This is B's exit condition, mirroring `wl_R_unconditional_exit`'s exit-to-halt; the gate is
discharged by global assembly from the region invariant (nothing writes reg.B in B — inc 8f battery).
Existence-only per AC-5d: no numeric bound. -/
theorem wl_B_handoff_to_rmat {cfg : walkPhaseTM.Cfg} (h130 : cfg.l = some (130 : Fin 168))
    (hb : cfg.var.2.1 = none) :
    ∃ N c', wlOrbit N cfg = some c' ∧ c'.l = some (132 : Fin 168) := by
  obtain ⟨k, cfg', horbit, hc'l, hc'7, _⟩ := wl_B_fuel_iterate h130 hb
  obtain ⟨c'', hseq, hc''l⟩ := wl_bdriver_none_step (cfg := cfg') hc'l hc'7
  refine ⟨k.succ, c'', ?_, hc''l⟩
  have h1 := wl_orbit_succ_bind k cfg
  rw [horbit] at h1
  have h2 : (some cfg') >>= walkPhaseTM.step = walkPhaseTM.step cfg' := rfl
  rw [h2, hseq] at h1
  exact h1

-- Verification: axiom baseline on every landed declaration.
#print axioms wl_bdriver_visit_consume_gen
#print axioms wl_B_fuel_iterate_aux
#print axioms wl_B_fuel_iterate
#print axioms wl_B_handoff_to_rmat

-- ================= B.2 inc 8h — MAT cluster + CTR_SEED → L-DRIVER(59) (Spec 1, item 7 first leg) =================
-- Prelude exit path, scoped from MAT_L_BRANCH(36) with an explicit BLANK@26 gate.
-- Scope survey (label-coverage histogram over this file — grep `some (N : Fin 168)`
-- per label): labels 0–3 carry step facts (peel laws + wl_step3_cons); labels 4–35
-- (conversion / parking / ACC drain / repair / dup / PSV derivation) carry ZERO step
-- facts; 36–40 + 159–160 carried zero before this increment; everything ≥ 41 is
-- covered. The conversion chain is therefore a SEPARATE prerequisite: any entry→59
-- composition in inc 8i needs a conversion battery first (recorded in design §9 +
-- spec status header same pass).
-- Gate honesty: δ's empty-BLANK@26 branch at 36 exits the machine early (real
-- behavior, not a proof artifact); the lemmas gate on `b :: rest`, to be discharged
-- at global assembly from the flow (@26 is seeded once by the peel section; no other
-- prelude label writes it). Degenerate instances flagged for assembly.
-- All existence-only per AC-5d (no numeric bounds). Mirror of inc 6e's CONST_DRAIN_A
-- pattern: `_gen` step facts by update-tower rewrite + rfl, drain inductions on the
-- source list (fully general over stack content — opaque successors instantiate),
-- orbit composition via wl_orbit_add.
-- ================= MAT_L_BRANCH(36) dispatch step facts =================

/-- **MAT_L_BRANCH false-bit step, generalized.** From any stack with BLANK@26 =
    false :: rest, one step at label 36 pops the bit into reg.1, pushes it back
    (net: @26 restored), and routes to MAT_PF_A(37). The push-back makes the
    successor tower a same-slot double update — stated in δ's execution order
    (pop innermost, push-back outermost). -/
theorem wl_mat_l_branch_false_gen (v : CCReg) (rest : List Bool)
    (stk : Fin 27 → List Bool) (h26 : stk (26 : Fin 27) = false :: rest) :
    walkPhaseTM.step ⟨some (36 : Fin 168), v, stk⟩ =
    some ⟨some (37 : Fin 168), (some false, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update (Function.update stk (26 : Fin 27) rest)
        (26 : Fin 27) (false :: rest)⟩ := by
  have hupd : Function.update stk (26 : Fin 27) (false :: rest) = stk := by
    funext k
    by_cases hk : k = (26 : Fin 27) <;> simp [Function.update, hk, h26]
  rw [← hupd]
  rfl

/-- **MAT_L_BRANCH true-bit step, generalized.** As above with the true bit: routes
    to MAT_PT_A(39). -/
theorem wl_mat_l_branch_true_gen (v : CCReg) (rest : List Bool)
    (stk : Fin 27 → List Bool) (h26 : stk (26 : Fin 27) = true :: rest) :
    walkPhaseTM.step ⟨some (36 : Fin 168), v, stk⟩ =
    some ⟨some (39 : Fin 168), (some true, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update (Function.update stk (26 : Fin 27) rest)
        (26 : Fin 27) (true :: rest)⟩ := by
  have hupd : Function.update stk (26 : Fin 27) (true :: rest) = stk := by
    funext k
    by_cases hk : k = (26 : Fin 27) <;> simp [Function.update, hk, h26]
  rw [← hupd]
  rfl

-- ================= MAT_PF_A(37) / MAT_PF_B(38) step facts =================

/-- **MAT_PF_A cons step, generalized.** From any stack with PF@12 = b :: rest, one
    step at label 37 pops b (reg.1 := some b), pushes it onto SCR@11, self-loops. -/
theorem wl_mat_pf_a_some_gen (v : CCReg) (b : Bool) (rest : List Bool)
    (stk : Fin 27 → List Bool) (h12 : stk (12 : Fin 27) = b :: rest) :
    walkPhaseTM.step ⟨some (37 : Fin 168), v, stk⟩ =
    some ⟨some (37 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update (Function.update stk (12 : Fin 27) rest)
        (11 : Fin 27) (b :: stk (11 : Fin 27))⟩ := by
  have hupd : Function.update stk (12 : Fin 27) (b :: rest) = stk := by
    funext k
    by_cases hk : k = (12 : Fin 27) <;> simp [Function.update, hk, h12]
  rw [← hupd]
  rfl

/-- **MAT_PF_A exhaustion step, generalized.** PF@12 = [] routes to MAT_PF_B(38);
    reg.1 := none, @12 written back empty. -/
theorem wl_mat_pf_a_none_gen (v : CCReg) (stk : Fin 27 → List Bool)
    (h12 : stk (12 : Fin 27) = []) :
    walkPhaseTM.step ⟨some (37 : Fin 168), v, stk⟩ =
    some ⟨some (38 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update stk (12 : Fin 27) []⟩ := by
  have hupd : Function.update stk (12 : Fin 27) [] = stk := by
    funext k
    by_cases hk : k = (12 : Fin 27) <;> simp [Function.update, hk, h12]
  rw [← hupd]
  rfl

/-- **MAT_PF_B cons step, generalized.** From any stack with SCR@11 = b :: rest, one
    step at label 38 pops b (reg.1 := some b), dual-pushes onto CONST@16 and PF@12
    (execution order: pop @11 innermost, push @16, push @12 outermost), self-loops. -/
theorem wl_mat_pf_b_some_gen (v : CCReg) (b : Bool) (rest : List Bool)
    (stk : Fin 27 → List Bool) (h11 : stk (11 : Fin 27) = b :: rest) :
    walkPhaseTM.step ⟨some (38 : Fin 168), v, stk⟩ =
    some ⟨some (38 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update
        (Function.update (Function.update stk (11 : Fin 27) rest)
          (16 : Fin 27) (b :: stk (16 : Fin 27)))
        (12 : Fin 27) (b :: stk (12 : Fin 27))⟩ := by
  have hupd : Function.update stk (11 : Fin 27) (b :: rest) = stk := by
    funext k
    by_cases hk : k = (11 : Fin 27) <;> simp [Function.update, hk, h11]
  rw [← hupd]
  rfl

/-- **MAT_PF_B exhaustion step, generalized.** SCR@11 = [] routes to CTR_SEED(159);
    reg.1 := none, @11 written back empty. -/
theorem wl_mat_pf_b_none_gen (v : CCReg) (stk : Fin 27 → List Bool)
    (h11 : stk (11 : Fin 27) = []) :
    walkPhaseTM.step ⟨some (38 : Fin 168), v, stk⟩ =
    some ⟨some (159 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update stk (11 : Fin 27) []⟩ := by
  have hupd : Function.update stk (11 : Fin 27) [] = stk := by
    funext k
    by_cases hk : k = (11 : Fin 27) <;> simp [Function.update, hk, h11]
  rw [← hupd]
  rfl

-- ================= MAT_PT_A(39) / MAT_PT_B(40) step facts =================

/-- **MAT_PT_A cons step, generalized.** Twin of wl_mat_pf_a_some_gen with PT@13 as
    the drain source. -/
theorem wl_mat_pt_a_some_gen (v : CCReg) (b : Bool) (rest : List Bool)
    (stk : Fin 27 → List Bool) (h13 : stk (13 : Fin 27) = b :: rest) :
    walkPhaseTM.step ⟨some (39 : Fin 168), v, stk⟩ =
    some ⟨some (39 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update (Function.update stk (13 : Fin 27) rest)
        (11 : Fin 27) (b :: stk (11 : Fin 27))⟩ := by
  have hupd : Function.update stk (13 : Fin 27) (b :: rest) = stk := by
    funext k
    by_cases hk : k = (13 : Fin 27) <;> simp [Function.update, hk, h13]
  rw [← hupd]
  rfl

/-- **MAT_PT_A exhaustion step, generalized.** PT@13 = [] routes to MAT_PT_B(40). -/
theorem wl_mat_pt_a_none_gen (v : CCReg) (stk : Fin 27 → List Bool)
    (h13 : stk (13 : Fin 27) = []) :
    walkPhaseTM.step ⟨some (39 : Fin 168), v, stk⟩ =
    some ⟨some (40 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update stk (13 : Fin 27) []⟩ := by
  have hupd : Function.update stk (13 : Fin 27) [] = stk := by
    funext k
    by_cases hk : k = (13 : Fin 27) <;> simp [Function.update, hk, h13]
  rw [← hupd]
  rfl

/-- **MAT_PT_B cons step, generalized.** Twin of wl_mat_pf_b_some_gen with the second
    dual-push target PT@13 (CONST@16 unchanged in role). -/
theorem wl_mat_pt_b_some_gen (v : CCReg) (b : Bool) (rest : List Bool)
    (stk : Fin 27 → List Bool) (h11 : stk (11 : Fin 27) = b :: rest) :
    walkPhaseTM.step ⟨some (40 : Fin 168), v, stk⟩ =
    some ⟨some (40 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update
        (Function.update (Function.update stk (11 : Fin 27) rest)
          (16 : Fin 27) (b :: stk (16 : Fin 27)))
        (13 : Fin 27) (b :: stk (13 : Fin 27))⟩ := by
  have hupd : Function.update stk (11 : Fin 27) (b :: rest) = stk := by
    funext k
    by_cases hk : k = (11 : Fin 27) <;> simp [Function.update, hk, h11]
  rw [← hupd]
  rfl

/-- **MAT_PT_B exhaustion step, generalized.** SCR@11 = [] routes to CTR_SEED(159). -/
theorem wl_mat_pt_b_none_gen (v : CCReg) (stk : Fin 27 → List Bool)
    (h11 : stk (11 : Fin 27) = []) :
    walkPhaseTM.step ⟨some (40 : Fin 168), v, stk⟩ =
    some ⟨some (159 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update stk (11 : Fin 27) []⟩ := by
  have hupd : Function.update stk (11 : Fin 27) [] = stk := by
    funext k
    by_cases hk : k = (11 : Fin 27) <;> simp [Function.update, hk, h11]
  rw [← hupd]
  rfl

-- ================= CTR_SEED(159/160) step facts =================

/-- **CTR_SEED pass-1 cons step, generalized.** From any stack with STR@14 = b ::
    rest, one step at label 159 pops b (reg.1 := some b), pushes it onto SCR@11,
    self-loops (dupTM pass-1 idiom verbatim). -/
theorem wl_ctr_seed_p1_some_gen (v : CCReg) (b : Bool) (rest : List Bool)
    (stk : Fin 27 → List Bool) (h14 : stk (14 : Fin 27) = b :: rest) :
    walkPhaseTM.step ⟨some (159 : Fin 168), v, stk⟩ =
    some ⟨some (159 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update (Function.update stk (14 : Fin 27) rest)
        (11 : Fin 27) (b :: stk (11 : Fin 27))⟩ := by
  have hupd : Function.update stk (14 : Fin 27) (b :: rest) = stk := by
    funext k
    by_cases hk : k = (14 : Fin 27) <;> simp [Function.update, hk, h14]
  rw [← hupd]
  rfl

/-- **CTR_SEED pass-1 exhaustion step, generalized.** STR@14 = [] routes to pass 2
    (label 160). -/
theorem wl_ctr_seed_p1_none_gen (v : CCReg) (stk : Fin 27 → List Bool)
    (h14 : stk (14 : Fin 27) = []) :
    walkPhaseTM.step ⟨some (159 : Fin 168), v, stk⟩ =
    some ⟨some (160 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update stk (14 : Fin 27) []⟩ := by
  have hupd : Function.update stk (14 : Fin 27) [] = stk := by
    funext k
    by_cases hk : k = (14 : Fin 27) <;> simp [Function.update, hk, h14]
  rw [← hupd]
  rfl

/-- **CTR_SEED pass-2 cons step, generalized.** From any stack with SCR@11 = b ::
    rest, one step at label 160 pops b (reg.1 := some b), dual-pushes onto Ctr@17
    and STR@14 (reverse-of-reverse restores the original order into BOTH; STR is
    preserved for region A), self-loops. -/
theorem wl_ctr_seed_p2_some_gen (v : CCReg) (b : Bool) (rest : List Bool)
    (stk : Fin 27 → List Bool) (h11 : stk (11 : Fin 27) = b :: rest) :
    walkPhaseTM.step ⟨some (160 : Fin 168), v, stk⟩ =
    some ⟨some (160 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update
        (Function.update (Function.update stk (11 : Fin 27) rest)
          (17 : Fin 27) (b :: stk (17 : Fin 27)))
        (14 : Fin 27) (b :: stk (14 : Fin 27))⟩ := by
  have hupd : Function.update stk (11 : Fin 27) (b :: rest) = stk := by
    funext k
    by_cases hk : k = (11 : Fin 27) <;> simp [Function.update, hk, h11]
  rw [← hupd]
  rfl

/-- **CTR_SEED pass-2 exhaustion step, generalized.** SCR@11 = [] resets the carry
    components c4/c5 := false (P2 entry sigma contract — cell 0 inherits carry-in;
    NEWCTR's per-cell reset does not cover cell 0) and routes to L-DRIVER(59). The
    load preserves reg.1/.2.1/.2.2.1 (reg.1 = none from the failed pop). -/
theorem wl_ctr_seed_p2_none_gen (v : CCReg) (stk : Fin 27 → List Bool)
    (h11 : stk (11 : Fin 27) = []) :
    walkPhaseTM.step ⟨some (160 : Fin 168), v, stk⟩ =
    some ⟨some (59 : Fin 168), (none, v.2.1, v.2.2.1, false, false),
      Function.update stk (11 : Fin 27) []⟩ := by
  have hupd : Function.update stk (11 : Fin 27) [] = stk := by
    funext k
    by_cases hk : k = (11 : Fin 27) <;> simp [Function.update, hk, h11]
  rw [← hupd]
  rfl

-- ================= drain inductions (6e template twins) =================

/-- **MAT_PF_A drain-to-38 iteration.** From any config at label 37 with PF@12 = o,
    some orbit reaches a config at MAT_PF_B(38). Induction on `o`: nil = one
    wl_mat_pf_a_none_gen step; cons = one discard-style transfer step + IH. Fully
    general over stack content (opaque successors instantiate). -/
theorem wl_mat_pf_a_reaches_38 : ∀ (o : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (37 : Fin 168) → cfg.stk (12 : Fin 27) = o →
      ∃ (k : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit k cfg = some c' ∧ c'.l = some (38 : Fin 168) := by
  intro o
  induction o with
  | nil =>
    intro cfg h161 hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (37 : Fin 168) := by simpa using h161
    subst hl0
    have h12' : S (12 : Fin 27) = [] := hstk
    have hstep := wl_mat_pf_a_none_gen v S h12'
    refine ⟨1, ⟨some (38 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update S (12 : Fin 27) []⟩, ?_, rfl⟩
    have hpeel : (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (37 : Fin 168), v, S⟩) =
      walkPhaseTM.step ⟨some (37 : Fin 168), v, S⟩ := rfl
    show (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (37 : Fin 168), v, S⟩) = _
    rw [hpeel, hstep]
  | cons b rest ih =>
    intro cfg h161 hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (37 : Fin 168) := by simpa using h161
    subst hl0
    have h12' : S (12 : Fin 27) = b :: rest := hstk
    have hstep₀ := wl_mat_pf_a_some_gen v b rest S h12'
    let cfg₁ : walkPhaseTM.Cfg := ⟨some (37 : Fin 168),
      (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update (Function.update S (12 : Fin 27) rest)
        (11 : Fin 27) (b :: S (11 : Fin 27))⟩
    have hc₁l : cfg₁.l = some (37 : Fin 168) := rfl
    have hc₁stk : cfg₁.stk (12 : Fin 27) = rest := rfl
    obtain ⟨k, c', horbit, hc'l⟩ := ih cfg₁ hc₁l hc₁stk
    have hcomp : wlOrbit (k + 1) ⟨some (37 : Fin 168), v, S⟩ = some c' := by
      have h2 : (flip bind walkPhaseTM.step)^[1]
          (some ⟨some (37 : Fin 168), v, S⟩) = some cfg₁ := hstep₀
      have h3 : (flip bind walkPhaseTM.step)^[k] (some cfg₁) = some c' := horbit
      have h4 : (flip bind walkPhaseTM.step)^[k]
          ((flip bind walkPhaseTM.step)^[1]
            (some ⟨some (37 : Fin 168), v, S⟩)) = some c' :=
        Eq.trans (congrArg _ h2) h3
      have h1 : (flip bind walkPhaseTM.step)^[k + 1]
          (some ⟨some (37 : Fin 168), v, S⟩) =
        (flip bind walkPhaseTM.step)^[k]
          ((flip bind walkPhaseTM.step)^[1]
            (some ⟨some (37 : Fin 168), v, S⟩)) := by
        rw [Function.iterate_add, Function.comp_apply]
      exact Eq.trans h1 h4
    refine ⟨k + 1, c', hcomp, hc'l⟩

/-- **MAT_PF_B drain-to-159 iteration.** From any config at label 38 with SCR@11 = o,
    some orbit reaches CTR_SEED(159). Twin of wl_mat_pf_a_reaches_38 (source slot
    @11, dual-push cons step, exit target 159). -/
theorem wl_mat_pf_b_reaches_159 : ∀ (o : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (38 : Fin 168) → cfg.stk (11 : Fin 27) = o →
      ∃ (k : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit k cfg = some c' ∧ c'.l = some (159 : Fin 168) := by
  intro o
  induction o with
  | nil =>
    intro cfg h161 hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (38 : Fin 168) := by simpa using h161
    subst hl0
    have h11' : S (11 : Fin 27) = [] := hstk
    have hstep := wl_mat_pf_b_none_gen v S h11'
    refine ⟨1, ⟨some (159 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update S (11 : Fin 27) []⟩, ?_, rfl⟩
    have hpeel : (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (38 : Fin 168), v, S⟩) =
      walkPhaseTM.step ⟨some (38 : Fin 168), v, S⟩ := rfl
    show (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (38 : Fin 168), v, S⟩) = _
    rw [hpeel, hstep]
  | cons b rest ih =>
    intro cfg h161 hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (38 : Fin 168) := by simpa using h161
    subst hl0
    have h11' : S (11 : Fin 27) = b :: rest := hstk
    have hstep₀ := wl_mat_pf_b_some_gen v b rest S h11'
    let cfg₁ : walkPhaseTM.Cfg := ⟨some (38 : Fin 168),
      (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update
        (Function.update (Function.update S (11 : Fin 27) rest)
          (16 : Fin 27) (b :: S (16 : Fin 27)))
        (12 : Fin 27) (b :: S (12 : Fin 27))⟩
    have hc₁l : cfg₁.l = some (38 : Fin 168) := rfl
    have hc₁stk : cfg₁.stk (11 : Fin 27) = rest := rfl
    obtain ⟨k, c', horbit, hc'l⟩ := ih cfg₁ hc₁l hc₁stk
    have hcomp : wlOrbit (k + 1) ⟨some (38 : Fin 168), v, S⟩ = some c' := by
      have h2 : (flip bind walkPhaseTM.step)^[1]
          (some ⟨some (38 : Fin 168), v, S⟩) = some cfg₁ := hstep₀
      have h3 : (flip bind walkPhaseTM.step)^[k] (some cfg₁) = some c' := horbit
      have h4 : (flip bind walkPhaseTM.step)^[k]
          ((flip bind walkPhaseTM.step)^[1]
            (some ⟨some (38 : Fin 168), v, S⟩)) = some c' :=
        Eq.trans (congrArg _ h2) h3
      have h1 : (flip bind walkPhaseTM.step)^[k + 1]
          (some ⟨some (38 : Fin 168), v, S⟩) =
        (flip bind walkPhaseTM.step)^[k]
          ((flip bind walkPhaseTM.step)^[1]
            (some ⟨some (38 : Fin 168), v, S⟩)) := by
        rw [Function.iterate_add, Function.comp_apply]
      exact Eq.trans h1 h4
    refine ⟨k + 1, c', hcomp, hc'l⟩

/-- **MAT_PT_A drain-to-40 iteration.** Twin of wl_mat_pf_a_reaches_38 with PT@13 as
    the drain source and MAT_PT_B(40) as the exit. -/
theorem wl_mat_pt_a_reaches_40 : ∀ (o : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (39 : Fin 168) → cfg.stk (13 : Fin 27) = o →
      ∃ (k : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit k cfg = some c' ∧ c'.l = some (40 : Fin 168) := by
  intro o
  induction o with
  | nil =>
    intro cfg h161 hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (39 : Fin 168) := by simpa using h161
    subst hl0
    have h13' : S (13 : Fin 27) = [] := hstk
    have hstep := wl_mat_pt_a_none_gen v S h13'
    refine ⟨1, ⟨some (40 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update S (13 : Fin 27) []⟩, ?_, rfl⟩
    have hpeel : (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (39 : Fin 168), v, S⟩) =
      walkPhaseTM.step ⟨some (39 : Fin 168), v, S⟩ := rfl
    show (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (39 : Fin 168), v, S⟩) = _
    rw [hpeel, hstep]
  | cons b rest ih =>
    intro cfg h161 hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (39 : Fin 168) := by simpa using h161
    subst hl0
    have h13' : S (13 : Fin 27) = b :: rest := hstk
    have hstep₀ := wl_mat_pt_a_some_gen v b rest S h13'
    let cfg₁ : walkPhaseTM.Cfg := ⟨some (39 : Fin 168),
      (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update (Function.update S (13 : Fin 27) rest)
        (11 : Fin 27) (b :: S (11 : Fin 27))⟩
    have hc₁l : cfg₁.l = some (39 : Fin 168) := rfl
    have hc₁stk : cfg₁.stk (13 : Fin 27) = rest := rfl
    obtain ⟨k, c', horbit, hc'l⟩ := ih cfg₁ hc₁l hc₁stk
    have hcomp : wlOrbit (k + 1) ⟨some (39 : Fin 168), v, S⟩ = some c' := by
      have h2 : (flip bind walkPhaseTM.step)^[1]
          (some ⟨some (39 : Fin 168), v, S⟩) = some cfg₁ := hstep₀
      have h3 : (flip bind walkPhaseTM.step)^[k] (some cfg₁) = some c' := horbit
      have h4 : (flip bind walkPhaseTM.step)^[k]
          ((flip bind walkPhaseTM.step)^[1]
            (some ⟨some (39 : Fin 168), v, S⟩)) = some c' :=
        Eq.trans (congrArg _ h2) h3
      have h1 : (flip bind walkPhaseTM.step)^[k + 1]
          (some ⟨some (39 : Fin 168), v, S⟩) =
        (flip bind walkPhaseTM.step)^[k]
          ((flip bind walkPhaseTM.step)^[1]
            (some ⟨some (39 : Fin 168), v, S⟩)) := by
        rw [Function.iterate_add, Function.comp_apply]
      exact Eq.trans h1 h4
    refine ⟨k + 1, c', hcomp, hc'l⟩

/-- **MAT_PT_B drain-to-159 iteration.** Twin of wl_mat_pf_b_reaches_159 with the
    second dual-push target PT@13. -/
theorem wl_mat_pt_b_reaches_159 : ∀ (o : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (40 : Fin 168) → cfg.stk (11 : Fin 27) = o →
      ∃ (k : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit k cfg = some c' ∧ c'.l = some (159 : Fin 168) := by
  intro o
  induction o with
  | nil =>
    intro cfg h161 hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (40 : Fin 168) := by simpa using h161
    subst hl0
    have h11' : S (11 : Fin 27) = [] := hstk
    have hstep := wl_mat_pt_b_none_gen v S h11'
    refine ⟨1, ⟨some (159 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update S (11 : Fin 27) []⟩, ?_, rfl⟩
    have hpeel : (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (40 : Fin 168), v, S⟩) =
      walkPhaseTM.step ⟨some (40 : Fin 168), v, S⟩ := rfl
    show (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (40 : Fin 168), v, S⟩) = _
    rw [hpeel, hstep]
  | cons b rest ih =>
    intro cfg h161 hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (40 : Fin 168) := by simpa using h161
    subst hl0
    have h11' : S (11 : Fin 27) = b :: rest := hstk
    have hstep₀ := wl_mat_pt_b_some_gen v b rest S h11'
    let cfg₁ : walkPhaseTM.Cfg := ⟨some (40 : Fin 168),
      (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update
        (Function.update (Function.update S (11 : Fin 27) rest)
          (16 : Fin 27) (b :: S (16 : Fin 27)))
        (13 : Fin 27) (b :: S (13 : Fin 27))⟩
    have hc₁l : cfg₁.l = some (40 : Fin 168) := rfl
    have hc₁stk : cfg₁.stk (11 : Fin 27) = rest := rfl
    obtain ⟨k, c', horbit, hc'l⟩ := ih cfg₁ hc₁l hc₁stk
    have hcomp : wlOrbit (k + 1) ⟨some (40 : Fin 168), v, S⟩ = some c' := by
      have h2 : (flip bind walkPhaseTM.step)^[1]
          (some ⟨some (40 : Fin 168), v, S⟩) = some cfg₁ := hstep₀
      have h3 : (flip bind walkPhaseTM.step)^[k] (some cfg₁) = some c' := horbit
      have h4 : (flip bind walkPhaseTM.step)^[k]
          ((flip bind walkPhaseTM.step)^[1]
            (some ⟨some (40 : Fin 168), v, S⟩)) = some c' :=
        Eq.trans (congrArg _ h2) h3
      have h1 : (flip bind walkPhaseTM.step)^[k + 1]
          (some ⟨some (40 : Fin 168), v, S⟩) =
        (flip bind walkPhaseTM.step)^[k]
          ((flip bind walkPhaseTM.step)^[1]
            (some ⟨some (40 : Fin 168), v, S⟩)) := by
        rw [Function.iterate_add, Function.comp_apply]
      exact Eq.trans h1 h4
    refine ⟨k + 1, c', hcomp, hc'l⟩

/-- **CTR_SEED pass-1 drain-to-160 iteration.** From any config at label 159 with
    STR@14 = o, some orbit reaches pass 2 (label 160). -/
theorem wl_ctr_seed_p1_reaches_160 : ∀ (o : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (159 : Fin 168) → cfg.stk (14 : Fin 27) = o →
      ∃ (k : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit k cfg = some c' ∧ c'.l = some (160 : Fin 168) := by
  intro o
  induction o with
  | nil =>
    intro cfg h161 hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (159 : Fin 168) := by simpa using h161
    subst hl0
    have h14' : S (14 : Fin 27) = [] := hstk
    have hstep := wl_ctr_seed_p1_none_gen v S h14'
    refine ⟨1, ⟨some (160 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update S (14 : Fin 27) []⟩, ?_, rfl⟩
    have hpeel : (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (159 : Fin 168), v, S⟩) =
      walkPhaseTM.step ⟨some (159 : Fin 168), v, S⟩ := rfl
    show (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (159 : Fin 168), v, S⟩) = _
    rw [hpeel, hstep]
  | cons b rest ih =>
    intro cfg h161 hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (159 : Fin 168) := by simpa using h161
    subst hl0
    have h14' : S (14 : Fin 27) = b :: rest := hstk
    have hstep₀ := wl_ctr_seed_p1_some_gen v b rest S h14'
    let cfg₁ : walkPhaseTM.Cfg := ⟨some (159 : Fin 168),
      (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update (Function.update S (14 : Fin 27) rest)
        (11 : Fin 27) (b :: S (11 : Fin 27))⟩
    have hc₁l : cfg₁.l = some (159 : Fin 168) := rfl
    have hc₁stk : cfg₁.stk (14 : Fin 27) = rest := rfl
    obtain ⟨k, c', horbit, hc'l⟩ := ih cfg₁ hc₁l hc₁stk
    have hcomp : wlOrbit (k + 1) ⟨some (159 : Fin 168), v, S⟩ = some c' := by
      have h2 : (flip bind walkPhaseTM.step)^[1]
          (some ⟨some (159 : Fin 168), v, S⟩) = some cfg₁ := hstep₀
      have h3 : (flip bind walkPhaseTM.step)^[k] (some cfg₁) = some c' := horbit
      have h4 : (flip bind walkPhaseTM.step)^[k]
          ((flip bind walkPhaseTM.step)^[1]
            (some ⟨some (159 : Fin 168), v, S⟩)) = some c' :=
        Eq.trans (congrArg _ h2) h3
      have h1 : (flip bind walkPhaseTM.step)^[k + 1]
          (some ⟨some (159 : Fin 168), v, S⟩) =
        (flip bind walkPhaseTM.step)^[k]
          ((flip bind walkPhaseTM.step)^[1]
            (some ⟨some (159 : Fin 168), v, S⟩)) := by
        rw [Function.iterate_add, Function.comp_apply]
      exact Eq.trans h1 h4
    refine ⟨k + 1, c', hcomp, hc'l⟩

/-- **CTR_SEED pass-2 drain-to-59 iteration.** From any config at label 160 with
    SCR@11 = o, some orbit reaches L-DRIVER(59) — the carry-reset exhaustion step
    (wl_ctr_seed_p2_none_gen) is the exit. -/
theorem wl_ctr_seed_p2_reaches_59 : ∀ (o : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (160 : Fin 168) → cfg.stk (11 : Fin 27) = o →
      ∃ (k : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit k cfg = some c' ∧ c'.l = some (59 : Fin 168) := by
  intro o
  induction o with
  | nil =>
    intro cfg h161 hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (160 : Fin 168) := by simpa using h161
    subst hl0
    have h11' : S (11 : Fin 27) = [] := hstk
    have hstep := wl_ctr_seed_p2_none_gen v S h11'
    refine ⟨1, ⟨some (59 : Fin 168), (none, v.2.1, v.2.2.1, false, false),
      Function.update S (11 : Fin 27) []⟩, ?_, rfl⟩
    have hpeel : (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (160 : Fin 168), v, S⟩) =
      walkPhaseTM.step ⟨some (160 : Fin 168), v, S⟩ := rfl
    show (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (160 : Fin 168), v, S⟩) = _
    rw [hpeel, hstep]
  | cons b rest ih =>
    intro cfg h161 hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (160 : Fin 168) := by simpa using h161
    subst hl0
    have h11' : S (11 : Fin 27) = b :: rest := hstk
    have hstep₀ := wl_ctr_seed_p2_some_gen v b rest S h11'
    let cfg₁ : walkPhaseTM.Cfg := ⟨some (160 : Fin 168),
      (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update
        (Function.update (Function.update S (11 : Fin 27) rest)
          (17 : Fin 27) (b :: S (17 : Fin 27)))
        (14 : Fin 27) (b :: S (14 : Fin 27))⟩
    have hc₁l : cfg₁.l = some (160 : Fin 168) := rfl
    have hc₁stk : cfg₁.stk (11 : Fin 27) = rest := rfl
    obtain ⟨k, c', horbit, hc'l⟩ := ih cfg₁ hc₁l hc₁stk
    have hcomp : wlOrbit (k + 1) ⟨some (160 : Fin 168), v, S⟩ = some c' := by
      have h2 : (flip bind walkPhaseTM.step)^[1]
          (some ⟨some (160 : Fin 168), v, S⟩) = some cfg₁ := hstep₀
      have h3 : (flip bind walkPhaseTM.step)^[k] (some cfg₁) = some c' := horbit
      have h4 : (flip bind walkPhaseTM.step)^[k]
          ((flip bind walkPhaseTM.step)^[1]
            (some ⟨some (160 : Fin 168), v, S⟩)) = some c' :=
        Eq.trans (congrArg _ h2) h3
      have h1 : (flip bind walkPhaseTM.step)^[k + 1]
          (some ⟨some (160 : Fin 168), v, S⟩) =
        (flip bind walkPhaseTM.step)^[k]
          ((flip bind walkPhaseTM.step)^[1]
            (some ⟨some (160 : Fin 168), v, S⟩)) := by
        rw [Function.iterate_add, Function.comp_apply]
      exact Eq.trans h1 h4
    refine ⟨k + 1, c', hcomp, hc'l⟩

-- ================= compositions: MAT cluster → 159, CTR_SEED → 59, combined =================

/-- **MAT-cluster reachability (gated).** From any config at MAT_L_BRANCH(36) with
    BLANK@26 = b :: rest, some orbit reaches CTR_SEED(159): one dispatch step routes
    to the PF path (37 → 38 → 159) or the PT path (39 → 40 → 159) per the bit. The
    BLANK@26 non-empty gate is discharged at global assembly from the flow (@26 is
    seeded once by the peel section; no other prelude label writes it). The δ empty-@26
    branch HALTS — real machine behavior, excluded by the gate (degenerate instances
    flagged for assembly). Existence-only per AC-5d. -/
theorem wl_mat_cluster_reaches_159 {cfg : walkPhaseTM.Cfg}
    (h36 : cfg.l = some (36 : Fin 168)) (b : Bool) (rest : List Bool)
    (h26 : cfg.stk (26 : Fin 27) = b :: rest) :
    ∃ N c', wlOrbit N cfg = some c' ∧ c'.l = some (159 : Fin 168) := by
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (36 : Fin 168) := by simpa using h36
  subst hl0
  have h26' : S (26 : Fin 27) = b :: rest := h26
  cases b with
  | false =>
    -- PF path: dispatch → 37, drain PF@12 → 38, drain SCR@11 → 159
    have hstep₀ := wl_mat_l_branch_false_gen v rest S h26'
    let cfg₁ : walkPhaseTM.Cfg := ⟨some (37 : Fin 168),
      (some false, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update (Function.update S (26 : Fin 27) rest)
        (26 : Fin 27) (false :: rest)⟩
    have hc₁l : cfg₁.l = some (37 : Fin 168) := rfl
    obtain ⟨k₁, c₂, horbit₁, hc₂l⟩ :=
      wl_mat_pf_a_reaches_38 (cfg₁.stk (12 : Fin 27)) cfg₁ hc₁l rfl
    have hc₂l' : c₂.l = some (38 : Fin 168) := hc₂l
    obtain ⟨k₂, c₃, horbit₂, hc₃l⟩ :=
      wl_mat_pf_b_reaches_159 (c₂.stk (11 : Fin 27)) c₂ hc₂l' rfl
    -- compose: 1 dispatch + k₁ + k₂ steps
    have hpeel : (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (36 : Fin 168), v, S⟩) =
      walkPhaseTM.step ⟨some (36 : Fin 168), v, S⟩ := rfl
    have h1 : wlOrbit 1 ⟨some (36 : Fin 168), v, S⟩ = some cfg₁ := by
      show (flip bind walkPhaseTM.step)^[1]
          (some ⟨some (36 : Fin 168), v, S⟩) = some cfg₁
      rw [hpeel, hstep₀]
    have h12 : wlOrbit (1 + k₁) ⟨some (36 : Fin 168), v, S⟩ = some c₂ := by
      rw [wl_orbit_add h1]
      exact horbit₁
    have hcomp : wlOrbit ((1 + k₁) + k₂) ⟨some (36 : Fin 168), v, S⟩ = some c₃ := by
      rw [wl_orbit_add h12]
      exact horbit₂
    refine ⟨(1 + k₁) + k₂, c₃, hcomp, hc₃l⟩
  | true =>
    -- PT path: dispatch → 39, drain PT@13 → 40, drain SCR@11 → 159
    have hstep₀ := wl_mat_l_branch_true_gen v rest S h26'
    let cfg₁ : walkPhaseTM.Cfg := ⟨some (39 : Fin 168),
      (some true, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update (Function.update S (26 : Fin 27) rest)
        (26 : Fin 27) (true :: rest)⟩
    have hc₁l : cfg₁.l = some (39 : Fin 168) := rfl
    obtain ⟨k₁, c₂, horbit₁, hc₂l⟩ :=
      wl_mat_pt_a_reaches_40 (cfg₁.stk (13 : Fin 27)) cfg₁ hc₁l rfl
    have hc₂l' : c₂.l = some (40 : Fin 168) := hc₂l
    obtain ⟨k₂, c₃, horbit₂, hc₃l⟩ :=
      wl_mat_pt_b_reaches_159 (c₂.stk (11 : Fin 27)) c₂ hc₂l' rfl
    have hpeel : (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (36 : Fin 168), v, S⟩) =
      walkPhaseTM.step ⟨some (36 : Fin 168), v, S⟩ := rfl
    have h1 : wlOrbit 1 ⟨some (36 : Fin 168), v, S⟩ = some cfg₁ := by
      show (flip bind walkPhaseTM.step)^[1]
          (some ⟨some (36 : Fin 168), v, S⟩) = some cfg₁
      rw [hpeel, hstep₀]
    have h12 : wlOrbit (1 + k₁) ⟨some (36 : Fin 168), v, S⟩ = some c₂ := by
      rw [wl_orbit_add h1]
      exact horbit₁
    have hcomp : wlOrbit ((1 + k₁) + k₂) ⟨some (36 : Fin 168), v, S⟩ = some c₃ := by
      rw [wl_orbit_add h12]
      exact horbit₂
    refine ⟨(1 + k₁) + k₂, c₃, hcomp, hc₃l⟩

/-- **CTR_SEED reachability (unconditional).** From any config at CTR_SEED(159), some
    orbit reaches L-DRIVER(59): pass 1 drains STR@14 → SCR@11, pass 2 drains SCR@11 →
    dual-push Ctr@17 + STR@14 with the carry-reset exhaustion step exiting to 59. No
    gate — both drains are unconditional on stack content (nil sources exit directly). -/
theorem wl_ctr_seed_reaches_59 {cfg : walkPhaseTM.Cfg} (h159 : cfg.l = some (159 : Fin 168)) :
    ∃ N c', wlOrbit N cfg = some c' ∧ c'.l = some (59 : Fin 168) := by
  obtain ⟨k₁, c₂, horbit₁, hc₂l⟩ :=
    wl_ctr_seed_p1_reaches_160 (cfg.stk (14 : Fin 27)) cfg h159 rfl
  obtain ⟨k₂, c₃, horbit₂, hc₃l⟩ :=
    wl_ctr_seed_p2_reaches_59 (c₂.stk (11 : Fin 27)) c₂ hc₂l rfl
  have hcomp : wlOrbit (k₁ + k₂) cfg = some c₃ := by
    rw [wl_orbit_add horbit₁]
    exact horbit₂
  exact ⟨k₁ + k₂, c₃, hcomp, hc₃l⟩

/-- **MAT + CTR_SEED → L-DRIVER (the prelude exit leg, gated).** From any config at
    MAT_L_BRANCH(36) with BLANK@26 = b :: rest, some orbit reaches L-DRIVER(59).
    Composes wl_mat_cluster_reaches_159 + wl_ctr_seed_reaches_59 through wl_orbit_add.
    This is the item-7 leg-inventory Gap 1's MAT/CTR_SEED portion; the conversion
    chain (labels 4–35, zero step facts per the coverage histogram) remains a separate
    gap before any entry→59 composition in inc 8i. Existence-only per AC-5d. -/
theorem wl_mat_ctr_seed_reaches_driver {cfg : walkPhaseTM.Cfg}
    (h36 : cfg.l = some (36 : Fin 168)) (b : Bool) (rest : List Bool)
    (h26 : cfg.stk (26 : Fin 27) = b :: rest) :
    ∃ N c', wlOrbit N cfg = some c' ∧ c'.l = some (59 : Fin 168) := by
  obtain ⟨j, c₁, horbit₁, hc₁l⟩ := wl_mat_cluster_reaches_159 h36 b rest h26
  obtain ⟨k, c₂, horbit₂, hc₂l⟩ := wl_ctr_seed_reaches_59 hc₁l
  have hcomp : wlOrbit (j + k) cfg = some c₂ := by
    rw [wl_orbit_add horbit₁]
    exact horbit₂
  exact ⟨j + k, c₂, hcomp, hc₂l⟩

#print axioms wl_mat_l_branch_false_gen
#print axioms wl_mat_l_branch_true_gen
#print axioms wl_mat_pf_a_some_gen
#print axioms wl_mat_pf_a_none_gen
#print axioms wl_mat_pf_b_some_gen
#print axioms wl_mat_pf_b_none_gen
#print axioms wl_mat_pt_a_some_gen
#print axioms wl_mat_pt_a_none_gen
#print axioms wl_mat_pt_b_some_gen
#print axioms wl_mat_pt_b_none_gen
#print axioms wl_ctr_seed_p1_some_gen
#print axioms wl_ctr_seed_p1_none_gen
#print axioms wl_ctr_seed_p2_some_gen
#print axioms wl_ctr_seed_p2_none_gen
#print axioms wl_mat_pf_a_reaches_38
#print axioms wl_mat_pf_b_reaches_159
#print axioms wl_mat_pt_a_reaches_40
#print axioms wl_mat_pt_b_reaches_159
#print axioms wl_ctr_seed_p1_reaches_160
#print axioms wl_ctr_seed_p2_reaches_59
#print axioms wl_mat_cluster_reaches_159
#print axioms wl_ctr_seed_reaches_59
#print axioms wl_mat_ctr_seed_reaches_driver

-- ================= B.2 inc 8i — conversion battery leg 1: P0 trivial steps + P2 dual-push drains =================
-- First leg of the conversion battery scoped in the spec ("Conversion battery scope", labels 4–35).
-- Naming note: the `wl_fin_*` family is TAKEN by the L-region FIN/FIN_C facts (labels 44/45,
-- :2014–2057); conversion step facts follow the peel cluster's `wl_step<N>_<case>` convention
-- instead. P0 = 15 trivial one-step facts (FIN carry-out pairs ×5 on labels 5/9/15/21/34, INC
-- push+load ×3 on 7/13/19, PUSH_ONE(31), QLOOP exhaustion — the nil counterpart to wl_step3_cons).
-- P2 = dual-push drains PARK_PF_B(12)/PARK_PT_B(18)/PARK_STR_B(24)/DUP_B(28)/CP_B(30): `_gen`
-- step-fact pairs + drain inductions, verbatim twins of the 8h wl_mat_pf_b_reaches_159 template.
-- All existence-only per AC-5d; raw transition facts feeding the future item-6 descent ties.
-- ================= P0: QLOOP exhaustion + FIN carry-out pairs =================

/-- **QLOOP exhaustion (label 3, @8 = []).** The nil counterpart to `wl_step3_cons`: pop fails
    (reg.1 := none), @8 written back empty, exit to INC1(7). -/
theorem wl_step3_nil (v : CCReg) (S : Fin 27 → List Bool) (h8 : S (8 : Fin 27) = []) :
    walkPhaseTM.step ⟨some (3 : Fin 168), v, S⟩ =
    some ⟨some (7 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update S (8 : Fin 27) []⟩ := by
  have hupd : Function.update S (8 : Fin 27) [] = S := by
    funext k
    by_cases hk : k = (8 : Fin 27) <;> simp [Function.update, hk, h8]
  rw [← hupd]
  rfl

/-- **FIN_c carry-out set (label 5, c4 = true).** Push a true digit into R@10, advance to FLIP_c(6);
    register unchanged. -/
theorem wl_step5_true (A B C : Option Bool) (E : Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (5 : Fin 168), (A, B, C, true, E), S⟩ =
    some ⟨some (6 : Fin 168), (A, B, C, true, E),
      Function.update S (10 : Fin 27) (true :: S (10 : Fin 27))⟩ := by rfl

/-- **FIN_c carry-out clear (label 5, c4 = false).** No-push goto to FLIP_c(6); register and stack
    unchanged. -/
theorem wl_step5_false (A B C : Option Bool) (E : Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (5 : Fin 168), (A, B, C, false, E), S⟩ =
    some ⟨some (6 : Fin 168), (A, B, C, false, E), S⟩ := by rfl

/-- **FIN_1 carry-out set (label 9, c4 = true).** Push a true digit into R@10, advance to FLIP_1(10);
    register unchanged. -/
theorem wl_step9_true (A B C : Option Bool) (E : Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (9 : Fin 168), (A, B, C, true, E), S⟩ =
    some ⟨some (10 : Fin 168), (A, B, C, true, E),
      Function.update S (10 : Fin 27) (true :: S (10 : Fin 27))⟩ := by rfl

/-- **FIN_1 carry-out clear (label 9, c4 = false).** No-push goto to FLIP_1(10). -/
theorem wl_step9_false (A B C : Option Bool) (E : Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (9 : Fin 168), (A, B, C, false, E), S⟩ =
    some ⟨some (10 : Fin 168), (A, B, C, false, E), S⟩ := by rfl

/-- **FIN_2 carry-out set (label 15, c4 = true).** Push a true digit into R@10, advance to FLIP_2(16);
    register unchanged. -/
theorem wl_step15_true (A B C : Option Bool) (E : Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (15 : Fin 168), (A, B, C, true, E), S⟩ =
    some ⟨some (16 : Fin 168), (A, B, C, true, E),
      Function.update S (10 : Fin 27) (true :: S (10 : Fin 27))⟩ := by rfl

/-- **FIN_2 carry-out clear (label 15, c4 = false).** No-push goto to FLIP_2(16). -/
theorem wl_step15_false (A B C : Option Bool) (E : Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (15 : Fin 168), (A, B, C, false, E), S⟩ =
    some ⟨some (16 : Fin 168), (A, B, C, false, E), S⟩ := by rfl

/-- **FIN_3 carry-out set (label 21, c4 = true).** Push a true digit into R@10, advance to FLIP_3(22);
    register unchanged. -/
theorem wl_step21_true (A B C : Option Bool) (E : Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (21 : Fin 168), (A, B, C, true, E), S⟩ =
    some ⟨some (22 : Fin 168), (A, B, C, true, E),
      Function.update S (10 : Fin 27) (true :: S (10 : Fin 27))⟩ := by rfl

/-- **FIN_3 carry-out clear (label 21, c4 = false).** No-push goto to FLIP_3(22). -/
theorem wl_step21_false (A B C : Option Bool) (E : Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (21 : Fin 168), (A, B, C, false, E), S⟩ =
    some ⟨some (22 : Fin 168), (A, B, C, false, E), S⟩ := by rfl

/-- **FIN_psv carry-out set (label 34, c4 = true).** PSV derivation's FIN: push a true digit into
    R@10, advance to FLIP(35); register unchanged. -/
theorem wl_step34_true (A B C : Option Bool) (E : Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (34 : Fin 168), (A, B, C, true, E), S⟩ =
    some ⟨some (35 : Fin 168), (A, B, C, true, E),
      Function.update S (10 : Fin 27) (true :: S (10 : Fin 27))⟩ := by rfl

/-- **FIN_psv carry-out clear (label 34, c4 = false).** No-push goto to FLIP(35). -/
theorem wl_step34_false (A B C : Option Bool) (E : Bool) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (34 : Fin 168), (A, B, C, false, E), S⟩ =
    some ⟨some (35 : Fin 168), (A, B, C, false, E), S⟩ := by rfl

-- ================= P0: INC push+load steps + PUSH_ONE =================

/-- **INC1 (label 7).** Push a true marker onto S@11 (ACC += 1), reset the carry c4 := false,
    advance to ADV_1(8). -/
theorem wl_step7 (v : CCReg) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (7 : Fin 168), v, S⟩ =
    some ⟨some (8 : Fin 168), (v.1, v.2.1, v.2.2.1, false, v.2.2.2.2),
      Function.update S (11 : Fin 27) (true :: S (11 : Fin 27))⟩ := by rfl

/-- **INC2 (label 13).** Twin of wl_step7: push true onto S@11, reset carry, advance to ADV_2(14). -/
theorem wl_step13 (v : CCReg) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (13 : Fin 168), v, S⟩ =
    some ⟨some (14 : Fin 168), (v.1, v.2.1, v.2.2.1, false, v.2.2.2.2),
      Function.update S (11 : Fin 27) (true :: S (11 : Fin 27))⟩ := by rfl

/-- **INC3 (label 19).** Twin of wl_step7: push true onto S@11, reset carry, advance to ADV_3(20). -/
theorem wl_step19 (v : CCReg) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (19 : Fin 168), v, S⟩ =
    some ⟨some (20 : Fin 168), (v.1, v.2.1, v.2.2.1, false, v.2.2.2.2),
      Function.update S (11 : Fin 27) (true :: S (11 : Fin 27))⟩ := by rfl

/-- **PUSH_ONE (label 31).** Push a true machine marker onto FUEL@8 (s+1 markers total), advance to
    LOOP(32); register unchanged. -/
theorem wl_step31 (v : CCReg) (S : Fin 27 → List Bool) :
    walkPhaseTM.step ⟨some (31 : Fin 168), v, S⟩ =
    some ⟨some (32 : Fin 168), v,
      Function.update S (8 : Fin 27) (true :: S (8 : Fin 27))⟩ := by rfl

-- ================= P2: dual-push drain step facts =================

/-- **PARK_PF_B cons step, generalized.** From any stack with SCR@10 = b :: rest, one step at label
    12 pops b (reg.1 := some b), dual-pushes onto PF@12 and ACC@9 (execution order: pop @10
    innermost, push @12, push @9 outermost), self-loops. -/
theorem wl_park_pf_b_some_gen (v : CCReg) (b : Bool) (rest : List Bool)
    (S : Fin 27 → List Bool) (h10 : S (10 : Fin 27) = b :: rest) :
    walkPhaseTM.step ⟨some (12 : Fin 168), v, S⟩ =
    some ⟨some (12 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update
        (Function.update (Function.update S (10 : Fin 27) rest)
          (12 : Fin 27) (b :: S (12 : Fin 27)))
        (9 : Fin 27) (b :: S (9 : Fin 27))⟩ := by
  have hupd : Function.update S (10 : Fin 27) (b :: rest) = S := by
    funext k
    by_cases hk : k = (10 : Fin 27) <;> simp [Function.update, hk, h10]
  rw [← hupd]
  rfl

/-- **PARK_PF_B exhaustion step, generalized.** SCR@10 = [] routes to INC2(13); reg.1 := none,
    @10 written back empty. -/
theorem wl_park_pf_b_none_gen (v : CCReg) (S : Fin 27 → List Bool)
    (h10 : S (10 : Fin 27) = []) :
    walkPhaseTM.step ⟨some (12 : Fin 168), v, S⟩ =
    some ⟨some (13 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update S (10 : Fin 27) []⟩ := by
  have hupd : Function.update S (10 : Fin 27) [] = S := by
    funext k
    by_cases hk : k = (10 : Fin 27) <;> simp [Function.update, hk, h10]
  rw [← hupd]
  rfl

/-- **PARK_PT_B cons step, generalized.** Twin of wl_park_pf_b_some_gen with the first dual-push
    target PT@13 (ACC@9 restore unchanged). -/
theorem wl_park_pt_b_some_gen (v : CCReg) (b : Bool) (rest : List Bool)
    (S : Fin 27 → List Bool) (h10 : S (10 : Fin 27) = b :: rest) :
    walkPhaseTM.step ⟨some (18 : Fin 168), v, S⟩ =
    some ⟨some (18 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update
        (Function.update (Function.update S (10 : Fin 27) rest)
          (13 : Fin 27) (b :: S (13 : Fin 27)))
        (9 : Fin 27) (b :: S (9 : Fin 27))⟩ := by
  have hupd : Function.update S (10 : Fin 27) (b :: rest) = S := by
    funext k
    by_cases hk : k = (10 : Fin 27) <;> simp [Function.update, hk, h10]
  rw [← hupd]
  rfl

/-- **PARK_PT_B exhaustion step, generalized.** SCR@10 = [] routes to INC3(19). -/
theorem wl_park_pt_b_none_gen (v : CCReg) (S : Fin 27 → List Bool)
    (h10 : S (10 : Fin 27) = []) :
    walkPhaseTM.step ⟨some (18 : Fin 168), v, S⟩ =
    some ⟨some (19 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update S (10 : Fin 27) []⟩ := by
  have hupd : Function.update S (10 : Fin 27) [] = S := by
    funext k
    by_cases hk : k = (10 : Fin 27) <;> simp [Function.update, hk, h10]
  rw [← hupd]
  rfl

/-- **PARK_STR_B cons step, generalized.** Twin of wl_park_pf_b_some_gen with the first dual-push
    target STR@14 (ACC@9 restore unchanged). -/
theorem wl_park_str_b_some_gen (v : CCReg) (b : Bool) (rest : List Bool)
    (S : Fin 27 → List Bool) (h10 : S (10 : Fin 27) = b :: rest) :
    walkPhaseTM.step ⟨some (24 : Fin 168), v, S⟩ =
    some ⟨some (24 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update
        (Function.update (Function.update S (10 : Fin 27) rest)
          (14 : Fin 27) (b :: S (14 : Fin 27)))
        (9 : Fin 27) (b :: S (9 : Fin 27))⟩ := by
  have hupd : Function.update S (10 : Fin 27) (b :: rest) = S := by
    funext k
    by_cases hk : k = (10 : Fin 27) <;> simp [Function.update, hk, h10]
  rw [← hupd]
  rfl

/-- **PARK_STR_B exhaustion step, generalized.** SCR@10 = [] routes to ACC_DRAIN(25) — NOT a
    machine exit (the stale δ comment at WalkPhase.lean :294 says "halt"; δ routes onward; spec
    scope flag (a)). -/
theorem wl_park_str_b_none_gen (v : CCReg) (S : Fin 27 → List Bool)
    (h10 : S (10 : Fin 27) = []) :
    walkPhaseTM.step ⟨some (24 : Fin 168), v, S⟩ =
    some ⟨some (25 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update S (10 : Fin 27) []⟩ := by
  have hupd : Function.update S (10 : Fin 27) [] = S := by
    funext k
    by_cases hk : k = (10 : Fin 27) <;> simp [Function.update, hk, h10]
  rw [← hupd]
  rfl

/-- **DUP_B cons step, generalized.** From any stack with SCR@9 = b :: rest, one step at label 28
    pops b (reg.1 := some b), dual-pushes onto TMARK2@4 and TMARK@5 (execution order: pop @9
    innermost, push @4, push @5 outermost), self-loops. -/
theorem wl_dup_b_some_gen (v : CCReg) (b : Bool) (rest : List Bool)
    (S : Fin 27 → List Bool) (h9 : S (9 : Fin 27) = b :: rest) :
    walkPhaseTM.step ⟨some (28 : Fin 168), v, S⟩ =
    some ⟨some (28 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update
        (Function.update (Function.update S (9 : Fin 27) rest)
          (4 : Fin 27) (b :: S (4 : Fin 27)))
        (5 : Fin 27) (b :: S (5 : Fin 27))⟩ := by
  have hupd : Function.update S (9 : Fin 27) (b :: rest) = S := by
    funext k
    by_cases hk : k = (9 : Fin 27) <;> simp [Function.update, hk, h9]
  rw [← hupd]
  rfl

/-- **DUP_B exhaustion step, generalized.** SCR@9 = [] seeds the PSV derivation: push a false
    marker onto @15, route to CP_A(29) — NOT a machine exit (the stale δ comment at
    WalkPhase.lean :330 says "halt"; δ routes onward; spec scope flag (a)). -/
theorem wl_dup_b_none_gen (v : CCReg) (S : Fin 27 → List Bool) (h9 : S (9 : Fin 27) = []) :
    walkPhaseTM.step ⟨some (28 : Fin 168), v, S⟩ =
    some ⟨some (29 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update (Function.update S (9 : Fin 27) [])
        (15 : Fin 27) (false :: S (15 : Fin 27))⟩ := by
  have hupd : Function.update S (9 : Fin 27) [] = S := by
    funext k
    by_cases hk : k = (9 : Fin 27) <;> simp [Function.update, hk, h9]
  rw [← hupd]
  rfl

/-- **CP_B cons step, generalized.** From any stack with TMP@11 = b :: rest, one step at label 30
    pops b (reg.1 := some b), dual-pushes onto START@2 (restored exactly) and FUEL@8 (fed),
    self-loops (execution order: pop @11 innermost, push @2, push @8 outermost). -/
theorem wl_cp_b_some_gen (v : CCReg) (b : Bool) (rest : List Bool)
    (S : Fin 27 → List Bool) (h11 : S (11 : Fin 27) = b :: rest) :
    walkPhaseTM.step ⟨some (30 : Fin 168), v, S⟩ =
    some ⟨some (30 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update
        (Function.update (Function.update S (11 : Fin 27) rest)
          (2 : Fin 27) (b :: S (2 : Fin 27)))
        (8 : Fin 27) (b :: S (8 : Fin 27))⟩ := by
  have hupd : Function.update S (11 : Fin 27) (b :: rest) = S := by
    funext k
    by_cases hk : k = (11 : Fin 27) <;> simp [Function.update, hk, h11]
  rw [← hupd]
  rfl

/-- **CP_B exhaustion step, generalized.** TMP@11 = [] routes to PUSH_ONE(31); reg.1 := none,
    @11 written back empty. -/
theorem wl_cp_b_none_gen (v : CCReg) (S : Fin 27 → List Bool)
    (h11 : S (11 : Fin 27) = []) :
    walkPhaseTM.step ⟨some (30 : Fin 168), v, S⟩ =
    some ⟨some (31 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update S (11 : Fin 27) []⟩ := by
  have hupd : Function.update S (11 : Fin 27) [] = S := by
    funext k
    by_cases hk : k = (11 : Fin 27) <;> simp [Function.update, hk, h11]
  rw [← hupd]
  rfl

-- ================= P2: drain inductions (8h template twins) =================

/-- **PARK_PF_B drain-to-13 iteration.** From any config at label 12 with SCR@10 = o, some orbit
    reaches INC2(13). Induction on `o`: nil = one wl_park_pf_b_none_gen step; cons = one
    dual-push transfer step + IH. Fully general over stack content. -/
theorem wl_park_pf_b_reaches_13 : ∀ (o : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (12 : Fin 168) → cfg.stk (10 : Fin 27) = o →
      ∃ (k : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit k cfg = some c' ∧ c'.l = some (13 : Fin 168) := by
  intro o
  induction o with
  | nil =>
    intro cfg hL hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (12 : Fin 168) := by simpa using hL
    subst hl0
    have h10' : S (10 : Fin 27) = [] := hstk
    have hstep := wl_park_pf_b_none_gen v S h10'
    refine ⟨1, ⟨some (13 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update S (10 : Fin 27) []⟩, ?_, rfl⟩
    have hpeel : (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (12 : Fin 168), v, S⟩) =
      walkPhaseTM.step ⟨some (12 : Fin 168), v, S⟩ := rfl
    show (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (12 : Fin 168), v, S⟩) = _
    rw [hpeel, hstep]
  | cons b rest ih =>
    intro cfg hL hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (12 : Fin 168) := by simpa using hL
    subst hl0
    have h10' : S (10 : Fin 27) = b :: rest := hstk
    have hstep₀ := wl_park_pf_b_some_gen v b rest S h10'
    let cfg₁ : walkPhaseTM.Cfg := ⟨some (12 : Fin 168),
      (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update
        (Function.update (Function.update S (10 : Fin 27) rest)
          (12 : Fin 27) (b :: S (12 : Fin 27)))
        (9 : Fin 27) (b :: S (9 : Fin 27))⟩
    have hc₁l : cfg₁.l = some (12 : Fin 168) := rfl
    have hc₁stk : cfg₁.stk (10 : Fin 27) = rest := rfl
    obtain ⟨k, c', horbit, hc'l⟩ := ih cfg₁ hc₁l hc₁stk
    have hcomp : wlOrbit (k + 1) ⟨some (12 : Fin 168), v, S⟩ = some c' := by
      have h2 : (flip bind walkPhaseTM.step)^[1]
          (some ⟨some (12 : Fin 168), v, S⟩) = some cfg₁ := hstep₀
      have h3 : (flip bind walkPhaseTM.step)^[k] (some cfg₁) = some c' := horbit
      have h4 : (flip bind walkPhaseTM.step)^[k]
          ((flip bind walkPhaseTM.step)^[1]
            (some ⟨some (12 : Fin 168), v, S⟩)) = some c' :=
        Eq.trans (congrArg _ h2) h3
      have h1 : (flip bind walkPhaseTM.step)^[k + 1]
          (some ⟨some (12 : Fin 168), v, S⟩) =
        (flip bind walkPhaseTM.step)^[k]
          ((flip bind walkPhaseTM.step)^[1]
            (some ⟨some (12 : Fin 168), v, S⟩)) := by
        rw [Function.iterate_add, Function.comp_apply]
      exact Eq.trans h1 h4
    refine ⟨k + 1, c', hcomp, hc'l⟩

/-- **PARK_PT_B drain-to-19 iteration.** Twin of wl_park_pf_b_reaches_13 with the first dual-push
    target PT@13 and exit INC3(19). -/
theorem wl_park_pt_b_reaches_19 : ∀ (o : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (18 : Fin 168) → cfg.stk (10 : Fin 27) = o →
      ∃ (k : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit k cfg = some c' ∧ c'.l = some (19 : Fin 168) := by
  intro o
  induction o with
  | nil =>
    intro cfg hL hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (18 : Fin 168) := by simpa using hL
    subst hl0
    have h10' : S (10 : Fin 27) = [] := hstk
    have hstep := wl_park_pt_b_none_gen v S h10'
    refine ⟨1, ⟨some (19 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update S (10 : Fin 27) []⟩, ?_, rfl⟩
    have hpeel : (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (18 : Fin 168), v, S⟩) =
      walkPhaseTM.step ⟨some (18 : Fin 168), v, S⟩ := rfl
    show (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (18 : Fin 168), v, S⟩) = _
    rw [hpeel, hstep]
  | cons b rest ih =>
    intro cfg hL hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (18 : Fin 168) := by simpa using hL
    subst hl0
    have h10' : S (10 : Fin 27) = b :: rest := hstk
    have hstep₀ := wl_park_pt_b_some_gen v b rest S h10'
    let cfg₁ : walkPhaseTM.Cfg := ⟨some (18 : Fin 168),
      (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update
        (Function.update (Function.update S (10 : Fin 27) rest)
          (13 : Fin 27) (b :: S (13 : Fin 27)))
        (9 : Fin 27) (b :: S (9 : Fin 27))⟩
    have hc₁l : cfg₁.l = some (18 : Fin 168) := rfl
    have hc₁stk : cfg₁.stk (10 : Fin 27) = rest := rfl
    obtain ⟨k, c', horbit, hc'l⟩ := ih cfg₁ hc₁l hc₁stk
    have hcomp : wlOrbit (k + 1) ⟨some (18 : Fin 168), v, S⟩ = some c' := by
      have h2 : (flip bind walkPhaseTM.step)^[1]
          (some ⟨some (18 : Fin 168), v, S⟩) = some cfg₁ := hstep₀
      have h3 : (flip bind walkPhaseTM.step)^[k] (some cfg₁) = some c' := horbit
      have h4 : (flip bind walkPhaseTM.step)^[k]
          ((flip bind walkPhaseTM.step)^[1]
            (some ⟨some (18 : Fin 168), v, S⟩)) = some c' :=
        Eq.trans (congrArg _ h2) h3
      have h1 : (flip bind walkPhaseTM.step)^[k + 1]
          (some ⟨some (18 : Fin 168), v, S⟩) =
        (flip bind walkPhaseTM.step)^[k]
          ((flip bind walkPhaseTM.step)^[1]
            (some ⟨some (18 : Fin 168), v, S⟩)) := by
        rw [Function.iterate_add, Function.comp_apply]
      exact Eq.trans h1 h4
    refine ⟨k + 1, c', hcomp, hc'l⟩

/-- **PARK_STR_B drain-to-25 iteration.** Twin of wl_park_pf_b_reaches_13 with the first dual-push
    target STR@14 and exit ACC_DRAIN(25). -/
theorem wl_park_str_b_reaches_25 : ∀ (o : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (24 : Fin 168) → cfg.stk (10 : Fin 27) = o →
      ∃ (k : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit k cfg = some c' ∧ c'.l = some (25 : Fin 168) := by
  intro o
  induction o with
  | nil =>
    intro cfg hL hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (24 : Fin 168) := by simpa using hL
    subst hl0
    have h10' : S (10 : Fin 27) = [] := hstk
    have hstep := wl_park_str_b_none_gen v S h10'
    refine ⟨1, ⟨some (25 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update S (10 : Fin 27) []⟩, ?_, rfl⟩
    have hpeel : (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (24 : Fin 168), v, S⟩) =
      walkPhaseTM.step ⟨some (24 : Fin 168), v, S⟩ := rfl
    show (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (24 : Fin 168), v, S⟩) = _
    rw [hpeel, hstep]
  | cons b rest ih =>
    intro cfg hL hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (24 : Fin 168) := by simpa using hL
    subst hl0
    have h10' : S (10 : Fin 27) = b :: rest := hstk
    have hstep₀ := wl_park_str_b_some_gen v b rest S h10'
    let cfg₁ : walkPhaseTM.Cfg := ⟨some (24 : Fin 168),
      (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update
        (Function.update (Function.update S (10 : Fin 27) rest)
          (14 : Fin 27) (b :: S (14 : Fin 27)))
        (9 : Fin 27) (b :: S (9 : Fin 27))⟩
    have hc₁l : cfg₁.l = some (24 : Fin 168) := rfl
    have hc₁stk : cfg₁.stk (10 : Fin 27) = rest := rfl
    obtain ⟨k, c', horbit, hc'l⟩ := ih cfg₁ hc₁l hc₁stk
    have hcomp : wlOrbit (k + 1) ⟨some (24 : Fin 168), v, S⟩ = some c' := by
      have h2 : (flip bind walkPhaseTM.step)^[1]
          (some ⟨some (24 : Fin 168), v, S⟩) = some cfg₁ := hstep₀
      have h3 : (flip bind walkPhaseTM.step)^[k] (some cfg₁) = some c' := horbit
      have h4 : (flip bind walkPhaseTM.step)^[k]
          ((flip bind walkPhaseTM.step)^[1]
            (some ⟨some (24 : Fin 168), v, S⟩)) = some c' :=
        Eq.trans (congrArg _ h2) h3
      have h1 : (flip bind walkPhaseTM.step)^[k + 1]
          (some ⟨some (24 : Fin 168), v, S⟩) =
        (flip bind walkPhaseTM.step)^[k]
          ((flip bind walkPhaseTM.step)^[1]
            (some ⟨some (24 : Fin 168), v, S⟩)) := by
        rw [Function.iterate_add, Function.comp_apply]
      exact Eq.trans h1 h4
    refine ⟨k + 1, c', hcomp, hc'l⟩

/-- **DUP_B drain-to-29 iteration.** From any config at label 28 with SCR@9 = o, some orbit reaches
    CP_A(29). The nil exit carries the false@15 seed push (wl_dup_b_none_gen). -/
theorem wl_dup_b_reaches_29 : ∀ (o : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (28 : Fin 168) → cfg.stk (9 : Fin 27) = o →
      ∃ (k : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit k cfg = some c' ∧ c'.l = some (29 : Fin 168) := by
  intro o
  induction o with
  | nil =>
    intro cfg hL hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (28 : Fin 168) := by simpa using hL
    subst hl0
    have h9' : S (9 : Fin 27) = [] := hstk
    have hstep := wl_dup_b_none_gen v S h9'
    refine ⟨1, ⟨some (29 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update (Function.update S (9 : Fin 27) [])
        (15 : Fin 27) (false :: S (15 : Fin 27))⟩, ?_, rfl⟩
    have hpeel : (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (28 : Fin 168), v, S⟩) =
      walkPhaseTM.step ⟨some (28 : Fin 168), v, S⟩ := rfl
    show (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (28 : Fin 168), v, S⟩) = _
    rw [hpeel, hstep]
  | cons b rest ih =>
    intro cfg hL hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (28 : Fin 168) := by simpa using hL
    subst hl0
    have h9' : S (9 : Fin 27) = b :: rest := hstk
    have hstep₀ := wl_dup_b_some_gen v b rest S h9'
    let cfg₁ : walkPhaseTM.Cfg := ⟨some (28 : Fin 168),
      (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update
        (Function.update (Function.update S (9 : Fin 27) rest)
          (4 : Fin 27) (b :: S (4 : Fin 27)))
        (5 : Fin 27) (b :: S (5 : Fin 27))⟩
    have hc₁l : cfg₁.l = some (28 : Fin 168) := rfl
    have hc₁stk : cfg₁.stk (9 : Fin 27) = rest := rfl
    obtain ⟨k, c', horbit, hc'l⟩ := ih cfg₁ hc₁l hc₁stk
    have hcomp : wlOrbit (k + 1) ⟨some (28 : Fin 168), v, S⟩ = some c' := by
      have h2 : (flip bind walkPhaseTM.step)^[1]
          (some ⟨some (28 : Fin 168), v, S⟩) = some cfg₁ := hstep₀
      have h3 : (flip bind walkPhaseTM.step)^[k] (some cfg₁) = some c' := horbit
      have h4 : (flip bind walkPhaseTM.step)^[k]
          ((flip bind walkPhaseTM.step)^[1]
            (some ⟨some (28 : Fin 168), v, S⟩)) = some c' :=
        Eq.trans (congrArg _ h2) h3
      have h1 : (flip bind walkPhaseTM.step)^[k + 1]
          (some ⟨some (28 : Fin 168), v, S⟩) =
        (flip bind walkPhaseTM.step)^[k]
          ((flip bind walkPhaseTM.step)^[1]
            (some ⟨some (28 : Fin 168), v, S⟩)) := by
        rw [Function.iterate_add, Function.comp_apply]
      exact Eq.trans h1 h4
    refine ⟨k + 1, c', hcomp, hc'l⟩

/-- **CP_B drain-to-31 iteration.** From any config at label 30 with TMP@11 = o, some orbit reaches
    PUSH_ONE(31). -/
theorem wl_cp_b_reaches_31 : ∀ (o : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (30 : Fin 168) → cfg.stk (11 : Fin 27) = o →
      ∃ (k : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit k cfg = some c' ∧ c'.l = some (31 : Fin 168) := by
  intro o
  induction o with
  | nil =>
    intro cfg hL hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (30 : Fin 168) := by simpa using hL
    subst hl0
    have h11' : S (11 : Fin 27) = [] := hstk
    have hstep := wl_cp_b_none_gen v S h11'
    refine ⟨1, ⟨some (31 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update S (11 : Fin 27) []⟩, ?_, rfl⟩
    have hpeel : (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (30 : Fin 168), v, S⟩) =
      walkPhaseTM.step ⟨some (30 : Fin 168), v, S⟩ := rfl
    show (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (30 : Fin 168), v, S⟩) = _
    rw [hpeel, hstep]
  | cons b rest ih =>
    intro cfg hL hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (30 : Fin 168) := by simpa using hL
    subst hl0
    have h11' : S (11 : Fin 27) = b :: rest := hstk
    have hstep₀ := wl_cp_b_some_gen v b rest S h11'
    let cfg₁ : walkPhaseTM.Cfg := ⟨some (30 : Fin 168),
      (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update
        (Function.update (Function.update S (11 : Fin 27) rest)
          (2 : Fin 27) (b :: S (2 : Fin 27)))
        (8 : Fin 27) (b :: S (8 : Fin 27))⟩
    have hc₁l : cfg₁.l = some (30 : Fin 168) := rfl
    have hc₁stk : cfg₁.stk (11 : Fin 27) = rest := rfl
    obtain ⟨k, c', horbit, hc'l⟩ := ih cfg₁ hc₁l hc₁stk
    have hcomp : wlOrbit (k + 1) ⟨some (30 : Fin 168), v, S⟩ = some c' := by
      have h2 : (flip bind walkPhaseTM.step)^[1]
          (some ⟨some (30 : Fin 168), v, S⟩) = some cfg₁ := hstep₀
      have h3 : (flip bind walkPhaseTM.step)^[k] (some cfg₁) = some c' := horbit
      have h4 : (flip bind walkPhaseTM.step)^[k]
          ((flip bind walkPhaseTM.step)^[1]
            (some ⟨some (30 : Fin 168), v, S⟩)) = some c' :=
        Eq.trans (congrArg _ h2) h3
      have h1 : (flip bind walkPhaseTM.step)^[k + 1]
          (some ⟨some (30 : Fin 168), v, S⟩) =
        (flip bind walkPhaseTM.step)^[k]
          ((flip bind walkPhaseTM.step)^[1]
            (some ⟨some (30 : Fin 168), v, S⟩)) := by
        rw [Function.iterate_add, Function.comp_apply]
      exact Eq.trans h1 h4
    refine ⟨k + 1, c', hcomp, hc'l⟩

#print axioms wl_step3_nil
#print axioms wl_step5_true
#print axioms wl_step5_false
#print axioms wl_step7
#print axioms wl_step9_true
#print axioms wl_step9_false
#print axioms wl_step13
#print axioms wl_step15_true
#print axioms wl_step15_false
#print axioms wl_step19
#print axioms wl_step21_true
#print axioms wl_step21_false
#print axioms wl_step31
#print axioms wl_step34_true
#print axioms wl_step34_false
#print axioms wl_park_pf_b_some_gen
#print axioms wl_park_pf_b_none_gen
#print axioms wl_park_pt_b_some_gen
#print axioms wl_park_pt_b_none_gen
#print axioms wl_park_str_b_some_gen
#print axioms wl_park_str_b_none_gen
#print axioms wl_dup_b_some_gen
#print axioms wl_dup_b_none_gen
#print axioms wl_cp_b_some_gen
#print axioms wl_cp_b_none_gen
#print axioms wl_park_pf_b_reaches_13
#print axioms wl_park_pt_b_reaches_19
#print axioms wl_park_str_b_reaches_25
#print axioms wl_dup_b_reaches_29
#print axioms wl_cp_b_reaches_31

-- ================= B.2 inc 8j — conversion battery leg 2: P1 single-source drains =================
-- Second leg of the conversion battery (spec "Conversion battery scope"). The twelve single-source
-- drain labels: FLIP_c(6)/FLIP_1(10)/FLIP_2(16)/FLIP_3(22)/FLIP_psv(35), PARK_PF_A(11)/
-- PARK_PT_A(17)/PARK_STR_A(23), ACC_DRAIN(25), repair(26), DUP_A(27), CP_A(29) — each with a `_gen`
-- step-fact pair + drain induction (8h template twin, fully general over stack content). Variants:
-- single push target (one-level tower instead of two), and ACC_DRAIN's discard shape (pop with NO
-- push on the cons branch — both arms gotos). FLIP_c/FLIP_psv exhaustions route to CYCLE HEADS
-- (3 / 32) — the 8l cycle compositions consume those inductions as return segments. All
-- existence-only per AC-5d; raw transition facts feeding the future item-6 descent ties.
-- ================= FLIP drains (R@10 → target; exhaustion → exit) =================

/-- **FLIP_c cons step, generalized.** From any stack with R@10 = b :: rest, one step at label 6
    pops b (reg.1 := some b), pushes it onto ACC@9, self-loops (reverse-of-reverse: the drain
    restores the addition result into ACC). -/
theorem wl_flip_c_some_gen (v : CCReg) (b : Bool) (rest : List Bool)
    (S : Fin 27 → List Bool) (h10 : S (10 : Fin 27) = b :: rest) :
    walkPhaseTM.step ⟨some (6 : Fin 168), v, S⟩ =
    some ⟨some (6 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update (Function.update S (10 : Fin 27) rest)
        (9 : Fin 27) (b :: S (9 : Fin 27))⟩ := by
  have hupd : Function.update S (10 : Fin 27) (b :: rest) = S := by
    funext k
    by_cases hk : k = (10 : Fin 27) <;> simp [Function.update, hk, h10]
  rw [← hupd]
  rfl

/-- **FLIP_c exhaustion step, generalized.** R@10 = [] routes to QLOOP(3) — the CYCLE HEAD (the
    QLOOP cycle composition in 8l consumes this as its return segment); reg.1 := none, @10 written
    back empty. -/
theorem wl_flip_c_none_gen (v : CCReg) (S : Fin 27 → List Bool)
    (h10 : S (10 : Fin 27) = []) :
    walkPhaseTM.step ⟨some (6 : Fin 168), v, S⟩ =
    some ⟨some (3 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update S (10 : Fin 27) []⟩ := by
  have hupd : Function.update S (10 : Fin 27) [] = S := by
    funext k
    by_cases hk : k = (10 : Fin 27) <;> simp [Function.update, hk, h10]
  rw [← hupd]
  rfl

/-- **FLIP_1 cons step, generalized.** Twin of wl_flip_c_some_gen at label 10. -/
theorem wl_flip_1_some_gen (v : CCReg) (b : Bool) (rest : List Bool)
    (S : Fin 27 → List Bool) (h10 : S (10 : Fin 27) = b :: rest) :
    walkPhaseTM.step ⟨some (10 : Fin 168), v, S⟩ =
    some ⟨some (10 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update (Function.update S (10 : Fin 27) rest)
        (9 : Fin 27) (b :: S (9 : Fin 27))⟩ := by
  have hupd : Function.update S (10 : Fin 27) (b :: rest) = S := by
    funext k
    by_cases hk : k = (10 : Fin 27) <;> simp [Function.update, hk, h10]
  rw [← hupd]
  rfl

/-- **FLIP_1 exhaustion step, generalized.** R@10 = [] routes to PARK_PF_A(11). -/
theorem wl_flip_1_none_gen (v : CCReg) (S : Fin 27 → List Bool)
    (h10 : S (10 : Fin 27) = []) :
    walkPhaseTM.step ⟨some (10 : Fin 168), v, S⟩ =
    some ⟨some (11 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update S (10 : Fin 27) []⟩ := by
  have hupd : Function.update S (10 : Fin 27) [] = S := by
    funext k
    by_cases hk : k = (10 : Fin 27) <;> simp [Function.update, hk, h10]
  rw [← hupd]
  rfl

/-- **FLIP_2 cons step, generalized.** Twin of wl_flip_c_some_gen at label 16. -/
theorem wl_flip_2_some_gen (v : CCReg) (b : Bool) (rest : List Bool)
    (S : Fin 27 → List Bool) (h10 : S (10 : Fin 27) = b :: rest) :
    walkPhaseTM.step ⟨some (16 : Fin 168), v, S⟩ =
    some ⟨some (16 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update (Function.update S (10 : Fin 27) rest)
        (9 : Fin 27) (b :: S (9 : Fin 27))⟩ := by
  have hupd : Function.update S (10 : Fin 27) (b :: rest) = S := by
    funext k
    by_cases hk : k = (10 : Fin 27) <;> simp [Function.update, hk, h10]
  rw [← hupd]
  rfl

/-- **FLIP_2 exhaustion step, generalized.** R@10 = [] routes to PARK_PT_A(17). -/
theorem wl_flip_2_none_gen (v : CCReg) (S : Fin 27 → List Bool)
    (h10 : S (10 : Fin 27) = []) :
    walkPhaseTM.step ⟨some (16 : Fin 168), v, S⟩ =
    some ⟨some (17 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update S (10 : Fin 27) []⟩ := by
  have hupd : Function.update S (10 : Fin 27) [] = S := by
    funext k
    by_cases hk : k = (10 : Fin 27) <;> simp [Function.update, hk, h10]
  rw [← hupd]
  rfl

/-- **FLIP_3 cons step, generalized.** Twin of wl_flip_c_some_gen at label 22. -/
theorem wl_flip_3_some_gen (v : CCReg) (b : Bool) (rest : List Bool)
    (S : Fin 27 → List Bool) (h10 : S (10 : Fin 27) = b :: rest) :
    walkPhaseTM.step ⟨some (22 : Fin 168), v, S⟩ =
    some ⟨some (22 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update (Function.update S (10 : Fin 27) rest)
        (9 : Fin 27) (b :: S (9 : Fin 27))⟩ := by
  have hupd : Function.update S (10 : Fin 27) (b :: rest) = S := by
    funext k
    by_cases hk : k = (10 : Fin 27) <;> simp [Function.update, hk, h10]
  rw [← hupd]
  rfl

/-- **FLIP_3 exhaustion step, generalized.** R@10 = [] routes to PARK_STR_A(23). -/
theorem wl_flip_3_none_gen (v : CCReg) (S : Fin 27 → List Bool)
    (h10 : S (10 : Fin 27) = []) :
    walkPhaseTM.step ⟨some (22 : Fin 168), v, S⟩ =
    some ⟨some (23 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update S (10 : Fin 27) []⟩ := by
  have hupd : Function.update S (10 : Fin 27) [] = S := by
    funext k
    by_cases hk : k = (10 : Fin 27) <;> simp [Function.update, hk, h10]
  rw [← hupd]
  rfl

/-- **FLIP_psv cons step, generalized.** Twin of wl_flip_c_some_gen at label 35 with the push
    target P_sv@15 (PSV derivation's double-reversal restores LSB-first). -/
theorem wl_flip_psv_some_gen (v : CCReg) (b : Bool) (rest : List Bool)
    (S : Fin 27 → List Bool) (h10 : S (10 : Fin 27) = b :: rest) :
    walkPhaseTM.step ⟨some (35 : Fin 168), v, S⟩ =
    some ⟨some (35 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update (Function.update S (10 : Fin 27) rest)
        (15 : Fin 27) (b :: S (15 : Fin 27))⟩ := by
  have hupd : Function.update S (10 : Fin 27) (b :: rest) = S := by
    funext k
    by_cases hk : k = (10 : Fin 27) <;> simp [Function.update, hk, h10]
  rw [← hupd]
  rfl

/-- **FLIP_psv exhaustion step, generalized.** R@10 = [] routes to LOOP(32) — the PSV CYCLE HEAD
    (the PSV-cycle composition in 8l consumes this as its return segment). -/
theorem wl_flip_psv_none_gen (v : CCReg) (S : Fin 27 → List Bool)
    (h10 : S (10 : Fin 27) = []) :
    walkPhaseTM.step ⟨some (35 : Fin 168), v, S⟩ =
    some ⟨some (32 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update S (10 : Fin 27) []⟩ := by
  have hupd : Function.update S (10 : Fin 27) [] = S := by
    funext k
    by_cases hk : k = (10 : Fin 27) <;> simp [Function.update, hk, h10]
  rw [← hupd]
  rfl

-- ================= PARK_A drains (ACC@9 → SCR@10) =================

/-- **PARK_PF_A cons step, generalized.** From any stack with ACC@9 = b :: rest, one step at label
    11 pops b (reg.1 := some b), pushes it onto SCR@10, self-loops (copy-park idiom pass 1). -/
theorem wl_park_pf_a_some_gen (v : CCReg) (b : Bool) (rest : List Bool)
    (S : Fin 27 → List Bool) (h9 : S (9 : Fin 27) = b :: rest) :
    walkPhaseTM.step ⟨some (11 : Fin 168), v, S⟩ =
    some ⟨some (11 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update (Function.update S (9 : Fin 27) rest)
        (10 : Fin 27) (b :: S (10 : Fin 27))⟩ := by
  have hupd : Function.update S (9 : Fin 27) (b :: rest) = S := by
    funext k
    by_cases hk : k = (9 : Fin 27) <;> simp [Function.update, hk, h9]
  rw [← hupd]
  rfl

/-- **PARK_PF_A exhaustion step, generalized.** ACC@9 = [] routes to PARK_PF_B(12). -/
theorem wl_park_pf_a_none_gen (v : CCReg) (S : Fin 27 → List Bool)
    (h9 : S (9 : Fin 27) = []) :
    walkPhaseTM.step ⟨some (11 : Fin 168), v, S⟩ =
    some ⟨some (12 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update S (9 : Fin 27) []⟩ := by
  have hupd : Function.update S (9 : Fin 27) [] = S := by
    funext k
    by_cases hk : k = (9 : Fin 27) <;> simp [Function.update, hk, h9]
  rw [← hupd]
  rfl

/-- **PARK_PT_A cons step, generalized.** Twin of wl_park_pf_a_some_gen at label 17. -/
theorem wl_park_pt_a_some_gen (v : CCReg) (b : Bool) (rest : List Bool)
    (S : Fin 27 → List Bool) (h9 : S (9 : Fin 27) = b :: rest) :
    walkPhaseTM.step ⟨some (17 : Fin 168), v, S⟩ =
    some ⟨some (17 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update (Function.update S (9 : Fin 27) rest)
        (10 : Fin 27) (b :: S (10 : Fin 27))⟩ := by
  have hupd : Function.update S (9 : Fin 27) (b :: rest) = S := by
    funext k
    by_cases hk : k = (9 : Fin 27) <;> simp [Function.update, hk, h9]
  rw [← hupd]
  rfl

/-- **PARK_PT_A exhaustion step, generalized.** ACC@9 = [] routes to PARK_PT_B(18). -/
theorem wl_park_pt_a_none_gen (v : CCReg) (S : Fin 27 → List Bool)
    (h9 : S (9 : Fin 27) = []) :
    walkPhaseTM.step ⟨some (17 : Fin 168), v, S⟩ =
    some ⟨some (18 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update S (9 : Fin 27) []⟩ := by
  have hupd : Function.update S (9 : Fin 27) [] = S := by
    funext k
    by_cases hk : k = (9 : Fin 27) <;> simp [Function.update, hk, h9]
  rw [← hupd]
  rfl

/-- **PARK_STR_A cons step, generalized.** Twin of wl_park_pf_a_some_gen at label 23. -/
theorem wl_park_str_a_some_gen (v : CCReg) (b : Bool) (rest : List Bool)
    (S : Fin 27 → List Bool) (h9 : S (9 : Fin 27) = b :: rest) :
    walkPhaseTM.step ⟨some (23 : Fin 168), v, S⟩ =
    some ⟨some (23 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update (Function.update S (9 : Fin 27) rest)
        (10 : Fin 27) (b :: S (10 : Fin 27))⟩ := by
  have hupd : Function.update S (9 : Fin 27) (b :: rest) = S := by
    funext k
    by_cases hk : k = (9 : Fin 27) <;> simp [Function.update, hk, h9]
  rw [← hupd]
  rfl

/-- **PARK_STR_A exhaustion step, generalized.** ACC@9 = [] routes to PARK_STR_B(24). -/
theorem wl_park_str_a_none_gen (v : CCReg) (S : Fin 27 → List Bool)
    (h9 : S (9 : Fin 27) = []) :
    walkPhaseTM.step ⟨some (23 : Fin 168), v, S⟩ =
    some ⟨some (24 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update S (9 : Fin 27) []⟩ := by
  have hupd : Function.update S (9 : Fin 27) [] = S := by
    funext k
    by_cases hk : k = (9 : Fin 27) <;> simp [Function.update, hk, h9]
  rw [← hupd]
  rfl

-- ================= ACC_DRAIN / repair / DUP_A / CP_A =================

/-- **ACC_DRAIN cons step, generalized (DISCARD shape).** From any stack with residue@9 = b ::
    rest, one step at label 25 pops b and DISCARDS it (reg.1 := some b; NO push — both branch
    arms are gotos). The dead conversion residue bin(q+3)@9 collides with dup-SCR@9, PSV-S@9,
    and region-A lenSV@9 downstream (WalkPhase.lean :303–309 comment). -/
theorem wl_acc_drain_some_gen (v : CCReg) (b : Bool) (rest : List Bool)
    (S : Fin 27 → List Bool) (h9 : S (9 : Fin 27) = b :: rest) :
    walkPhaseTM.step ⟨some (25 : Fin 168), v, S⟩ =
    some ⟨some (25 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update S (9 : Fin 27) rest⟩ := by
  have hupd : Function.update S (9 : Fin 27) (b :: rest) = S := by
    funext k
    by_cases hk : k = (9 : Fin 27) <;> simp [Function.update, hk, h9]
  rw [← hupd]
  rfl

/-- **ACC_DRAIN exhaustion step, generalized.** Residue@9 = [] routes to repair(26). -/
theorem wl_acc_drain_none_gen (v : CCReg) (S : Fin 27 → List Bool)
    (h9 : S (9 : Fin 27) = []) :
    walkPhaseTM.step ⟨some (25 : Fin 168), v, S⟩ =
    some ⟨some (26 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update S (9 : Fin 27) []⟩ := by
  have hupd : Function.update S (9 : Fin 27) [] = S := by
    funext k
    by_cases hk : k = (9 : Fin 27) <;> simp [Function.update, hk, h9]
  rw [← hupd]
  rfl

/-- **repair cons step, generalized.** From any stack with WREV@4 = b :: rest, one step at label
    26 pops b (reg.1 := some b), pushes it onto RFWD@6, self-loops (WREV → RFWD repair,
    correction #5). -/
theorem wl_repair_some_gen (v : CCReg) (b : Bool) (rest : List Bool)
    (S : Fin 27 → List Bool) (h4 : S (4 : Fin 27) = b :: rest) :
    walkPhaseTM.step ⟨some (26 : Fin 168), v, S⟩ =
    some ⟨some (26 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update (Function.update S (4 : Fin 27) rest)
        (6 : Fin 27) (b :: S (6 : Fin 27))⟩ := by
  have hupd : Function.update S (4 : Fin 27) (b :: rest) = S := by
    funext k
    by_cases hk : k = (4 : Fin 27) <;> simp [Function.update, hk, h4]
  rw [← hupd]
  rfl

/-- **repair exhaustion step, generalized.** WREV@4 = [] routes to DUP_A(27). -/
theorem wl_repair_none_gen (v : CCReg) (S : Fin 27 → List Bool)
    (h4 : S (4 : Fin 27) = []) :
    walkPhaseTM.step ⟨some (26 : Fin 168), v, S⟩ =
    some ⟨some (27 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update S (4 : Fin 27) []⟩ := by
  have hupd : Function.update S (4 : Fin 27) [] = S := by
    funext k
    by_cases hk : k = (4 : Fin 27) <;> simp [Function.update, hk, h4]
  rw [← hupd]
  rfl

/-- **DUP_A cons step, generalized.** From any stack with TMARK@5 = b :: rest, one step at label
    27 pops b (reg.1 := some b), pushes it onto SCR@9, self-loops (dup pass 1). -/
theorem wl_dup_a_some_gen (v : CCReg) (b : Bool) (rest : List Bool)
    (S : Fin 27 → List Bool) (h5 : S (5 : Fin 27) = b :: rest) :
    walkPhaseTM.step ⟨some (27 : Fin 168), v, S⟩ =
    some ⟨some (27 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update (Function.update S (5 : Fin 27) rest)
        (9 : Fin 27) (b :: S (9 : Fin 27))⟩ := by
  have hupd : Function.update S (5 : Fin 27) (b :: rest) = S := by
    funext k
    by_cases hk : k = (5 : Fin 27) <;> simp [Function.update, hk, h5]
  rw [← hupd]
  rfl

/-- **DUP_A exhaustion step, generalized.** TMARK@5 = [] routes to DUP_B(28). -/
theorem wl_dup_a_none_gen (v : CCReg) (S : Fin 27 → List Bool)
    (h5 : S (5 : Fin 27) = []) :
    walkPhaseTM.step ⟨some (27 : Fin 168), v, S⟩ =
    some ⟨some (28 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update S (5 : Fin 27) []⟩ := by
  have hupd : Function.update S (5 : Fin 27) [] = S := by
    funext k
    by_cases hk : k = (5 : Fin 27) <;> simp [Function.update, hk, h5]
  rw [← hupd]
  rfl

/-- **CP_A cons step, generalized.** From any stack with START@2 = b :: rest, one step at label
    29 pops b (reg.1 := some b), pushes it onto TMP@11, self-loops (preserving-copy pass 1 of the
    PSV derivation). -/
theorem wl_cp_a_some_gen (v : CCReg) (b : Bool) (rest : List Bool)
    (S : Fin 27 → List Bool) (h2 : S (2 : Fin 27) = b :: rest) :
    walkPhaseTM.step ⟨some (29 : Fin 168), v, S⟩ =
    some ⟨some (29 : Fin 168), (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update (Function.update S (2 : Fin 27) rest)
        (11 : Fin 27) (b :: S (11 : Fin 27))⟩ := by
  have hupd : Function.update S (2 : Fin 27) (b :: rest) = S := by
    funext k
    by_cases hk : k = (2 : Fin 27) <;> simp [Function.update, hk, h2]
  rw [← hupd]
  rfl

/-- **CP_A exhaustion step, generalized.** START@2 = [] routes to CP_B(30). -/
theorem wl_cp_a_none_gen (v : CCReg) (S : Fin 27 → List Bool)
    (h2 : S (2 : Fin 27) = []) :
    walkPhaseTM.step ⟨some (29 : Fin 168), v, S⟩ =
    some ⟨some (30 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update S (2 : Fin 27) []⟩ := by
  have hupd : Function.update S (2 : Fin 27) [] = S := by
    funext k
    by_cases hk : k = (2 : Fin 27) <;> simp [Function.update, hk, h2]
  rw [← hupd]
  rfl

-- ================= P1 drain inductions (8h template twins) =================

/-- **FLIP_c drain-to-3 iteration.** From any config at label 6 with R@10 = o, some orbit reaches
    QLOOP(3) — the cycle head. Induction on `o`: nil = one wl_flip_c_none_gen step; cons = one
    transfer step + IH. Fully general over stack content. -/
theorem wl_flip_c_reaches_3 : ∀ (o : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (6 : Fin 168) → cfg.stk (10 : Fin 27) = o →
      ∃ (k : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit k cfg = some c' ∧ c'.l = some (3 : Fin 168) := by
  intro o
  induction o with
  | nil =>
    intro cfg hL hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (6 : Fin 168) := by simpa using hL
    subst hl0
    have h10' : S (10 : Fin 27) = [] := hstk
    have hstep := wl_flip_c_none_gen v S h10'
    refine ⟨1, ⟨some (3 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update S (10 : Fin 27) []⟩, ?_, rfl⟩
    have hpeel : (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (6 : Fin 168), v, S⟩) =
      walkPhaseTM.step ⟨some (6 : Fin 168), v, S⟩ := rfl
    show (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (6 : Fin 168), v, S⟩) = _
    rw [hpeel, hstep]
  | cons b rest ih =>
    intro cfg hL hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (6 : Fin 168) := by simpa using hL
    subst hl0
    have h10' : S (10 : Fin 27) = b :: rest := hstk
    have hstep₀ := wl_flip_c_some_gen v b rest S h10'
    let cfg₁ : walkPhaseTM.Cfg := ⟨some (6 : Fin 168),
      (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update (Function.update S (10 : Fin 27) rest)
        (9 : Fin 27) (b :: S (9 : Fin 27))⟩
    have hc₁l : cfg₁.l = some (6 : Fin 168) := rfl
    have hc₁stk : cfg₁.stk (10 : Fin 27) = rest := rfl
    obtain ⟨k, c', horbit, hc'l⟩ := ih cfg₁ hc₁l hc₁stk
    have hcomp : wlOrbit (k + 1) ⟨some (6 : Fin 168), v, S⟩ = some c' := by
      have h2 : (flip bind walkPhaseTM.step)^[1]
          (some ⟨some (6 : Fin 168), v, S⟩) = some cfg₁ := hstep₀
      have h3 : (flip bind walkPhaseTM.step)^[k] (some cfg₁) = some c' := horbit
      have h4 : (flip bind walkPhaseTM.step)^[k]
          ((flip bind walkPhaseTM.step)^[1]
            (some ⟨some (6 : Fin 168), v, S⟩)) = some c' :=
        Eq.trans (congrArg _ h2) h3
      have h1 : (flip bind walkPhaseTM.step)^[k + 1]
          (some ⟨some (6 : Fin 168), v, S⟩) =
        (flip bind walkPhaseTM.step)^[k]
          ((flip bind walkPhaseTM.step)^[1]
            (some ⟨some (6 : Fin 168), v, S⟩)) := by
        rw [Function.iterate_add, Function.comp_apply]
      exact Eq.trans h1 h4
    refine ⟨k + 1, c', hcomp, hc'l⟩

/-- **FLIP_1 drain-to-11 iteration.** From any config at label 10 with R@10 = o, some orbit
    reaches PARK_PF_A(11). -/
theorem wl_flip_1_reaches_11 : ∀ (o : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (10 : Fin 168) → cfg.stk (10 : Fin 27) = o →
      ∃ (k : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit k cfg = some c' ∧ c'.l = some (11 : Fin 168) := by
  intro o
  induction o with
  | nil =>
    intro cfg hL hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (10 : Fin 168) := by simpa using hL
    subst hl0
    have h10' : S (10 : Fin 27) = [] := hstk
    have hstep := wl_flip_1_none_gen v S h10'
    refine ⟨1, ⟨some (11 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update S (10 : Fin 27) []⟩, ?_, rfl⟩
    have hpeel : (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (10 : Fin 168), v, S⟩) =
      walkPhaseTM.step ⟨some (10 : Fin 168), v, S⟩ := rfl
    show (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (10 : Fin 168), v, S⟩) = _
    rw [hpeel, hstep]
  | cons b rest ih =>
    intro cfg hL hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (10 : Fin 168) := by simpa using hL
    subst hl0
    have h10' : S (10 : Fin 27) = b :: rest := hstk
    have hstep₀ := wl_flip_1_some_gen v b rest S h10'
    let cfg₁ : walkPhaseTM.Cfg := ⟨some (10 : Fin 168),
      (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update (Function.update S (10 : Fin 27) rest)
        (9 : Fin 27) (b :: S (9 : Fin 27))⟩
    have hc₁l : cfg₁.l = some (10 : Fin 168) := rfl
    have hc₁stk : cfg₁.stk (10 : Fin 27) = rest := rfl
    obtain ⟨k, c', horbit, hc'l⟩ := ih cfg₁ hc₁l hc₁stk
    have hcomp : wlOrbit (k + 1) ⟨some (10 : Fin 168), v, S⟩ = some c' := by
      have h2 : (flip bind walkPhaseTM.step)^[1]
          (some ⟨some (10 : Fin 168), v, S⟩) = some cfg₁ := hstep₀
      have h3 : (flip bind walkPhaseTM.step)^[k] (some cfg₁) = some c' := horbit
      have h4 : (flip bind walkPhaseTM.step)^[k]
          ((flip bind walkPhaseTM.step)^[1]
            (some ⟨some (10 : Fin 168), v, S⟩)) = some c' :=
        Eq.trans (congrArg _ h2) h3
      have h1 : (flip bind walkPhaseTM.step)^[k + 1]
          (some ⟨some (10 : Fin 168), v, S⟩) =
        (flip bind walkPhaseTM.step)^[k]
          ((flip bind walkPhaseTM.step)^[1]
            (some ⟨some (10 : Fin 168), v, S⟩)) := by
        rw [Function.iterate_add, Function.comp_apply]
      exact Eq.trans h1 h4
    refine ⟨k + 1, c', hcomp, hc'l⟩

/-- **FLIP_2 drain-to-17 iteration.** From any config at label 16 with R@10 = o, some orbit
    reaches PARK_PT_A(17). -/
theorem wl_flip_2_reaches_17 : ∀ (o : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (16 : Fin 168) → cfg.stk (10 : Fin 27) = o →
      ∃ (k : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit k cfg = some c' ∧ c'.l = some (17 : Fin 168) := by
  intro o
  induction o with
  | nil =>
    intro cfg hL hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (16 : Fin 168) := by simpa using hL
    subst hl0
    have h10' : S (10 : Fin 27) = [] := hstk
    have hstep := wl_flip_2_none_gen v S h10'
    refine ⟨1, ⟨some (17 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update S (10 : Fin 27) []⟩, ?_, rfl⟩
    have hpeel : (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (16 : Fin 168), v, S⟩) =
      walkPhaseTM.step ⟨some (16 : Fin 168), v, S⟩ := rfl
    show (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (16 : Fin 168), v, S⟩) = _
    rw [hpeel, hstep]
  | cons b rest ih =>
    intro cfg hL hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (16 : Fin 168) := by simpa using hL
    subst hl0
    have h10' : S (10 : Fin 27) = b :: rest := hstk
    have hstep₀ := wl_flip_2_some_gen v b rest S h10'
    let cfg₁ : walkPhaseTM.Cfg := ⟨some (16 : Fin 168),
      (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update (Function.update S (10 : Fin 27) rest)
        (9 : Fin 27) (b :: S (9 : Fin 27))⟩
    have hc₁l : cfg₁.l = some (16 : Fin 168) := rfl
    have hc₁stk : cfg₁.stk (10 : Fin 27) = rest := rfl
    obtain ⟨k, c', horbit, hc'l⟩ := ih cfg₁ hc₁l hc₁stk
    have hcomp : wlOrbit (k + 1) ⟨some (16 : Fin 168), v, S⟩ = some c' := by
      have h2 : (flip bind walkPhaseTM.step)^[1]
          (some ⟨some (16 : Fin 168), v, S⟩) = some cfg₁ := hstep₀
      have h3 : (flip bind walkPhaseTM.step)^[k] (some cfg₁) = some c' := horbit
      have h4 : (flip bind walkPhaseTM.step)^[k]
          ((flip bind walkPhaseTM.step)^[1]
            (some ⟨some (16 : Fin 168), v, S⟩)) = some c' :=
        Eq.trans (congrArg _ h2) h3
      have h1 : (flip bind walkPhaseTM.step)^[k + 1]
          (some ⟨some (16 : Fin 168), v, S⟩) =
        (flip bind walkPhaseTM.step)^[k]
          ((flip bind walkPhaseTM.step)^[1]
            (some ⟨some (16 : Fin 168), v, S⟩)) := by
        rw [Function.iterate_add, Function.comp_apply]
      exact Eq.trans h1 h4
    refine ⟨k + 1, c', hcomp, hc'l⟩

/-- **FLIP_3 drain-to-23 iteration.** From any config at label 22 with R@10 = o, some orbit
    reaches PARK_STR_A(23). -/
theorem wl_flip_3_reaches_23 : ∀ (o : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (22 : Fin 168) → cfg.stk (10 : Fin 27) = o →
      ∃ (k : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit k cfg = some c' ∧ c'.l = some (23 : Fin 168) := by
  intro o
  induction o with
  | nil =>
    intro cfg hL hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (22 : Fin 168) := by simpa using hL
    subst hl0
    have h10' : S (10 : Fin 27) = [] := hstk
    have hstep := wl_flip_3_none_gen v S h10'
    refine ⟨1, ⟨some (23 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update S (10 : Fin 27) []⟩, ?_, rfl⟩
    have hpeel : (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (22 : Fin 168), v, S⟩) =
      walkPhaseTM.step ⟨some (22 : Fin 168), v, S⟩ := rfl
    show (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (22 : Fin 168), v, S⟩) = _
    rw [hpeel, hstep]
  | cons b rest ih =>
    intro cfg hL hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (22 : Fin 168) := by simpa using hL
    subst hl0
    have h10' : S (10 : Fin 27) = b :: rest := hstk
    have hstep₀ := wl_flip_3_some_gen v b rest S h10'
    let cfg₁ : walkPhaseTM.Cfg := ⟨some (22 : Fin 168),
      (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update (Function.update S (10 : Fin 27) rest)
        (9 : Fin 27) (b :: S (9 : Fin 27))⟩
    have hc₁l : cfg₁.l = some (22 : Fin 168) := rfl
    have hc₁stk : cfg₁.stk (10 : Fin 27) = rest := rfl
    obtain ⟨k, c', horbit, hc'l⟩ := ih cfg₁ hc₁l hc₁stk
    have hcomp : wlOrbit (k + 1) ⟨some (22 : Fin 168), v, S⟩ = some c' := by
      have h2 : (flip bind walkPhaseTM.step)^[1]
          (some ⟨some (22 : Fin 168), v, S⟩) = some cfg₁ := hstep₀
      have h3 : (flip bind walkPhaseTM.step)^[k] (some cfg₁) = some c' := horbit
      have h4 : (flip bind walkPhaseTM.step)^[k]
          ((flip bind walkPhaseTM.step)^[1]
            (some ⟨some (22 : Fin 168), v, S⟩)) = some c' :=
        Eq.trans (congrArg _ h2) h3
      have h1 : (flip bind walkPhaseTM.step)^[k + 1]
          (some ⟨some (22 : Fin 168), v, S⟩) =
        (flip bind walkPhaseTM.step)^[k]
          ((flip bind walkPhaseTM.step)^[1]
            (some ⟨some (22 : Fin 168), v, S⟩)) := by
        rw [Function.iterate_add, Function.comp_apply]
      exact Eq.trans h1 h4
    refine ⟨k + 1, c', hcomp, hc'l⟩

/-- **FLIP_psv drain-to-32 iteration.** From any config at label 35 with R@10 = o, some orbit
    reaches LOOP(32) — the PSV cycle head. -/
theorem wl_flip_psv_reaches_32 : ∀ (o : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (35 : Fin 168) → cfg.stk (10 : Fin 27) = o →
      ∃ (k : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit k cfg = some c' ∧ c'.l = some (32 : Fin 168) := by
  intro o
  induction o with
  | nil =>
    intro cfg hL hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (35 : Fin 168) := by simpa using hL
    subst hl0
    have h10' : S (10 : Fin 27) = [] := hstk
    have hstep := wl_flip_psv_none_gen v S h10'
    refine ⟨1, ⟨some (32 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update S (10 : Fin 27) []⟩, ?_, rfl⟩
    have hpeel : (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (35 : Fin 168), v, S⟩) =
      walkPhaseTM.step ⟨some (35 : Fin 168), v, S⟩ := rfl
    show (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (35 : Fin 168), v, S⟩) = _
    rw [hpeel, hstep]
  | cons b rest ih =>
    intro cfg hL hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (35 : Fin 168) := by simpa using hL
    subst hl0
    have h10' : S (10 : Fin 27) = b :: rest := hstk
    have hstep₀ := wl_flip_psv_some_gen v b rest S h10'
    let cfg₁ : walkPhaseTM.Cfg := ⟨some (35 : Fin 168),
      (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update (Function.update S (10 : Fin 27) rest)
        (15 : Fin 27) (b :: S (15 : Fin 27))⟩
    have hc₁l : cfg₁.l = some (35 : Fin 168) := rfl
    have hc₁stk : cfg₁.stk (10 : Fin 27) = rest := rfl
    obtain ⟨k, c', horbit, hc'l⟩ := ih cfg₁ hc₁l hc₁stk
    have hcomp : wlOrbit (k + 1) ⟨some (35 : Fin 168), v, S⟩ = some c' := by
      have h2 : (flip bind walkPhaseTM.step)^[1]
          (some ⟨some (35 : Fin 168), v, S⟩) = some cfg₁ := hstep₀
      have h3 : (flip bind walkPhaseTM.step)^[k] (some cfg₁) = some c' := horbit
      have h4 : (flip bind walkPhaseTM.step)^[k]
          ((flip bind walkPhaseTM.step)^[1]
            (some ⟨some (35 : Fin 168), v, S⟩)) = some c' :=
        Eq.trans (congrArg _ h2) h3
      have h1 : (flip bind walkPhaseTM.step)^[k + 1]
          (some ⟨some (35 : Fin 168), v, S⟩) =
        (flip bind walkPhaseTM.step)^[k]
          ((flip bind walkPhaseTM.step)^[1]
            (some ⟨some (35 : Fin 168), v, S⟩)) := by
        rw [Function.iterate_add, Function.comp_apply]
      exact Eq.trans h1 h4
    refine ⟨k + 1, c', hcomp, hc'l⟩

/-- **PARK_PF_A drain-to-12 iteration.** From any config at label 11 with ACC@9 = o, some orbit
    reaches PARK_PF_B(12). -/
theorem wl_park_pf_a_reaches_12 : ∀ (o : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (11 : Fin 168) → cfg.stk (9 : Fin 27) = o →
      ∃ (k : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit k cfg = some c' ∧ c'.l = some (12 : Fin 168) := by
  intro o
  induction o with
  | nil =>
    intro cfg hL hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (11 : Fin 168) := by simpa using hL
    subst hl0
    have h9' : S (9 : Fin 27) = [] := hstk
    have hstep := wl_park_pf_a_none_gen v S h9'
    refine ⟨1, ⟨some (12 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update S (9 : Fin 27) []⟩, ?_, rfl⟩
    have hpeel : (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (11 : Fin 168), v, S⟩) =
      walkPhaseTM.step ⟨some (11 : Fin 168), v, S⟩ := rfl
    show (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (11 : Fin 168), v, S⟩) = _
    rw [hpeel, hstep]
  | cons b rest ih =>
    intro cfg hL hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (11 : Fin 168) := by simpa using hL
    subst hl0
    have h9' : S (9 : Fin 27) = b :: rest := hstk
    have hstep₀ := wl_park_pf_a_some_gen v b rest S h9'
    let cfg₁ : walkPhaseTM.Cfg := ⟨some (11 : Fin 168),
      (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update (Function.update S (9 : Fin 27) rest)
        (10 : Fin 27) (b :: S (10 : Fin 27))⟩
    have hc₁l : cfg₁.l = some (11 : Fin 168) := rfl
    have hc₁stk : cfg₁.stk (9 : Fin 27) = rest := rfl
    obtain ⟨k, c', horbit, hc'l⟩ := ih cfg₁ hc₁l hc₁stk
    have hcomp : wlOrbit (k + 1) ⟨some (11 : Fin 168), v, S⟩ = some c' := by
      have h2 : (flip bind walkPhaseTM.step)^[1]
          (some ⟨some (11 : Fin 168), v, S⟩) = some cfg₁ := hstep₀
      have h3 : (flip bind walkPhaseTM.step)^[k] (some cfg₁) = some c' := horbit
      have h4 : (flip bind walkPhaseTM.step)^[k]
          ((flip bind walkPhaseTM.step)^[1]
            (some ⟨some (11 : Fin 168), v, S⟩)) = some c' :=
        Eq.trans (congrArg _ h2) h3
      have h1 : (flip bind walkPhaseTM.step)^[k + 1]
          (some ⟨some (11 : Fin 168), v, S⟩) =
        (flip bind walkPhaseTM.step)^[k]
          ((flip bind walkPhaseTM.step)^[1]
            (some ⟨some (11 : Fin 168), v, S⟩)) := by
        rw [Function.iterate_add, Function.comp_apply]
      exact Eq.trans h1 h4
    refine ⟨k + 1, c', hcomp, hc'l⟩

/-- **PARK_PT_A drain-to-18 iteration.** From any config at label 17 with ACC@9 = o, some orbit
    reaches PARK_PT_B(18). -/
theorem wl_park_pt_a_reaches_18 : ∀ (o : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (17 : Fin 168) → cfg.stk (9 : Fin 27) = o →
      ∃ (k : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit k cfg = some c' ∧ c'.l = some (18 : Fin 168) := by
  intro o
  induction o with
  | nil =>
    intro cfg hL hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (17 : Fin 168) := by simpa using hL
    subst hl0
    have h9' : S (9 : Fin 27) = [] := hstk
    have hstep := wl_park_pt_a_none_gen v S h9'
    refine ⟨1, ⟨some (18 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update S (9 : Fin 27) []⟩, ?_, rfl⟩
    have hpeel : (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (17 : Fin 168), v, S⟩) =
      walkPhaseTM.step ⟨some (17 : Fin 168), v, S⟩ := rfl
    show (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (17 : Fin 168), v, S⟩) = _
    rw [hpeel, hstep]
  | cons b rest ih =>
    intro cfg hL hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (17 : Fin 168) := by simpa using hL
    subst hl0
    have h9' : S (9 : Fin 27) = b :: rest := hstk
    have hstep₀ := wl_park_pt_a_some_gen v b rest S h9'
    let cfg₁ : walkPhaseTM.Cfg := ⟨some (17 : Fin 168),
      (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update (Function.update S (9 : Fin 27) rest)
        (10 : Fin 27) (b :: S (10 : Fin 27))⟩
    have hc₁l : cfg₁.l = some (17 : Fin 168) := rfl
    have hc₁stk : cfg₁.stk (9 : Fin 27) = rest := rfl
    obtain ⟨k, c', horbit, hc'l⟩ := ih cfg₁ hc₁l hc₁stk
    have hcomp : wlOrbit (k + 1) ⟨some (17 : Fin 168), v, S⟩ = some c' := by
      have h2 : (flip bind walkPhaseTM.step)^[1]
          (some ⟨some (17 : Fin 168), v, S⟩) = some cfg₁ := hstep₀
      have h3 : (flip bind walkPhaseTM.step)^[k] (some cfg₁) = some c' := horbit
      have h4 : (flip bind walkPhaseTM.step)^[k]
          ((flip bind walkPhaseTM.step)^[1]
            (some ⟨some (17 : Fin 168), v, S⟩)) = some c' :=
        Eq.trans (congrArg _ h2) h3
      have h1 : (flip bind walkPhaseTM.step)^[k + 1]
          (some ⟨some (17 : Fin 168), v, S⟩) =
        (flip bind walkPhaseTM.step)^[k]
          ((flip bind walkPhaseTM.step)^[1]
            (some ⟨some (17 : Fin 168), v, S⟩)) := by
        rw [Function.iterate_add, Function.comp_apply]
      exact Eq.trans h1 h4
    refine ⟨k + 1, c', hcomp, hc'l⟩

/-- **PARK_STR_A drain-to-24 iteration.** From any config at label 23 with ACC@9 = o, some orbit
    reaches PARK_STR_B(24). -/
theorem wl_park_str_a_reaches_24 : ∀ (o : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (23 : Fin 168) → cfg.stk (9 : Fin 27) = o →
      ∃ (k : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit k cfg = some c' ∧ c'.l = some (24 : Fin 168) := by
  intro o
  induction o with
  | nil =>
    intro cfg hL hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (23 : Fin 168) := by simpa using hL
    subst hl0
    have h9' : S (9 : Fin 27) = [] := hstk
    have hstep := wl_park_str_a_none_gen v S h9'
    refine ⟨1, ⟨some (24 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update S (9 : Fin 27) []⟩, ?_, rfl⟩
    have hpeel : (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (23 : Fin 168), v, S⟩) =
      walkPhaseTM.step ⟨some (23 : Fin 168), v, S⟩ := rfl
    show (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (23 : Fin 168), v, S⟩) = _
    rw [hpeel, hstep]
  | cons b rest ih =>
    intro cfg hL hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (23 : Fin 168) := by simpa using hL
    subst hl0
    have h9' : S (9 : Fin 27) = b :: rest := hstk
    have hstep₀ := wl_park_str_a_some_gen v b rest S h9'
    let cfg₁ : walkPhaseTM.Cfg := ⟨some (23 : Fin 168),
      (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update (Function.update S (9 : Fin 27) rest)
        (10 : Fin 27) (b :: S (10 : Fin 27))⟩
    have hc₁l : cfg₁.l = some (23 : Fin 168) := rfl
    have hc₁stk : cfg₁.stk (9 : Fin 27) = rest := rfl
    obtain ⟨k, c', horbit, hc'l⟩ := ih cfg₁ hc₁l hc₁stk
    have hcomp : wlOrbit (k + 1) ⟨some (23 : Fin 168), v, S⟩ = some c' := by
      have h2 : (flip bind walkPhaseTM.step)^[1]
          (some ⟨some (23 : Fin 168), v, S⟩) = some cfg₁ := hstep₀
      have h3 : (flip bind walkPhaseTM.step)^[k] (some cfg₁) = some c' := horbit
      have h4 : (flip bind walkPhaseTM.step)^[k]
          ((flip bind walkPhaseTM.step)^[1]
            (some ⟨some (23 : Fin 168), v, S⟩)) = some c' :=
        Eq.trans (congrArg _ h2) h3
      have h1 : (flip bind walkPhaseTM.step)^[k + 1]
          (some ⟨some (23 : Fin 168), v, S⟩) =
        (flip bind walkPhaseTM.step)^[k]
          ((flip bind walkPhaseTM.step)^[1]
            (some ⟨some (23 : Fin 168), v, S⟩)) := by
        rw [Function.iterate_add, Function.comp_apply]
      exact Eq.trans h1 h4
    refine ⟨k + 1, c', hcomp, hc'l⟩

/-- **ACC_DRAIN drain-to-26 iteration (discard shape).** From any config at label 25 with
    residue@9 = o, some orbit reaches repair(26). The cons case discards one element per step
    (NO push — wl_acc_drain_some_gen); nil exits. -/
theorem wl_acc_drain_reaches_26 : ∀ (o : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (25 : Fin 168) → cfg.stk (9 : Fin 27) = o →
      ∃ (k : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit k cfg = some c' ∧ c'.l = some (26 : Fin 168) := by
  intro o
  induction o with
  | nil =>
    intro cfg hL hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (25 : Fin 168) := by simpa using hL
    subst hl0
    have h9' : S (9 : Fin 27) = [] := hstk
    have hstep := wl_acc_drain_none_gen v S h9'
    refine ⟨1, ⟨some (26 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update S (9 : Fin 27) []⟩, ?_, rfl⟩
    have hpeel : (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (25 : Fin 168), v, S⟩) =
      walkPhaseTM.step ⟨some (25 : Fin 168), v, S⟩ := rfl
    show (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (25 : Fin 168), v, S⟩) = _
    rw [hpeel, hstep]
  | cons b rest ih =>
    intro cfg hL hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (25 : Fin 168) := by simpa using hL
    subst hl0
    have h9' : S (9 : Fin 27) = b :: rest := hstk
    have hstep₀ := wl_acc_drain_some_gen v b rest S h9'
    let cfg₁ : walkPhaseTM.Cfg := ⟨some (25 : Fin 168),
      (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update S (9 : Fin 27) rest⟩
    have hc₁l : cfg₁.l = some (25 : Fin 168) := rfl
    have hc₁stk : cfg₁.stk (9 : Fin 27) = rest := rfl
    obtain ⟨k, c', horbit, hc'l⟩ := ih cfg₁ hc₁l hc₁stk
    have hcomp : wlOrbit (k + 1) ⟨some (25 : Fin 168), v, S⟩ = some c' := by
      have h2 : (flip bind walkPhaseTM.step)^[1]
          (some ⟨some (25 : Fin 168), v, S⟩) = some cfg₁ := hstep₀
      have h3 : (flip bind walkPhaseTM.step)^[k] (some cfg₁) = some c' := horbit
      have h4 : (flip bind walkPhaseTM.step)^[k]
          ((flip bind walkPhaseTM.step)^[1]
            (some ⟨some (25 : Fin 168), v, S⟩)) = some c' :=
        Eq.trans (congrArg _ h2) h3
      have h1 : (flip bind walkPhaseTM.step)^[k + 1]
          (some ⟨some (25 : Fin 168), v, S⟩) =
        (flip bind walkPhaseTM.step)^[k]
          ((flip bind walkPhaseTM.step)^[1]
            (some ⟨some (25 : Fin 168), v, S⟩)) := by
        rw [Function.iterate_add, Function.comp_apply]
      exact Eq.trans h1 h4
    refine ⟨k + 1, c', hcomp, hc'l⟩

/-- **repair drain-to-27 iteration.** From any config at label 26 with WREV@4 = o, some orbit
    reaches DUP_A(27). -/
theorem wl_repair_reaches_27 : ∀ (o : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (26 : Fin 168) → cfg.stk (4 : Fin 27) = o →
      ∃ (k : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit k cfg = some c' ∧ c'.l = some (27 : Fin 168) := by
  intro o
  induction o with
  | nil =>
    intro cfg hL hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (26 : Fin 168) := by simpa using hL
    subst hl0
    have h4' : S (4 : Fin 27) = [] := hstk
    have hstep := wl_repair_none_gen v S h4'
    refine ⟨1, ⟨some (27 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update S (4 : Fin 27) []⟩, ?_, rfl⟩
    have hpeel : (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (26 : Fin 168), v, S⟩) =
      walkPhaseTM.step ⟨some (26 : Fin 168), v, S⟩ := rfl
    show (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (26 : Fin 168), v, S⟩) = _
    rw [hpeel, hstep]
  | cons b rest ih =>
    intro cfg hL hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (26 : Fin 168) := by simpa using hL
    subst hl0
    have h4' : S (4 : Fin 27) = b :: rest := hstk
    have hstep₀ := wl_repair_some_gen v b rest S h4'
    let cfg₁ : walkPhaseTM.Cfg := ⟨some (26 : Fin 168),
      (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update (Function.update S (4 : Fin 27) rest)
        (6 : Fin 27) (b :: S (6 : Fin 27))⟩
    have hc₁l : cfg₁.l = some (26 : Fin 168) := rfl
    have hc₁stk : cfg₁.stk (4 : Fin 27) = rest := rfl
    obtain ⟨k, c', horbit, hc'l⟩ := ih cfg₁ hc₁l hc₁stk
    have hcomp : wlOrbit (k + 1) ⟨some (26 : Fin 168), v, S⟩ = some c' := by
      have h2 : (flip bind walkPhaseTM.step)^[1]
          (some ⟨some (26 : Fin 168), v, S⟩) = some cfg₁ := hstep₀
      have h3 : (flip bind walkPhaseTM.step)^[k] (some cfg₁) = some c' := horbit
      have h4 : (flip bind walkPhaseTM.step)^[k]
          ((flip bind walkPhaseTM.step)^[1]
            (some ⟨some (26 : Fin 168), v, S⟩)) = some c' :=
        Eq.trans (congrArg _ h2) h3
      have h1 : (flip bind walkPhaseTM.step)^[k + 1]
          (some ⟨some (26 : Fin 168), v, S⟩) =
        (flip bind walkPhaseTM.step)^[k]
          ((flip bind walkPhaseTM.step)^[1]
            (some ⟨some (26 : Fin 168), v, S⟩)) := by
        rw [Function.iterate_add, Function.comp_apply]
      exact Eq.trans h1 h4
    refine ⟨k + 1, c', hcomp, hc'l⟩

/-- **DUP_A drain-to-28 iteration.** From any config at label 27 with TMARK@5 = o, some orbit
    reaches DUP_B(28). -/
theorem wl_dup_a_reaches_28 : ∀ (o : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (27 : Fin 168) → cfg.stk (5 : Fin 27) = o →
      ∃ (k : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit k cfg = some c' ∧ c'.l = some (28 : Fin 168) := by
  intro o
  induction o with
  | nil =>
    intro cfg hL hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (27 : Fin 168) := by simpa using hL
    subst hl0
    have h5' : S (5 : Fin 27) = [] := hstk
    have hstep := wl_dup_a_none_gen v S h5'
    refine ⟨1, ⟨some (28 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update S (5 : Fin 27) []⟩, ?_, rfl⟩
    have hpeel : (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (27 : Fin 168), v, S⟩) =
      walkPhaseTM.step ⟨some (27 : Fin 168), v, S⟩ := rfl
    show (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (27 : Fin 168), v, S⟩) = _
    rw [hpeel, hstep]
  | cons b rest ih =>
    intro cfg hL hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (27 : Fin 168) := by simpa using hL
    subst hl0
    have h5' : S (5 : Fin 27) = b :: rest := hstk
    have hstep₀ := wl_dup_a_some_gen v b rest S h5'
    let cfg₁ : walkPhaseTM.Cfg := ⟨some (27 : Fin 168),
      (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update (Function.update S (5 : Fin 27) rest)
        (9 : Fin 27) (b :: S (9 : Fin 27))⟩
    have hc₁l : cfg₁.l = some (27 : Fin 168) := rfl
    have hc₁stk : cfg₁.stk (5 : Fin 27) = rest := rfl
    obtain ⟨k, c', horbit, hc'l⟩ := ih cfg₁ hc₁l hc₁stk
    have hcomp : wlOrbit (k + 1) ⟨some (27 : Fin 168), v, S⟩ = some c' := by
      have h2 : (flip bind walkPhaseTM.step)^[1]
          (some ⟨some (27 : Fin 168), v, S⟩) = some cfg₁ := hstep₀
      have h3 : (flip bind walkPhaseTM.step)^[k] (some cfg₁) = some c' := horbit
      have h4 : (flip bind walkPhaseTM.step)^[k]
          ((flip bind walkPhaseTM.step)^[1]
            (some ⟨some (27 : Fin 168), v, S⟩)) = some c' :=
        Eq.trans (congrArg _ h2) h3
      have h1 : (flip bind walkPhaseTM.step)^[k + 1]
          (some ⟨some (27 : Fin 168), v, S⟩) =
        (flip bind walkPhaseTM.step)^[k]
          ((flip bind walkPhaseTM.step)^[1]
            (some ⟨some (27 : Fin 168), v, S⟩)) := by
        rw [Function.iterate_add, Function.comp_apply]
      exact Eq.trans h1 h4
    refine ⟨k + 1, c', hcomp, hc'l⟩

/-- **CP_A drain-to-30 iteration.** From any config at label 29 with START@2 = o, some orbit
    reaches CP_B(30). -/
theorem wl_cp_a_reaches_30 : ∀ (o : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (29 : Fin 168) → cfg.stk (2 : Fin 27) = o →
      ∃ (k : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit k cfg = some c' ∧ c'.l = some (30 : Fin 168) := by
  intro o
  induction o with
  | nil =>
    intro cfg hL hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (29 : Fin 168) := by simpa using hL
    subst hl0
    have h2' : S (2 : Fin 27) = [] := hstk
    have hstep := wl_cp_a_none_gen v S h2'
    refine ⟨1, ⟨some (30 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update S (2 : Fin 27) []⟩, ?_, rfl⟩
    have hpeel : (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (29 : Fin 168), v, S⟩) =
      walkPhaseTM.step ⟨some (29 : Fin 168), v, S⟩ := rfl
    show (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (29 : Fin 168), v, S⟩) = _
    rw [hpeel, hstep]
  | cons b rest ih =>
    intro cfg hL hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (29 : Fin 168) := by simpa using hL
    subst hl0
    have h2' : S (2 : Fin 27) = b :: rest := hstk
    have hstep₀ := wl_cp_a_some_gen v b rest S h2'
    let cfg₁ : walkPhaseTM.Cfg := ⟨some (29 : Fin 168),
      (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update (Function.update S (2 : Fin 27) rest)
        (11 : Fin 27) (b :: S (11 : Fin 27))⟩
    have hc₁l : cfg₁.l = some (29 : Fin 168) := rfl
    have hc₁stk : cfg₁.stk (2 : Fin 27) = rest := rfl
    obtain ⟨k, c', horbit, hc'l⟩ := ih cfg₁ hc₁l hc₁stk
    have hcomp : wlOrbit (k + 1) ⟨some (29 : Fin 168), v, S⟩ = some c' := by
      have h2 : (flip bind walkPhaseTM.step)^[1]
          (some ⟨some (29 : Fin 168), v, S⟩) = some cfg₁ := hstep₀
      have h3 : (flip bind walkPhaseTM.step)^[k] (some cfg₁) = some c' := horbit
      have h4 : (flip bind walkPhaseTM.step)^[k]
          ((flip bind walkPhaseTM.step)^[1]
            (some ⟨some (29 : Fin 168), v, S⟩)) = some c' :=
        Eq.trans (congrArg _ h2) h3
      have h1 : (flip bind walkPhaseTM.step)^[k + 1]
          (some ⟨some (29 : Fin 168), v, S⟩) =
        (flip bind walkPhaseTM.step)^[k]
          ((flip bind walkPhaseTM.step)^[1]
            (some ⟨some (29 : Fin 168), v, S⟩)) := by
        rw [Function.iterate_add, Function.comp_apply]
      exact Eq.trans h1 h4
    refine ⟨k + 1, c', hcomp, hc'l⟩

#print axioms wl_flip_c_some_gen
#print axioms wl_flip_c_none_gen
#print axioms wl_flip_1_some_gen
#print axioms wl_flip_1_none_gen
#print axioms wl_flip_2_some_gen
#print axioms wl_flip_2_none_gen
#print axioms wl_flip_3_some_gen
#print axioms wl_flip_3_none_gen
#print axioms wl_flip_psv_some_gen
#print axioms wl_flip_psv_none_gen
#print axioms wl_park_pf_a_some_gen
#print axioms wl_park_pf_a_none_gen
#print axioms wl_park_pt_a_some_gen
#print axioms wl_park_pt_a_none_gen
#print axioms wl_park_str_a_some_gen
#print axioms wl_park_str_a_none_gen
#print axioms wl_acc_drain_some_gen
#print axioms wl_acc_drain_none_gen
#print axioms wl_repair_some_gen
#print axioms wl_repair_none_gen
#print axioms wl_dup_a_some_gen
#print axioms wl_dup_a_none_gen
#print axioms wl_cp_a_some_gen
#print axioms wl_cp_a_none_gen
#print axioms wl_flip_c_reaches_3
#print axioms wl_flip_1_reaches_11
#print axioms wl_flip_2_reaches_17
#print axioms wl_flip_3_reaches_23
#print axioms wl_flip_psv_reaches_32
#print axioms wl_park_pf_a_reaches_12
#print axioms wl_park_pt_a_reaches_18
#print axioms wl_park_str_a_reaches_24
#print axioms wl_acc_drain_reaches_26
#print axioms wl_repair_reaches_27
#print axioms wl_dup_a_reaches_28
#print axioms wl_cp_a_reaches_30

-- ================= B.2 inc 8k — conversion battery leg 3: P3 adder passes + P4 LOOP step =================
-- Third leg of the conversion battery (spec "Conversion battery scope"). P3 = the five two-source
-- adder-pass labels ADV_c(4)/ADV_1(8)/ADV_2(14)/ADV_3(20) — δ-verbatim identical except self-loop
-- and exit targets — and ADV_psv(33) (slots swapped: a from @15, b from @9; dead `none, none`
-- match arms unreachable behind the both-none branch). Each label: FOUR case facts (cons-cons /
-- cons-nil / nil-cons / both-nil) + ONE pair induction (outer over o_a generalizing o_b; nil-a =
-- inner single-source drain of o_b). Two-slot step facts use a combined no-op rewrite
-- (`update (update S s1 x1) s2 x2 = S` by nested funext+by_cases following the dite structure);
-- faSum/faCarry stay symbolic (WalkPhase.lean:33 — δ match arms select syntactically on concrete
-- heads, no arithmetic reduction needed). P4 = LOOP(32): pop fuel@8 → push true@9 + carry reset →
-- 33; exhaustion → MAT dispatch(36). All existence-only per AC-5d. The 8l cycle compositions now
-- have every piece: QLOOP = wl_step3_cons + wl_adv_c_reaches_5 + wl_step5_* + wl_flip_c_reaches_3;
-- PSV LOOP = wl_step32_cons + wl_adv_psv_reaches_34 + wl_step34_* + wl_flip_psv_reaches_32.
-- ================= ADV_c(4): case facts =================

/-- **ADV_c cons-cons step, generalized.** From any stacks with ACC@9 = a :: ra and INC@11 =
    b :: rb, one step at label 4 pops both (reg.1 := some a, reg.2.1 := some b), pushes the
    full-adder sum `faSum a b c4` onto R@10, loads the carry `faCarry a b c4` into c4, self-loops. -/
theorem wl_adv_c_cons_cons_gen (v : CCReg) (a b : Bool) (ra rb : List Bool)
    (S : Fin 27 → List Bool) (h9 : S (9 : Fin 27) = a :: ra)
    (h11 : S (11 : Fin 27) = b :: rb) :
    walkPhaseTM.step ⟨some (4 : Fin 168), v, S⟩ =
    some ⟨some (4 : Fin 168),
      (some a, some b, v.2.2.1, faCarry a b v.2.2.2.1, v.2.2.2.2),
      Function.update
        (Function.update (Function.update S (9 : Fin 27) ra)
          (11 : Fin 27) rb)
        (10 : Fin 27) (faSum a b v.2.2.2.1 :: S (10 : Fin 27))⟩ := by
  have hW : Function.update (Function.update S (9 : Fin 27) (a :: ra))
      (11 : Fin 27) (b :: rb) = S := by
    funext k
    by_cases hk11 : k = (11 : Fin 27)
    · simp [Function.update, hk11, h11]
    · by_cases hk9 : k = (9 : Fin 27)
      · simp [Function.update, hk9, h9]
      · simp [Function.update, hk9, hk11]
  rw [← hW]
  rfl

/-- **ADV_c cons-nil step, generalized.** INC@11 = [] while ACC@9 = a :: ra: the sum arm is
    `faSum a false c4`, the carry arm `faCarry a false c4`; self-loop. -/
theorem wl_adv_c_cons_nil_gen (v : CCReg) (a : Bool) (ra : List Bool)
    (S : Fin 27 → List Bool) (h9 : S (9 : Fin 27) = a :: ra)
    (h11 : S (11 : Fin 27) = []) :
    walkPhaseTM.step ⟨some (4 : Fin 168), v, S⟩ =
    some ⟨some (4 : Fin 168),
      (some a, none, v.2.2.1, faCarry a false v.2.2.2.1, v.2.2.2.2),
      Function.update
        (Function.update (Function.update S (9 : Fin 27) ra)
          (11 : Fin 27) [])
        (10 : Fin 27) (faSum a false v.2.2.2.1 :: S (10 : Fin 27))⟩ := by
  have hW : Function.update (Function.update S (9 : Fin 27) (a :: ra))
      (11 : Fin 27) [] = S := by
    funext k
    by_cases hk11 : k = (11 : Fin 27)
    · simp [Function.update, hk11, h11]
    · by_cases hk9 : k = (9 : Fin 27)
      · simp [Function.update, hk9, h9]
      · simp [Function.update, hk9, hk11]
  rw [← hW]
  rfl

/-- **ADV_c nil-cons step, generalized.** ACC@9 = [] while INC@11 = b :: rb: sum arm
    `faSum false b c4`, carry arm `faCarry false b c4`; self-loop. -/
theorem wl_adv_c_nil_cons_gen (v : CCReg) (b : Bool) (rb : List Bool)
    (S : Fin 27 → List Bool) (h9 : S (9 : Fin 27) = [])
    (h11 : S (11 : Fin 27) = b :: rb) :
    walkPhaseTM.step ⟨some (4 : Fin 168), v, S⟩ =
    some ⟨some (4 : Fin 168),
      (none, some b, v.2.2.1, faCarry false b v.2.2.2.1, v.2.2.2.2),
      Function.update
        (Function.update (Function.update S (9 : Fin 27) [])
          (11 : Fin 27) rb)
        (10 : Fin 27) (faSum false b v.2.2.2.1 :: S (10 : Fin 27))⟩ := by
  have hW : Function.update (Function.update S (9 : Fin 27) [])
      (11 : Fin 27) (b :: rb) = S := by
    funext k
    by_cases hk11 : k = (11 : Fin 27)
    · simp [Function.update, hk11, h11]
    · by_cases hk9 : k = (9 : Fin 27)
      · simp [Function.update, hk9, h9]
      · simp [Function.update, hk9, hk11]
  rw [← hW]
  rfl

/-- **ADV_c both-nil exit step, generalized.** Both sources empty: no push, no load — the register
    keeps the two failed-pop `none`s; routes to FIN_c(5). -/
theorem wl_adv_c_both_nil_gen (v : CCReg) (S : Fin 27 → List Bool)
    (h9 : S (9 : Fin 27) = []) (h11 : S (11 : Fin 27) = []) :
    walkPhaseTM.step ⟨some (4 : Fin 168), v, S⟩ =
    some ⟨some (5 : Fin 168), (none, none, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update (Function.update S (9 : Fin 27) []) (11 : Fin 27) []⟩ := by
  have hW : Function.update (Function.update S (9 : Fin 27) [])
      (11 : Fin 27) [] = S := by
    funext k
    by_cases hk11 : k = (11 : Fin 27)
    · simp [Function.update, hk11, h11]
    · by_cases hk9 : k = (9 : Fin 27)
      · simp [Function.update, hk9, h9]
      · simp [Function.update, hk9, hk11]
  rw [← hW]
  rfl

-- ================= ADV_1(8): case facts (δ-verbatim twin of ADV_c) =================

/-- **ADV_1 cons-cons step, generalized.** Twin of wl_adv_c_cons_cons_gen at label 8. -/
theorem wl_adv_1_cons_cons_gen (v : CCReg) (a b : Bool) (ra rb : List Bool)
    (S : Fin 27 → List Bool) (h9 : S (9 : Fin 27) = a :: ra)
    (h11 : S (11 : Fin 27) = b :: rb) :
    walkPhaseTM.step ⟨some (8 : Fin 168), v, S⟩ =
    some ⟨some (8 : Fin 168),
      (some a, some b, v.2.2.1, faCarry a b v.2.2.2.1, v.2.2.2.2),
      Function.update
        (Function.update (Function.update S (9 : Fin 27) ra)
          (11 : Fin 27) rb)
        (10 : Fin 27) (faSum a b v.2.2.2.1 :: S (10 : Fin 27))⟩ := by
  have hW : Function.update (Function.update S (9 : Fin 27) (a :: ra))
      (11 : Fin 27) (b :: rb) = S := by
    funext k
    by_cases hk11 : k = (11 : Fin 27)
    · simp [Function.update, hk11, h11]
    · by_cases hk9 : k = (9 : Fin 27)
      · simp [Function.update, hk9, h9]
      · simp [Function.update, hk9, hk11]
  rw [← hW]
  rfl

/-- **ADV_1 cons-nil step, generalized.** Twin of wl_adv_c_cons_nil_gen at label 8. -/
theorem wl_adv_1_cons_nil_gen (v : CCReg) (a : Bool) (ra : List Bool)
    (S : Fin 27 → List Bool) (h9 : S (9 : Fin 27) = a :: ra)
    (h11 : S (11 : Fin 27) = []) :
    walkPhaseTM.step ⟨some (8 : Fin 168), v, S⟩ =
    some ⟨some (8 : Fin 168),
      (some a, none, v.2.2.1, faCarry a false v.2.2.2.1, v.2.2.2.2),
      Function.update
        (Function.update (Function.update S (9 : Fin 27) ra)
          (11 : Fin 27) [])
        (10 : Fin 27) (faSum a false v.2.2.2.1 :: S (10 : Fin 27))⟩ := by
  have hW : Function.update (Function.update S (9 : Fin 27) (a :: ra))
      (11 : Fin 27) [] = S := by
    funext k
    by_cases hk11 : k = (11 : Fin 27)
    · simp [Function.update, hk11, h11]
    · by_cases hk9 : k = (9 : Fin 27)
      · simp [Function.update, hk9, h9]
      · simp [Function.update, hk9, hk11]
  rw [← hW]
  rfl

/-- **ADV_1 nil-cons step, generalized.** Twin of wl_adv_c_nil_cons_gen at label 8. -/
theorem wl_adv_1_nil_cons_gen (v : CCReg) (b : Bool) (rb : List Bool)
    (S : Fin 27 → List Bool) (h9 : S (9 : Fin 27) = [])
    (h11 : S (11 : Fin 27) = b :: rb) :
    walkPhaseTM.step ⟨some (8 : Fin 168), v, S⟩ =
    some ⟨some (8 : Fin 168),
      (none, some b, v.2.2.1, faCarry false b v.2.2.2.1, v.2.2.2.2),
      Function.update
        (Function.update (Function.update S (9 : Fin 27) [])
          (11 : Fin 27) rb)
        (10 : Fin 27) (faSum false b v.2.2.2.1 :: S (10 : Fin 27))⟩ := by
  have hW : Function.update (Function.update S (9 : Fin 27) [])
      (11 : Fin 27) (b :: rb) = S := by
    funext k
    by_cases hk11 : k = (11 : Fin 27)
    · simp [Function.update, hk11, h11]
    · by_cases hk9 : k = (9 : Fin 27)
      · simp [Function.update, hk9, h9]
      · simp [Function.update, hk9, hk11]
  rw [← hW]
  rfl

/-- **ADV_1 both-nil exit step, generalized.** Twin of wl_adv_c_both_nil_gen at label 8; routes to
    FIN_1(9). -/
theorem wl_adv_1_both_nil_gen (v : CCReg) (S : Fin 27 → List Bool)
    (h9 : S (9 : Fin 27) = []) (h11 : S (11 : Fin 27) = []) :
    walkPhaseTM.step ⟨some (8 : Fin 168), v, S⟩ =
    some ⟨some (9 : Fin 168), (none, none, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update (Function.update S (9 : Fin 27) []) (11 : Fin 27) []⟩ := by
  have hW : Function.update (Function.update S (9 : Fin 27) [])
      (11 : Fin 27) [] = S := by
    funext k
    by_cases hk11 : k = (11 : Fin 27)
    · simp [Function.update, hk11, h11]
    · by_cases hk9 : k = (9 : Fin 27)
      · simp [Function.update, hk9, h9]
      · simp [Function.update, hk9, hk11]
  rw [← hW]
  rfl

-- ================= ADV_2(14): case facts (δ-verbatim twin of ADV_c) =================

/-- **ADV_2 cons-cons step, generalized.** Twin of wl_adv_c_cons_cons_gen at label 14. -/
theorem wl_adv_2_cons_cons_gen (v : CCReg) (a b : Bool) (ra rb : List Bool)
    (S : Fin 27 → List Bool) (h9 : S (9 : Fin 27) = a :: ra)
    (h11 : S (11 : Fin 27) = b :: rb) :
    walkPhaseTM.step ⟨some (14 : Fin 168), v, S⟩ =
    some ⟨some (14 : Fin 168),
      (some a, some b, v.2.2.1, faCarry a b v.2.2.2.1, v.2.2.2.2),
      Function.update
        (Function.update (Function.update S (9 : Fin 27) ra)
          (11 : Fin 27) rb)
        (10 : Fin 27) (faSum a b v.2.2.2.1 :: S (10 : Fin 27))⟩ := by
  have hW : Function.update (Function.update S (9 : Fin 27) (a :: ra))
      (11 : Fin 27) (b :: rb) = S := by
    funext k
    by_cases hk11 : k = (11 : Fin 27)
    · simp [Function.update, hk11, h11]
    · by_cases hk9 : k = (9 : Fin 27)
      · simp [Function.update, hk9, h9]
      · simp [Function.update, hk9, hk11]
  rw [← hW]
  rfl

/-- **ADV_2 cons-nil step, generalized.** Twin of wl_adv_c_cons_nil_gen at label 14. -/
theorem wl_adv_2_cons_nil_gen (v : CCReg) (a : Bool) (ra : List Bool)
    (S : Fin 27 → List Bool) (h9 : S (9 : Fin 27) = a :: ra)
    (h11 : S (11 : Fin 27) = []) :
    walkPhaseTM.step ⟨some (14 : Fin 168), v, S⟩ =
    some ⟨some (14 : Fin 168),
      (some a, none, v.2.2.1, faCarry a false v.2.2.2.1, v.2.2.2.2),
      Function.update
        (Function.update (Function.update S (9 : Fin 27) ra)
          (11 : Fin 27) [])
        (10 : Fin 27) (faSum a false v.2.2.2.1 :: S (10 : Fin 27))⟩ := by
  have hW : Function.update (Function.update S (9 : Fin 27) (a :: ra))
      (11 : Fin 27) [] = S := by
    funext k
    by_cases hk11 : k = (11 : Fin 27)
    · simp [Function.update, hk11, h11]
    · by_cases hk9 : k = (9 : Fin 27)
      · simp [Function.update, hk9, h9]
      · simp [Function.update, hk9, hk11]
  rw [← hW]
  rfl

/-- **ADV_2 nil-cons step, generalized.** Twin of wl_adv_c_nil_cons_gen at label 14. -/
theorem wl_adv_2_nil_cons_gen (v : CCReg) (b : Bool) (rb : List Bool)
    (S : Fin 27 → List Bool) (h9 : S (9 : Fin 27) = [])
    (h11 : S (11 : Fin 27) = b :: rb) :
    walkPhaseTM.step ⟨some (14 : Fin 168), v, S⟩ =
    some ⟨some (14 : Fin 168),
      (none, some b, v.2.2.1, faCarry false b v.2.2.2.1, v.2.2.2.2),
      Function.update
        (Function.update (Function.update S (9 : Fin 27) [])
          (11 : Fin 27) rb)
        (10 : Fin 27) (faSum false b v.2.2.2.1 :: S (10 : Fin 27))⟩ := by
  have hW : Function.update (Function.update S (9 : Fin 27) [])
      (11 : Fin 27) (b :: rb) = S := by
    funext k
    by_cases hk11 : k = (11 : Fin 27)
    · simp [Function.update, hk11, h11]
    · by_cases hk9 : k = (9 : Fin 27)
      · simp [Function.update, hk9, h9]
      · simp [Function.update, hk9, hk11]
  rw [← hW]
  rfl

/-- **ADV_2 both-nil exit step, generalized.** Twin of wl_adv_c_both_nil_gen at label 14; routes to
    FIN_2(15). -/
theorem wl_adv_2_both_nil_gen (v : CCReg) (S : Fin 27 → List Bool)
    (h9 : S (9 : Fin 27) = []) (h11 : S (11 : Fin 27) = []) :
    walkPhaseTM.step ⟨some (14 : Fin 168), v, S⟩ =
    some ⟨some (15 : Fin 168), (none, none, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update (Function.update S (9 : Fin 27) []) (11 : Fin 27) []⟩ := by
  have hW : Function.update (Function.update S (9 : Fin 27) [])
      (11 : Fin 27) [] = S := by
    funext k
    by_cases hk11 : k = (11 : Fin 27)
    · simp [Function.update, hk11, h11]
    · by_cases hk9 : k = (9 : Fin 27)
      · simp [Function.update, hk9, h9]
      · simp [Function.update, hk9, hk11]
  rw [← hW]
  rfl

-- ================= ADV_3(20): case facts (δ-verbatim twin of ADV_c) =================

/-- **ADV_3 cons-cons step, generalized.** Twin of wl_adv_c_cons_cons_gen at label 20. -/
theorem wl_adv_3_cons_cons_gen (v : CCReg) (a b : Bool) (ra rb : List Bool)
    (S : Fin 27 → List Bool) (h9 : S (9 : Fin 27) = a :: ra)
    (h11 : S (11 : Fin 27) = b :: rb) :
    walkPhaseTM.step ⟨some (20 : Fin 168), v, S⟩ =
    some ⟨some (20 : Fin 168),
      (some a, some b, v.2.2.1, faCarry a b v.2.2.2.1, v.2.2.2.2),
      Function.update
        (Function.update (Function.update S (9 : Fin 27) ra)
          (11 : Fin 27) rb)
        (10 : Fin 27) (faSum a b v.2.2.2.1 :: S (10 : Fin 27))⟩ := by
  have hW : Function.update (Function.update S (9 : Fin 27) (a :: ra))
      (11 : Fin 27) (b :: rb) = S := by
    funext k
    by_cases hk11 : k = (11 : Fin 27)
    · simp [Function.update, hk11, h11]
    · by_cases hk9 : k = (9 : Fin 27)
      · simp [Function.update, hk9, h9]
      · simp [Function.update, hk9, hk11]
  rw [← hW]
  rfl

/-- **ADV_3 cons-nil step, generalized.** Twin of wl_adv_c_cons_nil_gen at label 20. -/
theorem wl_adv_3_cons_nil_gen (v : CCReg) (a : Bool) (ra : List Bool)
    (S : Fin 27 → List Bool) (h9 : S (9 : Fin 27) = a :: ra)
    (h11 : S (11 : Fin 27) = []) :
    walkPhaseTM.step ⟨some (20 : Fin 168), v, S⟩ =
    some ⟨some (20 : Fin 168),
      (some a, none, v.2.2.1, faCarry a false v.2.2.2.1, v.2.2.2.2),
      Function.update
        (Function.update (Function.update S (9 : Fin 27) ra)
          (11 : Fin 27) [])
        (10 : Fin 27) (faSum a false v.2.2.2.1 :: S (10 : Fin 27))⟩ := by
  have hW : Function.update (Function.update S (9 : Fin 27) (a :: ra))
      (11 : Fin 27) [] = S := by
    funext k
    by_cases hk11 : k = (11 : Fin 27)
    · simp [Function.update, hk11, h11]
    · by_cases hk9 : k = (9 : Fin 27)
      · simp [Function.update, hk9, h9]
      · simp [Function.update, hk9, hk11]
  rw [← hW]
  rfl

/-- **ADV_3 nil-cons step, generalized.** Twin of wl_adv_c_nil_cons_gen at label 20. -/
theorem wl_adv_3_nil_cons_gen (v : CCReg) (b : Bool) (rb : List Bool)
    (S : Fin 27 → List Bool) (h9 : S (9 : Fin 27) = [])
    (h11 : S (11 : Fin 27) = b :: rb) :
    walkPhaseTM.step ⟨some (20 : Fin 168), v, S⟩ =
    some ⟨some (20 : Fin 168),
      (none, some b, v.2.2.1, faCarry false b v.2.2.2.1, v.2.2.2.2),
      Function.update
        (Function.update (Function.update S (9 : Fin 27) [])
          (11 : Fin 27) rb)
        (10 : Fin 27) (faSum false b v.2.2.2.1 :: S (10 : Fin 27))⟩ := by
  have hW : Function.update (Function.update S (9 : Fin 27) [])
      (11 : Fin 27) (b :: rb) = S := by
    funext k
    by_cases hk11 : k = (11 : Fin 27)
    · simp [Function.update, hk11, h11]
    · by_cases hk9 : k = (9 : Fin 27)
      · simp [Function.update, hk9, h9]
      · simp [Function.update, hk9, hk11]
  rw [← hW]
  rfl

/-- **ADV_3 both-nil exit step, generalized.** Twin of wl_adv_c_both_nil_gen at label 20; routes to
    FIN_3(21). -/
theorem wl_adv_3_both_nil_gen (v : CCReg) (S : Fin 27 → List Bool)
    (h9 : S (9 : Fin 27) = []) (h11 : S (11 : Fin 27) = []) :
    walkPhaseTM.step ⟨some (20 : Fin 168), v, S⟩ =
    some ⟨some (21 : Fin 168), (none, none, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update (Function.update S (9 : Fin 27) []) (11 : Fin 27) []⟩ := by
  have hW : Function.update (Function.update S (9 : Fin 27) [])
      (11 : Fin 27) [] = S := by
    funext k
    by_cases hk11 : k = (11 : Fin 27)
    · simp [Function.update, hk11, h11]
    · by_cases hk9 : k = (9 : Fin 27)
      · simp [Function.update, hk9, h9]
      · simp [Function.update, hk9, hk11]
  rw [← hW]
  rfl

-- ================= ADV_psv(33): case facts (slots swapped: a from @15, b from @9) =================

/-- **ADV_psv cons-cons step, generalized.** Twin of wl_adv_c_cons_cons_gen with the slots swapped:
    a from P_sv@15 (reg.1), b from ACC@9 (reg.2.1); sum onto R@10, carry into c4, self-loop. The
    δ `none, none` push/load arms are dead (unreachable behind the both-none branch). -/
theorem wl_adv_psv_cons_cons_gen (v : CCReg) (a b : Bool) (ra rb : List Bool)
    (S : Fin 27 → List Bool) (h15 : S (15 : Fin 27) = a :: ra)
    (h9 : S (9 : Fin 27) = b :: rb) :
    walkPhaseTM.step ⟨some (33 : Fin 168), v, S⟩ =
    some ⟨some (33 : Fin 168),
      (some a, some b, v.2.2.1, faCarry a b v.2.2.2.1, v.2.2.2.2),
      Function.update
        (Function.update (Function.update S (15 : Fin 27) ra)
          (9 : Fin 27) rb)
        (10 : Fin 27) (faSum a b v.2.2.2.1 :: S (10 : Fin 27))⟩ := by
  have hW : Function.update (Function.update S (15 : Fin 27) (a :: ra))
      (9 : Fin 27) (b :: rb) = S := by
    funext k
    by_cases hk9 : k = (9 : Fin 27)
    · simp [Function.update, hk9, h9]
    · by_cases hk15 : k = (15 : Fin 27)
      · simp [Function.update, hk15, h15]
      · simp [Function.update, hk9, hk15]
  rw [← hW]
  rfl

/-- **ADV_psv cons-nil step, generalized.** ACC@9 = [] while P_sv@15 = a :: ra: sum arm
    `faSum a false c4`, carry arm `faCarry a false c4`; self-loop. -/
theorem wl_adv_psv_cons_nil_gen (v : CCReg) (a : Bool) (ra : List Bool)
    (S : Fin 27 → List Bool) (h15 : S (15 : Fin 27) = a :: ra)
    (h9 : S (9 : Fin 27) = []) :
    walkPhaseTM.step ⟨some (33 : Fin 168), v, S⟩ =
    some ⟨some (33 : Fin 168),
      (some a, none, v.2.2.1, faCarry a false v.2.2.2.1, v.2.2.2.2),
      Function.update
        (Function.update (Function.update S (15 : Fin 27) ra)
          (9 : Fin 27) [])
        (10 : Fin 27) (faSum a false v.2.2.2.1 :: S (10 : Fin 27))⟩ := by
  have hW : Function.update (Function.update S (15 : Fin 27) (a :: ra))
      (9 : Fin 27) [] = S := by
    funext k
    by_cases hk9 : k = (9 : Fin 27)
    · simp [Function.update, hk9, h9]
    · by_cases hk15 : k = (15 : Fin 27)
      · simp [Function.update, hk15, h15]
      · simp [Function.update, hk9, hk15]
  rw [← hW]
  rfl

/-- **ADV_psv nil-cons step, generalized.** P_sv@15 = [] while ACC@9 = b :: rb: sum arm
    `faSum false b c4`, carry arm `faCarry false b c4`; self-loop. -/
theorem wl_adv_psv_nil_cons_gen (v : CCReg) (b : Bool) (rb : List Bool)
    (S : Fin 27 → List Bool) (h15 : S (15 : Fin 27) = [])
    (h9 : S (9 : Fin 27) = b :: rb) :
    walkPhaseTM.step ⟨some (33 : Fin 168), v, S⟩ =
    some ⟨some (33 : Fin 168),
      (none, some b, v.2.2.1, faCarry false b v.2.2.2.1, v.2.2.2.2),
      Function.update
        (Function.update (Function.update S (15 : Fin 27) [])
          (9 : Fin 27) rb)
        (10 : Fin 27) (faSum false b v.2.2.2.1 :: S (10 : Fin 27))⟩ := by
  have hW : Function.update (Function.update S (15 : Fin 27) [])
      (9 : Fin 27) (b :: rb) = S := by
    funext k
    by_cases hk9 : k = (9 : Fin 27)
    · simp [Function.update, hk9, h9]
    · by_cases hk15 : k = (15 : Fin 27)
      · simp [Function.update, hk15, h15]
      · simp [Function.update, hk9, hk15]
  rw [← hW]
  rfl

/-- **ADV_psv both-nil exit step, generalized.** Both sources empty: no push, no load; routes to
    FIN(34). -/
theorem wl_adv_psv_both_nil_gen (v : CCReg) (S : Fin 27 → List Bool)
    (h15 : S (15 : Fin 27) = []) (h9 : S (9 : Fin 27) = []) :
    walkPhaseTM.step ⟨some (33 : Fin 168), v, S⟩ =
    some ⟨some (34 : Fin 168), (none, none, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update (Function.update S (15 : Fin 27) []) (9 : Fin 27) []⟩ := by
  have hW : Function.update (Function.update S (15 : Fin 27) [])
      (9 : Fin 27) [] = S := by
    funext k
    by_cases hk9 : k = (9 : Fin 27)
    · simp [Function.update, hk9, h9]
    · by_cases hk15 : k = (15 : Fin 27)
      · simp [Function.update, hk15, h15]
      · simp [Function.update, hk9, hk15]
  rw [← hW]
  rfl

-- ================= P4: LOOP(32) step facts =================

/-- **LOOP cons step (label 32).** Pop one fuel marker from FUEL@8 (reg.1 := some b), push a true
    digit onto ACC@9, reset the carry c4 := false, advance to ADV(33). -/
theorem wl_step32_cons (v : CCReg) (b : Bool) (rest : List Bool)
    (S : Fin 27 → List Bool) (h8 : S (8 : Fin 27) = b :: rest) :
    walkPhaseTM.step ⟨some (32 : Fin 168), v, S⟩ =
    some ⟨some (33 : Fin 168), (some b, v.2.1, v.2.2.1, false, v.2.2.2.2),
      Function.update (Function.update S (8 : Fin 27) rest)
        (9 : Fin 27) (true :: S (9 : Fin 27))⟩ := by
  have hupd : Function.update S (8 : Fin 27) (b :: rest) = S := by
    funext k
    by_cases hk : k = (8 : Fin 27) <;> simp [Function.update, hk, h8]
  rw [← hupd]
  rfl

/-- **LOOP exhaustion step (label 32).** FUEL@8 = [] routes to MAT dispatch(36) — the PSV cycle's
    exit segment feeds the MAT cluster (landed in 8h); reg.1 := none, @8 written back empty. -/
theorem wl_step32_nil (v : CCReg) (S : Fin 27 → List Bool) (h8 : S (8 : Fin 27) = []) :
    walkPhaseTM.step ⟨some (32 : Fin 168), v, S⟩ =
    some ⟨some (36 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update S (8 : Fin 27) []⟩ := by
  have hupd : Function.update S (8 : Fin 27) [] = S := by
    funext k
    by_cases hk : k = (8 : Fin 27) <;> simp [Function.update, hk, h8]
  rw [← hupd]
  rfl

-- ================= P3 pair inductions (outer over o_a generalizing o_b) =================

/-- **ADV_c pass-to-5 iteration (PAIR INDUCTION).** From any config at label 4 with ACC@9 = oa and
    INC@11 = ob, some orbit reaches FIN_c(5). Outer induction on `oa` (the IH stays generalized
    over `ob`); the nil-a case runs an inner single-source drain of `ob` (each step: a = none,
    pop b, push faSum false b c4) until both are empty. Fully general over both stack contents. -/
theorem wl_adv_c_reaches_5 : ∀ (oa ob : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (4 : Fin 168) →
      cfg.stk (9 : Fin 27) = oa → cfg.stk (11 : Fin 27) = ob →
      ∃ (k : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit k cfg = some c' ∧ c'.l = some (5 : Fin 168) := by
  intro oa
  induction oa with
  | nil =>
    intro ob
    induction ob with
    | nil =>
      intro cfg hL h9 h11
      rcases cfg with ⟨l0, v, S⟩
      have hl0 : l0 = some (4 : Fin 168) := by simpa using hL
      subst hl0
      have h9' : S (9 : Fin 27) = [] := h9
      have h11' : S (11 : Fin 27) = [] := h11
      have hstep := wl_adv_c_both_nil_gen v S h9' h11'
      refine ⟨1, ⟨some (5 : Fin 168), (none, none, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update (Function.update S (9 : Fin 27) []) (11 : Fin 27) []⟩, ?_, rfl⟩
      have hpeel : (flip bind walkPhaseTM.step)^[1]
          (some ⟨some (4 : Fin 168), v, S⟩) =
        walkPhaseTM.step ⟨some (4 : Fin 168), v, S⟩ := rfl
      show (flip bind walkPhaseTM.step)^[1]
          (some ⟨some (4 : Fin 168), v, S⟩) = _
      rw [hpeel, hstep]
    | cons b rb ih =>
      intro cfg hL h9 h11
      rcases cfg with ⟨l0, v, S⟩
      have hl0 : l0 = some (4 : Fin 168) := by simpa using hL
      subst hl0
      have h9' : S (9 : Fin 27) = [] := h9
      have h11' : S (11 : Fin 27) = b :: rb := h11
      have hstep₀ := wl_adv_c_nil_cons_gen v b rb S h9' h11'
      let cfg₁ : walkPhaseTM.Cfg := ⟨some (4 : Fin 168),
        (none, some b, v.2.2.1, faCarry false b v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (Function.update S (9 : Fin 27) [])
            (11 : Fin 27) rb)
          (10 : Fin 27) (faSum false b v.2.2.2.1 :: S (10 : Fin 27))⟩
      have hc₁l : cfg₁.l = some (4 : Fin 168) := rfl
      have hc₁stk9 : cfg₁.stk (9 : Fin 27) = [] := rfl
      have hc₁stk11 : cfg₁.stk (11 : Fin 27) = rb := rfl
      obtain ⟨k, c', horbit, hc'l⟩ := ih cfg₁ hc₁l hc₁stk9 hc₁stk11
      have hcomp : wlOrbit (k + 1) ⟨some (4 : Fin 168), v, S⟩ = some c' := by
        have h2 : (flip bind walkPhaseTM.step)^[1]
            (some ⟨some (4 : Fin 168), v, S⟩) = some cfg₁ := hstep₀
        have h3 : (flip bind walkPhaseTM.step)^[k] (some cfg₁) = some c' := horbit
        have h4 : (flip bind walkPhaseTM.step)^[k]
            ((flip bind walkPhaseTM.step)^[1]
              (some ⟨some (4 : Fin 168), v, S⟩)) = some c' :=
          Eq.trans (congrArg _ h2) h3
        have h1 : (flip bind walkPhaseTM.step)^[k + 1]
            (some ⟨some (4 : Fin 168), v, S⟩) =
          (flip bind walkPhaseTM.step)^[k]
            ((flip bind walkPhaseTM.step)^[1]
              (some ⟨some (4 : Fin 168), v, S⟩)) := by
          rw [Function.iterate_add, Function.comp_apply]
        exact Eq.trans h1 h4
      refine ⟨k + 1, c', hcomp, hc'l⟩
  | cons a ra ih =>
    intro ob
    cases ob with
    | nil =>
      intro cfg hL h9 h11
      rcases cfg with ⟨l0, v, S⟩
      have hl0 : l0 = some (4 : Fin 168) := by simpa using hL
      subst hl0
      have h9' : S (9 : Fin 27) = a :: ra := h9
      have h11' : S (11 : Fin 27) = [] := h11
      have hstep₀ := wl_adv_c_cons_nil_gen v a ra S h9' h11'
      let cfg₁ : walkPhaseTM.Cfg := ⟨some (4 : Fin 168),
        (some a, none, v.2.2.1, faCarry a false v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (Function.update S (9 : Fin 27) ra)
            (11 : Fin 27) [])
          (10 : Fin 27) (faSum a false v.2.2.2.1 :: S (10 : Fin 27))⟩
      have hc₁l : cfg₁.l = some (4 : Fin 168) := rfl
      have hc₁stk9 : cfg₁.stk (9 : Fin 27) = ra := rfl
      have hc₁stk11 : cfg₁.stk (11 : Fin 27) = [] := rfl
      obtain ⟨k, c', horbit, hc'l⟩ := ih [] cfg₁ hc₁l hc₁stk9 hc₁stk11
      have hcomp : wlOrbit (k + 1) ⟨some (4 : Fin 168), v, S⟩ = some c' := by
        have h2 : (flip bind walkPhaseTM.step)^[1]
            (some ⟨some (4 : Fin 168), v, S⟩) = some cfg₁ := hstep₀
        have h3 : (flip bind walkPhaseTM.step)^[k] (some cfg₁) = some c' := horbit
        have h4 : (flip bind walkPhaseTM.step)^[k]
            ((flip bind walkPhaseTM.step)^[1]
              (some ⟨some (4 : Fin 168), v, S⟩)) = some c' :=
          Eq.trans (congrArg _ h2) h3
        have h1 : (flip bind walkPhaseTM.step)^[k + 1]
            (some ⟨some (4 : Fin 168), v, S⟩) =
          (flip bind walkPhaseTM.step)^[k]
            ((flip bind walkPhaseTM.step)^[1]
              (some ⟨some (4 : Fin 168), v, S⟩)) := by
          rw [Function.iterate_add, Function.comp_apply]
        exact Eq.trans h1 h4
      refine ⟨k + 1, c', hcomp, hc'l⟩
    | cons b rb =>
      intro cfg hL h9 h11
      rcases cfg with ⟨l0, v, S⟩
      have hl0 : l0 = some (4 : Fin 168) := by simpa using hL
      subst hl0
      have h9' : S (9 : Fin 27) = a :: ra := h9
      have h11' : S (11 : Fin 27) = b :: rb := h11
      have hstep₀ := wl_adv_c_cons_cons_gen v a b ra rb S h9' h11'
      let cfg₁ : walkPhaseTM.Cfg := ⟨some (4 : Fin 168),
        (some a, some b, v.2.2.1, faCarry a b v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (Function.update S (9 : Fin 27) ra)
            (11 : Fin 27) rb)
          (10 : Fin 27) (faSum a b v.2.2.2.1 :: S (10 : Fin 27))⟩
      have hc₁l : cfg₁.l = some (4 : Fin 168) := rfl
      have hc₁stk9 : cfg₁.stk (9 : Fin 27) = ra := rfl
      have hc₁stk11 : cfg₁.stk (11 : Fin 27) = rb := rfl
      obtain ⟨k, c', horbit, hc'l⟩ := ih rb cfg₁ hc₁l hc₁stk9 hc₁stk11
      have hcomp : wlOrbit (k + 1) ⟨some (4 : Fin 168), v, S⟩ = some c' := by
        have h2 : (flip bind walkPhaseTM.step)^[1]
            (some ⟨some (4 : Fin 168), v, S⟩) = some cfg₁ := hstep₀
        have h3 : (flip bind walkPhaseTM.step)^[k] (some cfg₁) = some c' := horbit
        have h4 : (flip bind walkPhaseTM.step)^[k]
            ((flip bind walkPhaseTM.step)^[1]
              (some ⟨some (4 : Fin 168), v, S⟩)) = some c' :=
          Eq.trans (congrArg _ h2) h3
        have h1 : (flip bind walkPhaseTM.step)^[k + 1]
            (some ⟨some (4 : Fin 168), v, S⟩) =
          (flip bind walkPhaseTM.step)^[k]
            ((flip bind walkPhaseTM.step)^[1]
              (some ⟨some (4 : Fin 168), v, S⟩)) := by
          rw [Function.iterate_add, Function.comp_apply]
        exact Eq.trans h1 h4
      refine ⟨k + 1, c', hcomp, hc'l⟩

/-- **ADV_1 pass-to-9 iteration.** Twin of wl_adv_c_reaches_5 at label 8; exit FIN_1(9). -/
theorem wl_adv_1_reaches_9 : ∀ (oa ob : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (8 : Fin 168) →
      cfg.stk (9 : Fin 27) = oa → cfg.stk (11 : Fin 27) = ob →
      ∃ (k : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit k cfg = some c' ∧ c'.l = some (9 : Fin 168) := by
  intro oa
  induction oa with
  | nil =>
    intro ob
    induction ob with
    | nil =>
      intro cfg hL h9 h11
      rcases cfg with ⟨l0, v, S⟩
      have hl0 : l0 = some (8 : Fin 168) := by simpa using hL
      subst hl0
      have h9' : S (9 : Fin 27) = [] := h9
      have h11' : S (11 : Fin 27) = [] := h11
      have hstep := wl_adv_1_both_nil_gen v S h9' h11'
      refine ⟨1, ⟨some (9 : Fin 168), (none, none, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update (Function.update S (9 : Fin 27) []) (11 : Fin 27) []⟩, ?_, rfl⟩
      have hpeel : (flip bind walkPhaseTM.step)^[1]
          (some ⟨some (8 : Fin 168), v, S⟩) =
        walkPhaseTM.step ⟨some (8 : Fin 168), v, S⟩ := rfl
      show (flip bind walkPhaseTM.step)^[1]
          (some ⟨some (8 : Fin 168), v, S⟩) = _
      rw [hpeel, hstep]
    | cons b rb ih =>
      intro cfg hL h9 h11
      rcases cfg with ⟨l0, v, S⟩
      have hl0 : l0 = some (8 : Fin 168) := by simpa using hL
      subst hl0
      have h9' : S (9 : Fin 27) = [] := h9
      have h11' : S (11 : Fin 27) = b :: rb := h11
      have hstep₀ := wl_adv_1_nil_cons_gen v b rb S h9' h11'
      let cfg₁ : walkPhaseTM.Cfg := ⟨some (8 : Fin 168),
        (none, some b, v.2.2.1, faCarry false b v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (Function.update S (9 : Fin 27) [])
            (11 : Fin 27) rb)
          (10 : Fin 27) (faSum false b v.2.2.2.1 :: S (10 : Fin 27))⟩
      have hc₁l : cfg₁.l = some (8 : Fin 168) := rfl
      have hc₁stk9 : cfg₁.stk (9 : Fin 27) = [] := rfl
      have hc₁stk11 : cfg₁.stk (11 : Fin 27) = rb := rfl
      obtain ⟨k, c', horbit, hc'l⟩ := ih cfg₁ hc₁l hc₁stk9 hc₁stk11
      have hcomp : wlOrbit (k + 1) ⟨some (8 : Fin 168), v, S⟩ = some c' := by
        have h2 : (flip bind walkPhaseTM.step)^[1]
            (some ⟨some (8 : Fin 168), v, S⟩) = some cfg₁ := hstep₀
        have h3 : (flip bind walkPhaseTM.step)^[k] (some cfg₁) = some c' := horbit
        have h4 : (flip bind walkPhaseTM.step)^[k]
            ((flip bind walkPhaseTM.step)^[1]
              (some ⟨some (8 : Fin 168), v, S⟩)) = some c' :=
          Eq.trans (congrArg _ h2) h3
        have h1 : (flip bind walkPhaseTM.step)^[k + 1]
            (some ⟨some (8 : Fin 168), v, S⟩) =
          (flip bind walkPhaseTM.step)^[k]
            ((flip bind walkPhaseTM.step)^[1]
              (some ⟨some (8 : Fin 168), v, S⟩)) := by
          rw [Function.iterate_add, Function.comp_apply]
        exact Eq.trans h1 h4
      refine ⟨k + 1, c', hcomp, hc'l⟩
  | cons a ra ih =>
    intro ob
    cases ob with
    | nil =>
      intro cfg hL h9 h11
      rcases cfg with ⟨l0, v, S⟩
      have hl0 : l0 = some (8 : Fin 168) := by simpa using hL
      subst hl0
      have h9' : S (9 : Fin 27) = a :: ra := h9
      have h11' : S (11 : Fin 27) = [] := h11
      have hstep₀ := wl_adv_1_cons_nil_gen v a ra S h9' h11'
      let cfg₁ : walkPhaseTM.Cfg := ⟨some (8 : Fin 168),
        (some a, none, v.2.2.1, faCarry a false v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (Function.update S (9 : Fin 27) ra)
            (11 : Fin 27) [])
          (10 : Fin 27) (faSum a false v.2.2.2.1 :: S (10 : Fin 27))⟩
      have hc₁l : cfg₁.l = some (8 : Fin 168) := rfl
      have hc₁stk9 : cfg₁.stk (9 : Fin 27) = ra := rfl
      have hc₁stk11 : cfg₁.stk (11 : Fin 27) = [] := rfl
      obtain ⟨k, c', horbit, hc'l⟩ := ih [] cfg₁ hc₁l hc₁stk9 hc₁stk11
      have hcomp : wlOrbit (k + 1) ⟨some (8 : Fin 168), v, S⟩ = some c' := by
        have h2 : (flip bind walkPhaseTM.step)^[1]
            (some ⟨some (8 : Fin 168), v, S⟩) = some cfg₁ := hstep₀
        have h3 : (flip bind walkPhaseTM.step)^[k] (some cfg₁) = some c' := horbit
        have h4 : (flip bind walkPhaseTM.step)^[k]
            ((flip bind walkPhaseTM.step)^[1]
              (some ⟨some (8 : Fin 168), v, S⟩)) = some c' :=
          Eq.trans (congrArg _ h2) h3
        have h1 : (flip bind walkPhaseTM.step)^[k + 1]
            (some ⟨some (8 : Fin 168), v, S⟩) =
          (flip bind walkPhaseTM.step)^[k]
            ((flip bind walkPhaseTM.step)^[1]
              (some ⟨some (8 : Fin 168), v, S⟩)) := by
          rw [Function.iterate_add, Function.comp_apply]
        exact Eq.trans h1 h4
      refine ⟨k + 1, c', hcomp, hc'l⟩
    | cons b rb =>
      intro cfg hL h9 h11
      rcases cfg with ⟨l0, v, S⟩
      have hl0 : l0 = some (8 : Fin 168) := by simpa using hL
      subst hl0
      have h9' : S (9 : Fin 27) = a :: ra := h9
      have h11' : S (11 : Fin 27) = b :: rb := h11
      have hstep₀ := wl_adv_1_cons_cons_gen v a b ra rb S h9' h11'
      let cfg₁ : walkPhaseTM.Cfg := ⟨some (8 : Fin 168),
        (some a, some b, v.2.2.1, faCarry a b v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (Function.update S (9 : Fin 27) ra)
            (11 : Fin 27) rb)
          (10 : Fin 27) (faSum a b v.2.2.2.1 :: S (10 : Fin 27))⟩
      have hc₁l : cfg₁.l = some (8 : Fin 168) := rfl
      have hc₁stk9 : cfg₁.stk (9 : Fin 27) = ra := rfl
      have hc₁stk11 : cfg₁.stk (11 : Fin 27) = rb := rfl
      obtain ⟨k, c', horbit, hc'l⟩ := ih rb cfg₁ hc₁l hc₁stk9 hc₁stk11
      have hcomp : wlOrbit (k + 1) ⟨some (8 : Fin 168), v, S⟩ = some c' := by
        have h2 : (flip bind walkPhaseTM.step)^[1]
            (some ⟨some (8 : Fin 168), v, S⟩) = some cfg₁ := hstep₀
        have h3 : (flip bind walkPhaseTM.step)^[k] (some cfg₁) = some c' := horbit
        have h4 : (flip bind walkPhaseTM.step)^[k]
            ((flip bind walkPhaseTM.step)^[1]
              (some ⟨some (8 : Fin 168), v, S⟩)) = some c' :=
          Eq.trans (congrArg _ h2) h3
        have h1 : (flip bind walkPhaseTM.step)^[k + 1]
            (some ⟨some (8 : Fin 168), v, S⟩) =
          (flip bind walkPhaseTM.step)^[k]
            ((flip bind walkPhaseTM.step)^[1]
              (some ⟨some (8 : Fin 168), v, S⟩)) := by
          rw [Function.iterate_add, Function.comp_apply]
        exact Eq.trans h1 h4
      refine ⟨k + 1, c', hcomp, hc'l⟩

/-- **ADV_2 pass-to-15 iteration.** Twin of wl_adv_c_reaches_5 at label 14; exit FIN_2(15). -/
theorem wl_adv_2_reaches_15 : ∀ (oa ob : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (14 : Fin 168) →
      cfg.stk (9 : Fin 27) = oa → cfg.stk (11 : Fin 27) = ob →
      ∃ (k : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit k cfg = some c' ∧ c'.l = some (15 : Fin 168) := by
  intro oa
  induction oa with
  | nil =>
    intro ob
    induction ob with
    | nil =>
      intro cfg hL h9 h11
      rcases cfg with ⟨l0, v, S⟩
      have hl0 : l0 = some (14 : Fin 168) := by simpa using hL
      subst hl0
      have h9' : S (9 : Fin 27) = [] := h9
      have h11' : S (11 : Fin 27) = [] := h11
      have hstep := wl_adv_2_both_nil_gen v S h9' h11'
      refine ⟨1, ⟨some (15 : Fin 168), (none, none, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update (Function.update S (9 : Fin 27) []) (11 : Fin 27) []⟩, ?_, rfl⟩
      have hpeel : (flip bind walkPhaseTM.step)^[1]
          (some ⟨some (14 : Fin 168), v, S⟩) =
        walkPhaseTM.step ⟨some (14 : Fin 168), v, S⟩ := rfl
      show (flip bind walkPhaseTM.step)^[1]
          (some ⟨some (14 : Fin 168), v, S⟩) = _
      rw [hpeel, hstep]
    | cons b rb ih =>
      intro cfg hL h9 h11
      rcases cfg with ⟨l0, v, S⟩
      have hl0 : l0 = some (14 : Fin 168) := by simpa using hL
      subst hl0
      have h9' : S (9 : Fin 27) = [] := h9
      have h11' : S (11 : Fin 27) = b :: rb := h11
      have hstep₀ := wl_adv_2_nil_cons_gen v b rb S h9' h11'
      let cfg₁ : walkPhaseTM.Cfg := ⟨some (14 : Fin 168),
        (none, some b, v.2.2.1, faCarry false b v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (Function.update S (9 : Fin 27) [])
            (11 : Fin 27) rb)
          (10 : Fin 27) (faSum false b v.2.2.2.1 :: S (10 : Fin 27))⟩
      have hc₁l : cfg₁.l = some (14 : Fin 168) := rfl
      have hc₁stk9 : cfg₁.stk (9 : Fin 27) = [] := rfl
      have hc₁stk11 : cfg₁.stk (11 : Fin 27) = rb := rfl
      obtain ⟨k, c', horbit, hc'l⟩ := ih cfg₁ hc₁l hc₁stk9 hc₁stk11
      have hcomp : wlOrbit (k + 1) ⟨some (14 : Fin 168), v, S⟩ = some c' := by
        have h2 : (flip bind walkPhaseTM.step)^[1]
            (some ⟨some (14 : Fin 168), v, S⟩) = some cfg₁ := hstep₀
        have h3 : (flip bind walkPhaseTM.step)^[k] (some cfg₁) = some c' := horbit
        have h4 : (flip bind walkPhaseTM.step)^[k]
            ((flip bind walkPhaseTM.step)^[1]
              (some ⟨some (14 : Fin 168), v, S⟩)) = some c' :=
          Eq.trans (congrArg _ h2) h3
        have h1 : (flip bind walkPhaseTM.step)^[k + 1]
            (some ⟨some (14 : Fin 168), v, S⟩) =
          (flip bind walkPhaseTM.step)^[k]
            ((flip bind walkPhaseTM.step)^[1]
              (some ⟨some (14 : Fin 168), v, S⟩)) := by
          rw [Function.iterate_add, Function.comp_apply]
        exact Eq.trans h1 h4
      refine ⟨k + 1, c', hcomp, hc'l⟩
  | cons a ra ih =>
    intro ob
    cases ob with
    | nil =>
      intro cfg hL h9 h11
      rcases cfg with ⟨l0, v, S⟩
      have hl0 : l0 = some (14 : Fin 168) := by simpa using hL
      subst hl0
      have h9' : S (9 : Fin 27) = a :: ra := h9
      have h11' : S (11 : Fin 27) = [] := h11
      have hstep₀ := wl_adv_2_cons_nil_gen v a ra S h9' h11'
      let cfg₁ : walkPhaseTM.Cfg := ⟨some (14 : Fin 168),
        (some a, none, v.2.2.1, faCarry a false v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (Function.update S (9 : Fin 27) ra)
            (11 : Fin 27) [])
          (10 : Fin 27) (faSum a false v.2.2.2.1 :: S (10 : Fin 27))⟩
      have hc₁l : cfg₁.l = some (14 : Fin 168) := rfl
      have hc₁stk9 : cfg₁.stk (9 : Fin 27) = ra := rfl
      have hc₁stk11 : cfg₁.stk (11 : Fin 27) = [] := rfl
      obtain ⟨k, c', horbit, hc'l⟩ := ih [] cfg₁ hc₁l hc₁stk9 hc₁stk11
      have hcomp : wlOrbit (k + 1) ⟨some (14 : Fin 168), v, S⟩ = some c' := by
        have h2 : (flip bind walkPhaseTM.step)^[1]
            (some ⟨some (14 : Fin 168), v, S⟩) = some cfg₁ := hstep₀
        have h3 : (flip bind walkPhaseTM.step)^[k] (some cfg₁) = some c' := horbit
        have h4 : (flip bind walkPhaseTM.step)^[k]
            ((flip bind walkPhaseTM.step)^[1]
              (some ⟨some (14 : Fin 168), v, S⟩)) = some c' :=
          Eq.trans (congrArg _ h2) h3
        have h1 : (flip bind walkPhaseTM.step)^[k + 1]
            (some ⟨some (14 : Fin 168), v, S⟩) =
          (flip bind walkPhaseTM.step)^[k]
            ((flip bind walkPhaseTM.step)^[1]
              (some ⟨some (14 : Fin 168), v, S⟩)) := by
          rw [Function.iterate_add, Function.comp_apply]
        exact Eq.trans h1 h4
      refine ⟨k + 1, c', hcomp, hc'l⟩
    | cons b rb =>
      intro cfg hL h9 h11
      rcases cfg with ⟨l0, v, S⟩
      have hl0 : l0 = some (14 : Fin 168) := by simpa using hL
      subst hl0
      have h9' : S (9 : Fin 27) = a :: ra := h9
      have h11' : S (11 : Fin 27) = b :: rb := h11
      have hstep₀ := wl_adv_2_cons_cons_gen v a b ra rb S h9' h11'
      let cfg₁ : walkPhaseTM.Cfg := ⟨some (14 : Fin 168),
        (some a, some b, v.2.2.1, faCarry a b v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (Function.update S (9 : Fin 27) ra)
            (11 : Fin 27) rb)
          (10 : Fin 27) (faSum a b v.2.2.2.1 :: S (10 : Fin 27))⟩
      have hc₁l : cfg₁.l = some (14 : Fin 168) := rfl
      have hc₁stk9 : cfg₁.stk (9 : Fin 27) = ra := rfl
      have hc₁stk11 : cfg₁.stk (11 : Fin 27) = rb := rfl
      obtain ⟨k, c', horbit, hc'l⟩ := ih rb cfg₁ hc₁l hc₁stk9 hc₁stk11
      have hcomp : wlOrbit (k + 1) ⟨some (14 : Fin 168), v, S⟩ = some c' := by
        have h2 : (flip bind walkPhaseTM.step)^[1]
            (some ⟨some (14 : Fin 168), v, S⟩) = some cfg₁ := hstep₀
        have h3 : (flip bind walkPhaseTM.step)^[k] (some cfg₁) = some c' := horbit
        have h4 : (flip bind walkPhaseTM.step)^[k]
            ((flip bind walkPhaseTM.step)^[1]
              (some ⟨some (14 : Fin 168), v, S⟩)) = some c' :=
          Eq.trans (congrArg _ h2) h3
        have h1 : (flip bind walkPhaseTM.step)^[k + 1]
            (some ⟨some (14 : Fin 168), v, S⟩) =
          (flip bind walkPhaseTM.step)^[k]
            ((flip bind walkPhaseTM.step)^[1]
              (some ⟨some (14 : Fin 168), v, S⟩)) := by
          rw [Function.iterate_add, Function.comp_apply]
        exact Eq.trans h1 h4
      refine ⟨k + 1, c', hcomp, hc'l⟩

/-- **ADV_3 pass-to-21 iteration.** Twin of wl_adv_c_reaches_5 at label 20; exit FIN_3(21). -/
theorem wl_adv_3_reaches_21 : ∀ (oa ob : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (20 : Fin 168) →
      cfg.stk (9 : Fin 27) = oa → cfg.stk (11 : Fin 27) = ob →
      ∃ (k : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit k cfg = some c' ∧ c'.l = some (21 : Fin 168) := by
  intro oa
  induction oa with
  | nil =>
    intro ob
    induction ob with
    | nil =>
      intro cfg hL h9 h11
      rcases cfg with ⟨l0, v, S⟩
      have hl0 : l0 = some (20 : Fin 168) := by simpa using hL
      subst hl0
      have h9' : S (9 : Fin 27) = [] := h9
      have h11' : S (11 : Fin 27) = [] := h11
      have hstep := wl_adv_3_both_nil_gen v S h9' h11'
      refine ⟨1, ⟨some (21 : Fin 168), (none, none, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update (Function.update S (9 : Fin 27) []) (11 : Fin 27) []⟩, ?_, rfl⟩
      have hpeel : (flip bind walkPhaseTM.step)^[1]
          (some ⟨some (20 : Fin 168), v, S⟩) =
        walkPhaseTM.step ⟨some (20 : Fin 168), v, S⟩ := rfl
      show (flip bind walkPhaseTM.step)^[1]
          (some ⟨some (20 : Fin 168), v, S⟩) = _
      rw [hpeel, hstep]
    | cons b rb ih =>
      intro cfg hL h9 h11
      rcases cfg with ⟨l0, v, S⟩
      have hl0 : l0 = some (20 : Fin 168) := by simpa using hL
      subst hl0
      have h9' : S (9 : Fin 27) = [] := h9
      have h11' : S (11 : Fin 27) = b :: rb := h11
      have hstep₀ := wl_adv_3_nil_cons_gen v b rb S h9' h11'
      let cfg₁ : walkPhaseTM.Cfg := ⟨some (20 : Fin 168),
        (none, some b, v.2.2.1, faCarry false b v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (Function.update S (9 : Fin 27) [])
            (11 : Fin 27) rb)
          (10 : Fin 27) (faSum false b v.2.2.2.1 :: S (10 : Fin 27))⟩
      have hc₁l : cfg₁.l = some (20 : Fin 168) := rfl
      have hc₁stk9 : cfg₁.stk (9 : Fin 27) = [] := rfl
      have hc₁stk11 : cfg₁.stk (11 : Fin 27) = rb := rfl
      obtain ⟨k, c', horbit, hc'l⟩ := ih cfg₁ hc₁l hc₁stk9 hc₁stk11
      have hcomp : wlOrbit (k + 1) ⟨some (20 : Fin 168), v, S⟩ = some c' := by
        have h2 : (flip bind walkPhaseTM.step)^[1]
            (some ⟨some (20 : Fin 168), v, S⟩) = some cfg₁ := hstep₀
        have h3 : (flip bind walkPhaseTM.step)^[k] (some cfg₁) = some c' := horbit
        have h4 : (flip bind walkPhaseTM.step)^[k]
            ((flip bind walkPhaseTM.step)^[1]
              (some ⟨some (20 : Fin 168), v, S⟩)) = some c' :=
          Eq.trans (congrArg _ h2) h3
        have h1 : (flip bind walkPhaseTM.step)^[k + 1]
            (some ⟨some (20 : Fin 168), v, S⟩) =
          (flip bind walkPhaseTM.step)^[k]
            ((flip bind walkPhaseTM.step)^[1]
              (some ⟨some (20 : Fin 168), v, S⟩)) := by
          rw [Function.iterate_add, Function.comp_apply]
        exact Eq.trans h1 h4
      refine ⟨k + 1, c', hcomp, hc'l⟩
  | cons a ra ih =>
    intro ob
    cases ob with
    | nil =>
      intro cfg hL h9 h11
      rcases cfg with ⟨l0, v, S⟩
      have hl0 : l0 = some (20 : Fin 168) := by simpa using hL
      subst hl0
      have h9' : S (9 : Fin 27) = a :: ra := h9
      have h11' : S (11 : Fin 27) = [] := h11
      have hstep₀ := wl_adv_3_cons_nil_gen v a ra S h9' h11'
      let cfg₁ : walkPhaseTM.Cfg := ⟨some (20 : Fin 168),
        (some a, none, v.2.2.1, faCarry a false v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (Function.update S (9 : Fin 27) ra)
            (11 : Fin 27) [])
          (10 : Fin 27) (faSum a false v.2.2.2.1 :: S (10 : Fin 27))⟩
      have hc₁l : cfg₁.l = some (20 : Fin 168) := rfl
      have hc₁stk9 : cfg₁.stk (9 : Fin 27) = ra := rfl
      have hc₁stk11 : cfg₁.stk (11 : Fin 27) = [] := rfl
      obtain ⟨k, c', horbit, hc'l⟩ := ih [] cfg₁ hc₁l hc₁stk9 hc₁stk11
      have hcomp : wlOrbit (k + 1) ⟨some (20 : Fin 168), v, S⟩ = some c' := by
        have h2 : (flip bind walkPhaseTM.step)^[1]
            (some ⟨some (20 : Fin 168), v, S⟩) = some cfg₁ := hstep₀
        have h3 : (flip bind walkPhaseTM.step)^[k] (some cfg₁) = some c' := horbit
        have h4 : (flip bind walkPhaseTM.step)^[k]
            ((flip bind walkPhaseTM.step)^[1]
              (some ⟨some (20 : Fin 168), v, S⟩)) = some c' :=
          Eq.trans (congrArg _ h2) h3
        have h1 : (flip bind walkPhaseTM.step)^[k + 1]
            (some ⟨some (20 : Fin 168), v, S⟩) =
          (flip bind walkPhaseTM.step)^[k]
            ((flip bind walkPhaseTM.step)^[1]
              (some ⟨some (20 : Fin 168), v, S⟩)) := by
          rw [Function.iterate_add, Function.comp_apply]
        exact Eq.trans h1 h4
      refine ⟨k + 1, c', hcomp, hc'l⟩
    | cons b rb =>
      intro cfg hL h9 h11
      rcases cfg with ⟨l0, v, S⟩
      have hl0 : l0 = some (20 : Fin 168) := by simpa using hL
      subst hl0
      have h9' : S (9 : Fin 27) = a :: ra := h9
      have h11' : S (11 : Fin 27) = b :: rb := h11
      have hstep₀ := wl_adv_3_cons_cons_gen v a b ra rb S h9' h11'
      let cfg₁ : walkPhaseTM.Cfg := ⟨some (20 : Fin 168),
        (some a, some b, v.2.2.1, faCarry a b v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (Function.update S (9 : Fin 27) ra)
            (11 : Fin 27) rb)
          (10 : Fin 27) (faSum a b v.2.2.2.1 :: S (10 : Fin 27))⟩
      have hc₁l : cfg₁.l = some (20 : Fin 168) := rfl
      have hc₁stk9 : cfg₁.stk (9 : Fin 27) = ra := rfl
      have hc₁stk11 : cfg₁.stk (11 : Fin 27) = rb := rfl
      obtain ⟨k, c', horbit, hc'l⟩ := ih rb cfg₁ hc₁l hc₁stk9 hc₁stk11
      have hcomp : wlOrbit (k + 1) ⟨some (20 : Fin 168), v, S⟩ = some c' := by
        have h2 : (flip bind walkPhaseTM.step)^[1]
            (some ⟨some (20 : Fin 168), v, S⟩) = some cfg₁ := hstep₀
        have h3 : (flip bind walkPhaseTM.step)^[k] (some cfg₁) = some c' := horbit
        have h4 : (flip bind walkPhaseTM.step)^[k]
            ((flip bind walkPhaseTM.step)^[1]
              (some ⟨some (20 : Fin 168), v, S⟩)) = some c' :=
          Eq.trans (congrArg _ h2) h3
        have h1 : (flip bind walkPhaseTM.step)^[k + 1]
            (some ⟨some (20 : Fin 168), v, S⟩) =
          (flip bind walkPhaseTM.step)^[k]
            ((flip bind walkPhaseTM.step)^[1]
              (some ⟨some (20 : Fin 168), v, S⟩)) := by
          rw [Function.iterate_add, Function.comp_apply]
        exact Eq.trans h1 h4
      refine ⟨k + 1, c', hcomp, hc'l⟩

/-- **ADV_psv pass-to-34 iteration (PAIR INDUCTION, slots swapped).** From any config at label 33
    with P_sv@15 = oa and ACC@9 = ob, some orbit reaches FIN(34). Same outer/inner structure as
    wl_adv_c_reaches_5 with the source slots exchanged. -/
theorem wl_adv_psv_reaches_34 : ∀ (oa ob : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (33 : Fin 168) →
      cfg.stk (15 : Fin 27) = oa → cfg.stk (9 : Fin 27) = ob →
      ∃ (k : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit k cfg = some c' ∧ c'.l = some (34 : Fin 168) := by
  intro oa
  induction oa with
  | nil =>
    intro ob
    induction ob with
    | nil =>
      intro cfg hL h15 h9
      rcases cfg with ⟨l0, v, S⟩
      have hl0 : l0 = some (33 : Fin 168) := by simpa using hL
      subst hl0
      have h15' : S (15 : Fin 27) = [] := h15
      have h9' : S (9 : Fin 27) = [] := h9
      have hstep := wl_adv_psv_both_nil_gen v S h15' h9'
      refine ⟨1, ⟨some (34 : Fin 168), (none, none, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update (Function.update S (15 : Fin 27) []) (9 : Fin 27) []⟩, ?_, rfl⟩
      have hpeel : (flip bind walkPhaseTM.step)^[1]
          (some ⟨some (33 : Fin 168), v, S⟩) =
        walkPhaseTM.step ⟨some (33 : Fin 168), v, S⟩ := rfl
      show (flip bind walkPhaseTM.step)^[1]
          (some ⟨some (33 : Fin 168), v, S⟩) = _
      rw [hpeel, hstep]
    | cons b rb ih =>
      intro cfg hL h15 h9
      rcases cfg with ⟨l0, v, S⟩
      have hl0 : l0 = some (33 : Fin 168) := by simpa using hL
      subst hl0
      have h15' : S (15 : Fin 27) = [] := h15
      have h9' : S (9 : Fin 27) = b :: rb := h9
      have hstep₀ := wl_adv_psv_nil_cons_gen v b rb S h15' h9'
      let cfg₁ : walkPhaseTM.Cfg := ⟨some (33 : Fin 168),
        (none, some b, v.2.2.1, faCarry false b v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (Function.update S (15 : Fin 27) [])
            (9 : Fin 27) rb)
          (10 : Fin 27) (faSum false b v.2.2.2.1 :: S (10 : Fin 27))⟩
      have hc₁l : cfg₁.l = some (33 : Fin 168) := rfl
      have hc₁stk15 : cfg₁.stk (15 : Fin 27) = [] := rfl
      have hc₁stk9 : cfg₁.stk (9 : Fin 27) = rb := rfl
      obtain ⟨k, c', horbit, hc'l⟩ := ih cfg₁ hc₁l hc₁stk15 hc₁stk9
      have hcomp : wlOrbit (k + 1) ⟨some (33 : Fin 168), v, S⟩ = some c' := by
        have h2 : (flip bind walkPhaseTM.step)^[1]
            (some ⟨some (33 : Fin 168), v, S⟩) = some cfg₁ := hstep₀
        have h3 : (flip bind walkPhaseTM.step)^[k] (some cfg₁) = some c' := horbit
        have h4 : (flip bind walkPhaseTM.step)^[k]
            ((flip bind walkPhaseTM.step)^[1]
              (some ⟨some (33 : Fin 168), v, S⟩)) = some c' :=
          Eq.trans (congrArg _ h2) h3
        have h1 : (flip bind walkPhaseTM.step)^[k + 1]
            (some ⟨some (33 : Fin 168), v, S⟩) =
          (flip bind walkPhaseTM.step)^[k]
            ((flip bind walkPhaseTM.step)^[1]
              (some ⟨some (33 : Fin 168), v, S⟩)) := by
          rw [Function.iterate_add, Function.comp_apply]
        exact Eq.trans h1 h4
      refine ⟨k + 1, c', hcomp, hc'l⟩
  | cons a ra ih =>
    intro ob
    cases ob with
    | nil =>
      intro cfg hL h15 h9
      rcases cfg with ⟨l0, v, S⟩
      have hl0 : l0 = some (33 : Fin 168) := by simpa using hL
      subst hl0
      have h15' : S (15 : Fin 27) = a :: ra := h15
      have h9' : S (9 : Fin 27) = [] := h9
      have hstep₀ := wl_adv_psv_cons_nil_gen v a ra S h15' h9'
      let cfg₁ : walkPhaseTM.Cfg := ⟨some (33 : Fin 168),
        (some a, none, v.2.2.1, faCarry a false v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (Function.update S (15 : Fin 27) ra)
            (9 : Fin 27) [])
          (10 : Fin 27) (faSum a false v.2.2.2.1 :: S (10 : Fin 27))⟩
      have hc₁l : cfg₁.l = some (33 : Fin 168) := rfl
      have hc₁stk15 : cfg₁.stk (15 : Fin 27) = ra := rfl
      have hc₁stk9 : cfg₁.stk (9 : Fin 27) = [] := rfl
      obtain ⟨k, c', horbit, hc'l⟩ := ih [] cfg₁ hc₁l hc₁stk15 hc₁stk9
      have hcomp : wlOrbit (k + 1) ⟨some (33 : Fin 168), v, S⟩ = some c' := by
        have h2 : (flip bind walkPhaseTM.step)^[1]
            (some ⟨some (33 : Fin 168), v, S⟩) = some cfg₁ := hstep₀
        have h3 : (flip bind walkPhaseTM.step)^[k] (some cfg₁) = some c' := horbit
        have h4 : (flip bind walkPhaseTM.step)^[k]
            ((flip bind walkPhaseTM.step)^[1]
              (some ⟨some (33 : Fin 168), v, S⟩)) = some c' :=
          Eq.trans (congrArg _ h2) h3
        have h1 : (flip bind walkPhaseTM.step)^[k + 1]
            (some ⟨some (33 : Fin 168), v, S⟩) =
          (flip bind walkPhaseTM.step)^[k]
            ((flip bind walkPhaseTM.step)^[1]
              (some ⟨some (33 : Fin 168), v, S⟩)) := by
          rw [Function.iterate_add, Function.comp_apply]
        exact Eq.trans h1 h4
      refine ⟨k + 1, c', hcomp, hc'l⟩
    | cons b rb =>
      intro cfg hL h15 h9
      rcases cfg with ⟨l0, v, S⟩
      have hl0 : l0 = some (33 : Fin 168) := by simpa using hL
      subst hl0
      have h15' : S (15 : Fin 27) = a :: ra := h15
      have h9' : S (9 : Fin 27) = b :: rb := h9
      have hstep₀ := wl_adv_psv_cons_cons_gen v a b ra rb S h15' h9'
      let cfg₁ : walkPhaseTM.Cfg := ⟨some (33 : Fin 168),
        (some a, some b, v.2.2.1, faCarry a b v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (Function.update S (15 : Fin 27) ra)
            (9 : Fin 27) rb)
          (10 : Fin 27) (faSum a b v.2.2.2.1 :: S (10 : Fin 27))⟩
      have hc₁l : cfg₁.l = some (33 : Fin 168) := rfl
      have hc₁stk15 : cfg₁.stk (15 : Fin 27) = ra := rfl
      have hc₁stk9 : cfg₁.stk (9 : Fin 27) = rb := rfl
      obtain ⟨k, c', horbit, hc'l⟩ := ih rb cfg₁ hc₁l hc₁stk15 hc₁stk9
      have hcomp : wlOrbit (k + 1) ⟨some (33 : Fin 168), v, S⟩ = some c' := by
        have h2 : (flip bind walkPhaseTM.step)^[1]
            (some ⟨some (33 : Fin 168), v, S⟩) = some cfg₁ := hstep₀
        have h3 : (flip bind walkPhaseTM.step)^[k] (some cfg₁) = some c' := horbit
        have h4 : (flip bind walkPhaseTM.step)^[k]
            ((flip bind walkPhaseTM.step)^[1]
              (some ⟨some (33 : Fin 168), v, S⟩)) = some c' :=
          Eq.trans (congrArg _ h2) h3
        have h1 : (flip bind walkPhaseTM.step)^[k + 1]
            (some ⟨some (33 : Fin 168), v, S⟩) =
          (flip bind walkPhaseTM.step)^[k]
            ((flip bind walkPhaseTM.step)^[1]
              (some ⟨some (33 : Fin 168), v, S⟩)) := by
          rw [Function.iterate_add, Function.comp_apply]
        exact Eq.trans h1 h4
      refine ⟨k + 1, c', hcomp, hc'l⟩

#print axioms wl_adv_c_cons_cons_gen
#print axioms wl_adv_c_cons_nil_gen
#print axioms wl_adv_c_nil_cons_gen
#print axioms wl_adv_c_both_nil_gen
#print axioms wl_adv_1_cons_cons_gen
#print axioms wl_adv_1_cons_nil_gen
#print axioms wl_adv_1_nil_cons_gen
#print axioms wl_adv_1_both_nil_gen
#print axioms wl_adv_2_cons_cons_gen
#print axioms wl_adv_2_cons_nil_gen
#print axioms wl_adv_2_nil_cons_gen
#print axioms wl_adv_2_both_nil_gen
#print axioms wl_adv_3_cons_cons_gen
#print axioms wl_adv_3_cons_nil_gen
#print axioms wl_adv_3_nil_cons_gen
#print axioms wl_adv_3_both_nil_gen
#print axioms wl_adv_psv_cons_cons_gen
#print axioms wl_adv_psv_cons_nil_gen
#print axioms wl_adv_psv_nil_cons_gen
#print axioms wl_adv_psv_both_nil_gen
#print axioms wl_step32_cons
#print axioms wl_step32_nil
#print axioms wl_adv_c_reaches_5
#print axioms wl_adv_1_reaches_9
#print axioms wl_adv_2_reaches_15
#print axioms wl_adv_3_reaches_21
#print axioms wl_adv_psv_reaches_34

-- ================= B.2 inc 8l — conversion battery leg 4: P5 cycles + chain stitch → wl_prelude_reaches_mat =================
-- # Scratch probe — B.2 inc 8l: P5 cycles + chain stitch → wl_prelude_reaches_mat (battery leg 4)
--
-- Final conversion-battery increment (spec "Conversion battery scope", item 8l). The headline: from
-- any entry config (peel family), some orbit reaches MAT dispatch(36).
--
-- Structure discovered while scoping the cycle compositions: the QLOOP/PSV-LOOP inductions are on the
-- FUEL stack @8, and their IH must apply to the post-cycle config — which requires knowing that slot
-- @8 is invariant through the cycle bodies (ADV/FIN/FLIP never write it). The landed drain lemmas hide
-- that behind existentials, so the four cycle-body drains are RE-RUN with a third conjunct
-- `c'.stk 8 = cfg.stk 8` (the `_p8` family): every step tower avoids slot 8, so the conjunct threads
-- by rfl read-throughs. Composition uses `wl_orbit_add` (orbit N = some c → orbit (N+M) = orbit M c);
-- step-segment orbit-1 equations go through `wl_orbit_succ hstep 0` + `simpa [wlOrbit]` (the landed
-- idiom). FIN carry branches case-split the register (`rcases v with ⟨A, B, C, E, F⟩` — CCReg is an
-- abbrev of a right-nested product, WalkPhase.lean:31 — then `cases E`).
--
-- Declaration map (14):
-- - wl_step3_cons_gen — generic label-3 cons step fact (the landed wl_step3_cons is wlConvStk-shaped).
-- - _p8 family: wl_adv_c_reaches_5_p8, wl_flip_c_reaches_3_p8, wl_fin_flip_c_reaches_3_p8,
--   wl_qloop_reaches_7; wl_adv_psv_reaches_34_p8, wl_flip_psv_reaches_32_p8,
--   wl_fin_flip_psv_reaches_32_p8, wl_psv_loop_reaches_36.
-- - Round fin-flips (plain): wl_fin_flip_1_reaches_11, wl_fin_flip_2_reaches_17,
--   wl_fin_flip_3_reaches_23.
-- - wl_conv_chain_reaches_32 — 22-segment linear stitch 7 → 32.
-- - wl_prelude_reaches_mat — entry peel + QLOOP cycle + chain + PSV LOOP cycle → 36.
--
-- All existence-only per AC-5d. Gate note: reaching 36 lands at MAT dispatch, whose BLANK@26 gate is
-- discharged at global assembly (PEEL_BLANK(2) seeds @26 once; no prelude label after the peel writes
-- it — see wl_mat_cluster_reaches_159's docstring).

-- ================= generic QLOOP cons step fact =================

/-- **QLOOP cons step, generalized (label 3).** From any stack with FUEL@8 = b :: rest, one step
    pops the marker (reg.1 := some b), pushes a true digit onto S@11, resets the carry c4 := false,
    advances to ADV_c(4). The generic-S counterpart to the wlConvStk-shaped wl_step3_cons; the nil
    counterpart is wl_step3_nil. -/
theorem wl_step3_cons_gen (v : CCReg) (b : Bool) (rest : List Bool)
    (S : Fin 27 → List Bool) (h8 : S (8 : Fin 27) = b :: rest) :
    walkPhaseTM.step ⟨some (3 : Fin 168), v, S⟩ =
    some ⟨some (4 : Fin 168), (some b, v.2.1, v.2.2.1, false, v.2.2.2.2),
      Function.update (Function.update S (8 : Fin 27) rest)
        (11 : Fin 27) (true :: S (11 : Fin 27))⟩ := by
  have hupd : Function.update S (8 : Fin 27) (b :: rest) = S := by
    funext k
    by_cases hk : k = (8 : Fin 27) <;> simp [Function.update, hk, h8]
  rw [← hupd]
  rfl

-- ================= _p8 family: QLOOP cycle body =================

/-- **ADV_c pass-to-5 iteration, @8-preserving.** Twin of wl_adv_c_reaches_5 with a third conjunct:
    the post-pass config's FUEL@8 is unchanged (every ADV_c step tower writes only slots 9/10/11).
    Needed by the QLOOP cycle induction, whose IH applies at label 3 and must see @8 = rest. -/
theorem wl_adv_c_reaches_5_p8 : ∀ (oa ob : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (4 : Fin 168) →
      cfg.stk (9 : Fin 27) = oa → cfg.stk (11 : Fin 27) = ob →
      ∃ (k : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit k cfg = some c' ∧ c'.l = some (5 : Fin 168) ∧
        c'.stk (8 : Fin 27) = cfg.stk (8 : Fin 27) := by
  intro oa
  induction oa with
  | nil =>
    intro ob
    induction ob with
    | nil =>
      intro cfg hL h9 h11
      rcases cfg with ⟨l0, v, S⟩
      have hl0 : l0 = some (4 : Fin 168) := by simpa using hL
      subst hl0
      have h9' : S (9 : Fin 27) = [] := h9
      have h11' : S (11 : Fin 27) = [] := h11
      have hstep := wl_adv_c_both_nil_gen v S h9' h11'
      refine ⟨1, ⟨some (5 : Fin 168), (none, none, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update (Function.update S (9 : Fin 27) []) (11 : Fin 27) []⟩, ?_, rfl, rfl⟩
      have hpeel : (flip bind walkPhaseTM.step)^[1]
          (some ⟨some (4 : Fin 168), v, S⟩) =
        walkPhaseTM.step ⟨some (4 : Fin 168), v, S⟩ := rfl
      show (flip bind walkPhaseTM.step)^[1]
          (some ⟨some (4 : Fin 168), v, S⟩) = _
      rw [hpeel, hstep]
    | cons b rb ih =>
      intro cfg hL h9 h11
      rcases cfg with ⟨l0, v, S⟩
      have hl0 : l0 = some (4 : Fin 168) := by simpa using hL
      subst hl0
      have h9' : S (9 : Fin 27) = [] := h9
      have h11' : S (11 : Fin 27) = b :: rb := h11
      have hstep₀ := wl_adv_c_nil_cons_gen v b rb S h9' h11'
      let cfg₁ : walkPhaseTM.Cfg := ⟨some (4 : Fin 168),
        (none, some b, v.2.2.1, faCarry false b v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (Function.update S (9 : Fin 27) [])
            (11 : Fin 27) rb)
          (10 : Fin 27) (faSum false b v.2.2.2.1 :: S (10 : Fin 27))⟩
      have hc₁l : cfg₁.l = some (4 : Fin 168) := rfl
      have hc₁stk9 : cfg₁.stk (9 : Fin 27) = [] := rfl
      have hc₁stk11 : cfg₁.stk (11 : Fin 27) = rb := rfl
      obtain ⟨k, c', horbit, hc'l, hp8⟩ := ih cfg₁ hc₁l hc₁stk9 hc₁stk11
      have hcomp : wlOrbit (k + 1) ⟨some (4 : Fin 168), v, S⟩ = some c' := by
        have h2 : (flip bind walkPhaseTM.step)^[1]
            (some ⟨some (4 : Fin 168), v, S⟩) = some cfg₁ := hstep₀
        have h3 : (flip bind walkPhaseTM.step)^[k] (some cfg₁) = some c' := horbit
        have h4 : (flip bind walkPhaseTM.step)^[k]
            ((flip bind walkPhaseTM.step)^[1]
              (some ⟨some (4 : Fin 168), v, S⟩)) = some c' :=
          Eq.trans (congrArg _ h2) h3
        have h1 : (flip bind walkPhaseTM.step)^[k + 1]
            (some ⟨some (4 : Fin 168), v, S⟩) =
          (flip bind walkPhaseTM.step)^[k]
            ((flip bind walkPhaseTM.step)^[1]
              (some ⟨some (4 : Fin 168), v, S⟩)) := by
          rw [Function.iterate_add, Function.comp_apply]
        exact Eq.trans h1 h4
      refine ⟨k + 1, c', hcomp, hc'l, hp8⟩
  | cons a ra ih =>
    intro ob
    cases ob with
    | nil =>
      intro cfg hL h9 h11
      rcases cfg with ⟨l0, v, S⟩
      have hl0 : l0 = some (4 : Fin 168) := by simpa using hL
      subst hl0
      have h9' : S (9 : Fin 27) = a :: ra := h9
      have h11' : S (11 : Fin 27) = [] := h11
      have hstep₀ := wl_adv_c_cons_nil_gen v a ra S h9' h11'
      let cfg₁ : walkPhaseTM.Cfg := ⟨some (4 : Fin 168),
        (some a, none, v.2.2.1, faCarry a false v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (Function.update S (9 : Fin 27) ra)
            (11 : Fin 27) [])
          (10 : Fin 27) (faSum a false v.2.2.2.1 :: S (10 : Fin 27))⟩
      have hc₁l : cfg₁.l = some (4 : Fin 168) := rfl
      have hc₁stk9 : cfg₁.stk (9 : Fin 27) = ra := rfl
      have hc₁stk11 : cfg₁.stk (11 : Fin 27) = [] := rfl
      obtain ⟨k, c', horbit, hc'l, hp8⟩ := ih [] cfg₁ hc₁l hc₁stk9 hc₁stk11
      have hcomp : wlOrbit (k + 1) ⟨some (4 : Fin 168), v, S⟩ = some c' := by
        have h2 : (flip bind walkPhaseTM.step)^[1]
            (some ⟨some (4 : Fin 168), v, S⟩) = some cfg₁ := hstep₀
        have h3 : (flip bind walkPhaseTM.step)^[k] (some cfg₁) = some c' := horbit
        have h4 : (flip bind walkPhaseTM.step)^[k]
            ((flip bind walkPhaseTM.step)^[1]
              (some ⟨some (4 : Fin 168), v, S⟩)) = some c' :=
          Eq.trans (congrArg _ h2) h3
        have h1 : (flip bind walkPhaseTM.step)^[k + 1]
            (some ⟨some (4 : Fin 168), v, S⟩) =
          (flip bind walkPhaseTM.step)^[k]
            ((flip bind walkPhaseTM.step)^[1]
              (some ⟨some (4 : Fin 168), v, S⟩)) := by
          rw [Function.iterate_add, Function.comp_apply]
        exact Eq.trans h1 h4
      refine ⟨k + 1, c', hcomp, hc'l, hp8⟩
    | cons b rb =>
      intro cfg hL h9 h11
      rcases cfg with ⟨l0, v, S⟩
      have hl0 : l0 = some (4 : Fin 168) := by simpa using hL
      subst hl0
      have h9' : S (9 : Fin 27) = a :: ra := h9
      have h11' : S (11 : Fin 27) = b :: rb := h11
      have hstep₀ := wl_adv_c_cons_cons_gen v a b ra rb S h9' h11'
      let cfg₁ : walkPhaseTM.Cfg := ⟨some (4 : Fin 168),
        (some a, some b, v.2.2.1, faCarry a b v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (Function.update S (9 : Fin 27) ra)
            (11 : Fin 27) rb)
          (10 : Fin 27) (faSum a b v.2.2.2.1 :: S (10 : Fin 27))⟩
      have hc₁l : cfg₁.l = some (4 : Fin 168) := rfl
      have hc₁stk9 : cfg₁.stk (9 : Fin 27) = ra := rfl
      have hc₁stk11 : cfg₁.stk (11 : Fin 27) = rb := rfl
      obtain ⟨k, c', horbit, hc'l, hp8⟩ := ih rb cfg₁ hc₁l hc₁stk9 hc₁stk11
      have hcomp : wlOrbit (k + 1) ⟨some (4 : Fin 168), v, S⟩ = some c' := by
        have h2 : (flip bind walkPhaseTM.step)^[1]
            (some ⟨some (4 : Fin 168), v, S⟩) = some cfg₁ := hstep₀
        have h3 : (flip bind walkPhaseTM.step)^[k] (some cfg₁) = some c' := horbit
        have h4 : (flip bind walkPhaseTM.step)^[k]
            ((flip bind walkPhaseTM.step)^[1]
              (some ⟨some (4 : Fin 168), v, S⟩)) = some c' :=
          Eq.trans (congrArg _ h2) h3
        have h1 : (flip bind walkPhaseTM.step)^[k + 1]
            (some ⟨some (4 : Fin 168), v, S⟩) =
          (flip bind walkPhaseTM.step)^[k]
            ((flip bind walkPhaseTM.step)^[1]
              (some ⟨some (4 : Fin 168), v, S⟩)) := by
          rw [Function.iterate_add, Function.comp_apply]
        exact Eq.trans h1 h4
      refine ⟨k + 1, c', hcomp, hc'l, hp8⟩

/-- **FLIP_c drain-to-3 iteration, @8-preserving.** Twin of wl_flip_c_reaches_3 with the third
    conjunct (every FLIP_c step tower writes only slots 9/10). -/
theorem wl_flip_c_reaches_3_p8 : ∀ (o : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (6 : Fin 168) → cfg.stk (10 : Fin 27) = o →
      ∃ (k : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit k cfg = some c' ∧ c'.l = some (3 : Fin 168) ∧
        c'.stk (8 : Fin 27) = cfg.stk (8 : Fin 27) := by
  intro o
  induction o with
  | nil =>
    intro cfg hL hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (6 : Fin 168) := by simpa using hL
    subst hl0
    have h10' : S (10 : Fin 27) = [] := hstk
    have hstep := wl_flip_c_none_gen v S h10'
    refine ⟨1, ⟨some (3 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update S (10 : Fin 27) []⟩, ?_, rfl, rfl⟩
    have hpeel : (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (6 : Fin 168), v, S⟩) =
      walkPhaseTM.step ⟨some (6 : Fin 168), v, S⟩ := rfl
    show (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (6 : Fin 168), v, S⟩) = _
    rw [hpeel, hstep]
  | cons b rest ih =>
    intro cfg hL hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (6 : Fin 168) := by simpa using hL
    subst hl0
    have h10' : S (10 : Fin 27) = b :: rest := hstk
    have hstep₀ := wl_flip_c_some_gen v b rest S h10'
    let cfg₁ : walkPhaseTM.Cfg := ⟨some (6 : Fin 168),
      (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update (Function.update S (10 : Fin 27) rest)
        (9 : Fin 27) (b :: S (9 : Fin 27))⟩
    have hc₁l : cfg₁.l = some (6 : Fin 168) := rfl
    have hc₁stk : cfg₁.stk (10 : Fin 27) = rest := rfl
    obtain ⟨k, c', horbit, hc'l, hp8⟩ := ih cfg₁ hc₁l hc₁stk
    have hcomp : wlOrbit (k + 1) ⟨some (6 : Fin 168), v, S⟩ = some c' := by
      have h2 : (flip bind walkPhaseTM.step)^[1]
          (some ⟨some (6 : Fin 168), v, S⟩) = some cfg₁ := hstep₀
      have h3 : (flip bind walkPhaseTM.step)^[k] (some cfg₁) = some c' := horbit
      have h4 : (flip bind walkPhaseTM.step)^[k]
          ((flip bind walkPhaseTM.step)^[1]
            (some ⟨some (6 : Fin 168), v, S⟩)) = some c' :=
        Eq.trans (congrArg _ h2) h3
      have h1 : (flip bind walkPhaseTM.step)^[k + 1]
          (some ⟨some (6 : Fin 168), v, S⟩) =
        (flip bind walkPhaseTM.step)^[k]
          ((flip bind walkPhaseTM.step)^[1]
            (some ⟨some (6 : Fin 168), v, S⟩)) := by
        rw [Function.iterate_add, Function.comp_apply]
      exact Eq.trans h1 h4
    refine ⟨k + 1, c', hcomp, hc'l, hp8⟩

/-- **FIN_c + FLIP_c composed, @8-preserving.** From any config at FIN_c(5), some orbit reaches the
    QLOOP head(3) with FUEL@8 unchanged. The register's carry bit is case-split (CCReg is a
    right-nested product abbrev); both branches then run wl_flip_c_reaches_3_p8. -/
theorem wl_fin_flip_c_reaches_3_p8 : ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (5 : Fin 168) →
    ∃ (k : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit k cfg = some c' ∧ c'.l = some (3 : Fin 168) ∧
      c'.stk (8 : Fin 27) = cfg.stk (8 : Fin 27) := by
  intro cfg hL
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (5 : Fin 168) := by simpa using hL
  subst hl0
  rcases v with ⟨A, B, C, E, F⟩
  cases E with
  | false =>
    have hstep₀ := wl_step5_false A B C F S
    obtain ⟨k₂, c₃, h₃, hc₃l, hp₃⟩ :=
      wl_flip_c_reaches_3_p8 (S (10 : Fin 27))
        ⟨some (6 : Fin 168), (A, B, C, false, F), S⟩ rfl rfl
    have hcomp : wlOrbit (1 + k₂) ⟨some (5 : Fin 168), (A, B, C, false, F), S⟩ = some c₃ := by
      have hp : wlOrbit 1 ⟨some (5 : Fin 168), (A, B, C, false, F), S⟩ =
          some ⟨some (6 : Fin 168), (A, B, C, false, F), S⟩ := by
        have hp' := wl_orbit_succ hstep₀ 0
        simpa [wlOrbit] using hp'
      rw [wl_orbit_add hp, h₃]
    exact ⟨1 + k₂, c₃, hcomp, hc₃l, hp₃⟩
  | true =>
    have hstep₀ := wl_step5_true A B C F S
    obtain ⟨k₂, c₃, h₃, hc₃l, hp₃⟩ :=
      wl_flip_c_reaches_3_p8 (true :: S (10 : Fin 27))
        ⟨some (6 : Fin 168), (A, B, C, true, F),
          Function.update S (10 : Fin 27) (true :: S (10 : Fin 27))⟩ rfl rfl
    have hcomp : wlOrbit (1 + k₂) ⟨some (5 : Fin 168), (A, B, C, true, F), S⟩ = some c₃ := by
      have hp : wlOrbit 1 ⟨some (5 : Fin 168), (A, B, C, true, F), S⟩ =
          some ⟨some (6 : Fin 168), (A, B, C, true, F),
            Function.update S (10 : Fin 27) (true :: S (10 : Fin 27))⟩ := by
        have hp' := wl_orbit_succ hstep₀ 0
        simpa [wlOrbit] using hp'
      rw [wl_orbit_add hp, h₃]
    exact ⟨1 + k₂, c₃, hcomp, hc₃l, hp₃⟩

/-- **QLOOP cycle-to-7 (fuel induction).** From any config at QLOOP(3) with FUEL@8 = o, some orbit
    reaches INC1(7). Induction on `o`: nil = the exhaustion step; cons = one full cycle iteration —
    QLOOP cons step → ADV_c drain → FIN_c+FLIP_c composed (all @8-preserving), landing back at the
    cycle head with @8 = rest, then the IH. -/
theorem wl_qloop_reaches_7 : ∀ (o : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (3 : Fin 168) → cfg.stk (8 : Fin 27) = o →
      ∃ (k : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit k cfg = some c' ∧ c'.l = some (7 : Fin 168) := by
  intro o
  induction o with
  | nil =>
    intro cfg hL h8
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (3 : Fin 168) := by simpa using hL
    subst hl0
    have hstep := wl_step3_nil v S h8
    refine ⟨1, ⟨some (7 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update S (8 : Fin 27) []⟩, ?_, rfl⟩
    have hpeel : (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (3 : Fin 168), v, S⟩) =
      walkPhaseTM.step ⟨some (3 : Fin 168), v, S⟩ := rfl
    show (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (3 : Fin 168), v, S⟩) = _
    rw [hpeel, hstep]
  | cons b rest ih =>
    intro cfg hL h8
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (3 : Fin 168) := by simpa using hL
    subst hl0
    have hstep₀ := wl_step3_cons_gen v b rest S h8
    let cfg₁ : walkPhaseTM.Cfg := ⟨some (4 : Fin 168),
      (some b, v.2.1, v.2.2.1, false, v.2.2.2.2),
      Function.update (Function.update S (8 : Fin 27) rest)
        (11 : Fin 27) (true :: S (11 : Fin 27))⟩
    have hc₁l : cfg₁.l = some (4 : Fin 168) := rfl
    obtain ⟨k₁, c₂, h₂, hc₂l, hp₂⟩ :=
      wl_adv_c_reaches_5_p8 (cfg₁.stk (9 : Fin 27)) (cfg₁.stk (11 : Fin 27)) cfg₁ hc₁l rfl rfl
    obtain ⟨k₃, c₃, h₃, hc₃l, hp₃⟩ := wl_fin_flip_c_reaches_3_p8 c₂ hc₂l
    have hp₁ : wlOrbit 1 ⟨some (3 : Fin 168), v, S⟩ = some cfg₁ := by
      have hp' := wl_orbit_succ hstep₀ 0
      simpa [wlOrbit] using hp'
    have hN₂ : wlOrbit (1 + k₁) ⟨some (3 : Fin 168), v, S⟩ = some c₂ := by
      rw [wl_orbit_add hp₁, h₂]
    have hN₃ : wlOrbit (1 + k₁ + k₃) ⟨some (3 : Fin 168), v, S⟩ = some c₃ := by
      rw [wl_orbit_add hN₂, h₃]
    have hc₁stk8 : cfg₁.stk (8 : Fin 27) = rest := rfl
    have hc₃stk : c₃.stk (8 : Fin 27) = rest := by rw [hp₃, hp₂, hc₁stk8]
    obtain ⟨k₄, c₄, h₄, hc₄l⟩ := ih c₃ hc₃l hc₃stk
    have hN₄ : wlOrbit (1 + k₁ + k₃ + k₄) ⟨some (3 : Fin 168), v, S⟩ = some c₄ := by
      rw [wl_orbit_add hN₃, h₄]
    exact ⟨1 + k₁ + k₃ + k₄, c₄, hN₄, hc₄l⟩

-- ================= _p8 family: PSV LOOP cycle body =================

/-- **ADV_psv pass-to-34 iteration, @8-preserving.** Twin of wl_adv_c_reaches_5_p8 with the slots
    swapped (a from P_sv@15, b from ACC@9); every step tower writes only slots 9/10/15. -/
theorem wl_adv_psv_reaches_34_p8 : ∀ (oa ob : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (33 : Fin 168) →
      cfg.stk (15 : Fin 27) = oa → cfg.stk (9 : Fin 27) = ob →
      ∃ (k : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit k cfg = some c' ∧ c'.l = some (34 : Fin 168) ∧
        c'.stk (8 : Fin 27) = cfg.stk (8 : Fin 27) := by
  intro oa
  induction oa with
  | nil =>
    intro ob
    induction ob with
    | nil =>
      intro cfg hL h15 h9
      rcases cfg with ⟨l0, v, S⟩
      have hl0 : l0 = some (33 : Fin 168) := by simpa using hL
      subst hl0
      have h15' : S (15 : Fin 27) = [] := h15
      have h9' : S (9 : Fin 27) = [] := h9
      have hstep := wl_adv_psv_both_nil_gen v S h15' h9'
      refine ⟨1, ⟨some (34 : Fin 168), (none, none, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update (Function.update S (15 : Fin 27) []) (9 : Fin 27) []⟩, ?_, rfl, rfl⟩
      have hpeel : (flip bind walkPhaseTM.step)^[1]
          (some ⟨some (33 : Fin 168), v, S⟩) =
        walkPhaseTM.step ⟨some (33 : Fin 168), v, S⟩ := rfl
      show (flip bind walkPhaseTM.step)^[1]
          (some ⟨some (33 : Fin 168), v, S⟩) = _
      rw [hpeel, hstep]
    | cons b rb ih =>
      intro cfg hL h15 h9
      rcases cfg with ⟨l0, v, S⟩
      have hl0 : l0 = some (33 : Fin 168) := by simpa using hL
      subst hl0
      have h15' : S (15 : Fin 27) = [] := h15
      have h9' : S (9 : Fin 27) = b :: rb := h9
      have hstep₀ := wl_adv_psv_nil_cons_gen v b rb S h15' h9'
      let cfg₁ : walkPhaseTM.Cfg := ⟨some (33 : Fin 168),
        (none, some b, v.2.2.1, faCarry false b v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (Function.update S (15 : Fin 27) [])
            (9 : Fin 27) rb)
          (10 : Fin 27) (faSum false b v.2.2.2.1 :: S (10 : Fin 27))⟩
      have hc₁l : cfg₁.l = some (33 : Fin 168) := rfl
      have hc₁stk15 : cfg₁.stk (15 : Fin 27) = [] := rfl
      have hc₁stk9 : cfg₁.stk (9 : Fin 27) = rb := rfl
      obtain ⟨k, c', horbit, hc'l, hp8⟩ := ih cfg₁ hc₁l hc₁stk15 hc₁stk9
      have hcomp : wlOrbit (k + 1) ⟨some (33 : Fin 168), v, S⟩ = some c' := by
        have h2 : (flip bind walkPhaseTM.step)^[1]
            (some ⟨some (33 : Fin 168), v, S⟩) = some cfg₁ := hstep₀
        have h3 : (flip bind walkPhaseTM.step)^[k] (some cfg₁) = some c' := horbit
        have h4 : (flip bind walkPhaseTM.step)^[k]
            ((flip bind walkPhaseTM.step)^[1]
              (some ⟨some (33 : Fin 168), v, S⟩)) = some c' :=
          Eq.trans (congrArg _ h2) h3
        have h1 : (flip bind walkPhaseTM.step)^[k + 1]
            (some ⟨some (33 : Fin 168), v, S⟩) =
          (flip bind walkPhaseTM.step)^[k]
            ((flip bind walkPhaseTM.step)^[1]
              (some ⟨some (33 : Fin 168), v, S⟩)) := by
          rw [Function.iterate_add, Function.comp_apply]
        exact Eq.trans h1 h4
      refine ⟨k + 1, c', hcomp, hc'l, hp8⟩
  | cons a ra ih =>
    intro ob
    cases ob with
    | nil =>
      intro cfg hL h15 h9
      rcases cfg with ⟨l0, v, S⟩
      have hl0 : l0 = some (33 : Fin 168) := by simpa using hL
      subst hl0
      have h15' : S (15 : Fin 27) = a :: ra := h15
      have h9' : S (9 : Fin 27) = [] := h9
      have hstep₀ := wl_adv_psv_cons_nil_gen v a ra S h15' h9'
      let cfg₁ : walkPhaseTM.Cfg := ⟨some (33 : Fin 168),
        (some a, none, v.2.2.1, faCarry a false v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (Function.update S (15 : Fin 27) ra)
            (9 : Fin 27) [])
          (10 : Fin 27) (faSum a false v.2.2.2.1 :: S (10 : Fin 27))⟩
      have hc₁l : cfg₁.l = some (33 : Fin 168) := rfl
      have hc₁stk15 : cfg₁.stk (15 : Fin 27) = ra := rfl
      have hc₁stk9 : cfg₁.stk (9 : Fin 27) = [] := rfl
      obtain ⟨k, c', horbit, hc'l, hp8⟩ := ih [] cfg₁ hc₁l hc₁stk15 hc₁stk9
      have hcomp : wlOrbit (k + 1) ⟨some (33 : Fin 168), v, S⟩ = some c' := by
        have h2 : (flip bind walkPhaseTM.step)^[1]
            (some ⟨some (33 : Fin 168), v, S⟩) = some cfg₁ := hstep₀
        have h3 : (flip bind walkPhaseTM.step)^[k] (some cfg₁) = some c' := horbit
        have h4 : (flip bind walkPhaseTM.step)^[k]
            ((flip bind walkPhaseTM.step)^[1]
              (some ⟨some (33 : Fin 168), v, S⟩)) = some c' :=
          Eq.trans (congrArg _ h2) h3
        have h1 : (flip bind walkPhaseTM.step)^[k + 1]
            (some ⟨some (33 : Fin 168), v, S⟩) =
          (flip bind walkPhaseTM.step)^[k]
            ((flip bind walkPhaseTM.step)^[1]
              (some ⟨some (33 : Fin 168), v, S⟩)) := by
          rw [Function.iterate_add, Function.comp_apply]
        exact Eq.trans h1 h4
      refine ⟨k + 1, c', hcomp, hc'l, hp8⟩
    | cons b rb =>
      intro cfg hL h15 h9
      rcases cfg with ⟨l0, v, S⟩
      have hl0 : l0 = some (33 : Fin 168) := by simpa using hL
      subst hl0
      have h15' : S (15 : Fin 27) = a :: ra := h15
      have h9' : S (9 : Fin 27) = b :: rb := h9
      have hstep₀ := wl_adv_psv_cons_cons_gen v a b ra rb S h15' h9'
      let cfg₁ : walkPhaseTM.Cfg := ⟨some (33 : Fin 168),
        (some a, some b, v.2.2.1, faCarry a b v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (Function.update S (15 : Fin 27) ra)
            (9 : Fin 27) rb)
          (10 : Fin 27) (faSum a b v.2.2.2.1 :: S (10 : Fin 27))⟩
      have hc₁l : cfg₁.l = some (33 : Fin 168) := rfl
      have hc₁stk15 : cfg₁.stk (15 : Fin 27) = ra := rfl
      have hc₁stk9 : cfg₁.stk (9 : Fin 27) = rb := rfl
      obtain ⟨k, c', horbit, hc'l, hp8⟩ := ih rb cfg₁ hc₁l hc₁stk15 hc₁stk9
      have hcomp : wlOrbit (k + 1) ⟨some (33 : Fin 168), v, S⟩ = some c' := by
        have h2 : (flip bind walkPhaseTM.step)^[1]
            (some ⟨some (33 : Fin 168), v, S⟩) = some cfg₁ := hstep₀
        have h3 : (flip bind walkPhaseTM.step)^[k] (some cfg₁) = some c' := horbit
        have h4 : (flip bind walkPhaseTM.step)^[k]
            ((flip bind walkPhaseTM.step)^[1]
              (some ⟨some (33 : Fin 168), v, S⟩)) = some c' :=
          Eq.trans (congrArg _ h2) h3
        have h1 : (flip bind walkPhaseTM.step)^[k + 1]
            (some ⟨some (33 : Fin 168), v, S⟩) =
          (flip bind walkPhaseTM.step)^[k]
            ((flip bind walkPhaseTM.step)^[1]
              (some ⟨some (33 : Fin 168), v, S⟩)) := by
          rw [Function.iterate_add, Function.comp_apply]
        exact Eq.trans h1 h4
      refine ⟨k + 1, c', hcomp, hc'l, hp8⟩

/-- **FLIP_psv drain-to-32 iteration, @8-preserving.** Twin of wl_flip_c_reaches_3_p8 for the PSV
    derivation (label 35 → LOOP(32); every step tower writes only slots 9/10… and 15 on exhaustion —
    all avoid slot 8). -/
theorem wl_flip_psv_reaches_32_p8 : ∀ (o : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (35 : Fin 168) → cfg.stk (10 : Fin 27) = o →
      ∃ (k : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit k cfg = some c' ∧ c'.l = some (32 : Fin 168) ∧
        c'.stk (8 : Fin 27) = cfg.stk (8 : Fin 27) := by
  intro o
  induction o with
  | nil =>
    intro cfg hL hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (35 : Fin 168) := by simpa using hL
    subst hl0
    have h10' : S (10 : Fin 27) = [] := hstk
    have hstep := wl_flip_psv_none_gen v S h10'
    refine ⟨1, ⟨some (32 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update S (10 : Fin 27) []⟩, ?_, rfl, rfl⟩
    have hpeel : (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (35 : Fin 168), v, S⟩) =
      walkPhaseTM.step ⟨some (35 : Fin 168), v, S⟩ := rfl
    show (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (35 : Fin 168), v, S⟩) = _
    rw [hpeel, hstep]
  | cons b rest ih =>
    intro cfg hL hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (35 : Fin 168) := by simpa using hL
    subst hl0
    have h10' : S (10 : Fin 27) = b :: rest := hstk
    have hstep₀ := wl_flip_psv_some_gen v b rest S h10'
    let cfg₁ : walkPhaseTM.Cfg := ⟨some (35 : Fin 168),
      (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update (Function.update S (10 : Fin 27) rest)
        (15 : Fin 27) (b :: S (15 : Fin 27))⟩
    have hc₁l : cfg₁.l = some (35 : Fin 168) := rfl
    have hc₁stk : cfg₁.stk (10 : Fin 27) = rest := rfl
    obtain ⟨k, c', horbit, hc'l, hp8⟩ := ih cfg₁ hc₁l hc₁stk
    have hcomp : wlOrbit (k + 1) ⟨some (35 : Fin 168), v, S⟩ = some c' := by
      have h2 : (flip bind walkPhaseTM.step)^[1]
          (some ⟨some (35 : Fin 168), v, S⟩) = some cfg₁ := hstep₀
      have h3 : (flip bind walkPhaseTM.step)^[k] (some cfg₁) = some c' := horbit
      have h4 : (flip bind walkPhaseTM.step)^[k]
          ((flip bind walkPhaseTM.step)^[1]
            (some ⟨some (35 : Fin 168), v, S⟩)) = some c' :=
        Eq.trans (congrArg _ h2) h3
      have h1 : (flip bind walkPhaseTM.step)^[k + 1]
          (some ⟨some (35 : Fin 168), v, S⟩) =
        (flip bind walkPhaseTM.step)^[k]
          ((flip bind walkPhaseTM.step)^[1]
            (some ⟨some (35 : Fin 168), v, S⟩)) := by
        rw [Function.iterate_add, Function.comp_apply]
      exact Eq.trans h1 h4
    refine ⟨k + 1, c', hcomp, hc'l, hp8⟩

/-- **FIN + FLIP (PSV) composed, @8-preserving.** From any config at FIN(34), some orbit reaches the
    LOOP head(32) with FUEL@8 unchanged. -/
theorem wl_fin_flip_psv_reaches_32_p8 : ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (34 : Fin 168) →
    ∃ (k : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit k cfg = some c' ∧ c'.l = some (32 : Fin 168) ∧
      c'.stk (8 : Fin 27) = cfg.stk (8 : Fin 27) := by
  intro cfg hL
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (34 : Fin 168) := by simpa using hL
  subst hl0
  rcases v with ⟨A, B, C, E, F⟩
  cases E with
  | false =>
    have hstep₀ := wl_step34_false A B C F S
    obtain ⟨k₂, c₃, h₃, hc₃l, hp₃⟩ :=
      wl_flip_psv_reaches_32_p8 (S (10 : Fin 27))
        ⟨some (35 : Fin 168), (A, B, C, false, F), S⟩ rfl rfl
    have hcomp : wlOrbit (1 + k₂) ⟨some (34 : Fin 168), (A, B, C, false, F), S⟩ = some c₃ := by
      have hp : wlOrbit 1 ⟨some (34 : Fin 168), (A, B, C, false, F), S⟩ =
          some ⟨some (35 : Fin 168), (A, B, C, false, F), S⟩ := by
        have hp' := wl_orbit_succ hstep₀ 0
        simpa [wlOrbit] using hp'
      rw [wl_orbit_add hp, h₃]
    exact ⟨1 + k₂, c₃, hcomp, hc₃l, hp₃⟩
  | true =>
    have hstep₀ := wl_step34_true A B C F S
    obtain ⟨k₂, c₃, h₃, hc₃l, hp₃⟩ :=
      wl_flip_psv_reaches_32_p8 (true :: S (10 : Fin 27))
        ⟨some (35 : Fin 168), (A, B, C, true, F),
          Function.update S (10 : Fin 27) (true :: S (10 : Fin 27))⟩ rfl rfl
    have hcomp : wlOrbit (1 + k₂) ⟨some (34 : Fin 168), (A, B, C, true, F), S⟩ = some c₃ := by
      have hp : wlOrbit 1 ⟨some (34 : Fin 168), (A, B, C, true, F), S⟩ =
          some ⟨some (35 : Fin 168), (A, B, C, true, F),
            Function.update S (10 : Fin 27) (true :: S (10 : Fin 27))⟩ := by
        have hp' := wl_orbit_succ hstep₀ 0
        simpa [wlOrbit] using hp'
      rw [wl_orbit_add hp, h₃]
    exact ⟨1 + k₂, c₃, hcomp, hc₃l, hp₃⟩

/-- **PSV LOOP cycle-to-36 (fuel induction).** From any config at LOOP(32) with FUEL@8 = o, some
    orbit reaches MAT dispatch(36). Induction on `o`: nil = the exhaustion step; cons = one full
    cycle iteration — LOOP cons step → ADV_psv drain → FIN+FLIP composed (all @8-preserving),
    landing back at the cycle head with @8 = rest, then the IH. -/
theorem wl_psv_loop_reaches_36 : ∀ (o : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (32 : Fin 168) → cfg.stk (8 : Fin 27) = o →
      ∃ (k : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit k cfg = some c' ∧ c'.l = some (36 : Fin 168) := by
  intro o
  induction o with
  | nil =>
    intro cfg hL h8
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (32 : Fin 168) := by simpa using hL
    subst hl0
    have hstep := wl_step32_nil v S h8
    refine ⟨1, ⟨some (36 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update S (8 : Fin 27) []⟩, ?_, rfl⟩
    have hpeel : (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (32 : Fin 168), v, S⟩) =
      walkPhaseTM.step ⟨some (32 : Fin 168), v, S⟩ := rfl
    show (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (32 : Fin 168), v, S⟩) = _
    rw [hpeel, hstep]
  | cons b rest ih =>
    intro cfg hL h8
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (32 : Fin 168) := by simpa using hL
    subst hl0
    have hstep₀ := wl_step32_cons v b rest S h8
    let cfg₁ : walkPhaseTM.Cfg := ⟨some (33 : Fin 168),
      (some b, v.2.1, v.2.2.1, false, v.2.2.2.2),
      Function.update (Function.update S (8 : Fin 27) rest)
        (9 : Fin 27) (true :: S (9 : Fin 27))⟩
    have hc₁l : cfg₁.l = some (33 : Fin 168) := rfl
    obtain ⟨k₁, c₂, h₂, hc₂l, hp₂⟩ :=
      wl_adv_psv_reaches_34_p8 (cfg₁.stk (15 : Fin 27)) (cfg₁.stk (9 : Fin 27)) cfg₁ hc₁l rfl rfl
    obtain ⟨k₃, c₃, h₃, hc₃l, hp₃⟩ := wl_fin_flip_psv_reaches_32_p8 c₂ hc₂l
    have hp₁ : wlOrbit 1 ⟨some (32 : Fin 168), v, S⟩ = some cfg₁ := by
      have hp' := wl_orbit_succ hstep₀ 0
      simpa [wlOrbit] using hp'
    have hN₂ : wlOrbit (1 + k₁) ⟨some (32 : Fin 168), v, S⟩ = some c₂ := by
      rw [wl_orbit_add hp₁, h₂]
    have hN₃ : wlOrbit (1 + k₁ + k₃) ⟨some (32 : Fin 168), v, S⟩ = some c₃ := by
      rw [wl_orbit_add hN₂, h₃]
    have hc₁stk8 : cfg₁.stk (8 : Fin 27) = rest := rfl
    have hc₃stk : c₃.stk (8 : Fin 27) = rest := by rw [hp₃, hp₂, hc₁stk8]
    obtain ⟨k₄, c₄, h₄, hc₄l⟩ := ih c₃ hc₃l hc₃stk
    have hN₄ : wlOrbit (1 + k₁ + k₃ + k₄) ⟨some (32 : Fin 168), v, S⟩ = some c₄ := by
      rw [wl_orbit_add hN₃, h₄]
    exact ⟨1 + k₁ + k₃ + k₄, c₄, hN₄, hc₄l⟩

-- ================= round fin-flips (plain) =================

/-- **FIN_1 + FLIP_1 composed.** From any config at FIN_1(9), some orbit reaches PARK_PF_A(11):
    the carry bit is case-split; both branches run wl_flip_1_reaches_11. -/
theorem wl_fin_flip_1_reaches_11 : ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (9 : Fin 168) →
    ∃ (k : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit k cfg = some c' ∧ c'.l = some (11 : Fin 168) := by
  intro cfg hL
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (9 : Fin 168) := by simpa using hL
  subst hl0
  rcases v with ⟨A, B, C, E, F⟩
  cases E with
  | false =>
    have hstep₀ := wl_step9_false A B C F S
    obtain ⟨k₂, c₃, h₃, hc₃l⟩ :=
      wl_flip_1_reaches_11 (S (10 : Fin 27))
        ⟨some (10 : Fin 168), (A, B, C, false, F), S⟩ rfl rfl
    have hcomp : wlOrbit (1 + k₂) ⟨some (9 : Fin 168), (A, B, C, false, F), S⟩ = some c₃ := by
      have hp : wlOrbit 1 ⟨some (9 : Fin 168), (A, B, C, false, F), S⟩ =
          some ⟨some (10 : Fin 168), (A, B, C, false, F), S⟩ := by
        have hp' := wl_orbit_succ hstep₀ 0
        simpa [wlOrbit] using hp'
      rw [wl_orbit_add hp, h₃]
    exact ⟨1 + k₂, c₃, hcomp, hc₃l⟩
  | true =>
    have hstep₀ := wl_step9_true A B C F S
    obtain ⟨k₂, c₃, h₃, hc₃l⟩ :=
      wl_flip_1_reaches_11 (true :: S (10 : Fin 27))
        ⟨some (10 : Fin 168), (A, B, C, true, F),
          Function.update S (10 : Fin 27) (true :: S (10 : Fin 27))⟩ rfl rfl
    have hcomp : wlOrbit (1 + k₂) ⟨some (9 : Fin 168), (A, B, C, true, F), S⟩ = some c₃ := by
      have hp : wlOrbit 1 ⟨some (9 : Fin 168), (A, B, C, true, F), S⟩ =
          some ⟨some (10 : Fin 168), (A, B, C, true, F),
            Function.update S (10 : Fin 27) (true :: S (10 : Fin 27))⟩ := by
        have hp' := wl_orbit_succ hstep₀ 0
        simpa [wlOrbit] using hp'
      rw [wl_orbit_add hp, h₃]
    exact ⟨1 + k₂, c₃, hcomp, hc₃l⟩

/-- **FIN_2 + FLIP_2 composed.** From any config at FIN_2(15), some orbit reaches PARK_PT_A(17). -/
theorem wl_fin_flip_2_reaches_17 : ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (15 : Fin 168) →
    ∃ (k : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit k cfg = some c' ∧ c'.l = some (17 : Fin 168) := by
  intro cfg hL
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (15 : Fin 168) := by simpa using hL
  subst hl0
  rcases v with ⟨A, B, C, E, F⟩
  cases E with
  | false =>
    have hstep₀ := wl_step15_false A B C F S
    obtain ⟨k₂, c₃, h₃, hc₃l⟩ :=
      wl_flip_2_reaches_17 (S (10 : Fin 27))
        ⟨some (16 : Fin 168), (A, B, C, false, F), S⟩ rfl rfl
    have hcomp : wlOrbit (1 + k₂) ⟨some (15 : Fin 168), (A, B, C, false, F), S⟩ = some c₃ := by
      have hp : wlOrbit 1 ⟨some (15 : Fin 168), (A, B, C, false, F), S⟩ =
          some ⟨some (16 : Fin 168), (A, B, C, false, F), S⟩ := by
        have hp' := wl_orbit_succ hstep₀ 0
        simpa [wlOrbit] using hp'
      rw [wl_orbit_add hp, h₃]
    exact ⟨1 + k₂, c₃, hcomp, hc₃l⟩
  | true =>
    have hstep₀ := wl_step15_true A B C F S
    obtain ⟨k₂, c₃, h₃, hc₃l⟩ :=
      wl_flip_2_reaches_17 (true :: S (10 : Fin 27))
        ⟨some (16 : Fin 168), (A, B, C, true, F),
          Function.update S (10 : Fin 27) (true :: S (10 : Fin 27))⟩ rfl rfl
    have hcomp : wlOrbit (1 + k₂) ⟨some (15 : Fin 168), (A, B, C, true, F), S⟩ = some c₃ := by
      have hp : wlOrbit 1 ⟨some (15 : Fin 168), (A, B, C, true, F), S⟩ =
          some ⟨some (16 : Fin 168), (A, B, C, true, F),
            Function.update S (10 : Fin 27) (true :: S (10 : Fin 27))⟩ := by
        have hp' := wl_orbit_succ hstep₀ 0
        simpa [wlOrbit] using hp'
      rw [wl_orbit_add hp, h₃]
    exact ⟨1 + k₂, c₃, hcomp, hc₃l⟩

/-- **FIN_3 + FLIP_3 composed.** From any config at FIN_3(21), some orbit reaches PARK_STR_A(23). -/
theorem wl_fin_flip_3_reaches_23 : ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (21 : Fin 168) →
    ∃ (k : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit k cfg = some c' ∧ c'.l = some (23 : Fin 168) := by
  intro cfg hL
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (21 : Fin 168) := by simpa using hL
  subst hl0
  rcases v with ⟨A, B, C, E, F⟩
  cases E with
  | false =>
    have hstep₀ := wl_step21_false A B C F S
    obtain ⟨k₂, c₃, h₃, hc₃l⟩ :=
      wl_flip_3_reaches_23 (S (10 : Fin 27))
        ⟨some (22 : Fin 168), (A, B, C, false, F), S⟩ rfl rfl
    have hcomp : wlOrbit (1 + k₂) ⟨some (21 : Fin 168), (A, B, C, false, F), S⟩ = some c₃ := by
      have hp : wlOrbit 1 ⟨some (21 : Fin 168), (A, B, C, false, F), S⟩ =
          some ⟨some (22 : Fin 168), (A, B, C, false, F), S⟩ := by
        have hp' := wl_orbit_succ hstep₀ 0
        simpa [wlOrbit] using hp'
      rw [wl_orbit_add hp, h₃]
    exact ⟨1 + k₂, c₃, hcomp, hc₃l⟩
  | true =>
    have hstep₀ := wl_step21_true A B C F S
    obtain ⟨k₂, c₃, h₃, hc₃l⟩ :=
      wl_flip_3_reaches_23 (true :: S (10 : Fin 27))
        ⟨some (22 : Fin 168), (A, B, C, true, F),
          Function.update S (10 : Fin 27) (true :: S (10 : Fin 27))⟩ rfl rfl
    have hcomp : wlOrbit (1 + k₂) ⟨some (21 : Fin 168), (A, B, C, true, F), S⟩ = some c₃ := by
      have hp : wlOrbit 1 ⟨some (21 : Fin 168), (A, B, C, true, F), S⟩ =
          some ⟨some (22 : Fin 168), (A, B, C, true, F),
            Function.update S (10 : Fin 27) (true :: S (10 : Fin 27))⟩ := by
        have hp' := wl_orbit_succ hstep₀ 0
        simpa [wlOrbit] using hp'
      rw [wl_orbit_add hp, h₃]
    exact ⟨1 + k₂, c₃, hcomp, hc₃l⟩

-- ================= chain stitch + headline =================

/-- **Conversion chain 7 → 32.** From any config at INC1(7), some orbit reaches LOOP(32): the full
    linear conversion path — INC₁/ADV₁/FIN₁+FLIP₁/PARK_PF_A/PARK_PF_B, INC₂/ADV₂/…/PARK_PT_B,
    INC₃/ADV₃/…/PARK_STR_B, ACC_DRAIN, repair, DUP_A/B, CP_A/B, PUSH_ONE — composed segment by
    segment via wl_orbit_add. Existence-only per AC-5d (no step-count bound). -/
theorem wl_conv_chain_reaches_32 : ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (7 : Fin 168) →
    ∃ (k : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit k cfg = some c' ∧ c'.l = some (32 : Fin 168) := by
  intro cfg hL
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (7 : Fin 168) := by simpa using hL
  subst hl0
  -- seg 1: INC1(7) → ADV_1(8)
  have hstep₁ := wl_step7 v S
  let cfg₁ : walkPhaseTM.Cfg := ⟨some (8 : Fin 168), (v.1, v.2.1, v.2.2.1, false, v.2.2.2.2),
      Function.update S (11 : Fin 27) (true :: S (11 : Fin 27))⟩
  have hc₁l : cfg₁.l = some (8 : Fin 168) := rfl
  have hN₁ : wlOrbit 1 ⟨some (7 : Fin 168), v, S⟩ = some cfg₁ := by
    have hp' := wl_orbit_succ hstep₁ 0
    simpa [wlOrbit] using hp'
  -- seg 2: ADV_1 drain → FIN_1(9)
  obtain ⟨k₂, c₂, h₂, hc₂l⟩ :=
    wl_adv_1_reaches_9 (cfg₁.stk (9 : Fin 27)) (cfg₁.stk (11 : Fin 27)) cfg₁ hc₁l rfl rfl
  have hN₂ : wlOrbit (1 + k₂) ⟨some (7 : Fin 168), v, S⟩ = some c₂ := by
    rw [wl_orbit_add hN₁, h₂]
  -- seg 3: FIN_1+FLIP_1 → PARK_PF_A(11)
  obtain ⟨k₃, c₃, h₃, hc₃l⟩ := wl_fin_flip_1_reaches_11 c₂ hc₂l
  have hN₃ : wlOrbit (1 + k₂ + k₃) ⟨some (7 : Fin 168), v, S⟩ = some c₃ := by
    rw [wl_orbit_add hN₂, h₃]
  -- seg 4: PARK_PF_A drain → PARK_PF_B(12)
  obtain ⟨k₄, c₄, h₄, hc₄l⟩ := wl_park_pf_a_reaches_12 (c₃.stk (9 : Fin 27)) c₃ hc₃l rfl
  have hN₄ : wlOrbit (1 + k₂ + k₃ + k₄) ⟨some (7 : Fin 168), v, S⟩ = some c₄ := by
    rw [wl_orbit_add hN₃, h₄]
  -- seg 5: PARK_PF_B drain → INC2(13)
  obtain ⟨k₅, c₅, h₅, hc₅l⟩ := wl_park_pf_b_reaches_13 (c₄.stk (10 : Fin 27)) c₄ hc₄l rfl
  have hN₅ : wlOrbit (1 + k₂ + k₃ + k₄ + k₅) ⟨some (7 : Fin 168), v, S⟩ = some c₅ := by
    rw [wl_orbit_add hN₄, h₅]
  -- seg 6: INC2(13) → ADV_2(14)
  rcases c₅ with ⟨l₅, v₅, S₅⟩
  have hl₅ : l₅ = some (13 : Fin 168) := by simpa using hc₅l
  subst hl₅
  have hstep₆ := wl_step13 v₅ S₅
  let cfg₆ : walkPhaseTM.Cfg := ⟨some (14 : Fin 168),
      (v₅.1, v₅.2.1, v₅.2.2.1, false, v₅.2.2.2.2),
      Function.update S₅ (11 : Fin 27) (true :: S₅ (11 : Fin 27))⟩
  have hc₆l : cfg₆.l = some (14 : Fin 168) := rfl
  have hN₆ : wlOrbit (1 + k₂ + k₃ + k₄ + k₅ + 1) ⟨some (7 : Fin 168), v, S⟩ = some cfg₆ := by
    rw [wl_orbit_add hN₅]
    exact hstep₆
  -- seg 7: ADV_2 drain → FIN_2(15)
  obtain ⟨k₇, c₇, h₇, hc₇l⟩ :=
    wl_adv_2_reaches_15 (cfg₆.stk (9 : Fin 27)) (cfg₆.stk (11 : Fin 27)) cfg₆ hc₆l rfl rfl
  have hN₇ : wlOrbit (1 + k₂ + k₃ + k₄ + k₅ + 1 + k₇) ⟨some (7 : Fin 168), v, S⟩ = some c₇ := by
    rw [wl_orbit_add hN₆, h₇]
  -- seg 8: FIN_2+FLIP_2 → PARK_PT_A(17)
  obtain ⟨k₈, c₈, h₈, hc₈l⟩ := wl_fin_flip_2_reaches_17 c₇ hc₇l
  have hN₈ : wlOrbit (1 + k₂ + k₃ + k₄ + k₅ + 1 + k₇ + k₈) ⟨some (7 : Fin 168), v, S⟩ = some c₈ := by
    rw [wl_orbit_add hN₇, h₈]
  -- seg 9: PARK_PT_A drain → PARK_PT_B(18)
  obtain ⟨k₉, c₉, h₉, hc₉l⟩ := wl_park_pt_a_reaches_18 (c₈.stk (9 : Fin 27)) c₈ hc₈l rfl
  have hN₉ : wlOrbit (1 + k₂ + k₃ + k₄ + k₅ + 1 + k₇ + k₈ + k₉) ⟨some (7 : Fin 168), v, S⟩ = some c₉ := by
    rw [wl_orbit_add hN₈, h₉]
  -- seg 10: PARK_PT_B drain → INC3(19)
  obtain ⟨k₁₀, c₁₀, h₁₀, hc₁₀l⟩ := wl_park_pt_b_reaches_19 (c₉.stk (10 : Fin 27)) c₉ hc₉l rfl
  have hN₁₀ : wlOrbit (1 + k₂ + k₃ + k₄ + k₅ + 1 + k₇ + k₈ + k₉ + k₁₀) ⟨some (7 : Fin 168), v, S⟩ = some c₁₀ := by
    rw [wl_orbit_add hN₉, h₁₀]
  -- seg 11: INC3(19) → ADV_3(20)
  rcases c₁₀ with ⟨l₁₀, v₁₀, S₁₀⟩
  have hl₁₀ : l₁₀ = some (19 : Fin 168) := by simpa using hc₁₀l
  subst hl₁₀
  have hstep₁₁ := wl_step19 v₁₀ S₁₀
  let cfg₁₁ : walkPhaseTM.Cfg := ⟨some (20 : Fin 168),
      (v₁₀.1, v₁₀.2.1, v₁₀.2.2.1, false, v₁₀.2.2.2.2),
      Function.update S₁₀ (11 : Fin 27) (true :: S₁₀ (11 : Fin 27))⟩
  have hc₁₁l : cfg₁₁.l = some (20 : Fin 168) := rfl
  have hN₁₁ : wlOrbit (1 + k₂ + k₃ + k₄ + k₅ + 1 + k₇ + k₈ + k₉ + k₁₀ + 1) ⟨some (7 : Fin 168), v, S⟩ = some cfg₁₁ := by
    rw [wl_orbit_add hN₁₀]
    exact hstep₁₁
  -- seg 12: ADV_3 drain → FIN_3(21)
  obtain ⟨k₁₂, c₁₂, h₁₂, hc₁₂l⟩ :=
    wl_adv_3_reaches_21 (cfg₁₁.stk (9 : Fin 27)) (cfg₁₁.stk (11 : Fin 27)) cfg₁₁ hc₁₁l rfl rfl
  have hN₁₂ : wlOrbit (1 + k₂ + k₃ + k₄ + k₅ + 1 + k₇ + k₈ + k₉ + k₁₀ + 1 + k₁₂) ⟨some (7 : Fin 168), v, S⟩ = some c₁₂ := by
    rw [wl_orbit_add hN₁₁, h₁₂]
  -- seg 13: FIN_3+FLIP_3 → PARK_STR_A(23)
  obtain ⟨k₁₃, c₁₃, h₁₃, hc₁₃l⟩ := wl_fin_flip_3_reaches_23 c₁₂ hc₁₂l
  have hN₁₃ : wlOrbit (1 + k₂ + k₃ + k₄ + k₅ + 1 + k₇ + k₈ + k₉ + k₁₀ + 1 + k₁₂ + k₁₃) ⟨some (7 : Fin 168), v, S⟩ = some c₁₃ := by
    rw [wl_orbit_add hN₁₂, h₁₃]
  -- seg 14: PARK_STR_A drain → PARK_STR_B(24)
  obtain ⟨k₁₄, c₁₄, h₁₄, hc₁₄l⟩ := wl_park_str_a_reaches_24 (c₁₃.stk (9 : Fin 27)) c₁₃ hc₁₃l rfl
  have hN₁₄ : wlOrbit (1 + k₂ + k₃ + k₄ + k₅ + 1 + k₇ + k₈ + k₉ + k₁₀ + 1 + k₁₂ + k₁₃ + k₁₄) ⟨some (7 : Fin 168), v, S⟩ = some c₁₄ := by
    rw [wl_orbit_add hN₁₃, h₁₄]
  -- seg 15: PARK_STR_B drain → ACC_DRAIN(25)
  obtain ⟨k₁₅, c₁₅, h₁₅, hc₁₅l⟩ := wl_park_str_b_reaches_25 (c₁₄.stk (10 : Fin 27)) c₁₄ hc₁₄l rfl
  have hN₁₅ : wlOrbit (1 + k₂ + k₃ + k₄ + k₅ + 1 + k₇ + k₈ + k₉ + k₁₀ + 1 + k₁₂ + k₁₃ + k₁₄ + k₁₅) ⟨some (7 : Fin 168), v, S⟩ = some c₁₅ := by
    rw [wl_orbit_add hN₁₄, h₁₅]
  -- seg 16: ACC_DRAIN → repair(26)
  obtain ⟨k₁₆, c₁₆, h₁₆, hc₁₆l⟩ := wl_acc_drain_reaches_26 (c₁₅.stk (9 : Fin 27)) c₁₅ hc₁₅l rfl
  have hN₁₆ : wlOrbit (1 + k₂ + k₃ + k₄ + k₅ + 1 + k₇ + k₈ + k₉ + k₁₀ + 1 + k₁₂ + k₁₃ + k₁₄ + k₁₅ + k₁₆) ⟨some (7 : Fin 168), v, S⟩ = some c₁₆ := by
    rw [wl_orbit_add hN₁₅, h₁₆]
  -- seg 17: repair → DUP_A(27)
  obtain ⟨k₁₇, c₁₇, h₁₇, hc₁₇l⟩ := wl_repair_reaches_27 (c₁₆.stk (4 : Fin 27)) c₁₆ hc₁₆l rfl
  have hN₁₇ : wlOrbit (1 + k₂ + k₃ + k₄ + k₅ + 1 + k₇ + k₈ + k₉ + k₁₀ + 1 + k₁₂ + k₁₃ + k₁₄ + k₁₅ + k₁₆ + k₁₇) ⟨some (7 : Fin 168), v, S⟩ = some c₁₇ := by
    rw [wl_orbit_add hN₁₆, h₁₇]
  -- seg 18: DUP_A → DUP_B(28)
  obtain ⟨k₁₈, c₁₈, h₁₈, hc₁₈l⟩ := wl_dup_a_reaches_28 (c₁₇.stk (5 : Fin 27)) c₁₇ hc₁₇l rfl
  have hN₁₈ : wlOrbit (1 + k₂ + k₃ + k₄ + k₅ + 1 + k₇ + k₈ + k₉ + k₁₀ + 1 + k₁₂ + k₁₃ + k₁₄ + k₁₅ + k₁₆ + k₁₇ + k₁₈) ⟨some (7 : Fin 168), v, S⟩ = some c₁₈ := by
    rw [wl_orbit_add hN₁₇, h₁₈]
  -- seg 19: DUP_B drain → CP_A(29)
  obtain ⟨k₁₉, c₁₉, h₁₉, hc₁₉l⟩ := wl_dup_b_reaches_29 (c₁₈.stk (9 : Fin 27)) c₁₈ hc₁₈l rfl
  have hN₁₉ : wlOrbit (1 + k₂ + k₃ + k₄ + k₅ + 1 + k₇ + k₈ + k₉ + k₁₀ + 1 + k₁₂ + k₁₃ + k₁₄ + k₁₅ + k₁₆ + k₁₇ + k₁₈ + k₁₉) ⟨some (7 : Fin 168), v, S⟩ = some c₁₉ := by
    rw [wl_orbit_add hN₁₈, h₁₉]
  -- seg 20: CP_A → CP_B(30)
  obtain ⟨k₂₀, c₂₀, h₂₀, hc₂₀l⟩ := wl_cp_a_reaches_30 (c₁₉.stk (2 : Fin 27)) c₁₉ hc₁₉l rfl
  have hN₂₀ : wlOrbit (1 + k₂ + k₃ + k₄ + k₅ + 1 + k₇ + k₈ + k₉ + k₁₀ + 1 + k₁₂ + k₁₃ + k₁₄ + k₁₅ + k₁₆ + k₁₇ + k₁₈ + k₁₉ + k₂₀) ⟨some (7 : Fin 168), v, S⟩ = some c₂₀ := by
    rw [wl_orbit_add hN₁₉, h₂₀]
  -- seg 21: CP_B drain → PUSH_ONE(31)
  obtain ⟨k₂₁, c₂₁, h₂₁, hc₂₁l⟩ := wl_cp_b_reaches_31 (c₂₀.stk (11 : Fin 27)) c₂₀ hc₂₀l rfl
  have hN₂₁ : wlOrbit (1 + k₂ + k₃ + k₄ + k₅ + 1 + k₇ + k₈ + k₉ + k₁₀ + 1 + k₁₂ + k₁₃ + k₁₄ + k₁₅ + k₁₆ + k₁₇ + k₁₈ + k₁₉ + k₂₀ + k₂₁) ⟨some (7 : Fin 168), v, S⟩ = some c₂₁ := by
    rw [wl_orbit_add hN₂₀, h₂₁]
  -- seg 22: PUSH_ONE(31) → LOOP(32)
  rcases c₂₁ with ⟨l₂₁, v₂₁, S₂₁⟩
  have hl₂₁ : l₂₁ = some (31 : Fin 168) := by simpa using hc₂₁l
  subst hl₂₁
  have hstep₂₂ := wl_step31 v₂₁ S₂₁
  let cfg₂₂ : walkPhaseTM.Cfg := ⟨some (32 : Fin 168), v₂₁,
      Function.update S₂₁ (8 : Fin 27) (true :: S₂₁ (8 : Fin 27))⟩
  have hc₂₂l : cfg₂₂.l = some (32 : Fin 168) := rfl
  have hN₂₂ : wlOrbit (1 + k₂ + k₃ + k₄ + k₅ + 1 + k₇ + k₈ + k₉ + k₁₀ + 1 + k₁₂ + k₁₃ + k₁₄ + k₁₅ + k₁₆ + k₁₇ + k₁₈ + k₁₉ + k₂₀ + k₂₁ + 1) ⟨some (7 : Fin 168), v, S⟩ = some cfg₂₂ := by
    rw [wl_orbit_add hN₂₁]
    exact hstep₂₂
  exact ⟨_, cfg₂₂, hN₂₂, hc₂₂l⟩

/-- **PRELUDE → MAT dispatch (HEADLINE).** From any entry config of the peel family — label 0 with
    tape `replicate j false ++ [true, true, b] ++ t`, accumulator `acc0`, abstract rest `S` — some
    orbit reaches MAT dispatch(36). Composition: entry peel (j+3 steps → QLOOP head) + the QLOOP
    fuel cycle (→ INC1) + the 22-segment conversion chain (→ LOOP) + the PSV LOOP fuel cycle
    (→ MAT dispatch). Existence-only per AC-5d.

    Gate note: label 36 is the MAT dispatch, whose BLANK@26 gate is discharged at global assembly —
    PEEL_BLANK(2) seeds @26 exactly once and no prelude label after the peel writes it (see
    wl_mat_cluster_reaches_159). The δ empty-@26 branch halts; real instances are excluded by the
    gate, degenerate ones flagged for assembly. -/
theorem wl_prelude_reaches_mat : ∀ (j : ℕ) (b : Bool) (t acc0 : List Bool) (v : CCReg)
    (S : Fin 27 → List Bool),
    ∃ (n : ℕ) (c' : walkPhaseTM.Cfg),
      wlOrbit n ⟨some (0 : Fin 168), v,
        wlRunStk (List.replicate j false ++ [true, true, b] ++ t) acc0 S⟩ = some c' ∧
      c'.l = some (36 : Fin 168) := by
  intro j b t acc0 v S
  have hpeel := wl_entry_peel j b t acc0 v S
  let entry : walkPhaseTM.Cfg := ⟨some (0 : Fin 168), v,
    wlRunStk (List.replicate j false ++ [true, true, b] ++ t) acc0 S⟩
  let cfg₃ : walkPhaseTM.Cfg := ⟨some (3 : Fin 168), (some b, v.2),
    wlBlankStk t (List.replicate j false ++ acc0) b S⟩
  have hp : wlOrbit (j + 3) entry = some cfg₃ := hpeel
  have hc₃l : cfg₃.l = some (3 : Fin 168) := rfl
  obtain ⟨k₁, c₇, h₁, hc₇l⟩ := wl_qloop_reaches_7 (cfg₃.stk (8 : Fin 27)) cfg₃ hc₃l rfl
  obtain ⟨k₂, c₃₂, h₂, hc₃₂l⟩ := wl_conv_chain_reaches_32 c₇ hc₇l
  obtain ⟨k₃, c₃₆, h₃, hc₃₆l⟩ :=
    wl_psv_loop_reaches_36 (c₃₂.stk (8 : Fin 27)) c₃₂ hc₃₂l rfl
  have hN₁ : wlOrbit ((j + 3) + k₁) entry = some c₇ := by
    rw [wl_orbit_add hp, h₁]
  have hN₂ : wlOrbit ((j + 3) + k₁ + k₂) entry = some c₃₂ := by
    rw [wl_orbit_add hN₁, h₂]
  have hN₃ : wlOrbit ((j + 3) + k₁ + k₂ + k₃) entry = some c₃₆ := by
    rw [wl_orbit_add hN₂, h₃]
  exact ⟨_, c₃₆, hN₃, hc₃₆l⟩

#print axioms wl_step3_cons_gen
#print axioms wl_adv_c_reaches_5_p8
#print axioms wl_flip_c_reaches_3_p8
#print axioms wl_fin_flip_c_reaches_3_p8
#print axioms wl_qloop_reaches_7
#print axioms wl_adv_psv_reaches_34_p8
#print axioms wl_flip_psv_reaches_32_p8
#print axioms wl_fin_flip_psv_reaches_32_p8
#print axioms wl_psv_loop_reaches_36
#print axioms wl_fin_flip_1_reaches_11
#print axioms wl_fin_flip_2_reaches_17
#print axioms wl_fin_flip_3_reaches_23
#print axioms wl_conv_chain_reaches_32
#print axioms wl_prelude_reaches_mat

-- ================= inc 9a — entry instantiation pin (Spec 1, item 7 assembly leg 1) =================
/-
# inc 9a probe — entry instantiation pin (cfgWalkPhase ↔ peel family)

Pins the generalized entry config `cfgWalkPhase` (WalkPhase.lean:1562) to the peel-family
shape that `wl_entry_peel` (WalkLedger.lean:~500) consumes:

- tape: `encLenUnary M.q ++ [true, M.blank] ++ residue` unfolds (BitString = List Bool,
  PvsNP.lean:32; encLenUnary n = replicate n false ++ [true], PvsNP.lean:4289) and re-associates
  to the peel shape `replicate j false ++ [true, true, b] ++ t` at
  **j := M.q, b := M.blank, t := residue** (append assoc; the inner `[true] ++ [true, blank] =
  [true, true, blank]` step is rfl-level). The residue = [] edge needs no special casing — the
  peel law is ∀-quantified over t.
- stack: cfgWalkPhase's `wpStk tape₀ runw start [] wrev tmark brun` equals
  `wlRunStk tape' [] S` at S := wpStk tape₀ …, acc0 := [] — slot 0 bridges by the tape equation,
  slot 8 is [] on both sides (wpStk default), all other slots read through.

Consequence pinned for the assembly: after M.q + 3 peel steps the config carries
BLANK@26 = [M.blank] (wlBlankStk pushes b :: S 26 with S 26 = [] at entry) — the seed that
discharges the 8h BLANK@26 gate and the rMat SEL@26 ≠ [] gate, modulo orbit preservation of @26
(δ audit: labels 36/132 pop/push-back only; no other label touches slot 26).

Companion `wl_entry_peel_from_cfgWalkPhase` is the exact shape inc 9c applies.
-/

/-- Tape-shape bridge: encLenUnary-associated entry tape = peel-family tape at j := q, b := blank,
t := residue. -/
theorem wl_tape_peel_bridge (q : ℕ) (blank : Bool) (residue : List Bool) :
    encLenUnary q ++ [true, blank] ++ residue =
      List.replicate q false ++ [true, true, blank] ++ residue := by
  have h1 : ([true] ++ [true, blank] : List Bool) = [true, true, blank] := rfl
  simp only [encLenUnary]
  rw [show (List.replicate q false ++ [true]) ++ [true, blank] =
        List.replicate q false ++ ([true] ++ [true, blank]) from List.append_assoc .., h1]

/-- **Entry instantiation pin**: cfgWalkPhase is the peel family at j := M.q, b := M.blank,
t := residue, acc0 := [], S := wpStk … (slot map: @0 tape, @1 runw, @2 start, @3 accept = [],
@4 wrev, @5 tmark, @7 brun; all other slots []). -/
theorem wl_cfgWalkPhase_peel_pin (M : SimpleTM) (T n : ℕ) (w residue : List Bool) :
    cfgWalkPhase M T n w residue =
    ⟨some (0 : Fin 168), (none, none, none, false, false),
      wlRunStk (List.replicate M.q false ++ [true, true, M.blank] ++ residue) []
        (wpStk (encLenUnary M.q ++ [true, M.blank] ++ residue)
          (List.replicate w.length false) (List.replicate M.start.val false) []
          (List.reverse w) (List.replicate T false)
          (List.replicate (n - (2 * w.length + 1)) false))⟩ := by
  have htape : (encLenUnary M.q ++ [true, M.blank] ++ residue : List Bool) =
      List.replicate M.q false ++ [true, true, M.blank] ++ residue :=
    wl_tape_peel_bridge M.q M.blank residue
  -- pointwise stack equality: slot 0 by htape; slot 8 = [] both sides; rest read through
  have hstk : ∀ (k : Fin 27),
      (wpStk (encLenUnary M.q ++ [true, M.blank] ++ residue)
        (List.replicate w.length false) (List.replicate M.start.val false) []
        (List.reverse w) (List.replicate T false)
        (List.replicate (n - (2 * w.length + 1)) false)) k =
      wlRunStk (List.replicate M.q false ++ [true, true, M.blank] ++ residue) []
        (wpStk (encLenUnary M.q ++ [true, M.blank] ++ residue)
          (List.replicate w.length false) (List.replicate M.start.val false) []
          (List.reverse w) (List.replicate T false)
          (List.replicate (n - (2 * w.length + 1)) false)) k := by
    intro k
    fin_cases k <;> simp only [wpStk, wlRunStk]
    · exact htape
    all_goals rfl
  have hfun : (wpStk (encLenUnary M.q ++ [true, M.blank] ++ residue)
        (List.replicate w.length false) (List.replicate M.start.val false) []
        (List.reverse w) (List.replicate T false)
        (List.replicate (n - (2 * w.length + 1)) false) : Fin 27 → List Bool) =
      wlRunStk (List.replicate M.q false ++ [true, true, M.blank] ++ residue) []
        (wpStk (encLenUnary M.q ++ [true, M.blank] ++ residue)
          (List.replicate w.length false) (List.replicate M.start.val false) []
          (List.reverse w) (List.replicate T false)
          (List.replicate (n - (2 * w.length + 1)) false)) := funext hstk
  -- assemble: rewrite the RHS's wlRunStk form BACK to wpStk first (the LHS is still folded
  -- cfgWalkPhase here, so only the RHS occurrence matches), then unfold both sides
  rw [← hfun]
  simp only [cfgWalkPhase]
  rfl

/-- **Peel from the generalized entry config** — the exact shape inc 9c applies: M.q + 3 steps
from cfgWalkPhase reach label 3 with BLANK@26 = [M.blank], Q accumulator = replicate M.q false. -/
theorem wl_entry_peel_from_cfgWalkPhase (M : SimpleTM) (T n : ℕ) (w residue : List Bool) :
    (flip bind walkPhaseTM.step)^[M.q + 3]
      (some (cfgWalkPhase M T n w residue)) =
    some ⟨some (3 : Fin 168), (some M.blank, none, none, false, false),
      wlBlankStk residue (List.replicate M.q false ++ []) M.blank
        (wpStk (encLenUnary M.q ++ [true, M.blank] ++ residue)
          (List.replicate w.length false) (List.replicate M.start.val false) []
          (List.reverse w) (List.replicate T false)
          (List.replicate (n - (2 * w.length + 1)) false))⟩ := by
  rw [wl_cfgWalkPhase_peel_pin]
  exact wl_entry_peel M.q M.blank residue [] (none, none, none, false, false)
    (wpStk (encLenUnary M.q ++ [true, M.blank] ++ residue)
      (List.replicate w.length false) (List.replicate M.start.val false) []
      (List.reverse w) (List.replicate T false)
      (List.replicate (n - (2 * w.length + 1)) false))

#print axioms wl_tape_peel_bridge
#print axioms wl_cfgWalkPhase_peel_pin
#print axioms wl_entry_peel_from_cfgWalkPhase

-- ================= inc 9b-1 — wlATerminates Prop def + B-entry dispatch (Spec 1, item 7 assembly leg 2a) =================
/-
# inc 9b-1 probe — wlATerminates Prop def + B-entry dispatch (Spec 1, item 7 assembly leg 2a)

The A-slot predicate lands as a Prop def per the zero-sorry shape policy (inc 4q): stated,
unproved until the A spec's nested dual-fuel WF argument fills it as hypothesis `hA`. The
register conjunct `c'.var.2.1 = none` is MANDATORY — inc 9a's reg.B audit fired the fallback:
only FUSED_B(117) reads a reg.B it did not write itself, and its value at B entry is region A's
last c2 write (labels 61/92/99), so the A-slot exit state must pin it.

B-entry dispatch: from any config in region B (labels 117–131) with reg.B = none, some orbit
reaches DRIVER_B(130):
- labels 117–119 / 120–129 / 131 ride `wl_b_cell_reaches_driver` via the cell-path derivation
  (`wl_regionB_cell_path`: regionOf-range → wlBComputeLabel ∨ wlBChainLabel ∨ label 131);
- label 130 IS the driver — orbit 0 (wlOrbitLabel 0 = cfg.l by iterate-zero).

The `_p26` preservation corollary family (BLANK@26 rides from peel to MAT) is scoped separately
as 9b-2 — route decision needs a survey of the three prelude legs' induction structure.
-/

/-- **A-slot termination predicate** (item-7 hypothesis slot). From cfg, some orbit reaches a
config that either halts or sits in region B, AND carries reg.B = none at that config — the
mandatory register conjunct from inc 9a's audit (FUSED_B(117)'s phantom operand: region B never
writes reg.B, so its value at B entry is whatever region A's last c2-writing step left; the A
spec must pin it to none or the phantom divergence is reachable in real execution).

Zero-sorry shape policy (inc 4q): this is a statement shape, not evidence. The future A nested
dual-fuel WF argument (item-6 decision (ii)) fills hypothesis `hA : ∀ cfg, regionOf-region A →
wlATerminates cfg` at the region boundary; 9c composes it with the B-entry dispatch below into
the conditional `walk_terminates`. -/
def wlATerminates (cfg : walkPhaseTM.Cfg) : Prop :=
  ∃ N c', wlOrbit N cfg = some c' ∧
    (wlHalted c' ∨ ∃ l, c'.l = some l ∧ regionOf l = .B) ∧
    c'.var.2.1 = none

/-- Region-B membership is the label range 117–131 (regionOf's if-chain inversion). -/
theorem wl_regionOf_B_range {l : Fin 168} (hr : regionOf l = .B) :
    117 ≤ l.val ∧ l.val ≤ 131 := by
  by_cases h35 : l.val ≤ 35
  · simp [regionOf, h35] at hr
  · by_cases h60 : l.val ≤ 60
    · simp [regionOf, h35, h60] at hr
    · by_cases h116 : l.val ≤ 116
      · simp [regionOf, h35, h60, h116] at hr
      · by_cases h131 : l.val ≤ 131
        · exact ⟨by omega, h131⟩
        · -- fall-through chain (≤136 → rMat, ≤158 → rDrain, ≤160 → L, ≤166 → A, else rDrain):
          -- never .B
          by_cases h136 : l.val ≤ 136
          · simp [regionOf, h35, h60, h116, h131, h136] at hr
          · by_cases h158 : l.val ≤ 158
            · simp [regionOf, h35, h60, h116, h131, h136, h158] at hr
            · by_cases h160 : l.val ≤ 160
              · simp [regionOf, h35, h60, h116, h131, h136, h158, h160] at hr
              · by_cases h166 : l.val ≤ 166
                · simp [regionOf, h35, h60, h116, h131, h136, h158, h160, h166] at hr
                · simp [regionOf, h35, h60, h116, h131, h136, h158, h160, h166] at hr

/-- **Region-B cell-path derivation**: a config whose label is in region B (117–131) satisfies
wlBCellPathLabel's disjunction, or sits at DRIVER_B(130) itself (which wlBCellPathLabel excludes —
the dispatch handles it separately). -/
theorem wl_regionB_cell_path {cfg : walkPhaseTM.Cfg}
    (hreg : ∃ l, cfg.l = some l ∧ regionOf l = .B) :
    wlBComputeLabel cfg ∨ wlBChainLabel cfg ∨ cfg.l = some (130 : Fin 168) ∨
      cfg.l = some (131 : Fin 168) := by
  rcases hreg with ⟨l, hl, hr⟩
  have hrange := wl_regionOf_B_range hr
  have hsplit : l.val ≤ 119 ∨ (120 ≤ l.val ∧ l.val ≤ 129) ∨ l.val = 130 ∨ l.val = 131 := by
    omega
  rcases hsplit with hle | ⟨h120, h129⟩ | h130v | h131v
  · left; exact ⟨l, hl, by omega⟩
  · right; left; exact ⟨l, hl, h120, h129⟩
  · right; right; left
    have hfe : l = (130 : Fin 168) := Fin.eq_of_val_eq h130v
    rw [hfe] at hl; exact hl
  · right; right; right
    have hfe : l = (131 : Fin 168) := Fin.eq_of_val_eq h131v
    rw [hfe] at hl; exact hl

/-- **B-entry dispatch**: from any config in region B with reg.B = none, some orbit reaches
DRIVER_B(130). The reg.B gate discharges from the A-slot's mandatory register conjunct (inc 9a);
this lemma is the bridge from `wlATerminates`'s B disjunct into `wl_b_cell_reaches_driver`. -/
theorem wl_B_entry_dispatch {cfg : walkPhaseTM.Cfg}
    (hreg : ∃ l, cfg.l = some l ∧ regionOf l = .B) (hb : cfg.var.2.1 = none) :
    wlReachesLabel (130 : Fin 168) cfg := by
  rcases wl_regionB_cell_path hreg with hcomp | hchain | h130 | h131
  · exact wl_b_cell_reaches_driver (Or.inl hcomp) hb
  · exact wl_b_cell_reaches_driver (Or.inr (Or.inl hchain)) hb
  · -- already at DRIVER_B: orbit 0 carries the label
    refine ⟨0, ?_⟩
    have h0 : wlOrbit 0 cfg = some cfg := by simp [wlOrbit]
    simp only [wlOrbitLabel, h0]
    exact h130
  · exact wl_b_cell_reaches_driver (Or.inr (Or.inr h131)) hb

#print axioms wl_regionOf_B_range
#print axioms wl_regionB_cell_path
#print axioms wl_B_entry_dispatch

-- ================= inc 9b-2a — _p26 QLOOP cycle body + qloop leg (Spec 1, item 7 assembly leg 2b-i) =================
/-
# inc 9b-2a probe — _p26 QLOOP cycle body + qloop leg (Spec 1, item 7 assembly leg 2b-i)

The `_p26` family: re-runs of the landed `_p8` cycle-body lemmas with a fourth conjunct
`c'.stk 26 = cfg.stk 26`. Every step tower in the QLOOP cycle body writes only slots 8–11
(QLOOP consumes @8, ADV_c drains @9/@11 into @10, FIN_c pushes @10 on carry-out, FLIP_c drains
@10 into @9) — slot 26 (BLANK) is untouched, so the conjunct threads by rfl tower-reads at every
composition point. This is the preservation BLANK@26 needs to ride from peel (label 3) to MAT(36)
so the reached config discharges the 8h BLANK@26 gate (design §9 inc-9b-1 scoping note).

Order: flip_c_p26 (drain 6→3) → adv_c_p26 (4→5) → fin_flip_c_p26 (5→3, rides flip_c_p26 +
step5 register cases) → qloop leg p26 (3→7, fuel induction with @26 threaded through the cycle).

PSV mirror (adv_psv/flip_psv/fin_flip_psv + psv_loop leg) and the conv-chain segment family are
scoped separately (9b-2a-ii / 9b-2b).
-/

theorem wl_flip_c_reaches_3_p26 : ∀ (o : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (6 : Fin 168) → cfg.stk (10 : Fin 27) = o →
      ∃ (k : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit k cfg = some c' ∧ c'.l = some (3 : Fin 168) ∧
        c'.stk (8 : Fin 27) = cfg.stk (8 : Fin 27) ∧
        c'.stk (26 : Fin 27) = cfg.stk (26 : Fin 27) := by
  intro o
  induction o with
  | nil =>
    intro cfg hL hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (6 : Fin 168) := by simpa using hL
    subst hl0
    have h10' : S (10 : Fin 27) = [] := hstk
    have hstep := wl_flip_c_none_gen v S h10'
    refine ⟨1, ⟨some (3 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update S (10 : Fin 27) []⟩, ?_, rfl, rfl, rfl⟩
    have hpeel : (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (6 : Fin 168), v, S⟩) =
      walkPhaseTM.step ⟨some (6 : Fin 168), v, S⟩ := rfl
    show (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (6 : Fin 168), v, S⟩) = _
    rw [hpeel, hstep]
  | cons b rest ih =>
    intro cfg hL hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (6 : Fin 168) := by simpa using hL
    subst hl0
    have h10' : S (10 : Fin 27) = b :: rest := hstk
    have hstep₀ := wl_flip_c_some_gen v b rest S h10'
    let cfg₁ : walkPhaseTM.Cfg := ⟨some (6 : Fin 168),
      (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update (Function.update S (10 : Fin 27) rest)
        (9 : Fin 27) (b :: S (9 : Fin 27))⟩
    have hc₁l : cfg₁.l = some (6 : Fin 168) := rfl
    have hc₁stk : cfg₁.stk (10 : Fin 27) = rest := rfl
    obtain ⟨k, c', horbit, hc'l, hp8, hp26⟩ := ih cfg₁ hc₁l hc₁stk
    have hcomp : wlOrbit (k + 1) ⟨some (6 : Fin 168), v, S⟩ = some c' := by
      have h2 : (flip bind walkPhaseTM.step)^[1]
          (some ⟨some (6 : Fin 168), v, S⟩) = some cfg₁ := hstep₀
      have h3 : (flip bind walkPhaseTM.step)^[k] (some cfg₁) = some c' := horbit
      have h4 : (flip bind walkPhaseTM.step)^[k]
          ((flip bind walkPhaseTM.step)^[1]
            (some ⟨some (6 : Fin 168), v, S⟩)) = some c' :=
        Eq.trans (congrArg _ h2) h3
      have h1 : (flip bind walkPhaseTM.step)^[k + 1]
          (some ⟨some (6 : Fin 168), v, S⟩) =
        (flip bind walkPhaseTM.step)^[k]
          ((flip bind walkPhaseTM.step)^[1]
            (some ⟨some (6 : Fin 168), v, S⟩)) := by
        rw [Function.iterate_add, Function.comp_apply]
      exact Eq.trans h1 h4
    refine ⟨k + 1, c', hcomp, hc'l, hp8, hp26⟩


theorem wl_adv_c_reaches_5_p26 : ∀ (oa ob : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (4 : Fin 168) →
      cfg.stk (9 : Fin 27) = oa → cfg.stk (11 : Fin 27) = ob →
      ∃ (k : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit k cfg = some c' ∧ c'.l = some (5 : Fin 168) ∧
        c'.stk (8 : Fin 27) = cfg.stk (8 : Fin 27) ∧
        c'.stk (26 : Fin 27) = cfg.stk (26 : Fin 27) := by
  intro oa
  induction oa with
  | nil =>
    intro ob
    induction ob with
    | nil =>
      intro cfg hL h9 h11
      rcases cfg with ⟨l0, v, S⟩
      have hl0 : l0 = some (4 : Fin 168) := by simpa using hL
      subst hl0
      have h9' : S (9 : Fin 27) = [] := h9
      have h11' : S (11 : Fin 27) = [] := h11
      have hstep := wl_adv_c_both_nil_gen v S h9' h11'
      refine ⟨1, ⟨some (5 : Fin 168), (none, none, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update (Function.update S (9 : Fin 27) []) (11 : Fin 27) []⟩, ?_, rfl, rfl, rfl⟩
      have hpeel : (flip bind walkPhaseTM.step)^[1]
          (some ⟨some (4 : Fin 168), v, S⟩) =
        walkPhaseTM.step ⟨some (4 : Fin 168), v, S⟩ := rfl
      show (flip bind walkPhaseTM.step)^[1]
          (some ⟨some (4 : Fin 168), v, S⟩) = _
      rw [hpeel, hstep]
    | cons b rb ih =>
      intro cfg hL h9 h11
      rcases cfg with ⟨l0, v, S⟩
      have hl0 : l0 = some (4 : Fin 168) := by simpa using hL
      subst hl0
      have h9' : S (9 : Fin 27) = [] := h9
      have h11' : S (11 : Fin 27) = b :: rb := h11
      have hstep₀ := wl_adv_c_nil_cons_gen v b rb S h9' h11'
      let cfg₁ : walkPhaseTM.Cfg := ⟨some (4 : Fin 168),
        (none, some b, v.2.2.1, faCarry false b v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (Function.update S (9 : Fin 27) [])
            (11 : Fin 27) rb)
          (10 : Fin 27) (faSum false b v.2.2.2.1 :: S (10 : Fin 27))⟩
      have hc₁l : cfg₁.l = some (4 : Fin 168) := rfl
      have hc₁stk9 : cfg₁.stk (9 : Fin 27) = [] := rfl
      have hc₁stk11 : cfg₁.stk (11 : Fin 27) = rb := rfl
      obtain ⟨k, c', horbit, hc'l, hp8, hp26⟩ := ih cfg₁ hc₁l hc₁stk9 hc₁stk11
      have hcomp : wlOrbit (k + 1) ⟨some (4 : Fin 168), v, S⟩ = some c' := by
        have h2 : (flip bind walkPhaseTM.step)^[1]
            (some ⟨some (4 : Fin 168), v, S⟩) = some cfg₁ := hstep₀
        have h3 : (flip bind walkPhaseTM.step)^[k] (some cfg₁) = some c' := horbit
        have h4 : (flip bind walkPhaseTM.step)^[k]
            ((flip bind walkPhaseTM.step)^[1]
              (some ⟨some (4 : Fin 168), v, S⟩)) = some c' :=
          Eq.trans (congrArg _ h2) h3
        have h1 : (flip bind walkPhaseTM.step)^[k + 1]
            (some ⟨some (4 : Fin 168), v, S⟩) =
          (flip bind walkPhaseTM.step)^[k]
            ((flip bind walkPhaseTM.step)^[1]
              (some ⟨some (4 : Fin 168), v, S⟩)) := by
          rw [Function.iterate_add, Function.comp_apply]
        exact Eq.trans h1 h4
      refine ⟨k + 1, c', hcomp, hc'l, hp8, hp26⟩
  | cons a ra ih =>
    intro ob
    cases ob with
    | nil =>
      intro cfg hL h9 h11
      rcases cfg with ⟨l0, v, S⟩
      have hl0 : l0 = some (4 : Fin 168) := by simpa using hL
      subst hl0
      have h9' : S (9 : Fin 27) = a :: ra := h9
      have h11' : S (11 : Fin 27) = [] := h11
      have hstep₀ := wl_adv_c_cons_nil_gen v a ra S h9' h11'
      let cfg₁ : walkPhaseTM.Cfg := ⟨some (4 : Fin 168),
        (some a, none, v.2.2.1, faCarry a false v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (Function.update S (9 : Fin 27) ra)
            (11 : Fin 27) [])
          (10 : Fin 27) (faSum a false v.2.2.2.1 :: S (10 : Fin 27))⟩
      have hc₁l : cfg₁.l = some (4 : Fin 168) := rfl
      have hc₁stk9 : cfg₁.stk (9 : Fin 27) = ra := rfl
      have hc₁stk11 : cfg₁.stk (11 : Fin 27) = [] := rfl
      obtain ⟨k, c', horbit, hc'l, hp8, hp26⟩ := ih [] cfg₁ hc₁l hc₁stk9 hc₁stk11
      have hcomp : wlOrbit (k + 1) ⟨some (4 : Fin 168), v, S⟩ = some c' := by
        have h2 : (flip bind walkPhaseTM.step)^[1]
            (some ⟨some (4 : Fin 168), v, S⟩) = some cfg₁ := hstep₀
        have h3 : (flip bind walkPhaseTM.step)^[k] (some cfg₁) = some c' := horbit
        have h4 : (flip bind walkPhaseTM.step)^[k]
            ((flip bind walkPhaseTM.step)^[1]
              (some ⟨some (4 : Fin 168), v, S⟩)) = some c' :=
          Eq.trans (congrArg _ h2) h3
        have h1 : (flip bind walkPhaseTM.step)^[k + 1]
            (some ⟨some (4 : Fin 168), v, S⟩) =
          (flip bind walkPhaseTM.step)^[k]
            ((flip bind walkPhaseTM.step)^[1]
              (some ⟨some (4 : Fin 168), v, S⟩)) := by
          rw [Function.iterate_add, Function.comp_apply]
        exact Eq.trans h1 h4
      refine ⟨k + 1, c', hcomp, hc'l, hp8, hp26⟩
    | cons b rb =>
      intro cfg hL h9 h11
      rcases cfg with ⟨l0, v, S⟩
      have hl0 : l0 = some (4 : Fin 168) := by simpa using hL
      subst hl0
      have h9' : S (9 : Fin 27) = a :: ra := h9
      have h11' : S (11 : Fin 27) = b :: rb := h11
      have hstep₀ := wl_adv_c_cons_cons_gen v a b ra rb S h9' h11'
      let cfg₁ : walkPhaseTM.Cfg := ⟨some (4 : Fin 168),
        (some a, some b, v.2.2.1, faCarry a b v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (Function.update S (9 : Fin 27) ra)
            (11 : Fin 27) rb)
          (10 : Fin 27) (faSum a b v.2.2.2.1 :: S (10 : Fin 27))⟩
      have hc₁l : cfg₁.l = some (4 : Fin 168) := rfl
      have hc₁stk9 : cfg₁.stk (9 : Fin 27) = ra := rfl
      have hc₁stk11 : cfg₁.stk (11 : Fin 27) = rb := rfl
      obtain ⟨k, c', horbit, hc'l, hp8, hp26⟩ := ih rb cfg₁ hc₁l hc₁stk9 hc₁stk11
      have hcomp : wlOrbit (k + 1) ⟨some (4 : Fin 168), v, S⟩ = some c' := by
        have h2 : (flip bind walkPhaseTM.step)^[1]
            (some ⟨some (4 : Fin 168), v, S⟩) = some cfg₁ := hstep₀
        have h3 : (flip bind walkPhaseTM.step)^[k] (some cfg₁) = some c' := horbit
        have h4 : (flip bind walkPhaseTM.step)^[k]
            ((flip bind walkPhaseTM.step)^[1]
              (some ⟨some (4 : Fin 168), v, S⟩)) = some c' :=
          Eq.trans (congrArg _ h2) h3
        have h1 : (flip bind walkPhaseTM.step)^[k + 1]
            (some ⟨some (4 : Fin 168), v, S⟩) =
          (flip bind walkPhaseTM.step)^[k]
            ((flip bind walkPhaseTM.step)^[1]
              (some ⟨some (4 : Fin 168), v, S⟩)) := by
          rw [Function.iterate_add, Function.comp_apply]
        exact Eq.trans h1 h4
      refine ⟨k + 1, c', hcomp, hc'l, hp8, hp26⟩


theorem wl_fin_flip_c_reaches_3_p26 : ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (5 : Fin 168) →
    ∃ (k : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit k cfg = some c' ∧ c'.l = some (3 : Fin 168) ∧
      c'.stk (8 : Fin 27) = cfg.stk (8 : Fin 27) ∧
        c'.stk (26 : Fin 27) = cfg.stk (26 : Fin 27) := by
  intro cfg hL
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (5 : Fin 168) := by simpa using hL
  subst hl0
  rcases v with ⟨A, B, C, E, F⟩
  cases E with
  | false =>
    have hstep₀ := wl_step5_false A B C F S
    obtain ⟨k₂, c₃, h₃, hc₃l, hp₃, hp₂₆⟩ :=
      wl_flip_c_reaches_3_p26 (S (10 : Fin 27))
        ⟨some (6 : Fin 168), (A, B, C, false, F), S⟩ rfl rfl
    have hcomp : wlOrbit (1 + k₂) ⟨some (5 : Fin 168), (A, B, C, false, F), S⟩ = some c₃ := by
      have hp : wlOrbit 1 ⟨some (5 : Fin 168), (A, B, C, false, F), S⟩ =
          some ⟨some (6 : Fin 168), (A, B, C, false, F), S⟩ := by
        have hp' := wl_orbit_succ hstep₀ 0
        simpa [wlOrbit] using hp'
      rw [wl_orbit_add hp, h₃]
    exact ⟨1 + k₂, c₃, hcomp, hc₃l, hp₃, hp₂₆⟩
  | true =>
    have hstep₀ := wl_step5_true A B C F S
    obtain ⟨k₂, c₃, h₃, hc₃l, hp₃, hp₂₆⟩ :=
      wl_flip_c_reaches_3_p26 (true :: S (10 : Fin 27))
        ⟨some (6 : Fin 168), (A, B, C, true, F),
          Function.update S (10 : Fin 27) (true :: S (10 : Fin 27))⟩ rfl rfl
    have hcomp : wlOrbit (1 + k₂) ⟨some (5 : Fin 168), (A, B, C, true, F), S⟩ = some c₃ := by
      have hp : wlOrbit 1 ⟨some (5 : Fin 168), (A, B, C, true, F), S⟩ =
          some ⟨some (6 : Fin 168), (A, B, C, true, F),
            Function.update S (10 : Fin 27) (true :: S (10 : Fin 27))⟩ := by
        have hp' := wl_orbit_succ hstep₀ 0
        simpa [wlOrbit] using hp'
      rw [wl_orbit_add hp, h₃]
    exact ⟨1 + k₂, c₃, hcomp, hc₃l, hp₃, hp₂₆⟩



theorem wl_qloop_reaches_7_p26 : ∀ (o : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (3 : Fin 168) → cfg.stk (8 : Fin 27) = o →
      ∃ (k : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit k cfg = some c' ∧ c'.l = some (7 : Fin 168) ∧
      c'.stk (26 : Fin 27) = cfg.stk (26 : Fin 27) := by
  intro o
  induction o with
  | nil =>
    intro cfg hL h8
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (3 : Fin 168) := by simpa using hL
    subst hl0
    have hstep := wl_step3_nil v S h8
    refine ⟨1, ⟨some (7 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update S (8 : Fin 27) []⟩, ?_, rfl, rfl⟩
    have hpeel : (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (3 : Fin 168), v, S⟩) =
      walkPhaseTM.step ⟨some (3 : Fin 168), v, S⟩ := rfl
    show (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (3 : Fin 168), v, S⟩) = _
    rw [hpeel, hstep]
  | cons b rest ih =>
    intro cfg hL h8
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (3 : Fin 168) := by simpa using hL
    subst hl0
    have hstep₀ := wl_step3_cons_gen v b rest S h8
    let cfg₁ : walkPhaseTM.Cfg := ⟨some (4 : Fin 168),
      (some b, v.2.1, v.2.2.1, false, v.2.2.2.2),
      Function.update (Function.update S (8 : Fin 27) rest)
        (11 : Fin 27) (true :: S (11 : Fin 27))⟩
    have hc₁l : cfg₁.l = some (4 : Fin 168) := rfl
    obtain ⟨k₁, c₂, h₂, hc₂l, hp₂, hp₂'⟩ :=
      wl_adv_c_reaches_5_p26 (cfg₁.stk (9 : Fin 27)) (cfg₁.stk (11 : Fin 27)) cfg₁ hc₁l rfl rfl
    obtain ⟨k₃, c₃, h₃, hc₃l, hp₃, hp₃'⟩ := wl_fin_flip_c_reaches_3_p26 c₂ hc₂l
    have hp₁ : wlOrbit 1 ⟨some (3 : Fin 168), v, S⟩ = some cfg₁ := by
      have hp' := wl_orbit_succ hstep₀ 0
      simpa [wlOrbit] using hp'
    have hN₂ : wlOrbit (1 + k₁) ⟨some (3 : Fin 168), v, S⟩ = some c₂ := by
      rw [wl_orbit_add hp₁, h₂]
    have hN₃ : wlOrbit (1 + k₁ + k₃) ⟨some (3 : Fin 168), v, S⟩ = some c₃ := by
      rw [wl_orbit_add hN₂, h₃]
    have hc₁stk8 : cfg₁.stk (8 : Fin 27) = rest := rfl
    have hc₃stk : c₃.stk (8 : Fin 27) = rest := by rw [hp₃, hp₂, hc₁stk8]
    obtain ⟨k₄, c₄, h₄, hc₄l, hp₄⟩ := ih c₃ hc₃l hc₃stk
    have hN₄ : wlOrbit (1 + k₁ + k₃ + k₄) ⟨some (3 : Fin 168), v, S⟩ = some c₄ := by
      rw [wl_orbit_add hN₃, h₄]
    have h26 : c₄.stk (26 : Fin 27) = S (26 : Fin 27) := by rw [hp₄, hp₃', hp₂']; rfl
    exact ⟨1 + k₁ + k₃ + k₄, c₄, hN₄, hc₄l, h26⟩

-- ================= _p8 family: PSV LOOP cycle body =================

#print axioms wl_flip_c_reaches_3_p26
#print axioms wl_adv_c_reaches_5_p26
#print axioms wl_fin_flip_c_reaches_3_p26
#print axioms wl_qloop_reaches_7_p26

-- ================= inc 9b-2a-ii — _p26 PSV mirror (Spec 1, item 7 assembly leg 2b-ii) =================
/-
# inc 9b-2a-ii probe — _p26 PSV mirror (Spec 1, item 7 assembly leg 2b-ii)

PSV-side twin of inc 9b-2a: same mechanical `_p8` → `_p26` transform, slots 15/9/10 instead of
9/11/10. Every PSV-cycle step tower writes only slots {8, 9, 10, 15} (LOOP consumes @8 → pushes
true@9; ADV drains @15/@9 into @10; FIN pushes @10 on carry-out; FLIP drains @10 into @9) — slot 26
(BLANK) untouched, conjunct threads by rfl tower-reads.

Order: flip_psv_p26 (drain 35→32) → adv_psv_p26 (33→34) → fin_flip_psv_p26 (34→32, rides
flip_psv_p26 + step34 register cases) → psv_loop leg p26 (32→36, fuel induction).
-/

theorem wl_flip_psv_reaches_32_p26 : ∀ (o : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (35 : Fin 168) → cfg.stk (10 : Fin 27) = o →
      ∃ (k : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit k cfg = some c' ∧ c'.l = some (32 : Fin 168) ∧
        c'.stk (8 : Fin 27) = cfg.stk (8 : Fin 27) ∧
        c'.stk (26 : Fin 27) = cfg.stk (26 : Fin 27) := by
  intro o
  induction o with
  | nil =>
    intro cfg hL hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (35 : Fin 168) := by simpa using hL
    subst hl0
    have h10' : S (10 : Fin 27) = [] := hstk
    have hstep := wl_flip_psv_none_gen v S h10'
    refine ⟨1, ⟨some (32 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update S (10 : Fin 27) []⟩, ?_, rfl, rfl, rfl⟩
    have hpeel : (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (35 : Fin 168), v, S⟩) =
      walkPhaseTM.step ⟨some (35 : Fin 168), v, S⟩ := rfl
    show (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (35 : Fin 168), v, S⟩) = _
    rw [hpeel, hstep]
  | cons b rest ih =>
    intro cfg hL hstk
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (35 : Fin 168) := by simpa using hL
    subst hl0
    have h10' : S (10 : Fin 27) = b :: rest := hstk
    have hstep₀ := wl_flip_psv_some_gen v b rest S h10'
    let cfg₁ : walkPhaseTM.Cfg := ⟨some (35 : Fin 168),
      (some b, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update (Function.update S (10 : Fin 27) rest)
        (15 : Fin 27) (b :: S (15 : Fin 27))⟩
    have hc₁l : cfg₁.l = some (35 : Fin 168) := rfl
    have hc₁stk : cfg₁.stk (10 : Fin 27) = rest := rfl
    obtain ⟨k, c', horbit, hc'l, hp8, hp26⟩ := ih cfg₁ hc₁l hc₁stk
    have hcomp : wlOrbit (k + 1) ⟨some (35 : Fin 168), v, S⟩ = some c' := by
      have h2 : (flip bind walkPhaseTM.step)^[1]
          (some ⟨some (35 : Fin 168), v, S⟩) = some cfg₁ := hstep₀
      have h3 : (flip bind walkPhaseTM.step)^[k] (some cfg₁) = some c' := horbit
      have h4 : (flip bind walkPhaseTM.step)^[k]
          ((flip bind walkPhaseTM.step)^[1]
            (some ⟨some (35 : Fin 168), v, S⟩)) = some c' :=
        Eq.trans (congrArg _ h2) h3
      have h1 : (flip bind walkPhaseTM.step)^[k + 1]
          (some ⟨some (35 : Fin 168), v, S⟩) =
        (flip bind walkPhaseTM.step)^[k]
          ((flip bind walkPhaseTM.step)^[1]
            (some ⟨some (35 : Fin 168), v, S⟩)) := by
        rw [Function.iterate_add, Function.comp_apply]
      exact Eq.trans h1 h4
    refine ⟨k + 1, c', hcomp, hc'l, hp8, hp26⟩


theorem wl_adv_psv_reaches_34_p26 : ∀ (oa ob : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (33 : Fin 168) →
      cfg.stk (15 : Fin 27) = oa → cfg.stk (9 : Fin 27) = ob →
      ∃ (k : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit k cfg = some c' ∧ c'.l = some (34 : Fin 168) ∧
        c'.stk (8 : Fin 27) = cfg.stk (8 : Fin 27) ∧
        c'.stk (26 : Fin 27) = cfg.stk (26 : Fin 27) := by
  intro oa
  induction oa with
  | nil =>
    intro ob
    induction ob with
    | nil =>
      intro cfg hL h15 h9
      rcases cfg with ⟨l0, v, S⟩
      have hl0 : l0 = some (33 : Fin 168) := by simpa using hL
      subst hl0
      have h15' : S (15 : Fin 27) = [] := h15
      have h9' : S (9 : Fin 27) = [] := h9
      have hstep := wl_adv_psv_both_nil_gen v S h15' h9'
      refine ⟨1, ⟨some (34 : Fin 168), (none, none, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
        Function.update (Function.update S (15 : Fin 27) []) (9 : Fin 27) []⟩, ?_, rfl, rfl, rfl⟩
      have hpeel : (flip bind walkPhaseTM.step)^[1]
          (some ⟨some (33 : Fin 168), v, S⟩) =
        walkPhaseTM.step ⟨some (33 : Fin 168), v, S⟩ := rfl
      show (flip bind walkPhaseTM.step)^[1]
          (some ⟨some (33 : Fin 168), v, S⟩) = _
      rw [hpeel, hstep]
    | cons b rb ih =>
      intro cfg hL h15 h9
      rcases cfg with ⟨l0, v, S⟩
      have hl0 : l0 = some (33 : Fin 168) := by simpa using hL
      subst hl0
      have h15' : S (15 : Fin 27) = [] := h15
      have h9' : S (9 : Fin 27) = b :: rb := h9
      have hstep₀ := wl_adv_psv_nil_cons_gen v b rb S h15' h9'
      let cfg₁ : walkPhaseTM.Cfg := ⟨some (33 : Fin 168),
        (none, some b, v.2.2.1, faCarry false b v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (Function.update S (15 : Fin 27) [])
            (9 : Fin 27) rb)
          (10 : Fin 27) (faSum false b v.2.2.2.1 :: S (10 : Fin 27))⟩
      have hc₁l : cfg₁.l = some (33 : Fin 168) := rfl
      have hc₁stk15 : cfg₁.stk (15 : Fin 27) = [] := rfl
      have hc₁stk9 : cfg₁.stk (9 : Fin 27) = rb := rfl
      obtain ⟨k, c', horbit, hc'l, hp8, hp26⟩ := ih cfg₁ hc₁l hc₁stk15 hc₁stk9
      have hcomp : wlOrbit (k + 1) ⟨some (33 : Fin 168), v, S⟩ = some c' := by
        have h2 : (flip bind walkPhaseTM.step)^[1]
            (some ⟨some (33 : Fin 168), v, S⟩) = some cfg₁ := hstep₀
        have h3 : (flip bind walkPhaseTM.step)^[k] (some cfg₁) = some c' := horbit
        have h4 : (flip bind walkPhaseTM.step)^[k]
            ((flip bind walkPhaseTM.step)^[1]
              (some ⟨some (33 : Fin 168), v, S⟩)) = some c' :=
          Eq.trans (congrArg _ h2) h3
        have h1 : (flip bind walkPhaseTM.step)^[k + 1]
            (some ⟨some (33 : Fin 168), v, S⟩) =
          (flip bind walkPhaseTM.step)^[k]
            ((flip bind walkPhaseTM.step)^[1]
              (some ⟨some (33 : Fin 168), v, S⟩)) := by
          rw [Function.iterate_add, Function.comp_apply]
        exact Eq.trans h1 h4
      refine ⟨k + 1, c', hcomp, hc'l, hp8, hp26⟩
  | cons a ra ih =>
    intro ob
    cases ob with
    | nil =>
      intro cfg hL h15 h9
      rcases cfg with ⟨l0, v, S⟩
      have hl0 : l0 = some (33 : Fin 168) := by simpa using hL
      subst hl0
      have h15' : S (15 : Fin 27) = a :: ra := h15
      have h9' : S (9 : Fin 27) = [] := h9
      have hstep₀ := wl_adv_psv_cons_nil_gen v a ra S h15' h9'
      let cfg₁ : walkPhaseTM.Cfg := ⟨some (33 : Fin 168),
        (some a, none, v.2.2.1, faCarry a false v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (Function.update S (15 : Fin 27) ra)
            (9 : Fin 27) [])
          (10 : Fin 27) (faSum a false v.2.2.2.1 :: S (10 : Fin 27))⟩
      have hc₁l : cfg₁.l = some (33 : Fin 168) := rfl
      have hc₁stk15 : cfg₁.stk (15 : Fin 27) = ra := rfl
      have hc₁stk9 : cfg₁.stk (9 : Fin 27) = [] := rfl
      obtain ⟨k, c', horbit, hc'l, hp8, hp26⟩ := ih [] cfg₁ hc₁l hc₁stk15 hc₁stk9
      have hcomp : wlOrbit (k + 1) ⟨some (33 : Fin 168), v, S⟩ = some c' := by
        have h2 : (flip bind walkPhaseTM.step)^[1]
            (some ⟨some (33 : Fin 168), v, S⟩) = some cfg₁ := hstep₀
        have h3 : (flip bind walkPhaseTM.step)^[k] (some cfg₁) = some c' := horbit
        have h4 : (flip bind walkPhaseTM.step)^[k]
            ((flip bind walkPhaseTM.step)^[1]
              (some ⟨some (33 : Fin 168), v, S⟩)) = some c' :=
          Eq.trans (congrArg _ h2) h3
        have h1 : (flip bind walkPhaseTM.step)^[k + 1]
            (some ⟨some (33 : Fin 168), v, S⟩) =
          (flip bind walkPhaseTM.step)^[k]
            ((flip bind walkPhaseTM.step)^[1]
              (some ⟨some (33 : Fin 168), v, S⟩)) := by
          rw [Function.iterate_add, Function.comp_apply]
        exact Eq.trans h1 h4
      refine ⟨k + 1, c', hcomp, hc'l, hp8, hp26⟩
    | cons b rb =>
      intro cfg hL h15 h9
      rcases cfg with ⟨l0, v, S⟩
      have hl0 : l0 = some (33 : Fin 168) := by simpa using hL
      subst hl0
      have h15' : S (15 : Fin 27) = a :: ra := h15
      have h9' : S (9 : Fin 27) = b :: rb := h9
      have hstep₀ := wl_adv_psv_cons_cons_gen v a b ra rb S h15' h9'
      let cfg₁ : walkPhaseTM.Cfg := ⟨some (33 : Fin 168),
        (some a, some b, v.2.2.1, faCarry a b v.2.2.2.1, v.2.2.2.2),
        Function.update
          (Function.update (Function.update S (15 : Fin 27) ra)
            (9 : Fin 27) rb)
          (10 : Fin 27) (faSum a b v.2.2.2.1 :: S (10 : Fin 27))⟩
      have hc₁l : cfg₁.l = some (33 : Fin 168) := rfl
      have hc₁stk15 : cfg₁.stk (15 : Fin 27) = ra := rfl
      have hc₁stk9 : cfg₁.stk (9 : Fin 27) = rb := rfl
      obtain ⟨k, c', horbit, hc'l, hp8, hp26⟩ := ih rb cfg₁ hc₁l hc₁stk15 hc₁stk9
      have hcomp : wlOrbit (k + 1) ⟨some (33 : Fin 168), v, S⟩ = some c' := by
        have h2 : (flip bind walkPhaseTM.step)^[1]
            (some ⟨some (33 : Fin 168), v, S⟩) = some cfg₁ := hstep₀
        have h3 : (flip bind walkPhaseTM.step)^[k] (some cfg₁) = some c' := horbit
        have h4 : (flip bind walkPhaseTM.step)^[k]
            ((flip bind walkPhaseTM.step)^[1]
              (some ⟨some (33 : Fin 168), v, S⟩)) = some c' :=
          Eq.trans (congrArg _ h2) h3
        have h1 : (flip bind walkPhaseTM.step)^[k + 1]
            (some ⟨some (33 : Fin 168), v, S⟩) =
          (flip bind walkPhaseTM.step)^[k]
            ((flip bind walkPhaseTM.step)^[1]
              (some ⟨some (33 : Fin 168), v, S⟩)) := by
          rw [Function.iterate_add, Function.comp_apply]
        exact Eq.trans h1 h4
      refine ⟨k + 1, c', hcomp, hc'l, hp8, hp26⟩


theorem wl_fin_flip_psv_reaches_32_p26 : ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (34 : Fin 168) →
    ∃ (k : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit k cfg = some c' ∧ c'.l = some (32 : Fin 168) ∧
      c'.stk (8 : Fin 27) = cfg.stk (8 : Fin 27) ∧
        c'.stk (26 : Fin 27) = cfg.stk (26 : Fin 27) := by
  intro cfg hL
  rcases cfg with ⟨l0, v, S⟩
  have hl0 : l0 = some (34 : Fin 168) := by simpa using hL
  subst hl0
  rcases v with ⟨A, B, C, E, F⟩
  cases E with
  | false =>
    have hstep₀ := wl_step34_false A B C F S
    obtain ⟨k₂, c₃, h₃, hc₃l, hp₃, hp₂₆⟩ :=
      wl_flip_psv_reaches_32_p26 (S (10 : Fin 27))
        ⟨some (35 : Fin 168), (A, B, C, false, F), S⟩ rfl rfl
    have hcomp : wlOrbit (1 + k₂) ⟨some (34 : Fin 168), (A, B, C, false, F), S⟩ = some c₃ := by
      have hp : wlOrbit 1 ⟨some (34 : Fin 168), (A, B, C, false, F), S⟩ =
          some ⟨some (35 : Fin 168), (A, B, C, false, F), S⟩ := by
        have hp' := wl_orbit_succ hstep₀ 0
        simpa [wlOrbit] using hp'
      rw [wl_orbit_add hp, h₃]
    exact ⟨1 + k₂, c₃, hcomp, hc₃l, hp₃, hp₂₆⟩
  | true =>
    have hstep₀ := wl_step34_true A B C F S
    obtain ⟨k₂, c₃, h₃, hc₃l, hp₃, hp₂₆⟩ :=
      wl_flip_psv_reaches_32_p26 (true :: S (10 : Fin 27))
        ⟨some (35 : Fin 168), (A, B, C, true, F),
          Function.update S (10 : Fin 27) (true :: S (10 : Fin 27))⟩ rfl rfl
    have hcomp : wlOrbit (1 + k₂) ⟨some (34 : Fin 168), (A, B, C, true, F), S⟩ = some c₃ := by
      have hp : wlOrbit 1 ⟨some (34 : Fin 168), (A, B, C, true, F), S⟩ =
          some ⟨some (35 : Fin 168), (A, B, C, true, F),
            Function.update S (10 : Fin 27) (true :: S (10 : Fin 27))⟩ := by
        have hp' := wl_orbit_succ hstep₀ 0
        simpa [wlOrbit] using hp'
      rw [wl_orbit_add hp, h₃]
    exact ⟨1 + k₂, c₃, hcomp, hc₃l, hp₃, hp₂₆⟩


theorem wl_psv_loop_reaches_36_p26 : ∀ (o : List Bool),
    ∀ (cfg : walkPhaseTM.Cfg), cfg.l = some (32 : Fin 168) → cfg.stk (8 : Fin 27) = o →
      ∃ (k : ℕ) (c' : walkPhaseTM.Cfg), wlOrbit k cfg = some c' ∧ c'.l = some (36 : Fin 168) ∧
      c'.stk (26 : Fin 27) = cfg.stk (26 : Fin 27) := by
  intro o
  induction o with
  | nil =>
    intro cfg hL h8
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (32 : Fin 168) := by simpa using hL
    subst hl0
    have hstep := wl_step32_nil v S h8
    refine ⟨1, ⟨some (36 : Fin 168), (none, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2),
      Function.update S (8 : Fin 27) []⟩, ?_, rfl, rfl⟩
    have hpeel : (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (32 : Fin 168), v, S⟩) =
      walkPhaseTM.step ⟨some (32 : Fin 168), v, S⟩ := rfl
    show (flip bind walkPhaseTM.step)^[1]
        (some ⟨some (32 : Fin 168), v, S⟩) = _
    rw [hpeel, hstep]
  | cons b rest ih =>
    intro cfg hL h8
    rcases cfg with ⟨l0, v, S⟩
    have hl0 : l0 = some (32 : Fin 168) := by simpa using hL
    subst hl0
    have hstep₀ := wl_step32_cons v b rest S h8
    let cfg₁ : walkPhaseTM.Cfg := ⟨some (33 : Fin 168),
      (some b, v.2.1, v.2.2.1, false, v.2.2.2.2),
      Function.update (Function.update S (8 : Fin 27) rest)
        (9 : Fin 27) (true :: S (9 : Fin 27))⟩
    have hc₁l : cfg₁.l = some (33 : Fin 168) := rfl
    obtain ⟨k₁, c₂, h₂, hc₂l, hp₂, hp₂'⟩ :=
      wl_adv_psv_reaches_34_p26 (cfg₁.stk (15 : Fin 27)) (cfg₁.stk (9 : Fin 27)) cfg₁ hc₁l rfl rfl
    obtain ⟨k₃, c₃, h₃, hc₃l, hp₃, hp₃'⟩ := wl_fin_flip_psv_reaches_32_p26 c₂ hc₂l
    have hp₁ : wlOrbit 1 ⟨some (32 : Fin 168), v, S⟩ = some cfg₁ := by
      have hp' := wl_orbit_succ hstep₀ 0
      simpa [wlOrbit] using hp'
    have hN₂ : wlOrbit (1 + k₁) ⟨some (32 : Fin 168), v, S⟩ = some c₂ := by
      rw [wl_orbit_add hp₁, h₂]
    have hN₃ : wlOrbit (1 + k₁ + k₃) ⟨some (32 : Fin 168), v, S⟩ = some c₃ := by
      rw [wl_orbit_add hN₂, h₃]
    have hc₁stk8 : cfg₁.stk (8 : Fin 27) = rest := rfl
    have hc₃stk : c₃.stk (8 : Fin 27) = rest := by rw [hp₃, hp₂, hc₁stk8]
    obtain ⟨k₄, c₄, h₄, hc₄l, hp₄⟩ := ih c₃ hc₃l hc₃stk
    have hN₄ : wlOrbit (1 + k₁ + k₃ + k₄) ⟨some (32 : Fin 168), v, S⟩ = some c₄ := by
      rw [wl_orbit_add hN₃, h₄]
    have h26 : c₄.stk (26 : Fin 27) = S (26 : Fin 27) := by rw [hp₄, hp₃', hp₂']; rfl
    exact ⟨1 + k₁ + k₃ + k₄, c₄, hN₄, hc₄l, h26⟩

-- ================= round fin-flips (plain) =================

#print axioms wl_flip_psv_reaches_32_p26
#print axioms wl_adv_psv_reaches_34_p26
#print axioms wl_fin_flip_psv_reaches_32_p26
#print axioms wl_psv_loop_reaches_36_p26

