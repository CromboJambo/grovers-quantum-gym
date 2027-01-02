import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Fintype.Prod
import PvsNP
import StreamModel
import WalkPhase

open Turing StateTransition TM2 Stmt

/-!
# Probe: WalkPhase assembly — pass 1 prelude (M3′c-1, §9.35)

P7 assembles the region walk per §9.34.F's staging; **pass 1 lands the prelude**
(peels + conversion/parking + repair + dup + PSV derivation), frontier halt at
PSV LOOP exhaustion (pass 2 retargets it to L-BRANCH).

## Correction #5 (§9.35.A) — repair slot swap

§9.34.A's "repairTM converts in place @4" is mechanically impossible: P1's
repairTM is a drain-reverse (pop → push per bit), which requires source ≠
target. Resolution at zero K cost: entry-empty **@6** hosts RFWD post-repair;
dupTM retargets TMARK2 to the freed **@4**. Liveness verified across the full
span (§9.35.A); D-A/D-C untouched — K stays Fin 27.

## Seeding (P1/P3 harness contracts)

Both conversion machines were probe-validated with their accumulator
preloaded `[false]` ("init [false]", §9.33.B). WalkPhase enters with working
slots empty, so the machine seeds them itself via transparent pushes (+0
steps): **PEEL_BLANK's exit chain seeds ACC@9 := [false]** before QLOOP;
**DUP_B's exhaustion arm seeds P_acc@15 := [false]** before PSV CP_A. The
first increment consumes the seed digit (no residue — re-traced: q=1 → bin(1)
exact width).

## Pass 2 (+L): correction #7 — Ctr seeding gap

P2's probe mirror preloaded ctr=bin(q+3)=STR; the walk spec never says where
WalkPhase gets it (census 16–25 empty at entry; NEWCTR rebuilds only covers
cells ≥1). Fix: **CTR_SEED** (labels 159–160, slack allocation — 36–60 fully
committed), dupTM idiom verbatim: SEED_A drains STR@14→SCR@11 (reverse),
SEED_B drains SCR@11→dual-push(Ctr@17, STR@14) (reverse-of-reverse = original
order into both; STR preserved for region A). Placed between L-MAT cluster
exit and L-DRIVER: PF_B/PT_B exhaustion → SEED_A(159); SEED_B exhaustion →
**load carry-reset c4/c5 := false** + goto L-DRIVER(59) — reproduces P2's
entry σ contract for cell 0 (PSV residue would otherwise poison the first
COMPUTE; D-E pattern: rides the exhaustion chain, zero new labels).

## Correction #6 (§9.35, found by pass-1 boundary scan)

PARK_STR_B's copy-park idiom **restores** ACC (validated P1 behavior), leaving
the dead residue bin(q+3)@9 after conversion. That residue collides with
dup-SCR@9 (observed: TMARK2/TMARK polluted to 5 bits), PSV-S@9, and region-A
lenSV@9 (§9.35.B). Fix: explicit **ACC_DRAIN (label 25)** discards the residue
between conversion and repair — STR@14 holds the copy, so nothing downstream
needs it. Prelude bases shift +1: repair 26, dup 27–28, PSV 29–35.

## σ unification (§9.35.C)

AddReg/Option Bool bodies converted mechanically to CCReg = (c1,c2,c3,c4,c5)
with embedding x?↦c1, y?↦c2, carry↦c4: set-x?/set-y? constructions and
`(fun s h => (h, s.2))` pop continuations pass through type-correct as-is;
carry reads translate to `s.2.2.2.1`; carry-reset/update builds nest to
preserve c3/c5. Converter residual report: every remaining `s.2.2` is a
verified passthrough construction (conversion ×19, PSV ×4).

## Instance and ledger

q=3, |w|=2 (w=[t,f] → WREV@4=[f,t]), s=2, T=2, B=2; blank tested at both
values (the prelude is blank-independent except the BLANK@26 park). Ledger
prediction **123** steps: peels 6 + conversion 75 (P1 q=3 pin — matched
exactly by boundary scan) + ACC_DRAIN 4 + repair 3 (|w|+1) + dup 6 (2T+2) +
PSV 29 (P3 s=2 pin — matched exactly). **Scan-authoritative** (gate-1
rhythm): scans and dumps first, pins after verification. Boundary-scan
findings: conversion = exactly 75, PSV = exactly 29, repair = 3; P_sv =
bin(3) = [t,t] LSB-first (3 = 11b).

## Labels (Λ := Fin 168; pass-1 usage 0–34)

0–2   peels (P6 verbatim; PEEL_BLANK exit + ACC seed)
3–24  conversion/parking (P1 derivePatternsTM 0–21 + 3)
25    ACC_DRAIN (correction #6: discard dead residue bin(q+3)@9)
26    repair (P1 repairTM; WREV@4 → RFWD@6)
27–28 dup (P1 dupTM 0–1 + 27; TMARK@5 → TMARK2@4, TMARK restored for L fuel)
29–35 PSV derivation (P3 derivePSVTM 0–6 + 29; P_sv = bin(s+1) @15)
36+   reserved: L-MAT/L-core/A/B/R-MAT/R (passes 2–5, §9.35.D shifted +1)
-/


/-- Step count until halt (None if maxN exhausted first) — P2/P5/P6 idiom. -/
partial def haltStep (M : FinTM2) (maxN : Nat) (cfg : M.Cfg) : Option Nat :=
  if maxN = 0 then none
  else
    match M.step cfg with
    | none => some 0
    | some c =>
        match haltStep M (maxN - 1) c with
        | none => none
        | some r => some (r + 1)

/-- Run to halt (or maxN); Some final config iff halted. -/
partial def finalWP (cfg : walkPhaseTM.Cfg) (maxN : Nat := 1600) :
    Option walkPhaseTM.Cfg :=
  if maxN = 0 then none
  else match walkPhaseTM.step cfg with
    | none => some cfg
    | some c' => finalWP c' (maxN - 1)

-- ================= expected values (q=3, |w|=2, s=2, T=2, B=2) =================

/-- PF = bin(q+1) = bin(4) LSB-first — the exact P1/P2 literal. -/
def wpPF : List Bool := [false, false, true]
/-- PT = bin(q+2) = bin(5) LSB-first. -/
def wpPT : List Bool := [true, false, true]
/-- STR = bin(q+3) = bin(6) LSB-first. -/
def wpSTR : List Bool := [false, true, true]
/-- P_sv = bin(s+1) = bin(3) LSB-first (s=2): 3 = 11b -> [t,t]. -/
def wpPSV : List Bool := [true, true]
/-- RFWD = w forward = [t,f] (repair reverses WREV=[f,t]). -/
def wpRFWD : List Bool := [true, false]
/-- 2-marker lists (T=2 / B=2 / |w|=2 / s=2). -/
def wpM : List Bool := [false, false]
/-- TAPE residue below the peel point — untouched by the prelude. -/
def wpResidue : List Bool := [false, true, false]
/-- Entry tape head-first: encLenUnary(3) ++ blankBlock(b) ++ residue. -/
def wpTape (b : Bool) : List Bool :=
  [false, false, false, true] ++ [true, b] ++ wpResidue

-- ================= expected O stream (P2 literals verbatim) =================

/-- Foldr skeleton and-tag — one per cell, before the cell unit. -/
def rlSkel : List Bool := [false, true, false]

/-- Cell k=0 unit (C=6, c=4, symIdx=10) — probe-cellcycle's cc1Stream verbatim. -/
def rlUnit10 : List Bool :=
  [false, true, false]
  ++ [false, false, false]
  ++ [false, false, false, false, true]
  ++ [true, false, true, false]
  ++ [false, false, true]
  ++ [false, false, false]
  ++ [false, false, false, true]
  ++ [true, true, false]

/-- Cell k=1 unit (C=12, c=4, symIdx=16 width extension) — cc2Stream verbatim. -/
def rlUnit16 : List Bool :=
  [false, true, false]
  ++ [false, false, false]
  ++ [false, false, false, false, false, true]
  ++ [true, false, false, false, false]
  ++ [false, false, true]
  ++ [false, false, false]
  ++ [false, false, false, false, true]
  ++ [true, true, false, false]

/-- blank=false region-L stream: skel ++ unit₁₀ ++ skel ++ unit₁₆. -/
def rlStreamFalse : List Bool := rlSkel ++ rlUnit10 ++ rlSkel ++ rlUnit16

/-- Cell unit for symIdx=11 (C=6, c=5): lenPref(11) L=4, encNat(11) = 1011₂. -/
def rlUnit11 : List Bool :=
  [false, true, false]
  ++ [false, false, false]
  ++ [false, false, false, false, true]
  ++ [true, false, true, true]
  ++ [false, false, true]
  ++ [false, false, false]
  ++ [false, false, false, true]
  ++ [true, true, false]

/-- Cell unit for symIdx=17 (C=12, c=5): lenPref(17) L=5, encNat(17) = 10001₂. -/
def rlUnit17 : List Bool :=
  [false, true, false]
  ++ [false, false, false]
  ++ [false, false, false, false, false, true]
  ++ [true, false, false, false, true]
  ++ [false, false, true]
  ++ [false, false, false]
  ++ [false, false, false, false, true]
  ++ [true, true, false, false]

/-- blank=true region-L stream: skel ++ unit₁₁ ++ skel ++ unit₁₇. -/
def rlStreamTrue : List Bool := rlSkel ++ rlUnit11 ++ rlSkel ++ rlUnit17

-- ================= expected region-A values (P3 literals verbatim) =================

/-- |w|=2, w=[t,f] stream: skel ++ special(22,18,21) ++ skel ++ A_f(28,24) ++ skel ++ A_true(35,30) ++ skel ++ A_w(41,36) ++ skel ++ A_w(46,42). -/
def raStreamA2 : List Bool := [false, true, false, false, true, false, false, false, false, false, false, false, false, false, true, true, false, true, true, false, false, true, false, false, false, false, false, false, false, false, false, true, true, false, false, true, false, false, false, false, false, false, false, false, false, true, true, false, true, false, true, false, true, false, false, true, false, false, false, false, false, false, false, false, false, true, true, true, true, false, false, false, false, true, false, false, false, false, false, false, false, false, true, true, true, false, false, false, false, true, false, false, true, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, true, true, false, false, true, false, false, false, false, false, false, false, false, true, true, true, true, true, false, false, true, false, false, true, false, false, false, false, false, false, false, false, false, false, true, true, false, true, false, false, true, false, false, true, false, false, false, false, false, false, false, false, false, true, true, false, false, true, false, false, false, true, false, false, true, false, false, false, false, false, false, false, false, false, false, true, true, false, true, true, true, false, false, false, true, false, false, false, false, false, false, false, false, false, true, true, false, true, false, true, false]

/-- Final counter, |w|=2: headIdx(7) = bin(48) LSB-first — region B handoff. -/
def raCtrA2 : List Bool := [false, false, false, false, true, true]

-- ================= expected region-B values (P4 literals verbatim) =================

/-- B = 2: heads 48, 54 (entry Ctr bin(48), stride 6). 2 × 28 = 56 bits. -/
def rbStreamB2 : List Bool :=
  [false, true, false, false, true, false, true, false, false, false, false, true, false, false, false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, true, false, false, true, false, true, false, false, false, false, true, false, false, false, false, false, false, false, false, false, true, true, true, false, true, true, false]

/-- Final counter after B=2: 48 + 12 = bin(60) LSB-first. -/
def rbCtrB2 : List Bool := [false, false, true, true, true, true]

-- ================= criterion-A instance defs (P5 probe-regionr.lean verbatim) =================

/-- Concrete minimal SimpleTM for the criterion-A instance pin: only q, blank
and start are inspected by gadget_initial_partial (delta/accept are never
evaluated on the initial family). -/
def probeTM : SimpleTM where
  q := 3
  start := ⟨2, by decide⟩
  accept := ⟨0, by decide⟩
  blank := false
  delta := fun _ _ => (⟨0, by decide⟩, false, HeadDir.L)

/-- x₀ = replicate |w| false ++ [true] ++ w with w = [t,f], |w| = 2
(§9.33.A instantiation; n = 7, B = 2). -/
def x0Probe : BitString := [false, false, true, true, false]

/-- Final counter after region R: bin(78) LSB-first (60 + 3·6; P5's rrCtrFinal
verbatim). y-independent: the SumC/carryC chain never reads CONST. -/
def wpCtrR78 : List Bool := [false, true, true, true, false, false, true]

-- ================= configs =================

/-- WP(b): prelude entry mirroring setupTM-halt (§9.34.A), q=3 tape with blank
bit b; RUNW/START/TMARK/BRUN = 2 markers each; working slots empty. -/
def cfgWP (b : Bool) : walkPhaseTM.Cfg :=
  ⟨some (0 : Fin 168), (none, none, none, false, false),
    wpStk (wpTape b) wpM wpM [] [false, true] wpM wpM⟩

-- ================= pass-3 A-zone scan (gate-1: authoritative before pinning) =================

#eval haltStep walkPhaseTM 1600 (cfgWP false)   -- predicted 1498 = 250 + 1 + 4 drain + 424 A + 1 catchall
#eval haltStep walkPhaseTM 1600 (cfgWP true)    -- predicted 1498 (PROVISIONAL — PT instance may diverge; scan-authoritative)

/-- Compact per-step dump: label, carries, key slots, O length. -/
def wpDumpLine (n : Nat) (c : walkPhaseTM.Cfg) : String :=
  s!"^{n} lbl={labelAtWP c} sig=[{c.var.1},{c.var.2.1},{c.var.2.2.1},{c.var.2.2.2.1},{c.var.2.2.2.2}] Ctr={ctrAtWP c} CONST={constAtWP c} STR={strAtWP c} TMARK={tmarkAtWP c} TMARK2={tmark2AtWP c} RUNW={runwAtWP c} BRUN={brunAtWP c} MF={mfAtWP c} H={hAtWP c} SC={sumcAtWP c} LH={lenhAtWP c} RS={rsAtWP c} SCR={sAtWP c} SV={sumsvAtWP c} SS={sumsAtWP c} LS={lensAtWP c} RC={rcAtWP c} O.len={(oAtWP c).length}"

#eval do
  for b in [false, true] do
    let cfg := cfgWP b
    IO.println s!"=== WP({b}) pass-5 scan (cluster zone + drain terminus) ==="
    let mut cur : Option walkPhaseTM.Cfg := some cfg
    let mut n := 0
    while n < 1600 && cur.isSome do
      n := n + 1
      cur := walkPhaseTM.step cur.get!
      if (n >= 782 && n <= 800) || (n >= 1490 && n <= 1500) then
        IO.println (match cur with
          | none => s!"^{n} HALTED"
          | some c' => wpDumpLine n c')
    IO.println s!"WP({b}): haltStep={haltStep walkPhaseTM 1600 cfg}"
    match finalWP cfg with
    | none => IO.println s!"WP({b}): did not halt within budget"
    | some fin =>
        IO.println s!"WP({b}): FINAL Ctr={ctrAtWP fin} CONST={constAtWP fin} O.len={(oAtWP fin).length}"
        IO.println s!"WP({b}):   RUNW={runwAtWP fin} MF={mfAtWP fin} STR={strAtWP fin} PF={pfAtWP fin} PT={ptAtWP fin} PSV={psvAtWP fin}"
        IO.println s!"WP({b}):   TMARK={tmarkAtWP fin} TMARK2={tmark2AtWP fin} RFWD={rfwdAtWP fin} TAPE={tapeAtWP fin} BLANK={blankAtWP fin} label={labelAtWP fin}"

-- ================= pins (native_decide; N = scan-authoritative) =================

/-- Q = 3 peeled qBlock markers (terminator dropped). -/
def wpQ3 : List Bool := [false, false, false]

/-- **WP full-chain halt, blank=false.** Exactly 1498 steps — exact ledger:
prelude+L+A 679 + region B 105 + catchall hop 1 (D-E boundary, ^[784]) +
R-MAT cluster 9 (branch 1 + PF drain 4 + dual-push 4; P6 ledger verbatim) +
region R 705 (P5's scan-authoritative count; entry contract ^[793] ≡ cfgRR
slot-by-slot — fuel value-insensitive per R_DRIVER's presence-only branch). -/
theorem wp_halt_false : haltStep walkPhaseTM 1600 (cfgWP false) = some 1498 := by
  native_decide

/-- **WP full-chain halt, blank=true.** PROVISIONAL same count — region B is
blank-independent, but R's CONST=PT changes the y digits feeding FIN's carry
branches; scan-authoritative (reconcile after first scan). -/
theorem wp_halt_true : haltStep walkPhaseTM 1600 (cfgWP true) = some 1498 := by
  native_decide


/-- **WP peels + ACC seed, ^[6].** qBlock → Q markers, blankBlock → BLANK@26,
PEEL_BLANK's exit chain seeds ACC@9 := [false] (the P1 harness contract),
TAPE = residue only. -/
theorem wp_peels_false :
    Option.map qAtWP ((flip bind walkPhaseTM.step)^[6] (cfgWP false)) = some wpQ3 ∧
    Option.map accAtWP ((flip bind walkPhaseTM.step)^[6] (cfgWP false)) = some [false] ∧
    Option.map blankAtWP ((flip bind walkPhaseTM.step)^[6] (cfgWP false)) = some [false] ∧
    Option.map tapeAtWP ((flip bind walkPhaseTM.step)^[6] (cfgWP false)) = some wpResidue := by
  native_decide

/-- **WP conversion exit, ^[81].** PF/PT/STR parked at the P1 literals; ACC@9
still holds the bin(6) residue — PARK_STR_B's copy-park RESTORE idiom captured
(the correction-#6 landmine); ACC_DRAIN is next. -/
theorem wp_conv_exit_false :
    Option.map pfAtWP ((flip bind walkPhaseTM.step)^[81] (cfgWP false)) = some wpPF ∧
    Option.map ptAtWP ((flip bind walkPhaseTM.step)^[81] (cfgWP false)) = some wpPT ∧
    Option.map strAtWP ((flip bind walkPhaseTM.step)^[81] (cfgWP false)) = some wpSTR ∧
    Option.map accAtWP ((flip bind walkPhaseTM.step)^[81] (cfgWP false)) = some [false, true, true] := by
  native_decide

/-- **WP repair exit, ^[88].** Correction #5 end-to-end: WREV@4=[f,t] drained
into RFWD@6=[t,f] (w forward); slot @4 freed for TMARK2. -/
theorem wp_repair_false :
    Option.map rfwdAtWP ((flip bind walkPhaseTM.step)^[88] (cfgWP false)) = some wpRFWD ∧
    Option.map tmark2AtWP ((flip bind walkPhaseTM.step)^[88] (cfgWP false)) = some [] := by
  native_decide

/-- **WP dup exit + PSV seed, ^[94].** TMARK2@4 = TMARK@5 = [f,f] (copy for
region R + restore for region-L fuel); DUP_B's exhaustion arm seeds
P_acc@15 := [false] before PSV CP_A. -/
theorem wp_dup_false :
    Option.map tmark2AtWP ((flip bind walkPhaseTM.step)^[94] (cfgWP false)) = some wpM ∧
    Option.map tmarkAtWP ((flip bind walkPhaseTM.step)^[94] (cfgWP false)) = some wpM ∧
    Option.map psvAtWP ((flip bind walkPhaseTM.step)^[94] (cfgWP false)) = some [false] := by
  native_decide

/-- **WP prelude exit / L entry, ^[123].** PSV LOOP exhaustion now transitions
to L-BRANCH(36) instead of halting: label=36 with the pass-1 final state
(patterns + P_sv parked, markers intact, BLANK/TAPE as parked). -/
theorem wp_l_entry_false :
    Option.map labelAtWP ((flip bind walkPhaseTM.step)^[123] (cfgWP false)) = some (some 36) ∧
    Option.map pfAtWP ((flip bind walkPhaseTM.step)^[123] (cfgWP false)) = some wpPF ∧
    Option.map ptAtWP ((flip bind walkPhaseTM.step)^[123] (cfgWP false)) = some wpPT ∧
    Option.map strAtWP ((flip bind walkPhaseTM.step)^[123] (cfgWP false)) = some wpSTR ∧
    Option.map psvAtWP ((flip bind walkPhaseTM.step)^[123] (cfgWP false)) = some wpPSV ∧
    Option.map tmarkAtWP ((flip bind walkPhaseTM.step)^[123] (cfgWP false)) = some wpM ∧
    Option.map blankAtWP ((flip bind walkPhaseTM.step)^[123] (cfgWP false)) = some [false] ∧
    Option.map tapeAtWP ((flip bind walkPhaseTM.step)^[123] (cfgWP false)) = some wpResidue := by
  native_decide

/-- **WP prelude exit / L entry, blank=true.** Same transition; BLANK=[true]. -/
theorem wp_l_entry_true :
    Option.map labelAtWP ((flip bind walkPhaseTM.step)^[123] (cfgWP true)) = some (some 36) ∧
    Option.map blankAtWP ((flip bind walkPhaseTM.step)^[123] (cfgWP true)) = some [true] := by
  native_decide

-- ================= pass-2 L-zone pins (all N scan-authoritative) =================

/-- **Cluster exit, ^[132].** Selection materialized: CONST@16 = PF (blank=false);
PF/PT both preserved by the dual-push; SCR drained; STR untouched. -/
theorem wp_cluster_exit_false :
    Option.map labelAtWP ((flip bind walkPhaseTM.step)^[132] (cfgWP false)) = some (some 159) ∧
    Option.map constAtWP ((flip bind walkPhaseTM.step)^[132] (cfgWP false)) = some wpPF ∧
    Option.map pfAtWP ((flip bind walkPhaseTM.step)^[132] (cfgWP false)) = some wpPF ∧
    Option.map ptAtWP ((flip bind walkPhaseTM.step)^[132] (cfgWP false)) = some wpPT ∧
    Option.map scrAtWP ((flip bind walkPhaseTM.step)^[132] (cfgWP false)) = some [] ∧
    Option.map strAtWP ((flip bind walkPhaseTM.step)^[132] (cfgWP false)) = some wpSTR := by
  native_decide

/-- **Cluster exit, blank=true.** CONST@16 = PT — the selection dispatch works. -/
theorem wp_cluster_exit_true :
    Option.map labelAtWP ((flip bind walkPhaseTM.step)^[132] (cfgWP true)) = some (some 159) ∧
    Option.map constAtWP ((flip bind walkPhaseTM.step)^[132] (cfgWP true)) = some wpPT := by
  native_decide

/-- **CTR_SEED exit, ^[140].** Correction #7 end-to-end: Ctr@17 = bin(q+3) seeded
from STR via the two-pass dupTM idiom; STR@14 preserved for region A; carries
c4/c5 reset false (P2 entry σ contract — cell 0 inherits them); TMARK intact. -/
theorem wp_seed_exit :
    Option.map labelAtWP ((flip bind walkPhaseTM.step)^[140] (cfgWP false)) = some (some 59) ∧
    Option.map ctrAtWP ((flip bind walkPhaseTM.step)^[140] (cfgWP false)) = some wpSTR ∧
    Option.map strAtWP ((flip bind walkPhaseTM.step)^[140] (cfgWP false)) = some wpSTR ∧
    Option.map scrAtWP ((flip bind walkPhaseTM.step)^[140] (cfgWP false)) = some [] ∧
    Option.map tmarkAtWP ((flip bind walkPhaseTM.step)^[140] (cfgWP false)) = some wpM ∧
    Option.map (fun c => c.var.2.2.2.1) ((flip bind walkPhaseTM.step)^[140] (cfgWP false)) = some false ∧
    Option.map (fun c => c.var.2.2.2.2) ((flip bind walkPhaseTM.step)^[140] (cfgWP false)) = some false := by
  native_decide

/-- **Cell-0 done, ^[191].** Counter advanced bin(6) → bin(12) = 6+6 (stride add);
O.len = 31 = skel(3) ++ unit₁₀(28); one TMARK consumed. -/
theorem wp_cell0_done :
    Option.map labelAtWP ((flip bind walkPhaseTM.step)^[191] (cfgWP false)) = some (some 59) ∧
    Option.map ctrAtWP ((flip bind walkPhaseTM.step)^[191] (cfgWP false)) = some [false, false, true, true] ∧
    Option.map (fun c => (oAtWP c).length) ((flip bind walkPhaseTM.step)^[191] (cfgWP false)) = some 31 ∧
    Option.map tmarkAtWP ((flip bind walkPhaseTM.step)^[191] (cfgWP false)) = some [false] := by
  native_decide

/-- **L exit / CONST_DRAIN_A entry, ^[251].** The pass-2 frontier state, now
mid-walk: label=161 with L's full output parked — O@18 = reverse(P2 stream),
Ctr hands off bin(18), CONST still holds the selection residue (the drain is
next). Everything else as pinned at pass-2 halt. -/
theorem wp_l_exit_false :
    Option.map labelAtWP ((flip bind walkPhaseTM.step)^[251] (cfgWP false)) = some (some 161) ∧
    Option.map oAtWP ((flip bind walkPhaseTM.step)^[251] (cfgWP false)) = some (List.reverse rlStreamFalse) ∧
    Option.map ctrAtWP ((flip bind walkPhaseTM.step)^[251] (cfgWP false)) = some [false, true, false, false, true] ∧
    Option.map constAtWP ((flip bind walkPhaseTM.step)^[251] (cfgWP false)) = some wpPF ∧
    Option.map strAtWP ((flip bind walkPhaseTM.step)^[251] (cfgWP false)) = some wpSTR ∧
    Option.map pfAtWP ((flip bind walkPhaseTM.step)^[251] (cfgWP false)) = some wpPF ∧
    Option.map ptAtWP ((flip bind walkPhaseTM.step)^[251] (cfgWP false)) = some wpPT ∧
    Option.map psvAtWP ((flip bind walkPhaseTM.step)^[251] (cfgWP false)) = some wpPSV ∧
    Option.map tmarkAtWP ((flip bind walkPhaseTM.step)^[251] (cfgWP false)) = some [] ∧
    Option.map tmark2AtWP ((flip bind walkPhaseTM.step)^[251] (cfgWP false)) = some wpM ∧
    Option.map blankAtWP ((flip bind walkPhaseTM.step)^[251] (cfgWP false)) = some [false] ∧
    Option.map tapeAtWP ((flip bind walkPhaseTM.step)^[251] (cfgWP false)) = some wpResidue := by
  native_decide

/-- **L exit, blank=true.** Same boundary; O residue = reverse(P2 true stream). -/
theorem wp_l_exit_true :
    Option.map labelAtWP ((flip bind walkPhaseTM.step)^[251] (cfgWP true)) = some (some 161) ∧
    Option.map oAtWP ((flip bind walkPhaseTM.step)^[251] (cfgWP true)) = some (List.reverse rlStreamTrue) ∧
    Option.map constAtWP ((flip bind walkPhaseTM.step)^[251] (cfgWP true)) = some wpPT ∧
    Option.map blankAtWP ((flip bind walkPhaseTM.step)^[251] (cfgWP true)) = some [true] := by
  native_decide


-- ================= pass-3 A-zone pins (all N predicted; scan-authoritative) =================

/-- **CONST_DRAIN_A boundary.** ^[251]: drain entry with residue intact;
^[255]: A-ENTRY reached — CONST@16 empty (P3's entry contract), RUNW still
[f,f] (ENTRY hasn't popped), O.len = 66 (L residue; A appends above it). -/
theorem wp_const_drain :
    Option.map constAtWP ((flip bind walkPhaseTM.step)^[251] (cfgWP false)) = some wpPF ∧
    Option.map labelAtWP ((flip bind walkPhaseTM.step)^[255] (cfgWP false)) = some (some 79) ∧
    Option.map constAtWP ((flip bind walkPhaseTM.step)^[255] (cfgWP false)) = some [] ∧
    Option.map runwAtWP ((flip bind walkPhaseTM.step)^[255] (cfgWP false)) = some wpM ∧
    Option.map (fun c => (oAtWP c).length) ((flip bind walkPhaseTM.step)^[255] (cfgWP false)) = some 66 := by
  native_decide

/-- **A exit / B-DRIVER entry, ^[679].** The pass-3 frontier state, now
mid-walk: label=130 with A's full output parked — O@18 = reverse(raStreamA2) ++
L residue (275 bits), Ctr hands off bin(48) = raCtrA2 (the §9.34.E chain),
RUNW/GENFUEL slot consumed, TMARK2 intact for R. Slot cleanliness derived from
A's own drain discipline: E8 drains lenH@22, E10 drains H@19, NEWCTR drains
SumC@21, RESTORE_S drains Rs@25 — all [] at the last cell's exhaustion (scan-
confirmed; pinned as boundary facts). -/
theorem wp_a_exit_false :
    Option.map labelAtWP ((flip bind walkPhaseTM.step)^[679] (cfgWP false)) = some (some 130) ∧
    Option.map oAtWP ((flip bind walkPhaseTM.step)^[679] (cfgWP false)) =
      some (List.reverse raStreamA2 ++ List.reverse rlStreamFalse) ∧
    Option.map ctrAtWP ((flip bind walkPhaseTM.step)^[679] (cfgWP false)) = some raCtrA2 ∧
    Option.map runwAtWP ((flip bind walkPhaseTM.step)^[679] (cfgWP false)) = some [] ∧
    Option.map mfAtWP ((flip bind walkPhaseTM.step)^[679] (cfgWP false)) = some [] ∧
    Option.map tmark2AtWP ((flip bind walkPhaseTM.step)^[679] (cfgWP false)) = some wpM ∧
    Option.map hAtWP ((flip bind walkPhaseTM.step)^[679] (cfgWP false)) = some [] ∧
    Option.map sumcAtWP ((flip bind walkPhaseTM.step)^[679] (cfgWP false)) = some [] ∧
    Option.map lenhAtWP ((flip bind walkPhaseTM.step)^[679] (cfgWP false)) = some [] ∧
    Option.map rsAtWP ((flip bind walkPhaseTM.step)^[679] (cfgWP false)) = some [] := by
  native_decide

/-- **A exit, blank=true.** Same boundary; O residue differs. -/
theorem wp_a_exit_true :
    Option.map labelAtWP ((flip bind walkPhaseTM.step)^[679] (cfgWP true)) = some (some 130) ∧
    Option.map oAtWP ((flip bind walkPhaseTM.step)^[679] (cfgWP true)) =
      some (List.reverse raStreamA2 ++ List.reverse rlStreamTrue) ∧
    Option.map ctrAtWP ((flip bind walkPhaseTM.step)^[679] (cfgWP true)) = some raCtrA2 := by
  native_decide

/-- **R-MAT entry / D-E boundary, ^[784].** The pass-4 frontier state: label=
R-BRANCH(132) with the B→R handoff parked — TMARK2=[t,f,f] (boundary marker
true per §9.34.D-D; R_DRIVER branches on presence only, value-insensitive),
BRUN consumed, Ctr = bin(60) = rbCtrB2 (§9.34.E chain), O@18 = reverse(B) ++
reverse(A) ++ L residue (331 bits ≡ P5's rrPrior.reverse — the integration
test), STR/PF/PT parked, CONST/MODE-GENFUEL slot empty (**§G item 1: GENFUEL@10
is the DRAIN SCRATCH — provably [] here and untouched by B and the R-MAT
cluster**), working stacks drained (H/SumC/lenH/Rs pinned ^[679]; SumS/lenS/Rc
drained by A's E5/E3/RESTORE_C discipline). -/
theorem wp_rmat_entry_false :
    Option.map labelAtWP ((flip bind walkPhaseTM.step)^[784] (cfgWP false)) = some (some 132) ∧
    Option.map tmark2AtWP ((flip bind walkPhaseTM.step)^[784] (cfgWP false)) = some [true, false, false] ∧
    Option.map brunAtWP ((flip bind walkPhaseTM.step)^[784] (cfgWP false)) = some [] ∧
    Option.map ctrAtWP ((flip bind walkPhaseTM.step)^[784] (cfgWP false)) = some rbCtrB2 ∧
    Option.map oAtWP ((flip bind walkPhaseTM.step)^[784] (cfgWP false)) =
      some (List.reverse rbStreamB2 ++ List.reverse raStreamA2 ++ List.reverse rlStreamFalse) ∧
    Option.map strAtWP ((flip bind walkPhaseTM.step)^[784] (cfgWP false)) = some wpSTR ∧
    Option.map pfAtWP ((flip bind walkPhaseTM.step)^[784] (cfgWP false)) = some wpPF ∧
    Option.map ptAtWP ((flip bind walkPhaseTM.step)^[784] (cfgWP false)) = some wpPT ∧
    Option.map constAtWP ((flip bind walkPhaseTM.step)^[784] (cfgWP false)) = some [] ∧
    Option.map mfAtWP ((flip bind walkPhaseTM.step)^[784] (cfgWP false)) = some [] ∧
    Option.map sAtWP ((flip bind walkPhaseTM.step)^[784] (cfgWP false)) = some [] ∧
    Option.map sumsAtWP ((flip bind walkPhaseTM.step)^[784] (cfgWP false)) = some [] ∧
    Option.map lensAtWP ((flip bind walkPhaseTM.step)^[784] (cfgWP false)) = some [] ∧
    Option.map rcAtWP ((flip bind walkPhaseTM.step)^[784] (cfgWP false)) = some [] ∧
    Option.map startAtWP ((flip bind walkPhaseTM.step)^[784] (cfgWP false)) = some wpM ∧
    Option.map tapeAtWP ((flip bind walkPhaseTM.step)^[784] (cfgWP false)) = some wpResidue ∧
    Option.map blankAtWP ((flip bind walkPhaseTM.step)^[784] (cfgWP false)) = some [false] := by
  native_decide

/-- **R-MAT entry, blank=true.** Same boundary; CONST will materialize from PT. -/
theorem wp_rmat_entry_true :
    Option.map labelAtWP ((flip bind walkPhaseTM.step)^[784] (cfgWP true)) = some (some 132) ∧
    Option.map tmark2AtWP ((flip bind walkPhaseTM.step)^[784] (cfgWP true)) = some [true, false, false] ∧
    Option.map ctrAtWP ((flip bind walkPhaseTM.step)^[784] (cfgWP true)) = some rbCtrB2 ∧
    Option.map oAtWP ((flip bind walkPhaseTM.step)^[784] (cfgWP true)) =
      some (List.reverse rbStreamB2 ++ List.reverse raStreamA2 ++ List.reverse rlStreamTrue) ∧
    Option.map blankAtWP ((flip bind walkPhaseTM.step)^[784] (cfgWP true)) = some [true] := by
  native_decide

/-- **R-MAT exit / R-DRIVER entry, ^[793].** The cluster ran: CONST materialized
from PF (blank=false → symClause var(false); bin(4) LSB-first = P5's rrConstPF),
SCR drained, PF preserved by the dual-push, label = R_DRIVER(155). This state ≡
P5's cfgRR slot-by-slot (fuel value differs — presence-identical; σ untouched by
the cluster's `(fun _ h => h)` continuations) → region R transfers at exactly
P5's 705 steps. -/
theorem wp_rmat_exit_false :
    Option.map labelAtWP ((flip bind walkPhaseTM.step)^[793] (cfgWP false)) = some (some 155) ∧
    Option.map constAtWP ((flip bind walkPhaseTM.step)^[793] (cfgWP false)) = some wpPF ∧
    Option.map sAtWP ((flip bind walkPhaseTM.step)^[793] (cfgWP false)) = some [] ∧
    Option.map mfAtWP ((flip bind walkPhaseTM.step)^[793] (cfgWP false)) = some [] ∧
    Option.map pfAtWP ((flip bind walkPhaseTM.step)^[793] (cfgWP false)) = some wpPF ∧
    Option.map ctrAtWP ((flip bind walkPhaseTM.step)^[793] (cfgWP false)) = some rbCtrB2 ∧
    Option.map tmark2AtWP ((flip bind walkPhaseTM.step)^[793] (cfgWP false)) = some [true, false, false] := by
  native_decide

/-- **R-MAT exit, blank=true.** CONST materialized from PT (bin(5) LSB-first). -/
theorem wp_rmat_exit_true :
    Option.map labelAtWP ((flip bind walkPhaseTM.step)^[793] (cfgWP true)) = some (some 155) ∧
    Option.map constAtWP ((flip bind walkPhaseTM.step)^[793] (cfgWP true)) = some wpPT ∧
    Option.map sAtWP ((flip bind walkPhaseTM.step)^[793] (cfgWP true)) = some [] ∧
    Option.map pfAtWP ((flip bind walkPhaseTM.step)^[793] (cfgWP true)) = some wpPF ∧
    Option.map ptAtWP ((flip bind walkPhaseTM.step)^[793] (cfgWP true)) = some wpPT := by
  native_decide

/-- **Criterion A — the atomic lemma, blank=false.** After region R + BASE_TT +
global drain-reversal, the final SCRATCH (GENFUEL slot @10, §G item 1) equals
the real encoder's output on the concrete instance: `encodeFormula
(gadget_initial_partial probeTM 2 7 x0Probe)` (467 bits). Obligation 2's proof
home at instance level; integration test of the P2⊕P3⊕P4 pinned segments
carried in the O preload (≡ P5's rr_criterion_a, now on the assembled walk). -/
theorem wp5_oracle_false :
    Option.map mfAtWP ((flip bind walkPhaseTM.step)^[1498] (cfgWP false)) =
      some (encodeFormula (gadget_initial_partial probeTM 2 7 x0Probe)) := by
  native_decide

/-- **WP full-chain final, blank=false.** Halted at ^[1498]: O drained ([]),
TMARK2 fuel consumed ([]), Ctr = bin(78) (§9.34.E chain complete:
bin(18)→bin(48)→bin(60)→bin(78)), CONST self-maintained (RESTORE_C per cell),
STR/PF/PT parked, frozen slots + TAPE residue intact, SCRATCH = the formula
(criterion-A pin above). -/
theorem wp5_final_false :
    Option.map labelAtWP ((flip bind walkPhaseTM.step)^[1498] (cfgWP false)) = some none ∧
    Option.map oAtWP ((flip bind walkPhaseTM.step)^[1498] (cfgWP false)) = some [] ∧
    Option.map tmark2AtWP ((flip bind walkPhaseTM.step)^[1498] (cfgWP false)) = some [] ∧
    Option.map ctrAtWP ((flip bind walkPhaseTM.step)^[1498] (cfgWP false)) = some wpCtrR78 ∧
    Option.map constAtWP ((flip bind walkPhaseTM.step)^[1498] (cfgWP false)) = some wpPF ∧
    Option.map strAtWP ((flip bind walkPhaseTM.step)^[1498] (cfgWP false)) = some wpSTR ∧
    Option.map pfAtWP ((flip bind walkPhaseTM.step)^[1498] (cfgWP false)) = some wpPF ∧
    Option.map ptAtWP ((flip bind walkPhaseTM.step)^[1498] (cfgWP false)) = some wpPT ∧
    Option.map startAtWP ((flip bind walkPhaseTM.step)^[1498] (cfgWP false)) = some wpM ∧
    Option.map acceptAtWP ((flip bind walkPhaseTM.step)^[1498] (cfgWP false)) = some [] ∧
    Option.map tapeAtWP ((flip bind walkPhaseTM.step)^[1498] (cfgWP false)) = some wpResidue ∧
    Option.map blankAtWP ((flip bind walkPhaseTM.step)^[1498] (cfgWP false)) = some [false] ∧
    Option.map sAtWP ((flip bind walkPhaseTM.step)^[1498] (cfgWP false)) = some [] := by
  native_decide

/-- **WP full-chain final, blank=true.** Structural completion — the PT instance
has no encoder oracle pin (P5 verified the PF/criterion-A instance only). Ctr =
bin(78) is y-independent (the SumC/carryC chain never reads CONST); fuel
consumed; O drained. SCRATCH content differs (PT-based formula) — unpinned by
design, documented in §9.35.L. -/
theorem wp5_final_true :
    Option.map labelAtWP ((flip bind walkPhaseTM.step)^[1498] (cfgWP true)) = some none ∧
    Option.map oAtWP ((flip bind walkPhaseTM.step)^[1498] (cfgWP true)) = some [] ∧
    Option.map tmark2AtWP ((flip bind walkPhaseTM.step)^[1498] (cfgWP true)) = some [] ∧
    Option.map ctrAtWP ((flip bind walkPhaseTM.step)^[1498] (cfgWP true)) = some wpCtrR78 ∧
    Option.map constAtWP ((flip bind walkPhaseTM.step)^[1498] (cfgWP true)) = some wpPT ∧
    Option.map blankAtWP ((flip bind walkPhaseTM.step)^[1498] (cfgWP true)) = some [true] := by
  native_decide


-- ================= §Correspondence: machine ≡ StreamModel generators (§9.36.I step 4) =================
-- Three-way tie at instance level. The existing wp_* pins tie the machine to hand
-- literals (rlStreamFalse / raStreamA2 / rbStreamB2); StreamModel.lean's sm_* pins tie
-- the generators to encodeFormula(gadget_initial_partial). These pins close the loop —
-- machine O-stack / DRAIN residue ↔ generator outputs directly — so the chain
--   machine ≡ literal ≡ generator ≡ encoder
-- is fully pinned with no gaps, and the correspondence layer required by U-4's
-- dependency direction (PvsNP → StreamModel → WalkPhase correspondence) exists.
-- All regression data per §9.36.E — never theorem assumptions.

/-- x₀ bridge: the harness literal equals StreamModel's encodeLenPref form. -/
theorem corr_x0_tie : x0Probe = smX0 [true, false] := by native_decide

/-- **L exit ^[251], machine O ≡ generator (blank=false).** Direct machine↔model tie
    for region L; wp_l_exit_false ties the same residue to the hand literal. -/
theorem corr_l_exit_o :
    Option.map oAtWP ((flip bind walkPhaseTM.step)^[251] (cfgWP false)) =
      some (List.reverse (smGenL probeTM 2 7 false)) := by native_decide

/-- **L exit ^[251], machine O ≡ generator (blank=true).** CONST materialization on the
    tape side: the true-run L stream uses blank=true sym indices via {probeTM with
    blank := true} — the same structure-update convention as StreamModel's
    sm_full_blank_true_encoder. -/
theorem corr_l_exit_o_true :
    Option.map oAtWP ((flip bind walkPhaseTM.step)^[251] (cfgWP true)) =
      some (List.reverse (smGenL { probeTM with blank := true } 2 7 true)) := by
  native_decide

/-- **A exit ^[679], machine O ≡ generators.** Stack order: reverse(A) ++ reverse(L),
    matching wp_a_exit_false's literal shape. -/
theorem corr_a_exit_o :
    Option.map oAtWP ((flip bind walkPhaseTM.step)^[679] (cfgWP false)) =
      some (List.reverse (smGenA probeTM 2 7 [true, false]) ++
            List.reverse (smGenL probeTM 2 7 false)) := by native_decide

/-- **R-MAT entry ^[784], machine O ≡ generators.** reverse(B) ++ reverse(A) ++
    reverse(L) = reverse(genL ++ genA ++ genB) — the full prior-residue stack that
    wp_rmat_entry_false pins against the hand literals. -/
theorem corr_rmat_entry_o :
    Option.map oAtWP ((flip bind walkPhaseTM.step)^[784] (cfgWP false)) =
      some (List.reverse (smGenB probeTM 2 7 [true, false]) ++
            List.reverse (smGenA probeTM 2 7 [true, false]) ++
            List.reverse (smGenL probeTM 2 7 false)) := by native_decide

/-- **Prior-residue decomposition.** The harness literals concatenate to the model
    generators in forward order: 331 bits = L 66 + A 209 + B 56. Pure StreamModel↔literal
    tie (no machine run) — localizes any mismatch to literal-vs-generator arithmetic. -/
theorem corr_prior_decomp :
    rlStreamFalse ++ raStreamA2 ++ rbStreamB2 =
      smGenL probeTM 2 7 false ++ smGenA probeTM 2 7 [true, false] ++
        smGenB probeTM 2 7 [true, false] := by native_decide

/-- **Model anchor at the real fixture.** StreamModel's anchor was pinned against the
    in-file smTestTM; this re-pins it against probeTM + x0Probe so the probe-side chain
    terminates at the model layer. -/
theorem corr_full_anchor :
    smFullStream probeTM 2 7 [true, false] false =
      encodeFormula (gadget_initial_partial probeTM 2 7 x0Probe) := by native_decide

/-- **DRAIN inversion, blank=false.** The final MF@10 residue (§G item 1: GENFUEL@10 is
    the DRAIN SCRATCH) equals the model's full stream — machine SCRATCH ≡ smFullStream
    directly; transitively with wp5_oracle_false both equal
    encodeFormula(gadget_initial_partial probeTM 2 7 x0Probe). -/
theorem corr_drain_false :
    Option.map mfAtWP ((flip bind walkPhaseTM.step)^[1498] (cfgWP false)) =
      some (smFullStream probeTM 2 7 [true, false] false) := by native_decide

/-- **DRAIN inversion, blank=true — U-2 PF/PT duality probe.** wp5_final_true's docstring
    documents the true-run SCRATCH as "PT-based formula — unpinned by design (§9.35.L)".
    This pin tests the natural candidate: smFullStream with blank=true sym indices on
    {probeTM with blank := true}, mirroring StreamModel's sm_full_blank_true_encoder
    convention. If this fails, CONST materialization for blank=true diverges from the
    naive encoder instantiation — a §9.36.B U-2 finding that must be resolved before the
    general theorem quantifies over blank (ruling: "investigate PF/PT duality before
    fixing the quantification"). -/
theorem corr_drain_true :
    Option.map mfAtWP ((flip bind walkPhaseTM.step)^[1498] (cfgWP true)) =
      some (smFullStream { probeTM with blank := true } 2 7 [true, false] true) := by
  native_decide



/-- **cfgWalkPhase ≡ cfgWP at the WalkPhase instance (blank=false).** Validates the
    generalized entry construction against the landed config — regression only (§E),
    never an assumption. Structural Cfg equality is not decidable (function slot
    field), so the tie is stated per accessor: label + all seven slots wpStk sets;
    remaining slots are [] on both sides by wpStk's else branch. Scope honesty (U-3
    discipline): at this instance T = B = |w| = s = 2, so slot values alone cannot
    distinguish the generalization rules — the pin catches construction drift (wrong
    slot order, wrong tape blocks, wrong literal), while rule distinctness rests on
    the fuel-provenance audit (§I.2/§I.3) and machine-side consumption. -/
theorem corr_cfg_tie_false :
    labelAtWP (cfgWalkPhase probeTM 2 7 [true, false] wpResidue) =
      labelAtWP (cfgWP false) ∧
    tapeAtWP (cfgWalkPhase probeTM 2 7 [true, false] wpResidue) =
      tapeAtWP (cfgWP false) ∧
    runwAtWP (cfgWalkPhase probeTM 2 7 [true, false] wpResidue) =
      runwAtWP (cfgWP false) ∧
    startAtWP (cfgWalkPhase probeTM 2 7 [true, false] wpResidue) =
      startAtWP (cfgWP false) ∧
    acceptAtWP (cfgWalkPhase probeTM 2 7 [true, false] wpResidue) =
      acceptAtWP (cfgWP false) ∧
    tmark2AtWP (cfgWalkPhase probeTM 2 7 [true, false] wpResidue) =
      tmark2AtWP (cfgWP false) ∧
    tmarkAtWP (cfgWalkPhase probeTM 2 7 [true, false] wpResidue) =
      tmarkAtWP (cfgWP false) ∧
    brunAtWP (cfgWalkPhase probeTM 2 7 [true, false] wpResidue) =
      brunAtWP (cfgWP false) := by
  native_decide

/-- **cfgWalkPhase ≡ cfgWP at the WalkPhase instance (blank=true).** Single-source
    blank: {probeTM with blank := true} drives both the tape blankBlock and CONST
    selection (§I). Same accessor-tie scope as corr_cfg_tie_false. -/
theorem corr_cfg_tie_true :
    labelAtWP (cfgWalkPhase { probeTM with blank := true } 2 7 [true, false] wpResidue) =
      labelAtWP (cfgWP true) ∧
    tapeAtWP (cfgWalkPhase { probeTM with blank := true } 2 7 [true, false] wpResidue) =
      tapeAtWP (cfgWP true) ∧
    runwAtWP (cfgWalkPhase { probeTM with blank := true } 2 7 [true, false] wpResidue) =
      runwAtWP (cfgWP true) ∧
    startAtWP (cfgWalkPhase { probeTM with blank := true } 2 7 [true, false] wpResidue) =
      startAtWP (cfgWP true) ∧
    acceptAtWP (cfgWalkPhase { probeTM with blank := true } 2 7 [true, false] wpResidue) =
      acceptAtWP (cfgWP true) ∧
    tmark2AtWP (cfgWalkPhase { probeTM with blank := true } 2 7 [true, false] wpResidue) =
      tmark2AtWP (cfgWP true) ∧
    tmarkAtWP (cfgWalkPhase { probeTM with blank := true } 2 7 [true, false] wpResidue) =
      tmarkAtWP (cfgWP true) ∧
    brunAtWP (cfgWalkPhase { probeTM with blank := true } 2 7 [true, false] wpResidue) =
      brunAtWP (cfgWP true) := by
  native_decide

-- ================= instance-level cell-count composition probe (derivation §9 path b) =================
-- Intermediate bridge between the six driver fuel-pop lemmas (level 3) and general cycle-return
-- composition (B.2 measure). Confirms cells(L)=T, cells(B)=B, cells(R)=T+1 at the pinned instance
-- (q=3, |w|=2, s=2, T=2, B=2, n=7) by counting the "one cell = one driver visit / one skeleton
-- entry" control-flow edge. LEVEL 1 (instance regression) — NOT a general proof; the §1 formulas
-- stay [DERIVED] for general (T,n,w,q). A-region is scoped out here: its fuel splits across
-- RUNW/RFWD with a fuel-less A_true cell, so there is no single per-cell driver signal;
-- cells(A)=2|w|+1 rides the §2 Ctr boundary law (A exit at k=T+(2|w|+1)) instead.

/-- Label trace of the WP(b) walk: labels of configs visited from cfgWP b, stepping until halt
    or maxN. Mirrors haltStep's iteration discipline; partial-def + native_decide is the
    established pattern in this file (wp_halt_false). -/
partial def wpLabelTrace (maxN : Nat) (cfg : walkPhaseTM.Cfg) : List (Option (Fin 168)) :=
  labelAtWP cfg ::
  if maxN = 0 then []
  else match walkPhaseTM.step cfg with
    | none => []
    | some c' => wpLabelTrace (maxN - 1) c'

def wpIsLbl (l : Option (Fin 168)) (n : Nat) : Bool :=
  match l with
  | some f => f.val == n
  | none => false

/-- Number of configs in the WP(b) walk whose current label is n. -/
def wpCountLbl (b : Bool) (n : Nat) : Nat :=
  ((wpLabelTrace 1600 (cfgWP b)).filter (fun l => wpIsLbl l n)).length

/-- **Composition probe — region L.** cells(L)=T=2 via the L-SKELETON(60) entry count (one per
    cell); L-DRIVER(59)=cells+1=3 (T some-visits + 1 exhaustion visit routing to A-entry).
    Blank-independent. Instance-level confirmation of derivation §1 cells(L)=T. -/
theorem wp_composition_L :
    wpCountLbl false 60 = 2 ∧ wpCountLbl false 59 = 3 ∧
    wpCountLbl true 60 = 2 ∧ wpCountLbl true 59 = 3 := by
  native_decide

/-- **Composition probe — region B.** cells(B)=B=2 via the B-SKELETON_B(131) entry count;
    B-DRIVER(130)=cells+1=3 (B some-visits + 1 exhaustion visit that pushes the TMARK2 machine
    marker and exits to R). Blank-independent. Confirms §1 cells(B)=n−(2|w|+1)=2. -/
theorem wp_composition_B :
    wpCountLbl false 131 = 2 ∧ wpCountLbl false 130 = 3 ∧
    wpCountLbl true 131 = 2 ∧ wpCountLbl true 130 = 3 := by
  native_decide

/-- **Composition probe — region R.** cells(R)=T+1=3 via the R_SKEL_R(157) entry count;
    R_DRIVER(155)=cells+1=4 (T+1 some-visits + 1 exhaustion visit to BASE_TT). The "+1" over T is
    the machine marker B's none-case pushes onto TMARK2. Blank-independent. Confirms §1 cells(R)=T+1. -/
theorem wp_composition_R :
    wpCountLbl false 157 = 3 ∧ wpCountLbl false 155 = 4 ∧
    wpCountLbl true 157 = 3 ∧ wpCountLbl true 155 = 4 := by
  native_decide
-- ================= inc 18: slot-5 preservation battery pins (scan-authoritative) =================

/-- **Slot-5 preservation at ACC_DRAIN(25), ^[81].** TMARK@5 = wpM survives the whole
conversion/parking phase untouched — the [0,26] preservation window of the touches5 writer-set
battery {27, 28, 59, 91, 99} (WalkLedger `m_touches_5_false`). @4 still holds WREV (REPAIR is
next); same step as wp_conv_exit_false. This is inc-17's c₂₅ anchor: wl_entry_route_seeds_rdriver's
@4 = true :: c₂₅.stk 5 becomes true :: wpM — the T+1 seed count at instance level. -/
theorem wp_tmark_at25_false :
    Option.map labelAtWP ((flip bind walkPhaseTM.step)^[81] (cfgWP false)) = some (some 25) ∧
    Option.map tmarkAtWP ((flip bind walkPhaseTM.step)^[81] (cfgWP false)) = some wpM := by
  native_decide

/-- **Slot-5 preservation at ACC_DRAIN(25), blank=true.** Same step, same value — cell structure
is blank-independent (§10). -/
theorem wp_tmark_at25_true :
    Option.map labelAtWP ((flip bind walkPhaseTM.step)^[81] (cfgWP true)) = some (some 25) ∧
    Option.map tmarkAtWP ((flip bind walkPhaseTM.step)^[81] (cfgWP true)) = some wpM := by
  native_decide

/-- **R_DRIVER(155) first-visit seed, ^[793].** TMARK2@4 = [t,f,f] = true :: wpM — the B-driver +1
machine marker over the T DUP-loaded markers: cells(R)=T+1's seed count at instance level (§10's
R entry-contract step). TMARK@5 = [] — region L consumed it as fuel (L-DRIVER(59) pops one per
cell visit, cells(L)=T) and region A's C0KEEP multiplexing netted out. Identical for both blanks. -/
theorem wp_rdriver_seed_false :
    Option.map labelAtWP ((flip bind walkPhaseTM.step)^[793] (cfgWP false)) = some (some 155) ∧
    Option.map tmark2AtWP ((flip bind walkPhaseTM.step)^[793] (cfgWP false)) = some [true, false, false] ∧
    Option.map tmarkAtWP ((flip bind walkPhaseTM.step)^[793] (cfgWP false)) = some [] := by
  native_decide

/-- **R_DRIVER(155) first-visit seed, blank=true.** Same step, same values. -/
theorem wp_rdriver_seed_true :
    Option.map labelAtWP ((flip bind walkPhaseTM.step)^[793] (cfgWP true)) = some (some 155) ∧
    Option.map tmark2AtWP ((flip bind walkPhaseTM.step)^[793] (cfgWP true)) = some [true, false, false] ∧
    Option.map tmarkAtWP ((flip bind walkPhaseTM.step)^[793] (cfgWP true)) = some [] := by
  native_decide
