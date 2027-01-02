import WalkLedger

open Turing StateTransition TM2 Stmt

/-!
# Probe: slot-5 preservation battery — inc 18

Twin of `m_touches_4_false` for TMARK@5. Scan-authoritative writer set (decide-exhaustive over
all 168 labels): **{27, 28, 59, 91, 99}**. The slot-5 multiplexing timeline this pins:

1. Entry: @5 = TMARK = replicate T false (`wl_entry_tmark` census).
2. **[0,26] preservation window**: no label outside the writer set touches @5 — TMARK survives
   peel + conversion/parking + ACC_DRAIN + REPAIR untouched. This is inc-17's c₂₅ anchor:
   `wl_entry_route_seeds_rdriver`'s conclusion @4 = true :: c₂₅.stk 5 becomes true :: wpM at
   instance level (pins in probe-walkphase.lean: ^[81] first-visit-to-25, ^[793] R_DRIVER seed).
3. DUP_A(27) drains TMARK → SCR@9; DUP_B(28) restores @5 AND copies to @4 for region R
   ("copy for region R + restore for region-L fuel", wp_dup_false docstring). Net: @5 = TMARK
   at CP_A(29) (pinned ^[94]).
4. **Region L consumes @5 as fuel**: L-DRIVER(59) pops one marker per cell visit — cells(L)=T,
   the exhaustion visit sees none → CONST_DRAIN_A(161). (§10's driver-count = cells+1 ledger.)
5. Region A multiplexes @5 as C0KEEP: CC_B(91) pushes SV-pass bits; FUSED_SV(99) pops them
   (balanced pass; scan confirms @5 = [] at R_DRIVER first visit).
6. Regions B/R: untouched.

Instance-level consequence (pins in probe-walkphase.lean, both blanks): @5 = wpM at ^[81]
(first visit to ACC_DRAIN(25) — same step as wp_conv_exit_false); @4 = [true,false,false] =
true :: wpM at ^[793] (first visit to R_DRIVER(155) — §10's R entry-contract step). The general
promotion |c₂₅.stk 5| = T still needs range closure + entry-census threading along the truncation
orbit (rides B.2 / Gap R-2).
-/

/-- Structural "arm mentions stack slot 5" predicate (mirror of `touches4`). -/
def touches5 : Stmt (fun _ : Fin 27 => Bool) (Fin 168) CCReg → Bool
  | .push k _ q => decide (k = (5 : Fin 27)) || touches5 q
  | .peek k _ q => decide (k = (5 : Fin 27)) || touches5 q
  | .pop k _ q => decide (k = (5 : Fin 27)) || touches5 q
  | .load _ q => touches5 q
  | .branch _ q₁ q₂ => touches5 q₁ || touches5 q₂
  | .goto _ => false
  | .halt => false

/-- Per-label discharge: every arm outside {27, 28, 59, 91, 99} avoids slot 5 — the formal backing
for the δ scan, which found exactly five `(5 : Fin 27)` occurrences in WalkPhase.lean: DUP_A(27)'s
TMARK-drain pop (:324), DUP_B(28)'s TMARK restore push (:336), L-DRIVER(59)'s per-cell fuel pop
(:624, cells(L)=T consumption), CC_B(91)'s C0KEEP push (:892, region-A SV-pass multiplexing), and
FUSED_SV(99)'s C0KEEP pop (:969). Decide-exhaustive over all 168 labels. Consequence: the slot-5
preservation window (labels 0–26 — TMARK@5 survives peel + conversion + ACC_DRAIN + REPAIR) is a
machine fact, anchoring inc-17's entry route at c₂₅.stk 5 = entry TMARK. -/
theorem m_touches_5_false (l' : Fin 168) (h27 : l' ≠ (27 : Fin 168))
    (h28 : l' ≠ (28 : Fin 168)) (h59 : l' ≠ (59 : Fin 168))
    (h91 : l' ≠ (91 : Fin 168)) (h99 : l' ≠ (99 : Fin 168)) :
    touches5 (walkPhaseTM.m l') = false := by
  fin_cases l'
  all_goals
    first
    | decide
    | exfalso; simp_all

#print axioms m_touches_5_false