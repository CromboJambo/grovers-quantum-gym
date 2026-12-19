import WalkLedger

/-!
# probe-regionof — regression pins for `regionOf : Fin 168 → WalkRegion` (landed in WalkLedger, inc 4b).

`regionOf` now lives in WalkLedger.lean; this probe pins its label→region boundaries against the
WalkPhase δ-table layout so any future edit that shifts a boundary is caught at build time. The pins
reference the EXPORTED regionOf (no local redefinition), making this a true regression test of the
committed definition. Grounding: WalkPhase δ-table case patterns (`| N =>`) + `-- ===== <section> =====`
headers + goto trace. Label numbering tracks file/provenance order, NOT execution order; the correction
labels (159–166) execute mid-flow. Halt is `l = none` (haltList), never a Fin index — this map returns
active regions only and NEVER `.halt` (reference: termination-measure-lex).

Owner-steered boundary calls (2026-12-19):
  - CONST_DRAIN_A (161) → A   ("before A-ENTRY", part of entering A)   [confirmed]
  - L-selection MAT (36–40) + CTR_SEED (159–160) → L   [lean; prelude alt flagged]
Label 167 is the δ-table catch-all default (`| _ => halt`), dead/unreachable; given an active
region arbitrarily — never evaluated in execution. The A section embeds an L-cycle copy at 61–78;
those labels are region A (classify by flow, not shape).
-/

-- Boundary pins: every region edge, grounded against the δ-table layout.
example : regionOf (0 : Fin 168) = .prelude := by native_decide
example : regionOf (35 : Fin 168) = .prelude := by native_decide
example : regionOf (36 : Fin 168) = .L := by native_decide
example : regionOf (60 : Fin 168) = .L := by native_decide
example : regionOf (61 : Fin 168) = .A := by native_decide
example : regionOf (116 : Fin 168) = .A := by native_decide
example : regionOf (117 : Fin 168) = .B := by native_decide
example : regionOf (131 : Fin 168) = .B := by native_decide
example : regionOf (132 : Fin 168) = .rMat := by native_decide
example : regionOf (136 : Fin 168) = .rMat := by native_decide
example : regionOf (137 : Fin 168) = .rDrain := by native_decide
example : regionOf (158 : Fin 168) = .rDrain := by native_decide
example : regionOf (159 : Fin 168) = .L := by native_decide
example : regionOf (160 : Fin 168) = .L := by native_decide
example : regionOf (161 : Fin 168) = .A := by native_decide
example : regionOf (166 : Fin 168) = .A := by native_decide
example : regionOf (167 : Fin 168) = .rDrain := by native_decide

-- Interior labels for confidence.
example : regionOf (50 : Fin 168) = .L := by native_decide
example : regionOf (90 : Fin 168) = .A := by native_decide
example : regionOf (125 : Fin 168) = .B := by native_decide
example : regionOf (145 : Fin 168) = .rDrain := by native_decide

#print axioms regionOf