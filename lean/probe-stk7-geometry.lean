import WalkLedger

/-!
# probe-stk7-geometry — TMARK2 inc 9 grounding: POST_S/DRIVER visit geometry on cfgWP(false)

Question (walkledger-spec-tmark2.md, inc 8 amendment): at the corridor endpoint POST_S(89),
the seed handoff `wl_post_s_bseed_tmark2` requires @10 zero-width AND BRUN@7 = []. But
`wl_entry_brun` says @7 = replicate B false at entry (B = n − (2|w|+1) ≥ 0), and the δ scan
finds NO writer of slot 7 anywhere in WalkPhase.lean except label 130's pop — so @7 cannot
thread from entry as [] on a first arrival when B > 0.

This probe settles the route geometry empirically (scan-authoritative, house pattern):
iterate cfgWP(false)'s orbit and dump every visit to {89, 130, 131, 132, 155, 156, 158}
with step number + slots @4 (TMARK2) / @7 (BRUN) / @10 (GENFUEL) contents.

Predictions to test:
- P1: POST_S(89) is visited multiple times (A-region dispatch hub), not once.
- P2: label 130 is visited B+1 times (once per BRUN item + the exhausting visit that seeds).
- P3: at the seeding visit (→132), @7 = [] and @4 grew by one marker.
-/

open Turing StateTransition TM2 Stmt

-- Instance literals copied verbatim from probe-walkphase.lean (pass-5 scan-authoritative).
def wpM : List Bool := [false, false]
def wpResidue : List Bool := [false, true, false]
/-- Entry tape head-first: encLenUnary(3) ++ blankBlock(b) ++ residue. -/
def wpTape (b : Bool) : List Bool :=
  [false, false, false, true] ++ [true, b] ++ wpResidue

def cfgWP (b : Bool) : walkPhaseTM.Cfg :=
  ⟨some (0 : Fin 168), (none, none, none, false, false),
    wpStk (wpTape b) wpM wpM [] [false, true] wpM wpM⟩

def bits : List Bool → String
  | [] => ""
  | b :: rest => (if b then "t" else "f") ++ bits rest

partial def scanGeometry (maxN : Nat) (cfg : walkPhaseTM.Cfg) : IO Unit := do
  let mut cur : Option walkPhaseTM.Cfg := some cfg
  let mut n := 0
  let mut visits89 := 0
  let mut visits130 := 0
  while n < maxN && cur.isSome do
    cur := walkPhaseTM.step cur.get!
    n := n + 1
    if let some c := cur then
      match c.l with
      | some l =>
        let v := l.val
        if v == 89 || v == 130 || v == 131 || v == 132 || v == 155 || v == 156 || v == 158
            || (n >= 679 && n <= 790) then
          if v == 89 then visits89 := visits89 + 1
          if v == 130 then visits130 := visits130 + 1
          IO.println s!"^{n} lbl={v} @4={bits (c.stk (4 : Fin 27))} @7={bits (c.stk (7 : Fin 27))} @10={bits (c.stk (10 : Fin 27))}"
      | none => IO.println s!"^{n} HALTED"
  IO.println s!"=== total: visits(89)={visits89} visits(130)={visits130} steps={n}"

#eval scanGeometry 1600 (cfgWP false)
