import WalkLedger

/-!
# probe-stk7-geometry — TMARK2 inc 9/10 grounding: seeding route + O@18 timeline

Inc 9 (landed, commit d3b431d): POST_S seeding route falsified; seeding lives at B DRIVER(130).
Inc 10 question: O@18 accumulates during B cell units (SKELETON_B + phases 5-8 push), yet DRAIN
runs only ~4 steps at ^1495 — something must drain O@18 mid-walk. This probe dumps the O@18
length timeline (every change) + label visits to {89,130,131,132,155,156,157,158}, scan-
authoritative on cfgWP(false).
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
  let mut prevO18 : Nat := (cfg.stk (18 : Fin 27)).length
  let mut visits130 := 0
  while n < maxN && cur.isSome do
    cur := walkPhaseTM.step cur.get!
    n := n + 1
    if let some c := cur then
      let o18 := (c.stk (18 : Fin 27)).length
      if o18 != prevO18 then
        IO.println s!"^{n} O18: {prevO18} → {o18} (lbl={match c.l with | none => "halt" | some l => toString l.val})"
        prevO18 := o18
      match c.l with
      | some l =>
        let v := l.val
        if v == 130 then visits130 := visits130 + 1
        if v == 89 || v == 130 || v == 132 || v == 155 || v == 156 || v == 157 || v == 158 then
          IO.println s!"^{n} lbl={v} @4={bits (c.stk (4 : Fin 27))} @7={bits (c.stk (7 : Fin 27))} @10.len={(c.stk (10 : Fin 27)).length} @18.len={o18}"
      | none => IO.println s!"^{n} HALTED"
  IO.println s!"=== total: visits(130)={visits130} steps={n}"

#eval scanGeometry 1600 (cfgWP false)
