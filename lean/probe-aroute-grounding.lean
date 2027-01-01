import WalkLedger

open Turing StateTransition TM2 Stmt

/-!
# Probe: region-A route-stitch grounding (M3′c-1 / B.4, §9.38 Addendum 3)

Grounds the remaining route-stitch fact for cells(R)=T+1: the region-A dual-fuel
segment POST_S(89) → A-loop iteration → DRIVER_B(130), with TMARK2@4 preserved and
reg.B (= `var.2.1`) = none at arrival. "Descent territory" (wlFuelSlot .A = none by
design); the finite-leg skeleton through POST_S is fully landed (`wl_A_corridor_tmark2`),
and `wl_A_region_exit` discharges the termination disjunction — what is NOT yet a machine
fact is the iteration structure of the dual-fuel branch and the register state at 130.

This probe traces the pinned fixture orbit (`cfgWP false`, haltStep 1498 both blanks)
and records, empirically:
  1. the first step index reaching POST_S(89), and every subsequent visit;
  2. at each POST_S visit: GENFUEL@10 head, reg.B, TMARK2@4, fuel lengths @1/@6/@10/@11;
  3. the compressed label-run sequence from the first 89-visit to the first 130 arrival
     (the A-loop iteration structure);
  4. any TMARK2@4 change inside the segment (expected: none — all segment labels are
     off the writer set {26, 28, 130, 155});
  5. reg.B / TMARK2@4 / BRUN@7 at the first DRIVER_B(130) arrival.

Fixture definitions copied verbatim from probe-walkphase.lean (probe-local there).
-/

-- ================= fixture (probe-walkphase.lean verbatim) =================

def wpM : List Bool := [false, false]
def wpResidue : List Bool := [false, true, false]
def wpTape (b : Bool) : List Bool :=
  [false, false, false, true] ++ [true, b] ++ wpResidue

def cfgWP (b : Bool) : walkPhaseTM.Cfg :=
  ⟨some (0 : Fin 168), (none, none, none, false, false),
    wpStk (wpTape b) wpM wpM [] [false, true] wpM wpM⟩

-- ================= trace helpers =================

/-- Label as a Nat option for compact printing. -/
def lblNat (c : walkPhaseTM.Cfg) : Option Nat := c.l.map Fin.val

/-- GENFUEL@10 head: `none` = empty stack, else the head bit. -/
def genfuelHead (c : walkPhaseTM.Cfg) : Option Bool :=
  match c.stk (10 : Fin 27) with
  | [] => none
  | b :: _ => some b

/-- GENFUEL@10 as a plain List Bool (Γ-defeq ascription). -/
def genfuelAtWP (c : walkPhaseTM.Cfg) : List Bool := c.stk (10 : Fin 27)

/-- Compress a label sequence into (label, count) runs. -/
def runLengths (ls : List (Option Nat)) : List (Option Nat × Nat) :=
  go ls []
where
  go : List (Option Nat) → List (Option Nat × Nat) → List (Option Nat × Nat)
    | [], acc => acc.reverse
    | l :: rest, acc =>
      match acc with
      | (l₀, k)::r => if l₀ == l then go rest ((l, k + 1) :: r) else go rest ((l, 1) :: (l₀, k) :: r)
      | [] => go rest [(l, 1)]

#eval do
  let cfg := cfgWP false
  -- Phase 1: run to the first POST_S(89).
  let mut cur : Option walkPhaseTM.Cfg := some cfg
  let mut n := 0
  let mut firstS := -1
  while n < 1600 && cur.isSome && firstS < 0 do
    n := n + 1
    cur := walkPhaseTM.step cur.get!
    if (match cur with | some c' => lblNat c' == some 89 | none => false) then
      firstS := n
  IO.println s!"first POST_S(89) at ^{firstS}"
  match cur with
  | none => IO.println "did not reach POST_S within budget"
  | some c0 =>
    -- Phase 2: from the first 89-visit, trace to the first DRIVER_B(130).
    let mut seg : List (Option Nat) := [lblNat c0]
    let mut visits : List String := []
    let mut tmarkRef := tmark2AtWP c0
    let mut tmarkChanged := false
    let mut step89 := 0
    let mut matSelVisits : List String := []
    let mut arrived := false
    let mut m := 0
    let mut cur2 : Option walkPhaseTM.Cfg := some c0
    while m < 1600 && cur2.isSome && !arrived do
      m := m + 1
      cur2 := walkPhaseTM.step cur2.get!
      match cur2 with
      | none => IO.println s!"^+{m}: HALTED before reaching 130"
      | some c' =>
        seg := seg ++ [lblNat c']
        if lblNat c' == some 89 then
          step89 := step89 + 1
          visits := visits ++ [s!"visit#{step89} ^+{m}: GENFUEL@10 head={genfuelHead c'} reg.B={c'.var.2.1} TMARK2@4.len={(tmark2AtWP c').length} RUNW@1.len={(runwAtWP c').length} RFWD@6.len={(rfwdAtWP c').length} SCR@11.len={(sAtWP c').length}"]
        if lblNat c' == some 116 then
          matSelVisits := matSelVisits ++ [s!"MAT_SEL ^+{m}: @10={genfuelAtWP c'} reg.B={c'.var.2.1} TMARK2@4.len={(tmark2AtWP c').length} CONST@16.len={(constAtWP c').length} Ctr@17.len={(ctrAtWP c').length} STR@14.len={(strAtWP c').length} O.len={(oAtWP c').length}"]
        if lblNat c' == some 130 then
          arrived := true
          IO.println s!"first DRIVER_B(130) at ^+{m} (segment length {m})"
          IO.println s!"  reg.B={c'.var.2.1} TMARK2@4={tmark2AtWP c'} BRUN@7.len={(brunAtWP c').length}"
        if tmark2AtWP c' != tmarkRef then
          tmarkChanged := true
          IO.println s!"  !! TMARK2@4 CHANGED at ^+{m} lbl={lblNat c'}: {tmark2AtWP c'}"
    IO.println s!"POST_S(89) visits inside segment: {step89}"
    for v in visits do IO.println s!"  {v}"
    IO.println s!"MAT_SEL(116) visits: {matSelVisits.length}"
    for v in matSelVisits do IO.println s!"  {v}"
    IO.println s!"TMARK2@4 stable over segment: {!tmarkChanged} (ref len={tmarkRef.length})"
    IO.println "label runs (first 89 → first 130):"
    for (l, k) in runLengths seg do
      IO.println s!"  {l} ×{k}"

-- ================= blank=true fixture: compact structural summary =================

#eval do
  let cfg := cfgWP true
  let mut cur : Option walkPhaseTM.Cfg := some cfg
  let mut n := 0
  let mut firstS := -1
  while n < 1600 && cur.isSome && firstS < 0 do
    n := n + 1
    cur := walkPhaseTM.step cur.get!
    if (match cur with | some c' => lblNat c' == some 89 | none => false) then
      firstS := n
  match cur with
  | none => IO.println "WP(true): did not reach POST_S within budget"
  | some c0 =>
    let mut m := 0
    let mut matSelLens : List Nat := []
    let mut regBAllNone := true
    let mut tmarkRef := tmark2AtWP c0
    let mut tmarkChanged := false
    let mut arrived := -1
    let mut cur2 : Option walkPhaseTM.Cfg := some c0
    while m < 1600 && cur2.isSome && arrived < 0 do
      m := m + 1
      cur2 := walkPhaseTM.step cur2.get!
      match cur2 with
      | none => IO.println "WP(true): halted before 130"
      | some c' =>
        if lblNat c' == some 116 then
          matSelLens := matSelLens ++ [(genfuelAtWP c').length]
          if c'.var.2.1 != none then regBAllNone := false
        if lblNat c' == some 130 then arrived := m
        if tmark2AtWP c' != tmarkRef then tmarkChanged := true
    IO.println s!"WP(true): first POST_S(89) at ^{firstS}; first DRIVER_B(130) at ^+{arrived} (total ^{firstS + arrived})"
    IO.println s!"WP(true): MAT_SEL @10 lengths: {matSelLens}; reg.B all none: {regBAllNone}; TMARK2@4 stable: {!tmarkChanged}"

-- ================= evidence pins (native_decide; indices scan-authoritative) =================

/-- **A-route grounding, POST_S entry.** The pinned fixture orbit first reaches
POST_S(89) at ^361 (label pin; minimality per the trace output above). -/
theorem aroute_post_s_entry :
    Option.map lblNat ((flip bind walkPhaseTM.step)^[361] (cfgWP false)) = some (some 89) := by
  native_decide

/-- **A-route grounding, GENFUEL@10 consumption law.** The five MAT_SEL(116) visits
of the segment (^371/^443/^518/^598/^678) consume exactly one @10 bit per iteration:
[f,t,t,f] → [t,t,f] → [t,f] → [f] → []; reg.B = none and TMARK2@4 = [f,f] at every
visit. Termination measure for the A-loop: |GENFUEL@10|. -/
theorem aroute_mat_sel_consumption :
    Option.map (fun c => (genfuelAtWP c, c.var.2.1, tmark2AtWP c))
        ((flip bind walkPhaseTM.step)^[371] (cfgWP false))
      = some ([false, true, true, false], none, [false, false]) ∧
    Option.map (fun c => (genfuelAtWP c, c.var.2.1, tmark2AtWP c))
        ((flip bind walkPhaseTM.step)^[443] (cfgWP false))
      = some ([true, true, false], none, [false, false]) ∧
    Option.map (fun c => (genfuelAtWP c, c.var.2.1, tmark2AtWP c))
        ((flip bind walkPhaseTM.step)^[518] (cfgWP false))
      = some ([true, false], none, [false, false]) ∧
    Option.map (fun c => (genfuelAtWP c, c.var.2.1, tmark2AtWP c))
        ((flip bind walkPhaseTM.step)^[598] (cfgWP false))
      = some ([false], none, [false, false]) ∧
    Option.map (fun c => (genfuelAtWP c, c.var.2.1, tmark2AtWP c))
        ((flip bind walkPhaseTM.step)^[678] (cfgWP false))
      = some ([], none, [false, false]) := by
  native_decide

/-- **A-route grounding, DRIVER_B(130) arrival.** At ^679 (= 361 + 318; the exact
prelude+L+A boundary of the wp_halt_false ledger) the orbit reaches DRIVER_B(130) with
reg.B = none (the wl_B_handoff_to_rmat gate), TMARK2@4 = [f,f] preserved end-to-end, and
BRUN@7 = [f,f] intact (B fuel untouched). -/
theorem aroute_arrival_130 :
    Option.map (fun c => (lblNat c, c.var.2.1, tmark2AtWP c, brunAtWP c))
        ((flip bind walkPhaseTM.step)^[679] (cfgWP false))
      = some (some 130, none, [false, false], [false, false]) := by
  native_decide

#print axioms aroute_post_s_entry
#print axioms aroute_mat_sel_consumption
#print axioms aroute_arrival_130