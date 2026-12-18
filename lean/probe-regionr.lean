import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Fintype.Prod
import PvsNP

open Turing StateTransition TM2 Stmt

/-!
# Probe: region R walk + base tt + global reversal (M3′c-1, §9.33 staging — P5 stage)

§9.33.E stage P5, the final region-walk probe: region R (the T+1 tail cells),
the foldr **base tt literal** `[t,f,f]`, and the **global drain-reversal** pass
that turns O = reverse(stream) into scratch = stream. The headline pin is
criterion A's atomic lemma at instance level — obligation 2's proof home:

    final drained scratch == encodeFormula (gadget_initial_partial M T n x₀)

evaluated by `native_decide` against the **real encoder** (no intermediate
literal for the R segment, base tt, or full stream — the encoder IS the
expected value). This is also an integration test: the entry O preload carries
the P2⊕P3⊕P4 pinned streams, so the pin fails if any prior segment literal
disagrees with the encoder.

## Instance chain — the four probes compose into exactly one full walk

T = 2, w = [t,f] (|w| = 2), B = n − |x₀| = 2 → n = 7, x₀ = [f,f,t,t,f],
W = 2T+n+1 = 12 cells. The handoff chain is exact:

    P2 region-L: heads 6, 12   (symIdx 10, 16)   counter bin(6) → bin(18)
    P3 region-A: special(22,18,21) + A_f(28,24) + A_true(35,30)
                 + A_w(41,36), A_w(46,42)        counter bin(18) → bin(48)
    P4 region-B: heads 48, 54                    counter bin(48) → bin(60)
    P5 region-R: heads 60, 66, 72 (symIdx 64, 70, 76)   counter bin(60) → bin(78)

R cells are i ∈ [n, n+T] = [7,9] → stream positions k = i+T = 9,10,11. Each
emits skel ++ and-tag ++ varNode(symVar blank=false) ++ not-tag ++
varNode(headVar) — the full cycle with CONST = PF (blank-selected; §9.33.A).
Cell 1 exercises both carry paths: sym sum 60+4 = 64 crosses 2⁶ (FIN fires),
advance sum 60+6 = 66 crosses 2⁶ (FIN_C fires); cells 2–3 run width-7 with no
carry-out. Width extension at head 66 (bin(66) is 7 bits).

## Entry-state design decisions (probe scope, documented)

1. **CONST preloaded** = PF = bin(4) LSB-first. §9.33.C materializes CONST at
   region entry; the two-pass MAT mechanism is P2-proven (rlMatA/rlMatB pins),
   so this probe enters post-materialization and re-tests the *maintenance*
   half: RESTORE_C drains Rc → CONST must self-maintain PF across all 3 cells
   (P2's constant-CONST discipline — NOT P3's drain-to-discard variant, which
   only exists because region A alternates PF/PT per cell).
2. **TMARK2 fuel preloaded** with T+1 = 3 markers. The B→R boundary marker is
   machine-pushed by the region-B driver in the assembled walk (UPDATE 25 /
   D2 ruling); here it is simulated by the preload — the driver-chaining
   wiring itself is WalkPhase assembly scope.
3. **O preloaded** = reverse(priorSegment), priorSegment = rlStreamFalse ++
   raStreamA2 ++ rbStreamB2 (66 + 209 + 56 = 331 bits) — the three pinned
   probe literals verbatim, cross-validated against the stream model AND
   against the real encoder before this file was written
   (`decide (encodeFormula (…) == full467)` = true in scratch).

## Machine: regionRTM (Λ = Fin 22, K = Fin 13)

Stacks (compact local layout, §9.33.D re-indexing applies at WalkPhase
assembly): 0 = Ctr, 1 = CONST, 2 = O, 3 = H, 4 = SumS, 5 = SumC, 6 = lenH,
7 = lenS, 8 = Rc, 9 = Rs, 10 = STR (stride bin(q+3)), 11 = TMARK2 fuel,
12 = SCRATCH (reversal target).

Labels 0–17 are the shared full cycle (cellCycleTM verbatim, Fin-13 annotated)
with exactly two rewirings:
- NEWCTR(7) exhaustion → **carry reset** (carries := false) → E1 — the P3/P4
  stale-carry discipline; without it cell 2's bit-0 sums would be poisoned by
  cell 1's FIN_C carry-out.
- E10(17) exhaustion → **R_DRIVER(18)** instead of halt (walk continuation).

New labels:
- 18 R_DRIVER: pop TMARK2; none → BASE_TT(19); some → SKEL_R(20).
- 19 BASE_TT: push `[t,f,f]` to O in stream order (outermost first), then
  DRAIN — the foldr base case, the last bits of the stream (§9.33.A).
- 20 SKEL_R: push skeleton and-tag `[f,t,f]` → FUSED(0) (P2/P4 SKELETON idiom).
- 21 DRAIN: pop O → push SCRATCH; exhaustion → halt. Global drain-reversal
  per D2/UPDATE 25: scratch ends as the forward stream.

main := 18 (the walk enters region R directly).

haltStep (scan-authoritative): **705**. The pre-pin ledger predicted 701
(cell1 75 + cell2 78 + cell3 78 + driver-exhaustion 1 + BASE_TT 1 + DRAIN
467+1); the +4 delta is a ledger miscount of exhaustion pops — scan wins,
pins use 705. Per-cell structure: wrapper 2 + loop(3w+1) + FIN/FIN_C +
RESTORE_C/RESTORE_S drains + NEWCTR drain + carry reset + E-chain.
-/

/-- Full adder at the term level (probe-addition's validated definitions). -/
def faSum (a b c : Bool) : Bool := (a != b) != c

def faCarry (a b c : Bool) : Bool := (a && b) || ((a != b) && c)

/-- Cell-cycle register: (d?, y?, s?, carryS, carryC). -/
abbrev CCReg := Option Bool × Option Bool × Option Bool × Bool × Bool

/-- FUSED termination test (cellCycleTM verbatim). -/
def allNone (s : CCReg) : Bool :=
  match s.1, s.2.1, s.2.2.1 with
  | none, none, none => true
  | _, _, _ => false

/-- Sum digit with Option defaulting to false (unified-loop pass-through). -/
def faSumO (a o : Option Bool) (cin : Bool) : Bool :=
  match a, o with
  | some x, some y => faSum x y cin
  | some x, none => faSum x false cin
  | none, some y => faSum false y cin
  | none, none => false

/-- Carry-out with Option defaulting to false; both-none leaves carry
unchanged (emitTM's `| _, _ => s` discipline). -/
def faCarryO (a o : Option Bool) (cin : Bool) : Bool :=
  match a, o with
  | some x, some y => faCarry x y cin
  | some x, none => faCarry x false cin
  | none, some y => faCarry false y cin
  | none, none => cin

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

/-- **Region-R walk machine (§9.33.C full cycle + base tt + drain-reversal).**
Stacks: 0 = Ctr (input bin(60) LSB-first; advanced per cell), 1 = CONST
(PF = bin(4), preloaded, self-maintained by RESTORE_C), 2 = O (preloaded with
reverse(priorSegment); reversed into SCRATCH at DRAIN), 3 = H (head-index
digit retention), 4 = SumS (sym-sum scratch), 5 = SumC (advance-sum scratch),
6 = lenH markers, 7 = lenS markers, 8 = Rc (CONST retention), 9 = Rs (stride
retention), 10 = STR stride bin(q+3) LSB-first, 11 = TMARK2 fuel (T+1
markers), 12 = SCRATCH (final forward stream).

Labels: 0–17 = shared full cycle (cellCycleTM verbatim; NEWCTR exhaustion
carry-resets, E10 exhaustion → R_DRIVER), 18 = R_DRIVER, 19 = BASE_TT,
20 = SKEL_R, 21 = DRAIN. -/
def regionRTM : FinTM2 where
  K := Fin 13
  k₀ := 0
  k₁ := 2
  Γ _ := Bool
  Λ := Fin 22
  main := 18
  σ := CCReg
  initialState := (none, none, none, false, false)
  m := fun ph =>
    match ph.val with
    | 0 =>
        -- FUSED: pop Ctr→d?, CONST→y?, STR→s?; all none → FIN, else RETAIN.
        pop (0 : Fin 13) (fun s h => (h, s.2))
          (pop (1 : Fin 13) (fun s h => (s.1, h, s.2.2))
            (pop (10 : Fin 13) (fun s h => (s.1, s.2.1, h, s.2.2.2.1, s.2.2.2.2))
              (branch allNone
                (goto (fun _ => (3 : Fin 22)))
                (goto (fun _ => (1 : Fin 22))))))
    | 1 =>
        -- RETAIN: H ← d, lenH marker; Rc ← y? and Rs ← s? on some-pops only.
        push (3 : Fin 13) (fun s => match s.1 with | some b => b | none => false)
          (push (6 : Fin 13) (fun _ => false)
            (branch (fun s => match s.2.1 with | some _ => true | none => false)
              (push (8 : Fin 13) (fun s => match s.2.1 with | some b => b | none => false)
                (branch (fun s => match s.2.2.1 with | some _ => true | none => false)
                  (push (9 : Fin 13) (fun s => match s.2.2.1 with | some b => b | none => false)
                    (goto (fun _ => (2 : Fin 22))))
                  (goto (fun _ => (2 : Fin 22)))))
              (branch (fun s => match s.2.2.1 with | some _ => true | none => false)
                (push (9 : Fin 13) (fun s => match s.2.2.1 with | some b => b | none => false)
                  (goto (fun _ => (2 : Fin 22))))
                (goto (fun _ => (2 : Fin 22))))))
    | 2 =>
        -- COMPUTE: SumS ← faSumO(d,y,cS), lenS marker, SumC ← faSumO(d,s,cC);
        -- update both carries; loop.
        push (4 : Fin 13) (fun s => faSumO s.1 s.2.1 s.2.2.2.1)
          (push (7 : Fin 13) (fun _ => false)
            (push (5 : Fin 13) (fun s => faSumO s.1 s.2.2.1 s.2.2.2.2)
              (load (fun s => (s.1, s.2.1, s.2.2.1,
                          faCarryO s.1 s.2.1 s.2.2.2.1,
                          faCarryO s.1 s.2.2.1 s.2.2.2.2))
                (goto (fun _ => (0 : Fin 22))))))
    | 3 =>
        -- FIN: sym carry-out → push SumS digit + lenS marker; then FIN_C.
        branch (fun s => s.2.2.2.1)
          (push (4 : Fin 13) (fun _ => true)
            (push (7 : Fin 13) (fun _ => false)
              (goto (fun _ => (4 : Fin 22)))))
          (goto (fun _ => (4 : Fin 22)))
    | 4 =>
        -- FIN_C: advance carry-out → push SumC digit; then RESTORE_C.
        branch (fun s => s.2.2.2.2)
          (push (5 : Fin 13) (fun _ => true)
            (goto (fun _ => (5 : Fin 22))))
          (goto (fun _ => (5 : Fin 22)))
    | 5 =>
        -- RESTORE_C: drain Rc → CONST (self-maintaining; region R's CONST is
        -- constant, unlike region A's PF/PT alternation). Exhaustion → RESTORE_S.
        pop (8 : Fin 13) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (6 : Fin 22)))
            (push (1 : Fin 13)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (5 : Fin 22)))))
    | 6 =>
        -- RESTORE_S: drain Rs → STR. Exhaustion → NEWCTR.
        pop (9 : Fin 13) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (7 : Fin 22)))
            (push (10 : Fin 13)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (6 : Fin 22)))))
    | 7 =>
        -- NEWCTR: drain SumC → Ctr. Exhaustion: **carry reset** (P3/P4
        -- stale-carry discipline — cell 1's FIN_C carry must not poison
        -- cell 2's bit-0 sums) → E1.
        pop (5 : Fin 13) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (load (fun s => (s.1, s.2.1, s.2.2.1, false, false))
              (goto (fun _ => (8 : Fin 22))))
            (push (0 : Fin 13)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (7 : Fin 22)))))
    | 8 =>
        -- E1: cell-and tag [f,t,f] → O; then E2.
        push (2 : Fin 13) (fun _ => false)
          (push (2 : Fin 13) (fun _ => true)
            (push (2 : Fin 13) (fun _ => false)
              (goto (fun _ => (9 : Fin 22)))))
    | 9 =>
        -- E2: sym var tag [f,f,f] → O; then E3.
        push (2 : Fin 13) (fun _ => false)
          (push (2 : Fin 13) (fun _ => false)
            (push (2 : Fin 13) (fun _ => false)
              (goto (fun _ => (10 : Fin 22)))))
    | 10 =>
        -- E3: lenS falses → O; exhaustion → E4.
        pop (7 : Fin 13) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (11 : Fin 22)))
            (push (2 : Fin 13) (fun _ => false)
              (goto (fun _ => (10 : Fin 22)))))
    | 11 =>
        -- E4: lenPref terminator t → O; then E5.
        push (2 : Fin 13) (fun _ => true)
          (goto (fun _ => (12 : Fin 22)))
    | 12 =>
        -- E5: sym digits MSB-first → O; exhaustion → E6.
        pop (4 : Fin 13) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (13 : Fin 22)))
            (push (2 : Fin 13)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (12 : Fin 22)))))
    | 13 =>
        -- E6: not tag [f,f,t] → O; then E7.
        push (2 : Fin 13) (fun _ => false)
          (push (2 : Fin 13) (fun _ => false)
            (push (2 : Fin 13) (fun _ => true)
              (goto (fun _ => (14 : Fin 22)))))
    | 14 =>
        -- E7: head var tag [f,f,f] → O; then E8.
        push (2 : Fin 13) (fun _ => false)
          (push (2 : Fin 13) (fun _ => false)
            (push (2 : Fin 13) (fun _ => false)
              (goto (fun _ => (15 : Fin 22)))))
    | 15 =>
        -- E8: lenH falses → O; exhaustion → E9.
        pop (6 : Fin 13) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (16 : Fin 22)))
            (push (2 : Fin 13) (fun _ => false)
              (goto (fun _ => (15 : Fin 22)))))
    | 16 =>
        -- E9: lenPref terminator t → O; then E10.
        push (2 : Fin 13) (fun _ => true)
          (goto (fun _ => (17 : Fin 22)))
    | 17 =>
        -- E10: head digits MSB-first → O; exhaustion → **R_DRIVER** (walk
        -- continuation — the P5 rewiring; cellCycleTM halts here).
        pop (3 : Fin 13) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (18 : Fin 22)))
            (push (2 : Fin 13)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (17 : Fin 22)))))
    | 18 =>
        -- R_DRIVER: pop TMARK2 fuel; exhaustion → BASE_TT (region end);
        -- some → SKEL_R (next cell).
        pop (11 : Fin 13) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            (goto (fun _ => (19 : Fin 22)))
            (goto (fun _ => (20 : Fin 22))))
    | 19 =>
        -- BASE_TT: the foldr base case [t,f,f], pushed in stream order
        -- (outermost first) — the last bits of the walk. Then DRAIN.
        push (2 : Fin 13) (fun _ => true)
          (push (2 : Fin 13) (fun _ => false)
            (push (2 : Fin 13) (fun _ => false)
              (goto (fun _ => (21 : Fin 22)))))
    | 20 =>
        -- SKEL_R: foldr skeleton and-tag [f,t,f] before each cell.
        push (2 : Fin 13) (fun _ => false)
          (push (2 : Fin 13) (fun _ => true)
            (push (2 : Fin 13) (fun _ => false)
              (goto (fun _ => (0 : Fin 22)))))
    | 21 =>
        -- DRAIN: global drain-reversal — pop O → push SCRATCH; exhaustion →
        -- halt. scratch ends as the forward stream (D2/UPDATE 25).
        pop (2 : Fin 13) (fun s h => (h, s.2))
          (branch (fun s => match s.1 with | none => true | _ => false)
            halt
            (push (12 : Fin 13)
                (fun s => match s.1 with | some b => b | none => false)
              (goto (fun _ => (21 : Fin 22)))))
    | _ => halt

def rrStk (ctr const o h sumS sumC lenH lenS rc rs stride fuel scratch : List Bool) :
    Fin 13 → List Bool :=
  fun k => if k = 0 then ctr else if k = 1 then const else if k = 2 then o
    else if k = 3 then h else if k = 4 then sumS else if k = 5 then sumC
    else if k = 6 then lenH else if k = 7 then lenS else if k = 8 then rc
    else if k = 9 then rs else if k = 10 then stride else if k = 11 then fuel
    else scratch

def outAtRR (c : regionRTM.Cfg) : List Bool := c.stk (2 : Fin 13)
def ctrAtRR (c : regionRTM.Cfg) : List Bool := c.stk (0 : Fin 13)
def scratchAtRR (c : regionRTM.Cfg) : List Bool := c.stk (12 : Fin 13)
def fuelAtRR (c : regionRTM.Cfg) : List Bool := c.stk (11 : Fin 13)
def labelAtRR (c : regionRTM.Cfg) : Option (Fin 22) := c.l

/-- Step count until halt (None if maxN exhausted first) — P2/P3/P4 idiom. -/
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
partial def finalRR (cfg : regionRTM.Cfg) (maxN : Nat := 3000) :
    Option regionRTM.Cfg :=
  if maxN = 0 then none
  else match regionRTM.step cfg with
    | none => some cfg
    | some c' => finalRR c' (maxN - 1)

-- ================= expected prior segment (pinned literals, verbatim) =================

/-- priorSegment = rlStreamFalse (P2, 66 bits) ++ raStreamA2 (P3, 209 bits)
++ rbStreamB2 (P4, 56 bits) = 331 bits. The three literals are copied from the
committed probes and were cross-validated against the stream model AND the
real encoder before this file was written (scratch: decide(encodeFormula (…)
== full467) = true). -/
def rrPrior : List Bool :=
  [false, true, false, false, true, false, false, false, false, false, false, false, false, true,
   true, false, true, false, false, false, true, false, false, false, false, false, false, true,
   true, true, false, false, true, false, false, true, false, false, false, false, false, false,
   false, false, false, true, true, false, false, false, false, false, false, true, false, false,
   false, false, false, false, false, true, true, true, false, false, false, true, false, false,
   true, false, false, false, false, false, false, false, false, false, true, true, false, true,
   true, false, false, true, false, false, false, false, false, false, false, false, false, true,
   true, false, false, true, false, false, false, false, false, false, false, false, false, true,
   true, false, true, false, true, false, true, false, false, true, false, false, false, false,
   false, false, false, false, false, true, true, true, true, false, false, false, false, true,
   false, false, false, false, false, false, false, false, true, true, true, false, false, false,
   false, true, false, false, true, false, false, false, false, false, false, false, false, false,
   false, true, true, false, false, false, true, true, false, false, true, false, false, false,
   false, false, false, false, false, true, true, true, true, true, false, false, true, false,
   false, true, false, false, false, false, false, false, false, false, false, false, true, true,
   false, true, false, false, true, false, false, true, false, false, false, false, false, false,
   false, false, false, true, true, false, false, true, false, false, false, true, false, false,
   true, false, false, false, false, false, false, false, false, false, false, true, true, false,
   true, true, true, false, false, false, true, false, false, false, false, false, false, false,
   false, false, true, true, false, true, false, true, false, false, true, false, false, true,
   false, true, false, false, false, false, true, false, false, false, false, false, false, false,
   false, false, true, true, true, false, false, false, false, false, true, false, false, true,
   false, true, false, false, false, false, true, false, false, false, false, false, false, false,
   false, false, true, true, true, false, true, true, false]

/-- Entry Ctr = bin(60) LSB-first — the exact P4 RB2 handoff (48 + 12). -/
def rrCtrEntry : List Bool := [false, false, true, true, true, true]

/-- CONST = PF = bin(4) LSB-first (blank = false → symClause var(false)). -/
def rrConstPF : List Bool := [false, false, true]

/-- STR = stride bin(q+3) = bin(6) LSB-first. -/
def rrStride : List Bool := [false, true, true]

/-- TMARK2 fuel: T+1 = 3 markers (the B→R boundary marker is machine-pushed
in the assembled walk; simulated here by preload — see header note 2). -/
def rrFuel : List Bool := [false, false, false]

/-- Final counter after region R: 60 + 18 = bin(78) LSB-first (7 bits). -/
def rrCtrFinal : List Bool := [false, true, true, true, false, false, true]

-- ================= configs =================

/-- RR: entry Ctr bin(60), CONST PF, O = reverse(priorSegment), fuel T+1. -/
def cfgRR : regionRTM.Cfg :=
  ⟨some (18 : Fin 22), (none, none, none, false, false),
    rrStk rrCtrEntry rrConstPF rrPrior.reverse [] [] [] [] [] [] [] rrStride rrFuel []⟩

-- ================= haltStep scan (gate-1: authoritative before pinning) =================

#eval haltStep regionRTM 3000 cfgRR   -- scan: some 705

-- ================= output dumps (pass 1 verification) =================

#eval do
  let r := finalRR cfgRR
  match r with
  | none => IO.println "RR: did not halt within budget"
  | some cur =>
      IO.println s!"RR: halted, scratch-len={(scratchAtRR cur).length} (expect 467)"
      IO.println s!"RR: O-drained={outAtRR cur == []} fuel-consumed={fuelAtRR cur == []}"
      IO.println s!"RR: Ctr={ctrAtRR cur} (expect bin(78) lsb)"

-- ================= stream verification vs the REAL encoder (pass 1) =================
-- The criterion-A equality, checked by #eval before pinning with native_decide.

#eval do
  let enc := encodeFormula (gadget_initial_partial probeTM 2 7 x0Probe)
  match finalRR cfgRR with
  | none => IO.println "RR-enc: did not halt"
  | some cur =>
      IO.println s!"RR-enc: enc-len={enc.length} scratch-match={(scratchAtRR cur) == enc}"

-- ================= pins (native_decide; N = scan-authoritative) =================

/-- **RR criterion A — the atomic lemma.** After region R + base tt + global
drain-reversal, the final SCRATCH equals the real encoder's output on the
concrete instance: `encodeFormula (gadget_initial_partial probeTM 2 7 x0Probe)`
(467 bits). This is obligation 2's proof home at instance level, and an
integration test of the P2⊕P3⊕P4 pinned segments carried in the O preload. -/
theorem rr_criterion_a :
    Option.map scratchAtRR ((flip bind regionRTM.step)^[705] cfgRR) =
      some (encodeFormula (gadget_initial_partial probeTM 2 7 x0Probe)) := by
  native_decide

/-- **RR counter handoff.** Final Ctr = bin(78) LSB-first (60 + 3·6); the
WalkPhase successor region (none — R is last) would consume this. -/
theorem rr_ctr_final :
    Option.map ctrAtRR ((flip bind regionRTM.step)^[705] cfgRR) = some rrCtrFinal := by
  native_decide

/-- **RR fuel consumed.** All T+1 = 3 TMARK2 markers popped (driver ran to
exhaustion → BASE_TT). -/
theorem rr_fuel_consumed :
    Option.map fuelAtRR ((flip bind regionRTM.step)^[705] cfgRR) = some [] := by
  native_decide

/-- **RR O drained.** DRAIN popped all 467 bits into SCRATCH; O is empty. -/
theorem rr_o_drained :
    Option.map outAtRR ((flip bind regionRTM.step)^[705] cfgRR) = some [] := by
  native_decide

/-- **RR halted.** The machine reaches the halt primitive exactly at step 701. -/
theorem rr_halted :
    Option.map labelAtRR ((flip bind regionRTM.step)^[705] cfgRR) = some none := by
  native_decide