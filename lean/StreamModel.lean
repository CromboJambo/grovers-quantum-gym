import PvsNP

/-!
# StreamModel — region-structured stream model of the initial gadget

M3′c-1 obligation 2 (uniform trace correspondence), step 2 of the §9.36.I ruling
sequence. Dependency direction (U-4): **PvsNP encoder → StreamModel → WalkPhase
correspondence → M3′c-1 theorem → M3′c-2 assembly.** This file describes the
mathematical output only — no FinTM2 execution semantics, no machine imports.

## Structure law (§9.33.A, arithmetic-verified against the instance ledger)

`gadget_initial_partial M T n x₀ = foldr and tt (cells)` over W = 2T+n+1 cells
(cell k ↔ table position i = k−T). Under `encodeFormula`'s prefix scheme
(var=[f,f,f]++lenPref, not=[f,f,t], and=[f,t,f], tt=[t,f,f]) the full stream is:

    for each k ∈ [0, W):  skeleton tag [f,t,f] ++ enc(cell_k)   ... then base tt [t,f,f]

where `enc(cell_k) = [f,t,f] ++ symEnc_k ++ headEnc_k` (the cell's internal
and-tag). So every cell carries TWO consecutive [f,t,f] tags: the foldr skeleton
tag and the cell-internal tag. The machine's O stack accumulates `reverse(full)`
(D2 raw-stream emission); DRAIN reverses to forward order — SCRATCH = full stream.
That cancellation is the correspondence layer's lemma, not this file's business.

Index arithmetic (t = 0 row): headIdx(k) = (k+1)·(q+3), symIdx(k,b) = headIdx(k)
+ 1 + q + (b ? 1 : 0); cellSize M = q+3; x₀ w = encodeLenPref w so |x₀| = 2|w|+1.

Instance verification (T=2, n=7, |w|=2, B=2, q=3 — the WalkPhase probe instance):

| Region | cells (k)      | per-cell widths                          | total |
|--------|----------------|------------------------------------------|-------|
| L      | k=0,1          | 31, 35                                   | 66 ✓  |
| A      | k=2..6         | special 51, A_f 37, A_true 39, A_w 41+41 | 209 ✓ |
| B      | k=7,8          | 2 × 28                                   | 56 ✓  |
| R      | k=9..11        | 43, 45, 45                               | 133 ✓ |
| base tt| —              | 3                                        | 3 ✓   |
| **total** |            |                                          | **467 ✓** |

## D-w0 note

`smGenA` uses the unified formula (cell j carries sym bit x₀[j], j=0 gets the
extended head clause). The four-sub-region decomposition (A_special/A_f/A_true/
A_w) is machine fuel mechanics; mathematically it collapses into this formula:
A_f's bits are x₀'s false prefix, A_true's delimiter is x₀[|w|] = true, A_w's
bits are w. The |w|=0 degenerate case falls out naturally — range(1) yields the
special cell alone with sym = x₀[0] = true — so the machine's D-w0 mode bit
(§9.33.F.5, exercised by P3 at |w|=2/1/0 → 424/261/107) is the fuel-side shadow
of this formula, not a separate model branch.

## Pins: regression only (§9.36.C.4/§E)

Every pin below validates the generators against concrete encoder output; none
may become an assumption of a general theorem. The three-way correspondence
(machine literal = generator output = encoder segment) is completed at the
correspondence layer, which imports both this file and the probe machines.
-/

-- ================= §1 stream primitives (walk-layer vocabulary) =================

/-- Var node: tag [f,f,f] ++ lenPref(encNat v) — exactly `encodeFormula (BoolFormula.var v)`. -/
def smVarN (v : Nat) : List Bool := [false, false, false] ++ encodeLenPref (encNat v)

/-- not-head node: tag [f,f,t] ++ varNode h — exactly `encodeFormula (BoolFormula.not (BoolFormula.var h))`. -/
def smNotH (h : Nat) : List Bool := [false, false, true] ++ smVarN h

/-- and tag [f,t,f] — doubles as the foldr skeleton tag and the cell-internal and(sym,head) tag. -/
def smAndTag : List Bool := [false, true, false]

/-- tt literal [t,f,f] — free-cell symClause and the foldr base. -/
def smTTLit : List Bool := [true, false, false]

-- ================= §2 cell encodings (skeleton tag interleaved per §9.33.A) =================

/-- Padding/symbol cell (L, A_f, A_true, A_w, R): skel ++ intTag ++ varNode(symIdx) ++ notTag ++ varNode(headIdx). -/
def smPadCell (symIdx headIdx : Nat) : List Bool :=
  smAndTag ++ smAndTag ++ smVarN symIdx ++ smNotH headIdx

/-- Free-certificate cell (B, tt shape): skel ++ intTag ++ ttLit ++ notTag ++ varNode(headIdx). -/
def smFreeCell (headIdx : Nat) : List Bool :=
  smAndTag ++ smAndTag ++ smTTLit ++ smNotH headIdx

/-- Special cell (i=0, extended head clause and(headVar, stateVar)): skel ++ intTag ++ varNode(symIdx)
    ++ andTag ++ varNode(headIdx) ++ varNode(stateIdx). -/
def smSpecialCell (symIdx headIdx stateIdx : Nat) : List Bool :=
  smAndTag ++ smAndTag ++ smVarN symIdx ++ smAndTag ++ smVarN headIdx ++ smVarN stateIdx

-- ================= §3 index helpers (row t=0; cell k ↔ position i = k−T) =================
-- Built on PvsNP's own index functions — the model is tied to the encoder by construction.

def smI (T : ℕ) (k : ℕ) : Int := (k : Int) - (T : Int)

def smHeadIdx (M : SimpleTM) (T n : ℕ) (k : ℕ) : ℕ := headVar M T n 0 (smI T k)

def smSymIdx (M : SimpleTM) (T n : ℕ) (k : ℕ) (b : Bool) : ℕ := symVar M T n 0 (smI T k) b

def smStateIdx (M : SimpleTM) (T n : ℕ) (k : ℕ) (s : Fin M.q) : ℕ := stateVar M T n 0 (smI T k) s

-- ================= §4 region generators (forward order; skeleton tags included) =================

/-- x₀ w = encodeLenPref w = replicate |w| false ++ [true] ++ w; |x₀| = 2|w|+1 (§9.33.A instantiation). -/
def smX0 (w : List Bool) : BitString := encodeLenPref w

/-- Region L — left padding i ∈ [−T,−1] → k ∈ [0,T); T cells; sym = var(symVar blank). -/
def smGenL (M : SimpleTM) (T n : ℕ) (blank : Bool) : List Bool :=
  (List.range T).flatMap fun k => smPadCell (smSymIdx M T n k blank) (smHeadIdx M T n k)

/-- Region A — symbol prefix i ∈ [0,2|w|] → k ∈ [T,T+2|w|]; unified formula per the D-w0 note
    above: cell j carries sym bit x₀[j], j=0 gets the extended head clause (and(headVar,stateVar)). -/
def smGenA (M : SimpleTM) (T n : ℕ) (w : List Bool) : List Bool :=
  let x₀ := smX0 w
  (List.range (2 * w.length + 1)).flatMap fun j =>
    if j == 0 then
      smSpecialCell (smSymIdx M T n (T + j) x₀[j]!) (smHeadIdx M T n (T + j))
        (smStateIdx M T n (T + j) M.start)
    else
      smPadCell (smSymIdx M T n (T + j) x₀[j]!) (smHeadIdx M T n (T + j))

/-- Region B — free certificate cells i ∈ [2|w|+1,n−1] → k ∈ [T+2|w|+1, T+n−1); count
    B = n − (2|w|+1) (truncated subtraction; the validity predicate gates the theorem). -/
def smGenB (M : SimpleTM) (T n : ℕ) (w : List Bool) : List Bool :=
  let bCount := n - (2 * w.length + 1)
  (List.range bCount).flatMap fun j =>
    smFreeCell (smHeadIdx M T n (T + 2 * w.length + 1 + j))

/-- Region R — right padding i ∈ [n,n+T] → k ∈ [n+T,n+2T]; T+1 cells; sym = var(symVar blank). -/
def smGenR (M : SimpleTM) (T n : ℕ) (blank : Bool) : List Bool :=
  (List.range (T + 1)).flatMap fun j =>
    smPadCell (smSymIdx M T n (n + T + j) blank) (smHeadIdx M T n (n + T + j))

/-- Full stream: genL ++ genA ++ genB ++ genR ++ base tt literal (the foldr base). -/
def smFullStream (M : SimpleTM) (T n : ℕ) (w : List Bool) (blank : Bool) : List Bool :=
  smGenL M T n blank ++ smGenA M T n w ++ smGenB M T n w ++ smGenR M T n blank ++ smTTLit

-- ================= §5 test machine + regression pins =================

/-- Test machine mirroring probeTM's inspected fields (q=3, start=2, blank=false).
    delta/accept are never inspected by `gadget_initial_partial` — the value is inert. -/
def smTestTM : SimpleTM :=
  { q := 3, start := ⟨2, by decide⟩, accept := ⟨0, by decide⟩, blank := false,
    delta := fun _ _ => (⟨0, by decide⟩, false, HeadDir.R) }

/-- Anchor pin: full stream = encoder output at the WalkPhase instance
    (T=2, n=7, w=[t,f], x₀=[f,f,t,t,f], B=2). The transitive equality that ties
    this whole file to PvsNP's own encoder. -/
theorem sm_full_instance_encoder :
    smFullStream smTestTM 2 7 [true, false] false =
      encodeFormula (gadget_initial_partial smTestTM 2 7 (smX0 [true, false])) := by
  native_decide

/-- Region-length regression pins — probe-ledger values (L=66 rlStream*, A=209 raStreamA2,
    B=56 rbStreamB2, R cells=133, baseTT=3, total=467). Regression data per §9.36.E;
    never theorem assumptions. -/
theorem sm_genL_len : (smGenL smTestTM 2 7 false).length = 66 := by native_decide
theorem sm_genA_len : (smGenA smTestTM 2 7 [true, false]).length = 209 := by native_decide
theorem sm_genB_len : (smGenB smTestTM 2 7 [true, false]).length = 56 := by native_decide
theorem sm_genR_len : (smGenR smTestTM 2 7 false).length = 133 := by native_decide
theorem sm_full_len : (smFullStream smTestTM 2 7 [true, false] false).length = 467 := by native_decide

/-- Composition law — definitional, stated for the correspondence layer. -/
theorem sm_composition :
    smFullStream smTestTM 2 7 [true, false] false =
      smGenL smTestTM 2 7 false ++ smGenA smTestTM 2 7 [true, false]
        ++ smGenB smTestTM 2 7 [true, false] ++ smGenR smTestTM 2 7 false ++ smTTLit := by
  rfl

/-- D-w0 edge (|w|=0): x₀ = [t], region A collapses to the special cell alone;
    validity n ≥ 2|w|+1 = 1 holds at n=3. Model-side counterpart of P3's mode-bit pins. -/
theorem sm_full_dw0_encoder :
    smFullStream smTestTM 2 3 [] false =
      encodeFormula (gadget_initial_partial smTestTM 2 3 (smX0 [])) := by
  native_decide

/-- |w|=1 edge (P3's 261-step case): x₀ = [f,t,t]; A = special ++ A_true ++ A_w. -/
theorem sm_full_w1_encoder :
    smFullStream smTestTM 2 5 [true] false =
      encodeFormula (gadget_initial_partial smTestTM 2 5 (smX0 [true])) := by
  native_decide

/-- blank=true (U-2 per-blank coverage, model side): structure update flips M.blank;
    the encoder reads the same field, so equality is structural — pinned to catch
    any accidental blank-independence smuggled into a generator. -/
theorem sm_full_blank_true_encoder :
    smFullStream { smTestTM with blank := true } 2 7 [true, false] true =
      encodeFormula
        (gadget_initial_partial { smTestTM with blank := true } 2 7 (smX0 [true, false])) := by
  native_decide

-- ================= §6 per-region encoder ties (step 3 of §9.36.I sequence) =================
-- A sub-foldr over a region's tablePositions slice encodes to exactly
-- `genRegion ++ baseTT`: the foldr skeleton tags interleave one per cell and the
-- foldr base tt lands at the tail. These pins tie each generator to PvsNP's own
-- gadget functions (gadget_initial_partial_cell / tablePositions) — no hand
-- literals, no probe imports — giving region-localized failure detection.

def smSliceL (T n : ℕ) : List Int := (tablePositions T n).take T

def smSliceA (T n : ℕ) (w : List Bool) : List Int :=
  ((tablePositions T n).drop T).take (2 * w.length + 1)

def smSliceB (T n : ℕ) (w : List Bool) : List Int :=
  ((tablePositions T n).drop (T + 2 * w.length + 1)).take (n - (2 * w.length + 1))

/-- R slice: everything after drop (n+T) — exactly the last T+1 positions. -/
def smSliceR (T n : ℕ) : List Int := (tablePositions T n).drop (n + T)

/-- Encoder output of a cell slice as a standalone foldr-and formula. -/
def smSliceEnc (M : SimpleTM) (T n : ℕ) (w : List Bool) (slice : List Int) : List Bool :=
  encodeFormula (List.foldr BoolFormula.and BoolFormula.tt
    (slice.map (fun i => gadget_initial_partial_cell M T n (smX0 w) i)))

theorem sm_genL_encoder :
    smSliceEnc smTestTM 2 7 [true, false] (smSliceL 2 7) =
      smGenL smTestTM 2 7 false ++ smTTLit := by native_decide

theorem sm_genA_encoder :
    smSliceEnc smTestTM 2 7 [true, false] (smSliceA 2 7 [true, false]) =
      smGenA smTestTM 2 7 [true, false] ++ smTTLit := by native_decide

theorem sm_genB_encoder :
    smSliceEnc smTestTM 2 7 [true, false] (smSliceB 2 7 [true, false]) =
      smGenB smTestTM 2 7 [true, false] ++ smTTLit := by native_decide

theorem sm_genR_encoder :
    smSliceEnc smTestTM 2 7 [true, false] (smSliceR 2 7) =
      smGenR smTestTM 2 7 false ++ smTTLit := by native_decide

-- Scan-time visibility (gate-1 discipline: numbers printed before trusting pins).
#eval s!"region lengths: L={((smGenL smTestTM 2 7 false).length)} " ++
  s!"A={((smGenA smTestTM 2 7 [true, false]).length)} " ++
  s!"B={((smGenB smTestTM 2 7 [true, false]).length)} " ++
  s!"R={((smGenR smTestTM 2 7 false).length)} " ++
  s!"full={(smFullStream smTestTM 2 7 [true, false] false).length}"