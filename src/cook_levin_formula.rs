//! Cook–Levin formula builder + serializer — independent Rust port of the Lean
//! definitions in `lean/PvsNP.lean`, for cross-validation of the serialization
//! contract that G5b (Route B) must formalize.
//!
//! Purpose: pin down, before any FinTM2 machinery is built, *exactly* what bit
//! string `f(w) = encodeFormula (cookLevinFormulaPartial M T n x₀)` produces.
//! This module re-expresses the Lean definitions independently; agreement with
//! Lean's own `#eval` on identical tiny instances is evidence both match intent,
//! and disagreement localizes a transcription bug to one side.
//!
//! Provenance (each fn cites its Lean source):
//! - [`BoolFormula`]        ← PvsNP.lean:61  (`inductive BoolFormula`)
//! - variable numbering     ← PvsNP.lean:931-957 (`posOffset`/`cellSize`/`cellIndex`/`headVar`/`stateVar`/`symVar`)
//! - encoding               ← PvsNP.lean `encNat`/`encLenUnary`/`encodeFormula` — structural scheme: lenpref retired from and/or children (grammar position delimits), kept for the `var` index (design doc §9.22 fix pass)
//! - transition gadgets     ← PvsNP.lean:1022-1180 (`transHeadLeaves`/`transArriveFromLeft`/`transArriveFromRight`/`transNoHeadNearby`/`gadget_transition`)
//! - initial gadget         ← PvsNP.lean:3925-3949 (`gadget_initial_partial_cell`/`gadget_initial_partial`)
//! - accept/uniqueness/etc  ← PvsNP.lean:1185-1258 (`acceptDisjunct`/`gadget_accept`/`gadget_headUniqueness`/`gadget_stateUniqueness`/`gadget_symbolConsistency`/`gadget_consistency`)
//! - top formula            ← PvsNP.lean:3951-3960 (`cookLevinFormulaPartial`)
//!
//! Variable-numbering convention (critical): Lean's `headVar M T n t i` takes the
//! time **bound** `T` (which sets the row width `2T+n+3` and the position offset
//! `i+T+1`) AND the **row index** `t` (the row multiplier) as separate arguments.
//! [`head_var`] etc. mirror this with `(m, T, n, t_row, i)`.
//!
//! Semantics notes:
//! - Lean `List.foldr and tt xs` is right-associated: `and x₁ (and x₂ (... tt))`.
//!   [`foldr_and`]/[`foldr_or`] reproduce this exactly.
//! - Lean positions are `Int`; we use `i64`. `posOffset` uses `Int.toNat`
//!   (negative → 0), reproduced with `.max(0)`.
//! - Lean's `SimpleTM.delta` is total (`Fin q → Bool → _`); the Rust
//!   [`crate::simple_tm::SimpleTM`] stores `Option`. Cook–Levin machines have
//!   total δ, so [`delta_get`] fails loudly on a missing entry (house convention:
//!   a transcription gap must not pass silently).

use crate::simple_tm::{HeadDir, SimpleTM};

/// Boolean formula AST — mirrors `BoolFormula` (PvsNP.lean:61).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoolFormula {
    /// Variable x_n.
    Var(usize),
    /// ¬φ.
    Not(Box<BoolFormula>),
    /// φ ∧ ψ.
    And(Box<BoolFormula>, Box<BoolFormula>),
    /// φ ∨ ψ.
    Or(Box<BoolFormula>, Box<BoolFormula>),
    /// ⊤.
    Tt,
    /// ⊥.
    Ff,
}

use BoolFormula::{And, Ff, Not, Or, Tt, Var};

/// `implies A B = or (not A) B` (PvsNP.lean).
fn implies(a: BoolFormula, b: BoolFormula) -> BoolFormula {
    Or(Box::new(Not(Box::new(a))), Box::new(b))
}

/// `List.foldr BoolFormula.and tt xs` — right-associated conjunction.
fn foldr_and(xs: impl IntoIterator<Item = BoolFormula>, init: BoolFormula) -> BoolFormula {
    let v: Vec<BoolFormula> = xs.into_iter().collect();
    v.into_iter()
        .rev()
        .fold(init, |acc, x| And(Box::new(x), Box::new(acc)))
}

/// `List.foldr BoolFormula.or ff xs` — right-associated disjunction.
fn foldr_or(xs: impl IntoIterator<Item = BoolFormula>, init: BoolFormula) -> BoolFormula {
    let v: Vec<BoolFormula> = xs.into_iter().collect();
    v.into_iter()
        .rev()
        .fold(init, |acc, x| Or(Box::new(x), Box::new(acc)))
}

/// Total δ lookup; panics on a missing entry (Cook–Levin machines are total).
fn delta_get(m: &SimpleTM, q: usize, s: bool) -> (usize, bool, HeadDir) {
    m.step_transition(q, s)
        .expect("delta must be total for Cook-Levin formula construction")
}

// ---------------------------------------------------------------------------
// Variable numbering (PvsNP.lean:931-957)
// ---------------------------------------------------------------------------

/// `posOffset T i = (i + T + 1).toNat` — negative results clamp to 0.
fn pos_offset(t_bound: usize, i: i64) -> usize {
    (i + t_bound as i64 + 1).max(0) as usize
}

/// `cellSize M = M.q + 3` (1 head + q states + 2 symbols).
fn cell_size(m: &SimpleTM) -> usize {
    m.q + 3
}

/// `cellIndex T n t i = t * width + posOffset T i`, `width = 2T + n + 3`.
/// `t_bound` sets the width; `t_row` is the row multiplier.
fn cell_index(t_bound: usize, n: usize, t_row: usize, i: i64) -> usize {
    let width = 2 * t_bound + n + 3;
    t_row * width + pos_offset(t_bound, i)
}

/// `headVar M T n t i` — slot 0 of the cell block.
fn head_var(m: &SimpleTM, t_bound: usize, n: usize, t_row: usize, i: i64) -> usize {
    cell_index(t_bound, n, t_row, i) * cell_size(m)
}

/// `stateVar M T n t i s` — slot `1 + s`.
fn state_var(m: &SimpleTM, t_bound: usize, n: usize, t_row: usize, i: i64, s: usize) -> usize {
    cell_index(t_bound, n, t_row, i) * cell_size(m) + 1 + s
}

/// `symVar M T n t i b` — slot `1 + q + (b ? 1 : 0)`.
fn sym_var(m: &SimpleTM, t_bound: usize, n: usize, t_row: usize, i: i64, b: bool) -> usize {
    cell_index(t_bound, n, t_row, i) * cell_size(m) + 1 + m.q + usize::from(b)
}

/// `tablePositions T n = [k - T | k ∈ [0, 2T+n+1))`.
fn table_positions(t_bound: usize, n: usize) -> Vec<i64> {
    (0..(2 * t_bound + n + 1))
        .map(|k| k as i64 - t_bound as i64)
        .collect()
}

// ---------------------------------------------------------------------------
// Encoding (PvsNP.lean:4284-4305)
// ---------------------------------------------------------------------------

/// `encodeNatAux` — big-endian binary via halving-and-prepending bits.
fn encode_nat_aux(n: usize, acc: &[bool]) -> Vec<bool> {
    let mut acc = acc.to_vec();
    let mut v = n;
    loop {
        match v {
            0 => return if acc.is_empty() { vec![true] } else { acc },
            1 => {
                acc.insert(0, true);
                return acc;
            }
            _ => {
                let bit = (v % 2) == 1;
                acc.insert(0, bit);
                v /= 2;
            }
        }
    }
}

/// `encNat n` — `[false]` for 0, else big-endian binary.
fn enc_nat(n: usize) -> Vec<bool> {
    if n == 0 {
        vec![false]
    } else {
        encode_nat_aux(n, &[])
    }
}

/// `encLenUnary n` — n zeros followed by a terminating one.
fn enc_len_unary(n: usize) -> Vec<bool> {
    let mut v = vec![false; n];
    v.push(true);
    v
}

/// `encodeLenPref bs` — self-delimiting unary length prefix + payload.
/// Mirrors Lean's `encodeLenPref`. Under the structural scheme (design doc
/// §9.22 fix pass) formula encoding uses it for exactly one field: the `var`
/// index — the sole unbounded-length payload. And/or children are delimited
/// by grammar position instead. The tape-machine encodings (`scanLenPrefTM`
/// et al.) also use it on Lean's side.
fn encode_len_pref(bs: &[bool]) -> Vec<bool> {
    let mut v = enc_len_unary(bs.len());
    v.extend_from_slice(bs);
    v
}

/// `encodeFormula` — prefix-free 3-bit-tag scheme with structural child
/// delimiting. Tags: 000=var, 001=not, 010=and, 011=or, 100=tt, 101=ff.
/// And/or children follow the tag directly (no length prefixes): the grammar
/// position delimits each child, so decoding recurses structurally. The `var`
/// index keeps a unary length prefix — it is the single unbounded-length
/// field, and the prefix makes every var node self-delimiting.
pub fn encode_formula(f: &BoolFormula) -> Vec<bool> {
    match f {
        Var(n) => {
            let mut v = vec![false, false, false];
            v.extend(encode_len_pref(&enc_nat(*n)));
            v
        }
        Not(g) => {
            let mut v = vec![false, false, true];
            v.extend_from_slice(&encode_formula(g));
            v
        }
        And(a, b) => {
            let mut v = vec![false, true, false];
            v.extend_from_slice(&encode_formula(a));
            v.extend_from_slice(&encode_formula(b));
            v
        }
        Or(a, b) => {
            let mut v = vec![false, true, true];
            v.extend_from_slice(&encode_formula(a));
            v.extend_from_slice(&encode_formula(b));
            v
        }
        Tt => vec![true, false, false],
        Ff => vec![true, false, true],
    }
}

// ---------------------------------------------------------------------------
// Transition gadgets (PvsNP.lean:1022-1180)
// ---------------------------------------------------------------------------

/// `symUnchanged` helper: sym(t,i,b) → sym(t+1,i,b) for both b.
fn sym_unchanged(m: &SimpleTM, t_bound: usize, n: usize, t_row: usize, i: i64) -> BoolFormula {
    And(
        Box::new(implies(
            Var(sym_var(m, t_bound, n, t_row, i, true)),
            Var(sym_var(m, t_bound, n, t_row + 1, i, true)),
        )),
        Box::new(implies(
            Var(sym_var(m, t_bound, n, t_row, i, false)),
            Var(sym_var(m, t_bound, n, t_row + 1, i, false)),
        )),
    )
}

/// `transHeadLeaves M T n t i q s` — head at (t,i) in state q reading s leaves:
/// δ(q,s) = (_, s', _), so (t+1,i) has symbol s' and no head.
fn trans_head_leaves(
    m: &SimpleTM,
    t_bound: usize,
    n: usize,
    t_row: usize,
    i: i64,
    q: usize,
    s: bool,
) -> BoolFormula {
    let (_q2, s2, _d) = delta_get(m, q, s);
    let premise = And(
        Box::new(Var(head_var(m, t_bound, n, t_row, i))),
        Box::new(And(
            Box::new(Var(state_var(m, t_bound, n, t_row, i, q))),
            Box::new(Var(sym_var(m, t_bound, n, t_row, i, s))),
        )),
    );
    let conclusion = And(
        Box::new(Not(Box::new(Var(head_var(m, t_bound, n, t_row + 1, i))))),
        Box::new(Var(sym_var(m, t_bound, n, t_row + 1, i, s2))),
    );
    implies(premise, conclusion)
}

/// `transArriveFromLeft M T n t i q s` — head arrives at i from i-1.
fn trans_arrive_from_left(
    m: &SimpleTM,
    t_bound: usize,
    n: usize,
    t_row: usize,
    i: i64,
    q: usize,
    s: bool,
) -> BoolFormula {
    let (q2, _s2, d) = delta_get(m, q, s);
    let moves_right = d == HeadDir::R;
    let premise = And(
        Box::new(Var(head_var(m, t_bound, n, t_row, i - 1))),
        Box::new(And(
            Box::new(Var(state_var(m, t_bound, n, t_row, i - 1, q))),
            Box::new(Var(sym_var(m, t_bound, n, t_row, i - 1, s))),
        )),
    );
    if moves_right {
        let conclusion = And(
            Box::new(Var(head_var(m, t_bound, n, t_row + 1, i))),
            Box::new(And(
                Box::new(Var(state_var(m, t_bound, n, t_row + 1, i, q2))),
                Box::new(sym_unchanged(m, t_bound, n, t_row, i)),
            )),
        );
        implies(premise, conclusion)
    } else {
        // departs leftward: no head at (t+1,i), symbol at i preserved.
        let conclusion = And(
            Box::new(Not(Box::new(Var(head_var(m, t_bound, n, t_row + 1, i))))),
            Box::new(sym_unchanged(m, t_bound, n, t_row, i)),
        );
        implies(premise, conclusion)
    }
}

/// `transArriveFromRight M T n t i q s` — head arrives at i from i+1.
fn trans_arrive_from_right(
    m: &SimpleTM,
    t_bound: usize,
    n: usize,
    t_row: usize,
    i: i64,
    q: usize,
    s: bool,
) -> BoolFormula {
    let (q2, _s2, d) = delta_get(m, q, s);
    let moves_left = d == HeadDir::L;
    let premise = And(
        Box::new(Var(head_var(m, t_bound, n, t_row, i + 1))),
        Box::new(And(
            Box::new(Var(state_var(m, t_bound, n, t_row, i + 1, q))),
            Box::new(Var(sym_var(m, t_bound, n, t_row, i + 1, s))),
        )),
    );
    if moves_left {
        let conclusion = And(
            Box::new(Var(head_var(m, t_bound, n, t_row + 1, i))),
            Box::new(And(
                Box::new(Var(state_var(m, t_bound, n, t_row + 1, i, q2))),
                Box::new(sym_unchanged(m, t_bound, n, t_row, i)),
            )),
        );
        implies(premise, conclusion)
    } else {
        let conclusion = And(
            Box::new(Not(Box::new(Var(head_var(m, t_bound, n, t_row + 1, i))))),
            Box::new(sym_unchanged(m, t_bound, n, t_row, i)),
        );
        implies(premise, conclusion)
    }
}

/// `transNoHeadNearby M T n t i` — no head near i at time t ⇒ cell i unchanged.
fn trans_no_head_nearby(
    m: &SimpleTM,
    t_bound: usize,
    n: usize,
    t_row: usize,
    i: i64,
) -> BoolFormula {
    let guarded_not = |j: i64| -> BoolFormula {
        if -(t_bound as i64) <= j && j <= n as i64 + t_bound as i64 {
            Not(Box::new(Var(head_var(m, t_bound, n, t_row, j))))
        } else {
            Tt
        }
    };
    let premise = And(
        Box::new(guarded_not(i - 1)),
        Box::new(And(Box::new(guarded_not(i)), Box::new(guarded_not(i + 1)))),
    );
    let conclusion = And(
        Box::new(Not(Box::new(Var(head_var(m, t_bound, n, t_row + 1, i))))),
        Box::new(sym_unchanged(m, t_bound, n, t_row, i)),
    );
    implies(premise, conclusion)
}

/// `gadget_transition M T n t i` — conjunction of all transition cases for (t,i).
fn gadget_transition(m: &SimpleTM, t_bound: usize, n: usize, t_row: usize, i: i64) -> BoolFormula {
    let states: Vec<usize> = (0..m.q).collect();
    let symbols = [true, false];
    // headLeaves / fromLeft / fromRight: outer states, inner symbols (flatMap order).
    let mut all: Vec<BoolFormula> = Vec::new();
    for &q in &states {
        for &s in &symbols {
            all.push(trans_head_leaves(m, t_bound, n, t_row, i, q, s));
        }
    }
    for &q in &states {
        for &s in &symbols {
            all.push(trans_arrive_from_left(m, t_bound, n, t_row, i, q, s));
        }
    }
    for &q in &states {
        for &s in &symbols {
            all.push(trans_arrive_from_right(m, t_bound, n, t_row, i, q, s));
        }
    }
    all.push(trans_no_head_nearby(m, t_bound, n, t_row, i));
    foldr_and(all, Tt)
}

// ---------------------------------------------------------------------------
// Initial gadget (PvsNP.lean:3925-3949)
// ---------------------------------------------------------------------------

/// `gadget_initial_partial_cell M T n x₀ i` — row-0 cell constraint for prefix x₀.
fn gadget_initial_partial_cell(
    m: &SimpleTM,
    t_bound: usize,
    n: usize,
    x0: &[bool],
    i: i64,
) -> BoolFormula {
    let sym_clause = if i < 0 {
        Var(sym_var(m, t_bound, n, 0, i, m.blank))
    } else if (i as usize) < x0.len() {
        Var(sym_var(m, t_bound, n, 0, i, x0[i as usize]))
    } else if i < n as i64 {
        Tt
    } else {
        Var(sym_var(m, t_bound, n, 0, i, m.blank))
    };
    let head_clause = if i == 0 {
        And(
            Box::new(Var(head_var(m, t_bound, n, 0, i))),
            Box::new(Var(state_var(m, t_bound, n, 0, i, m.start))),
        )
    } else {
        Not(Box::new(Var(head_var(m, t_bound, n, 0, i))))
    };
    And(Box::new(sym_clause), Box::new(head_clause))
}

/// `gadget_initial_partial M T n x₀` — conjunction over all table positions.
fn gadget_initial_partial(m: &SimpleTM, t_bound: usize, n: usize, x0: &[bool]) -> BoolFormula {
    foldr_and(
        table_positions(t_bound, n)
            .into_iter()
            .map(|i| gadget_initial_partial_cell(m, t_bound, n, x0, i)),
        Tt,
    )
}

// ---------------------------------------------------------------------------
// Accept / uniqueness / consistency gadgets (PvsNP.lean:1185-1258)
// ---------------------------------------------------------------------------

/// `acceptDisjunct M T n k` — head at row T, position (k-T), in the accept state.
fn accept_disjunct(m: &SimpleTM, t_bound: usize, n: usize, k: usize) -> BoolFormula {
    let i = k as i64 - t_bound as i64;
    And(
        Box::new(Var(head_var(m, t_bound, n, t_bound, i))),
        Box::new(Var(state_var(m, t_bound, n, t_bound, i, m.accept))),
    )
}

/// `gadget_accept M T n` — OR of accept-disjuncts over all positions.
fn gadget_accept(m: &SimpleTM, t_bound: usize, n: usize) -> BoolFormula {
    foldr_or(
        (0..(2 * t_bound + n + 1)).map(|k| accept_disjunct(m, t_bound, n, k)),
        Ff,
    )
}

/// `gadget_head_uniqueness M T n` — each row has exactly one head.
fn gadget_head_uniqueness(m: &SimpleTM, t_bound: usize, n: usize) -> BoolFormula {
    let positions = table_positions(t_bound, n);
    let row_uniqueness = |row: usize| -> BoolFormula {
        let at_least_one = foldr_or(
            positions
                .iter()
                .map(|&i| Var(head_var(m, t_bound, n, row, i))),
            Ff,
        );
        let mut pairs: Vec<BoolFormula> = Vec::new();
        for &i in &positions {
            for &i2 in &positions {
                if i < i2 {
                    pairs.push(Not(Box::new(And(
                        Box::new(Var(head_var(m, t_bound, n, row, i))),
                        Box::new(Var(head_var(m, t_bound, n, row, i2))),
                    ))));
                }
            }
        }
        let exclusions = foldr_and(pairs, Tt);
        And(Box::new(at_least_one), Box::new(exclusions))
    };
    foldr_and((0..=t_bound).map(row_uniqueness), Tt)
}

/// `gadget_state_uniqueness M T n t i` — at most one state variable true per cell.
fn gadget_state_uniqueness(
    m: &SimpleTM,
    t_bound: usize,
    n: usize,
    t_row: usize,
    i: i64,
) -> BoolFormula {
    let mut pairs: Vec<BoolFormula> = Vec::new();
    for q1 in 0..m.q {
        for q2 in 0..m.q {
            if q1 != q2 {
                pairs.push(Not(Box::new(And(
                    Box::new(Var(state_var(m, t_bound, n, t_row, i, q1))),
                    Box::new(Var(state_var(m, t_bound, n, t_row, i, q2))),
                ))));
            }
        }
    }
    foldr_and(pairs, Tt)
}

/// `gadget_symbol_consistency M T n t i` — exactly one symbol variable true.
fn gadget_symbol_consistency(
    m: &SimpleTM,
    t_bound: usize,
    n: usize,
    t_row: usize,
    i: i64,
) -> BoolFormula {
    let at_least_one = Or(
        Box::new(Var(sym_var(m, t_bound, n, t_row, i, true))),
        Box::new(Var(sym_var(m, t_bound, n, t_row, i, false))),
    );
    let at_most_one = Not(Box::new(And(
        Box::new(Var(sym_var(m, t_bound, n, t_row, i, true))),
        Box::new(Var(sym_var(m, t_bound, n, t_row, i, false))),
    )));
    And(Box::new(at_least_one), Box::new(at_most_one))
}

/// `gadget_consistency M T n` — state + symbol uniqueness for all cells.
fn gadget_consistency(m: &SimpleTM, t_bound: usize, n: usize) -> BoolFormula {
    let positions = table_positions(t_bound, n);
    let mut cells: Vec<BoolFormula> = Vec::new();
    for row in 0..=t_bound {
        for &i in &positions {
            cells.push(And(
                Box::new(gadget_state_uniqueness(m, t_bound, n, row, i)),
                Box::new(gadget_symbol_consistency(m, t_bound, n, row, i)),
            ));
        }
    }
    foldr_and(cells, Tt)
}

// ---------------------------------------------------------------------------
// Top-level formula (PvsNP.lean:3951-3960)
// ---------------------------------------------------------------------------

/// `cookLevinFormulaPartial M T n x₀` — the partial-input Cook–Levin formula.
pub fn cook_levin_formula_partial(
    m: &SimpleTM,
    t_bound: usize,
    n: usize,
    x0: &[bool],
) -> BoolFormula {
    let positions = table_positions(t_bound, n);
    // transitions: (range T).flatMap (t => positions.map (gadget_transition t i))
    let mut transitions: Vec<BoolFormula> = Vec::new();
    for row in 0..t_bound {
        for &i in &positions {
            transitions.push(gadget_transition(m, t_bound, n, row, i));
        }
    }
    And(
        Box::new(gadget_initial_partial(m, t_bound, n, x0)),
        Box::new(And(
            Box::new(foldr_and(transitions, Tt)),
            Box::new(And(
                Box::new(gadget_consistency(m, t_bound, n)),
                Box::new(And(
                    Box::new(gadget_accept(m, t_bound, n)),
                    Box::new(gadget_head_uniqueness(m, t_bound, n)),
                )),
            )),
        )),
    )
}

/// The reduction function `f(w) = encodeFormula (cookLevinFormulaPartial M T n x₀)`.
pub fn serialize(m: &SimpleTM, t_bound: usize, n: usize, x0: &[bool]) -> Vec<bool> {
    encode_formula(&cook_levin_formula_partial(m, t_bound, n, x0))
}

// ---------------------------------------------------------------------------
// Tests — encoder contract pinned on hand-computable instances
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn enc_nat_matches_big_endian() {
        assert_eq!(enc_nat(0), vec![false]);
        assert_eq!(enc_nat(1), vec![true]);
        assert_eq!(enc_nat(2), vec![true, false]);
        assert_eq!(enc_nat(3), vec![true, true]);
        assert_eq!(enc_nat(4), vec![true, false, false]);
        assert_eq!(enc_nat(5), vec![true, false, true]); // 101
    }

    #[test]
    fn enc_len_unary_is_zeros_then_one() {
        assert_eq!(enc_len_unary(0), vec![true]);
        assert_eq!(enc_len_unary(2), vec![false, false, true]);
    }

    #[test]
    fn encode_formula_tags() {
        assert_eq!(encode_formula(&Tt), vec![true, false, false]);
        assert_eq!(encode_formula(&Ff), vec![true, false, true]);
        // var 0: tag 000 ++ lenPref(encNat 0 = [false]) = 000 ++ (len=1: false,true) ++ [false]
        assert_eq!(
            encode_formula(&Var(0)),
            vec![false, false, false, false, true, false]
        );
        // var 5: tag 000 ++ lenPref(encNat 5 = [T,F,T]) = 000 ++ (len=3: F,F,F,T) ++ [T,F,T]
        assert_eq!(
            encode_formula(&Var(5)),
            vec![false, false, false, false, false, false, true, true, false, true]
        );
    }

    #[test]
    fn encode_formula_and_or_structural() {
        // and tt ff: tag 010 ++ [T,F,F] ++ [T,F,T] — children directly delimited
        assert_eq!(
            encode_formula(&And(Box::new(Tt), Box::new(Ff))),
            vec![false, true, false, true, false, false, true, false, true]
        );
        // or tt ff: tag 011 ++ [T,F,F] ++ [T,F,T]
        assert_eq!(
            encode_formula(&Or(Box::new(Tt), Box::new(Ff))),
            vec![false, true, true, true, false, false, true, false, true]
        );
    }

    /// `quickAcceptTM` mirror (PvsNP.lean:6162): 2 states, start 0, accept 1,
    /// blank false; every transition writes the read symbol and moves R.
    fn quick_accept_tm() -> SimpleTM {
        SimpleTM::new(
            2,
            0,
            1,
            false,
            vec![
                Some((1, false, HeadDir::R)),
                Some((1, true, HeadDir::R)),
                Some((1, false, HeadDir::R)),
                Some((1, true, HeadDir::R)),
            ],
        )
    }

    /// Cross-validation against Lean `#eval` (probe-postfix.lean, post-fix):
    /// f1 = cookLevinFormulaPartial quickAcceptTM 1 2 [false,true] → 11,783 bits.
    /// Pre-fix this instance serialized to 6,612,524,113 bits (OOM).
    #[test]
    fn crossval_f1_size_and_ends() {
        let bits = serialize(&quick_accept_tm(), 1, 2, &[false, true]);
        assert_eq!(bits.len(), 11_783);
        assert_eq!(bits.iter().filter(|b| **b).count(), 3681);
        let head48: Vec<bool> = vec![
            false, true, false, false, true, false, false, true, false, false, false, false,
            false, false, false, false, true, true, false, false, false, false, false, true,
            false, false, false, false, false, false, true, true, false, true, false, true,
            false, false, true, false, false, false, false, false, false, false, false, true,
        ];
        assert_eq!(&bits[..48], &head48[..]);
        let tail48: Vec<bool> = vec![false, false, true, false, false, false, true, false, true, false, false, false, false, false, false, false, false, false, false, true, true, true, false, true, true, true, false, false, false, false, false, false, false, false, false, true, true, true, true, true, false, false, true, false, false, true, false, false];
        assert_eq!(&bits[bits.len() - 48..], &tail48[..]);
    }

    /// f2 = quickAcceptTM 2 3 [true,false,false] → 41,325 bits.
    /// Pre-fix: 38,121,010,946,865 bits.
    #[test]
    fn crossval_f2_size_and_ends() {
        let bits = serialize(&quick_accept_tm(), 2, 3, &[true, false, false]);
        assert_eq!(bits.len(), 41_325);
        assert_eq!(bits.iter().filter(|b| **b).count(), 12_156);
        let head48: Vec<bool> = vec![
            false, true, false, false, true, false, false, true, false, false, false, false,
            false, false, false, false, true, true, false, false, false, false, false, true,
            false, false, false, false, false, false, true, true, false, true, false, true,
            false, false, true, false, false, false, false, false, false, false, false, true,
        ];
        assert_eq!(&bits[..48], &head48[..]);
        let tail48: Vec<bool> = vec![true, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, true, true, false, false, true, false, false, true, false, false];
        assert_eq!(&bits[bits.len() - 48..], &tail48[..]);
    }

    /// f3 = quickAcceptTM 4 8 (alternating x₀) → 212,918 bits.
    /// Pre-fix: ≈3.4×10⁴⁶ bits — not materializable by any physical machine.
    #[test]
    fn crossval_f3_size_and_ends() {
        let x0 = [false, true, false, true, false, true, false, true];
        let bits = serialize(&quick_accept_tm(), 4, 8, &x0);
        assert_eq!(bits.len(), 212_918);
        assert_eq!(bits.iter().filter(|b| **b).count(), 61_605);
        let head48: Vec<bool> = vec![
            false, true, false, false, true, false, false, true, false, false, false, false,
            false, false, false, false, true, true, false, false, false, false, false, true,
            false, false, false, false, false, false, true, true, false, true, false, true,
            false, false, true, false, false, false, false, false, false, false, false, true,
        ];
        assert_eq!(&bits[..48], &head48[..]);
        let tail48: Vec<bool> = vec![false, false, false, false, false, false, false, false, false, false, true, true, true, true, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, false, true, false, false, false, true, true, false, false, true, false, false];
        assert_eq!(&bits[bits.len() - 48..], &tail48[..]);
    }

    #[test]
    fn pos_offset_clamps_negative() {
        assert_eq!(pos_offset(3, -4), 0); // (-4+3+1) = 0 -> toNat 0
        assert_eq!(pos_offset(3, -3), 1); // 1
        assert_eq!(pos_offset(3, 0), 4); // 0+3+1 = 4
    }

    #[test]
    fn cell_index_uses_bound_for_width_and_row_as_multiplier() {
        // T=2, n=1: width = 2*2+1+3 = 8. row t=1, i=0 -> posOffset(2,0)=3 -> 1*8+3 = 11
        assert_eq!(cell_index(2, 1, 1, 0), 11);
        // row 0, i=-2 -> posOffset(2,-2)=1 -> 0*8+1 = 1
        assert_eq!(cell_index(2, 1, 0, -2), 1);
    }

    #[test]
    fn foldr_and_is_right_associated() {
        let a = Var(1);
        let b = Var(2);
        let got = foldr_and(vec![a.clone(), b.clone()], Tt);
        let want = And(Box::new(a), Box::new(And(Box::new(b), Box::new(Tt))));
        assert_eq!(got, want);
    }

    #[test]
    fn table_positions_range() {
        // T=1, n=2: 2*1+2+1 = 5 positions, from -1 to 3
        assert_eq!(table_positions(1, 2), vec![-1, 0, 1, 2, 3]);
    }
}
