//! G3 machine ports — independent Rust cross-validation of the SimpleTM
//! machines in `lean/G3Evaluator.lean`.
//!
//! Purpose: the Lean controls (`native_decide`) evaluate each machine against
//! its own δ table — ground truth for the formalization, but blind to
//! transcription errors between a machine's *intended design* and its encoded
//! table. These ports re-express the same δ tables independently; every Lean
//! control assertion is mirrored as a Rust test. Agreement across two
//! implementations is evidence both match the design intent; disagreement
//! localizes a bug to one side's transcription.
//!
//! Provenance: each `*_tm()` fn cites its Lean source section. δ rows are
//! transcribed by hand from the Lean `delta := fun q s => if ...` chains —
//! pass-through writes (`s`) spelled out per symbol. The `run_exact` harness
//! asserts no early halt, so a missing entry in a port fails loudly.
//!
//! Semantics: mirrors `PvsNP.lean`'s eager-window `Config.step` exactly via
//! [`crate::simple_tm`] (see that module's divergence note).
//!
//! What this does NOT check: semantic equivalence with the design intent
//! beyond the asserted controls (tests find bugs, not prove their absence);
//! the correctness of the Lean-side proofs.

use crate::simple_tm::{Config, HeadDir, SimpleTM};

/// Build a total δ table from per-state rows indexed `[state][symbol as usize]`.
/// Every G3 machine's Lean `delta` is total; a `None` left here would halt the
/// machine early and fail `run_exact`.
fn build_delta(rows: &[[(usize, bool, HeadDir); 2]]) -> Vec<Option<(usize, bool, HeadDir)>> {
    let mut delta = vec![None; rows.len() * 2];
    for (s, row) in rows.iter().enumerate() {
        for (sym_i, entry) in row.iter().enumerate() {
            delta[s * 2 + sym_i] = Some(*entry);
        }
    }
    delta
}

/// `bandWriteTM` — lean/G3Evaluator.lean "Band-write fragment" section (§9.17).
/// Reads each c bit at source cell x, deposits it Δ=3 cells behind the head.
/// 12 states: qEnter1(0) qEnter2(1) L1_T(2) L2_T(3) W_T(4) R1(5) R2(6) R3(7)
/// L1_F(8) L2_F(9) W_F(10) qRead(11). `accept` is vestigial (exact-T fragment,
/// no halting discipline — matches Lean).
pub fn band_write_tm() -> SimpleTM {
    let rows: [[(usize, bool, HeadDir); 2]; 12] = [
        /* 0  qEnter1 */ [(0, false, HeadDir::R), (1, true, HeadDir::R)],
        /* 1  qEnter2 */ [(1, false, HeadDir::R), (2, true, HeadDir::L)],
        /* 2  L1_T    */ [(3, false, HeadDir::L), (3, true, HeadDir::L)],
        /* 3  L2_T    */ [(4, false, HeadDir::L), (4, true, HeadDir::L)],
        /* 4  W_T     */ [(5, true, HeadDir::R), (5, true, HeadDir::R)],
        /* 5  R1      */ [(6, false, HeadDir::R), (6, true, HeadDir::R)],
        /* 6  R2      */ [(7, false, HeadDir::R), (7, true, HeadDir::R)],
        /* 7  R3      */ [(11, false, HeadDir::R), (11, true, HeadDir::R)],
        /* 8  L1_F    */ [(9, false, HeadDir::L), (9, true, HeadDir::L)],
        /* 9  L2_F    */ [(10, false, HeadDir::L), (10, true, HeadDir::L)],
        /* 10 W_F     */ [(5, false, HeadDir::R), (5, false, HeadDir::R)],
        /* 11 qRead   */ [(8, false, HeadDir::L), (2, true, HeadDir::L)],
    ];
    SimpleTM {
        q: 12,
        start: 0,
        accept: 0,
        blank: false,
        delta: build_delta(&rows),
    }
}

/// `layRulerTM` — lean/G3Evaluator.lean "Ruler-laying" section (§9.7/§9.12).
/// Event walk over the w region: isolated false cells (events) are consumed
/// (written true) and a mark frontier is laid leftward over the TRUE sea;
/// the adjacent-false sentinel pair halts acceptance. 6 states: qEnter(0)
/// qScan(1) qPeek(2) qBackL(3) qLeftWalk(4) accept(5).
pub fn lay_ruler_tm() -> SimpleTM {
    let rows: [[(usize, bool, HeadDir); 2]; 6] = [
        /* 0 qEnter    */ [(0, false, HeadDir::R), (1, true, HeadDir::R)],
        /* 1 qScan     */ [(2, false, HeadDir::R), (1, true, HeadDir::R)],
        /* 2 qPeek     */ [(5, false, HeadDir::R), (3, true, HeadDir::L)],
        /* 3 qBackL    */ [(4, true, HeadDir::L), (4, true, HeadDir::L)],
        /* 4 qLeftWalk */ [(1, true, HeadDir::R), (4, true, HeadDir::L)],
        /* 5 accept    */ [(5, false, HeadDir::R), (5, true, HeadDir::R)],
    ];
    SimpleTM {
        q: 6,
        start: 0,
        accept: 5,
        blank: false,
        delta: build_delta(&rows),
    }
}

/// `pairEncode` (PvsNP.lean): `false^|w| · true · w · c`.
pub fn pair_encode(w: &[bool], c: &[bool]) -> Vec<bool> {
    let mut t = vec![false; w.len()];
    t.push(true);
    t.extend_from_slice(w);
    t.extend_from_slice(c);
    t
}

/// `lrTape` (lean/G3Evaluator.lean): `pairEncode w (true^cLen) ++ [false, false]`.
pub fn lr_tape(w: &[bool], c_len: usize) -> Vec<bool> {
    let mut t = pair_encode(w, &vec![true; c_len]);
    t.push(false);
    t.push(false);
    t
}

/// `bwTape` (lean/G3Evaluator.lean): `false^p · true · false^p · cbits`.
pub fn bw_tape(p: usize, cbits: &[bool]) -> Vec<bool> {
    let mut t = vec![false; p];
    t.push(true);
    t.extend(std::iter::repeat(false).take(p));
    t.extend_from_slice(cbits);
    t
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Run exactly T steps (Lean's `runSteps`): asserts the machine never
    /// halts early — a missing δ entry in a port would surface here.
    fn run_exact(m: &SimpleTM, tape: &[bool], t: usize) -> Config {
        let c = Config::initial(m, tape);
        let (final_c, steps) = c.run(m, t);
        assert_eq!(steps, t, "machine halted early — delta port incomplete");
        final_c
    }

    // ---- bandWriteTM controls (mirror ctrl_bw_* in G3Evaluator.lean) ----

    /// p = 4, L = 5 all-true c: band cells 6..10 deposited; separator, sea
    /// cell 5, and remaining c bits untouched. T = 9 + 7·5 = 44.
    #[test]
    fn ctrl_bw_p4l5_alltrue() {
        let m = band_write_tm();
        let tape = bw_tape(4, &[true; 5]);
        let c = run_exact(&m, &tape, 44);
        assert_eq!(c.state, 11);
        assert_eq!(c.head, 14);
        assert!(!c.tape_at(&m, 0));
        assert!(c.tape_at(&m, 4));
        assert!(!c.tape_at(&m, 5));
        for i in 6..=13 {
            assert!(c.tape_at(&m, i as i64), "cell {} should be true", i);
        }
    }

    /// p = 4, mixed c = [T,F,T,F,T]: band = [T,F,T,F,T] at cells 6..10. Four
    /// flips distinguish deposition from pass-through; sea cell 5 and c bits
    /// 11..13 preserved.
    #[test]
    fn ctrl_bw_p4l5_mixed() {
        let m = band_write_tm();
        let tape = bw_tape(4, &[true, false, true, false, true]);
        let c = run_exact(&m, &tape, 44);
        assert_eq!(c.state, 11);
        assert_eq!(c.head, 14);
        assert!(!c.tape_at(&m, 5));
        assert!(c.tape_at(&m, 6));
        assert!(!c.tape_at(&m, 7));
        assert!(c.tape_at(&m, 8));
        assert!(!c.tape_at(&m, 9));
        assert!(c.tape_at(&m, 10));
        assert!(c.tape_at(&m, 11));
        assert!(!c.tape_at(&m, 12));
        assert!(c.tape_at(&m, 13));
    }

    /// p = 4, L = 3: T = 9 + 7·3 = 30; band cells 6..8 deposited entirely
    /// within the sea/boundary zone, head at 12.
    #[test]
    fn ctrl_bw_p4l3() {
        let m = band_write_tm();
        let tape = bw_tape(4, &[true; 3]);
        let c = run_exact(&m, &tape, 30);
        assert_eq!(c.state, 11);
        assert_eq!(c.head, 12);
        assert!(!c.tape_at(&m, 5));
        for i in 6..=11 {
            assert!(c.tape_at(&m, i as i64), "cell {} should be true", i);
        }
    }

    // ---- layRulerTM controls (mirror ctrl_lr_* in G3Evaluator.lean) ----

    /// p = 3, events at w₀ and w₂: two marks at cells 1..2, w normalized,
    /// tail untouched.
    #[test]
    fn ctrl_lr_p3mixed() {
        let m = lay_ruler_tm();
        let tape = lr_tape(&[false, true, false], 3);
        let c = run_exact(&m, &tape, 30);
        assert!(c.is_accepting(&m));
        assert_eq!(c.state, 5);
        assert_eq!(c.head, 12);
        assert!(!c.tape_at(&m, 0));
        for i in 1..=6 {
            assert!(c.tape_at(&m, i as i64), "cell {} should be true", i);
        }
        assert!(!c.tape_at(&m, 10));
        assert!(!c.tape_at(&m, 11));
    }

    /// p = 5, alternating events: three marks at cells 2..4.
    #[test]
    fn ctrl_lr_p5alt() {
        let m = lay_ruler_tm();
        let tape = lr_tape(&[false, true, false, true, false], 5);
        let c = run_exact(&m, &tape, 54);
        assert!(c.is_accepting(&m));
        assert_eq!(c.state, 5);
        assert_eq!(c.head, 18);
        assert!(!c.tape_at(&m, 0));
        assert!(!c.tape_at(&m, 1));
        for i in 2..=5 {
            assert!(c.tape_at(&m, i as i64), "cell {} should be true", i);
        }
        assert!(!c.tape_at(&m, 16));
        assert!(!c.tape_at(&m, 17));
    }

    /// p = 0: empty w — no events, no marks; machine walks c and halts at the
    /// sentinel.
    #[test]
    fn ctrl_lr_p0() {
        let m = lay_ruler_tm();
        let tape = lr_tape(&[], 3);
        let c = run_exact(&m, &tape, 6);
        assert!(c.is_accepting(&m));
        assert_eq!(c.state, 5);
        assert_eq!(c.head, 6);
        assert!(c.tape_at(&m, 0));
        assert!(!c.tape_at(&m, 4));
        assert!(!c.tape_at(&m, 5));
    }

    /// No events (w all true): zero marks, header untouched.
    #[test]
    fn ctrl_lr_noev() {
        let m = lay_ruler_tm();
        let tape = lr_tape(&[true; 4], 4);
        let c = run_exact(&m, &tape, 15);
        assert!(c.is_accepting(&m));
        assert_eq!(c.state, 5);
        assert_eq!(c.head, 15);
        assert!(!c.tape_at(&m, 0));
        assert!(!c.tape_at(&m, 3));
        assert!(c.tape_at(&m, 4));
        assert!(!c.tape_at(&m, 13));
        assert!(!c.tape_at(&m, 14));
    }

    /// Events at both w edges (first and last cell): marks still land
    /// contiguously at p-m..p-1.
    #[test]
    fn ctrl_lr_edges() {
        let m = lay_ruler_tm();
        let tape = lr_tape(&[false, true, true, true, true, false], 6);
        let c = run_exact(&m, &tape, 45);
        assert!(c.is_accepting(&m));
        assert_eq!(c.state, 5);
        assert_eq!(c.head, 21);
        assert!(!c.tape_at(&m, 3));
        for i in 4..=6 {
            assert!(c.tape_at(&m, i as i64), "cell {} should be true", i);
        }
        assert!(!c.tape_at(&m, 19));
        assert!(!c.tape_at(&m, 20));
    }

    /// p = 7, three interior events: marks at cells 4..6, all seven header
    /// cells pinned.
    #[test]
    fn ctrl_lr_p7() {
        let m = lay_ruler_tm();
        let tape = lr_tape(&[true, false, true, false, true, true, false], 7);
        let c = run_exact(&m, &tape, 68);
        assert!(c.is_accepting(&m));
        assert_eq!(c.state, 5);
        assert_eq!(c.head, 24);
        for i in 0..=3 {
            assert!(!c.tape_at(&m, i as i64), "cell {} should be false", i);
        }
        for i in 4..=7 {
            assert!(c.tape_at(&m, i as i64), "cell {} should be true", i);
        }
        assert!(!c.tape_at(&m, 22));
        assert!(!c.tape_at(&m, 23));
    }
}
