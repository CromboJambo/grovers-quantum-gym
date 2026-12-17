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

/// `headerScanTM` — lean/G3Evaluator.lean G3.0 (§ milestone pattern validation).
/// Walks header false's; first true (separator) enters accept state 1 and
/// self-loops. 2 states.
pub fn header_scan_tm() -> SimpleTM {
    let rows: [[(usize, bool, HeadDir); 2]; 2] = [
        /* 0 scan   */ [(0, false, HeadDir::R), (1, true, HeadDir::R)],
        /* 1 accept */ [(1, false, HeadDir::R), (1, true, HeadDir::R)],
    ];
    SimpleTM {
        q: 2,
        start: 0,
        accept: 1,
        blank: false,
        delta: build_delta(&rows),
    }
}

/// `incTM` — lean/G3Evaluator.lean G3.1 (counter subroutine S1). Binary
/// increment, LSB-first: state 0 carries over true's (writes false), resolves
/// on the first false (writes true, parks in state 1). All moves right.
pub fn inc_tm() -> SimpleTM {
    let rows: [[(usize, bool, HeadDir); 2]; 2] = [
        /* 0 run  */ [(1, true, HeadDir::R), (0, false, HeadDir::R)],
        /* 1 park */ [(1, false, HeadDir::R), (1, true, HeadDir::R)],
    ];
    SimpleTM {
        q: 2,
        start: 0,
        accept: 1,
        blank: false,
        delta: build_delta(&rows),
    }
}

/// `zeroTestTM` — lean/G3Evaluator.lean G3.1 (bounded zero-test, width W).
/// W+3 states: walking states W..1 scan right over the counter cells; a true
/// diverts to nonzero-found (W+1); all-zero reaches state 1 → accept (W+2).
pub fn zero_test_tm(w: usize) -> SimpleTM {
    let q_count = w + 3;
    let mut delta = vec![None; q_count * 2];
    for state in 0..q_count {
        for sym in [false, true] {
            let t = if (1..=w).contains(&state) {
                if sym {
                    (w + 1, sym, HeadDir::R) // found a 1: nonzero
                } else if state == 1 {
                    (w + 2, sym, HeadDir::R) // last cell was 0: zero → accept
                } else {
                    (state - 1, sym, HeadDir::R) // keep walking right
                }
            } else {
                (state, sym, HeadDir::R) // halt/parked self-loop
            };
            delta[state * 2 + sym as usize] = Some(t);
        }
    }
    SimpleTM {
        q: q_count,
        start: w,
        accept: w + 2,
        blank: false,
        delta,
    }
}

/// `copyTM` — lean/G3Evaluator.lean G3.1 (toy interleaved-band copy, width 3).
/// Source bit j at cell 2j, destination at 2j+1; single rightward pass.
/// Start state 1, accept/park state 0. Pattern validation only (§5.2 rejects
/// interleaved bands in the real design).
pub fn copy_tm() -> SimpleTM {
    let rows: [[(usize, bool, HeadDir); 2]; 10] = [
        /* 0 park        */ [(0, false, HeadDir::R), (0, true, HeadDir::R)],
        /* 1 read src 0  */ [(4, false, HeadDir::R), (5, true, HeadDir::R)],
        /* 2 read src 1  */ [(6, false, HeadDir::R), (7, true, HeadDir::R)],
        /* 3 read src 2  */ [(8, false, HeadDir::R), (9, true, HeadDir::R)],
        /* 4 write dst0 F*/ [(2, false, HeadDir::R), (2, false, HeadDir::R)],
        /* 5 write dst0 T*/ [(2, true, HeadDir::R), (2, true, HeadDir::R)],
        /* 6 write dst1 F*/ [(3, false, HeadDir::R), (3, false, HeadDir::R)],
        /* 7 write dst1 T*/ [(3, true, HeadDir::R), (3, true, HeadDir::R)],
        /* 8 write dst2 F*/ [(0, false, HeadDir::R), (0, false, HeadDir::R)],
        /* 9 write dst2 T*/ [(0, true, HeadDir::R), (0, true, HeadDir::R)],
    ];
    SimpleTM {
        q: 10,
        start: 1,
        accept: 0,
        blank: false,
        delta: build_delta(&rows),
    }
}

/// `scanLenPrefTM` — lean/G3Evaluator.lean G3.2a (lenPref terminator walker).
/// Walks right from cell 0 marking each consumed false true; halts on the
/// first original true (terminator), preserving it. 2 states.
pub fn scan_len_pref_tm() -> SimpleTM {
    let rows: [[(usize, bool, HeadDir); 2]; 2] = [
        /* 0 scan */ [(0, true, HeadDir::R), (1, true, HeadDir::R)],
        /* 1 loop */ [(1, false, HeadDir::R), (1, true, HeadDir::R)],
    ];
    SimpleTM {
        q: 2,
        start: 0,
        accept: 1,
        blank: false,
        delta: build_delta(&rows),
    }
}

/// `countLenPrefTM` — lean/G3Evaluator.lean G3.2b (burn-down shuttle counter,
/// width W ≥ 1). Counts the lenPref field `0^m 1` into a binary counter at
/// cells -2..-(W+1) (LSB at -2); m ≥ 2^W diverts to reject (2W+8). State
/// layout: 0 qStart, 1 qScan, 2 qC0, 3 qLeftWalk, 4+k ripple depth k
/// (k = 0..W-1), 4+W+j transit, then findR0, findR, erase, findT, reject,
/// accept (2W+9). Transcribed branch-for-branch from the Lean if-chain.
pub fn count_len_pref_tm(w: usize) -> SimpleTM {
    let q_count = 2 * w + 10;
    let accept = 2 * w + 9;
    let reject = 2 * w + 8;
    let mut delta = vec![None; q_count * 2];
    for state in 0..q_count {
        for sym in [false, true] {
            let t: (usize, bool, HeadDir) = if state == 0 {
                // qStart: first lenPref cell
                if sym {
                    (accept, sym, HeadDir::R) // m = 0: terminator at cell 0
                } else {
                    (1, true, HeadDir::R) // mark zero, advance
                }
            } else if state == 1 {
                // qScan: pass-1 walk right
                if sym {
                    (2, sym, HeadDir::L) // terminator: step onto cycle-0 target
                } else {
                    (1, true, HeadDir::R) // mark zero, advance
                }
            } else if state == 2 {
                // qC0: erase cycle-0 target
                (3, false, HeadDir::L)
            } else if state == 3 {
                // qLeftWalk: left to sentinel
                if sym {
                    (3, sym, HeadDir::L) // keep walking over marked ruler
                } else {
                    (4, sym, HeadDir::L) // sentinel: step onto LSB
                }
            } else if state <= 3 + w {
                // ripple depth k = state - 4 (LSB at state 4)
                if sym {
                    if state == 3 + w {
                        (reject, false, HeadDir::L) // carry past MSB: overflow
                    } else {
                        (state + 1, false, HeadDir::L) // carry left
                    }
                } else {
                    (state + w, true, HeadDir::R) // resolve: transit k steps
                }
            } else if state <= 3 + 2 * w {
                // transit qT{j}, j = state - (4+W)
                if state == 4 + w {
                    (4 + 2 * w, sym, HeadDir::R) // at sentinel: check cell 0
                } else {
                    (state - 1, sym, HeadDir::R) // one more right step
                }
            } else if state == 4 + 2 * w {
                // findR0: exhaustion check on cell 0
                if sym {
                    (5 + 2 * w, sym, HeadDir::R) // cell 0 true: normal cycle target search
                } else {
                    (7 + 2 * w, sym, HeadDir::R) // exhausted: walk right until first true
                }
            } else if state == 5 + 2 * w {
                // findR: right until first false
                if sym {
                    (5 + 2 * w, sym, HeadDir::R)
                } else {
                    (6 + 2 * w, sym, HeadDir::L) // first false: step left onto target
                }
            } else if state == 6 + 2 * w {
                // erase: at target cell
                (3, false, HeadDir::L)
            } else if state == 7 + 2 * w {
                // findT: right until first true
                if sym {
                    (accept, sym, HeadDir::R) // terminator: done
                } else {
                    (7 + 2 * w, sym, HeadDir::R)
                }
            } else {
                (state, sym, HeadDir::R) // reject/accept self-loops
            };
            delta[state * 2 + sym as usize] = Some(t);
        }
    }
    SimpleTM {
        q: q_count,
        start: 0,
        accept,
        blank: false,
        delta,
    }
}

/// `consumeRulerTM` — lean/G3Evaluator.lean G3.2f (ruler consumption, K1).
/// Erase-and-peek chain consumes ruler marks right-to-left on gap-augmented
/// geometry; exhaustion detected locally at the unwritten header false.
/// 6 states: qA(0) qB(1) qC(2) qD(3) qChain(4) accept(5).
pub fn consume_ruler_tm() -> SimpleTM {
    let rows: [[(usize, bool, HeadDir); 2]; 6] = [
        /* 0 qA     */ [(0, false, HeadDir::R), (1, true, HeadDir::R)],
        /* 1 qB     */ [(2, false, HeadDir::R), (1, true, HeadDir::R)],
        /* 2 qC     */ [(5, false, HeadDir::R), (3, true, HeadDir::L)],
        /* 3 qD     */ [(4, false, HeadDir::L), (4, true, HeadDir::L)],
        /* 4 qChain */ [(5, false, HeadDir::R), (4, false, HeadDir::L)],
        /* 5 accept */ [(5, false, HeadDir::R), (5, true, HeadDir::R)],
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

/// `gapLayTape` (lean/G3Evaluator.lean G3.2f): gap-augmented post-lay tape —
/// unwritten header `false^(p-m-1)`, m marks, gap false at p-1, separator true
/// at p, TRUE sea `true^(p-2)`, sentinel pair at 2p-1..2p, then all-true c.
/// Nat subtraction truncates as in Lean (saturating).
pub fn gap_lay_tape(p: usize, m: usize, c_len: usize) -> Vec<bool> {
    let mut t = vec![false; p.saturating_sub(m).saturating_sub(1)];
    t.extend(std::iter::repeat(true).take(m));
    t.push(false); // gap cell p-1
    t.push(true); // separator p
    t.extend(std::iter::repeat(true).take(p.saturating_sub(2)));
    t.push(false); // sentinel pair 2p-1..2p
    t.push(false);
    t.extend(std::iter::repeat(true).take(c_len));
    t
}

/// `postParseTape` (lean/G3Evaluator.lean §9.13): post-parse geometry — header
/// `false^p`, separator, w = TRUE sea with FALSE markers at `markers` positions
/// and the parse-written sentinel zone at w-positions ≥ p-2, then all-true c.
pub fn post_parse_tape(p: usize, markers: &[usize], c_len: usize) -> Vec<bool> {
    let mut t = vec![false; p];
    t.push(true);
    for i in 0..p {
        // Lean: `markers.contains i || i >= p - 2` with truncating Nat
        // subtraction; `i + 2 >= p` is equivalent for all p (no underflow).
        let sentinel_zone = i + 2 >= p;
        t.push(!(markers.contains(&i) || sentinel_zone));
    }
    t.extend(std::iter::repeat(true).take(c_len));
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

    // ---- headerScanTM (G3.0) ----------------------------------------------

    #[test]
    fn ctrl_scan_ex1_accepts() {
        let m = header_scan_tm();
        let tape = pair_encode(&[true], &[]); // [F, T, T]
        let c = run_exact(&m, &tape, 2);
        assert!(c.is_accepting(&m));
    }

    #[test]
    fn ctrl_scan_ex1_midscan() {
        let m = header_scan_tm();
        let tape = pair_encode(&[true], &[]);
        let c = run_exact(&m, &tape, 1);
        assert!(!c.is_accepting(&m));
        assert_eq!(c.head, 1);
    }

    #[test]
    fn ctrl_scan_ex0_accepts() {
        let m = header_scan_tm();
        let tape = pair_encode(&[], &[false]); // [T, F]
        let c = run_exact(&m, &tape, 1);
        assert!(c.is_accepting(&m));
    }

    #[test]
    fn ctrl_scan_ex3_accepts() {
        let m = header_scan_tm();
        let tape = pair_encode(&[false, false, true], &[true]); // [F,F,F,T,F,F,T,T]
        let c = run_exact(&m, &tape, 4);
        assert!(c.is_accepting(&m));
        assert_eq!(c.head, 4);
    }

    #[test]
    fn ctrl_scan_no_sep_loops() {
        let m = header_scan_tm();
        let tape = vec![false; 3];
        let c = run_exact(&m, &tape, 5);
        assert!(!c.is_accepting(&m));
        assert_eq!(c.head, 5);
    }

    // ---- incTM (G3.1) -------------------------------------------------------

    #[test]
    fn ctrl_inc_1_plus_1() {
        let m = inc_tm();
        let c = run_exact(&m, &[true], 2);
        assert_eq!(c.state, 1);
        assert_eq!(c.head, 2);
        assert!(!c.tape_at(&m, 0)); // carry resolved
        assert!(c.tape_at(&m, 1)); // new bit written
    }

    #[test]
    fn ctrl_inc_3_plus_1() {
        let m = inc_tm();
        let c = run_exact(&m, &[true, true], 3);
        assert_eq!(c.state, 1);
        assert_eq!(c.head, 3);
        assert!(!c.tape_at(&m, 0));
        assert!(!c.tape_at(&m, 1));
        assert!(c.tape_at(&m, 2)); // 11₂ + 1 = 100₂
    }

    #[test]
    fn ctrl_inc_2_plus_1() {
        let m = inc_tm();
        let c = run_exact(&m, &[false, true], 1);
        assert_eq!(c.state, 1);
        assert_eq!(c.head, 1);
        assert!(c.tape_at(&m, 0)); // LSB resolves immediately
        assert!(c.tape_at(&m, 1)); // high bit untouched
    }

    #[test]
    fn ctrl_inc_5_plus_1() {
        let m = inc_tm();
        let c = run_exact(&m, &[true, false, true], 2);
        assert_eq!(c.state, 1);
        assert_eq!(c.head, 2);
        assert!(!c.tape_at(&m, 0));
        assert!(c.tape_at(&m, 1)); // carry resolved at bit 1
        assert!(c.tape_at(&m, 2)); // high bit untouched
    }

    #[test]
    fn ctrl_inc_0_plus_1() {
        let m = inc_tm();
        let c = run_exact(&m, &[], 1);
        assert_eq!(c.state, 1);
        assert_eq!(c.head, 1);
        assert!(c.tape_at(&m, 0)); // 0 + 1 = 1 on blank
    }

    // ---- zeroTestTM (G3.1) --------------------------------------------------

    #[test]
    fn ctrl_zero_test_all_zero_accepts() {
        let m = zero_test_tm(3);
        let c3 = run_exact(&m, &[false; 3], 3);
        assert!(c3.is_accepting(&m));
        let c2 = run_exact(&m, &[false; 3], 2);
        assert!(!c2.is_accepting(&m)); // mid-walk: not yet decided
    }

    #[test]
    fn ctrl_zero_test_lsb_one_nonzero() {
        let m = zero_test_tm(3);
        let c = run_exact(&m, &[true, false, false], 1);
        assert_eq!(c.state, 4); // W+1: nonzero found
        assert!(!c.is_accepting(&m));
    }

    #[test]
    fn ctrl_zero_test_mid_bit_nonzero() {
        let m = zero_test_tm(3);
        let c2 = run_exact(&m, &[false, true, false], 2);
        assert_eq!(c2.state, 4); // nonzero found at cell 1
        let c1 = run_exact(&m, &[false, true, false], 1);
        assert!(!c1.is_accepting(&m)); // mid-walk
    }

    #[test]
    fn ctrl_zero_test_w1() {
        let m = zero_test_tm(1);
        let cz = run_exact(&m, &[false], 1);
        assert!(cz.is_accepting(&m));
        let cn = run_exact(&m, &[true], 1);
        assert_eq!(cn.state, 2); // W+1: nonzero found
    }

    // ---- copyTM (G3.1) ------------------------------------------------------

    #[test]
    fn ctrl_copy_interleaved() {
        let m = copy_tm();
        let tape = vec![true, false, false, false, true]; // source (T,F,T) at 0,2,4
        let c = run_exact(&m, &tape, 6);
        assert_eq!(c.state, 0); // parked
        assert_eq!(c.head, 6);
        assert!(c.tape_at(&m, 1)); // dest 0 = b_0
        assert!(!c.tape_at(&m, 3)); // dest 1 = b_1
        assert!(c.tape_at(&m, 5)); // dest 2 = b_2
        assert!(c.tape_at(&m, 0)); // source preserved
        assert!(!c.tape_at(&m, 2));
        assert!(c.tape_at(&m, 4));
    }

    #[test]
    fn ctrl_copy_interleaved2() {
        let m = copy_tm();
        let tape = vec![false, false, true, false, false]; // source (F,T,F)
        let c = run_exact(&m, &tape, 6);
        assert!(!c.tape_at(&m, 1));
        assert!(c.tape_at(&m, 3));
        assert!(!c.tape_at(&m, 5));
    }

    // ---- scanLenPrefTM (G3.2a) ----------------------------------------------

    #[test]
    fn ctrl_scanpref_ex0_accepts() {
        let m = scan_len_pref_tm();
        let c = run_exact(&m, &[true, false], 1);
        assert!(c.is_accepting(&m));
        assert_eq!(c.head, 1);
        assert!(c.tape_at(&m, 0)); // terminator preserved
    }

    #[test]
    fn ctrl_scanpref_ex3_accepts() {
        let m = scan_len_pref_tm();
        let c = run_exact(&m, &[false, false, false, true, true], 4);
        assert!(c.is_accepting(&m));
        assert_eq!(c.head, 4);
        for i in 0..=3usize {
            assert!(c.tape_at(&m, i as i64), "cell {} marked", i);
        }
    }

    #[test]
    fn ctrl_scanpref_ex1_junk_marks_stop() {
        let m = scan_len_pref_tm();
        let c = run_exact(&m, &[false, true, false, false], 2);
        assert!(c.is_accepting(&m));
        assert!(c.tape_at(&m, 0)); // marked consumed zero
        assert!(!c.tape_at(&m, 2)); // junk untouched
        assert!(!c.tape_at(&m, 3));
    }

    #[test]
    fn ctrl_scanpref_no_term_loops() {
        let m = scan_len_pref_tm();
        let c = run_exact(&m, &[false; 3], 5);
        assert!(!c.is_accepting(&m));
        assert_eq!(c.head, 5);
        assert!(c.tape_at(&m, 0)); // everything passed over is marked
        assert!(c.tape_at(&m, 4));
    }

    // ---- countLenPrefTM (G3.2b) — standalone geometry ------------------------

    #[test]
    fn ctrl_clp_m0() {
        let m = count_len_pref_tm(3);
        let c = run_exact(&m, &[true, false], 1);
        assert!(c.is_accepting(&m));
        assert_eq!(c.head, 1);
        assert!(!c.tape_at(&m, -2)); // counter untouched
        assert!(!c.tape_at(&m, -3));
    }

    #[test]
    fn ctrl_clp_m1() {
        let m = count_len_pref_tm(3);
        let c = run_exact(&m, &[false, true], 8);
        assert!(c.is_accepting(&m));
        assert_eq!(c.head, 2);
        assert!(c.tape_at(&m, -2)); // counter bit 0 set (m=1)
        assert!(!c.tape_at(&m, -3));
    }

    #[test]
    fn ctrl_clp_m2() {
        let m = count_len_pref_tm(3);
        let c = run_exact(&m, &[false, false, true], 19);
        assert!(c.is_accepting(&m));
        assert_eq!(c.head, 3);
        assert!(!c.tape_at(&m, -2)); // counter = 010₂
        assert!(c.tape_at(&m, -3));
    }

    #[test]
    fn ctrl_clp_m3() {
        let m = count_len_pref_tm(3);
        let c = run_exact(&m, &[false, false, false, true], 30);
        assert!(c.is_accepting(&m));
        assert_eq!(c.head, 4);
        assert!(c.tape_at(&m, -2)); // counter = 011₂
        assert!(c.tape_at(&m, -3));
        assert!(!c.tape_at(&m, -4));
    }

    #[test]
    fn ctrl_clp_m5() {
        let m = count_len_pref_tm(3);
        let mut tape = vec![false; 5];
        tape.push(true);
        let c = run_exact(&m, &tape, 62);
        assert!(c.is_accepting(&m));
        assert_eq!(c.head, 6);
        assert!(c.tape_at(&m, -2)); // counter = 101₂
        assert!(!c.tape_at(&m, -3));
        assert!(c.tape_at(&m, -4));
    }

    #[test]
    fn ctrl_clp_m7() {
        let m = count_len_pref_tm(3);
        let mut tape = vec![false; 7];
        tape.push(true);
        let c = run_exact(&m, &tape, 100);
        assert!(c.is_accepting(&m));
        assert_eq!(c.head, 8);
        assert!(c.tape_at(&m, -2)); // counter = 111₂
        assert!(c.tape_at(&m, -4));
    }

    #[test]
    fn ctrl_clp_junk() {
        let m = count_len_pref_tm(3);
        let tape = vec![false, false, false, true, true, false]; // m=3 + junk
        let c = run_exact(&m, &tape, 30);
        assert!(c.is_accepting(&m));
        assert!(c.tape_at(&m, 4)); // junk untouched
        assert!(!c.tape_at(&m, 5));
    }

    #[test]
    fn ctrl_clp_overflow() {
        let m = count_len_pref_tm(3);
        let mut tape = vec![false; 8];
        tape.push(true);
        let c = run_exact(&m, &tape, 120);
        assert!(!c.is_accepting(&m));
        assert_eq!(c.state, 14); // reject = 2W+8
    }

    #[test]
    fn ctrl_clp_no_term() {
        let m = count_len_pref_tm(3);
        let c = run_exact(&m, &[false; 3], 200);
        assert!(!c.is_accepting(&m)); // marks forever, never accepts
    }

    #[test]
    fn ctrl_clp_w1() {
        let m = count_len_pref_tm(1);
        let c1 = run_exact(&m, &[false, true], 8);
        assert!(c1.is_accepting(&m)); // m=1 fits W=1 counter
        let c2 = run_exact(&m, &[false, false, true], 13);
        assert!(!c2.is_accepting(&m)); // m=2 overflows W=1
        assert_eq!(c2.state, 10); // reject = 2·1+8
    }

    // ---- countLenPrefTM — deployment geometry (pairEncode tapes) ------------

    #[test]
    fn ctrl_pe_p0() {
        let m = count_len_pref_tm(3);
        let tape = pair_encode(&[], &[true]); // [T, T]
        let c = run_exact(&m, &tape, 1);
        assert!(c.is_accepting(&m));
        assert_eq!(c.head, 1);
        assert!(c.tape_at(&m, 1)); // separator untouched
        assert!(!c.tape_at(&m, -2));
    }

    #[test]
    fn ctrl_pe_p2() {
        let m = count_len_pref_tm(3);
        let tape = pair_encode(&[false, true], &[true]); // [F,F,T,F,T,T]
        let c = run_exact(&m, &tape, 19);
        assert!(c.is_accepting(&m));
        assert_eq!(c.head, 3);
        assert!(!c.tape_at(&m, -2)); // counter = 2 (010₂)
        assert!(c.tape_at(&m, -3));
        assert!(!c.tape_at(&m, 0)); // header net-restored
        assert!(!c.tape_at(&m, 1));
        assert!(c.tape_at(&m, 2)); // separator untouched
        assert!(!c.tape_at(&m, 3)); // w[0] = F
        assert!(c.tape_at(&m, 4)); // w[1] = T
        assert!(c.tape_at(&m, 5)); // c bit
    }

    #[test]
    fn ctrl_pe_p3_mixed() {
        let m = count_len_pref_tm(3);
        let tape = pair_encode(&[false, true, false], &[true, true]); // [F,F,F,T,F,T,F,T,T]
        let c = run_exact(&m, &tape, 30);
        assert!(c.is_accepting(&m));
        assert_eq!(c.head, 4);
        assert!(c.tape_at(&m, -2)); // counter = 3 (011₂)
        assert!(c.tape_at(&m, -3));
        assert!(!c.tape_at(&m, -4));
        assert!(c.tape_at(&m, 3)); // separator
        assert!(!c.tape_at(&m, 4)); // w bits intact
        assert!(c.tape_at(&m, 5));
        assert!(!c.tape_at(&m, 6));
        assert!(c.tape_at(&m, 7));
        assert!(c.tape_at(&m, 8));
    }

    #[test]
    fn ctrl_pe_p5() {
        let m = count_len_pref_tm(3);
        let tape = pair_encode(&[false, true, false, true, false], &[true]);
        let c = run_exact(&m, &tape, 62);
        assert!(c.is_accepting(&m));
        assert_eq!(c.head, 6);
        assert!(c.tape_at(&m, -2)); // counter = 5 (101₂)
        assert!(!c.tape_at(&m, -3));
        assert!(c.tape_at(&m, -4));
        assert!(c.tape_at(&m, 5)); // separator
        assert!(!c.tape_at(&m, 6)); // w = cells 6..10 intact
        assert!(c.tape_at(&m, 7));
        assert!(!c.tape_at(&m, 8));
        assert!(c.tape_at(&m, 9));
        assert!(!c.tape_at(&m, 10));
        assert!(c.tape_at(&m, 11)); // c bit
    }

    #[test]
    fn ctrl_pe_overflow() {
        let m = count_len_pref_tm(3);
        let tape = pair_encode(&vec![false; 8], &[true]); // [F×8, T, F×8, T]
        let c = run_exact(&m, &tape, 120);
        assert!(!c.is_accepting(&m));
        assert_eq!(c.state, 14); // reject
        assert!(c.tape_at(&m, 8)); // separator untouched even on overflow
        assert!(!c.tape_at(&m, 9));
        assert!(c.tape_at(&m, 17)); // c bit intact
    }

    // ---- consumeRulerTM (G3.2f) ----------------------------------------------

    #[test]
    fn ctrl_cr_p8m1() {
        let m = consume_ruler_tm();
        let tape = gap_lay_tape(8, 1, 2);
        let c = run_exact(&m, &tape, 12);
        assert!(c.is_accepting(&m));
        assert_eq!(c.state, 5);
        assert_eq!(c.head, 6); // ends at p-m-1
        assert!(!c.tape_at(&m, 0));
        assert!(!c.tape_at(&m, 5));
        assert!(!c.tape_at(&m, 6)); // mark erased
        assert!(!c.tape_at(&m, 7)); // gap untouched
        assert!(c.tape_at(&m, 8)); // separator untouched
        assert!(!c.tape_at(&m, 15));
        assert!(!c.tape_at(&m, 16));
        assert!(c.tape_at(&m, 17)); // c bit intact
    }

    #[test]
    fn ctrl_cr_p8m3() {
        let m = consume_ruler_tm();
        let tape = gap_lay_tape(8, 3, 2);
        let c = run_exact(&m, &tape, 14);
        assert!(c.is_accepting(&m));
        assert_eq!(c.state, 5);
        assert_eq!(c.head, 4); // p-m-1 = 4
        assert!(!c.tape_at(&m, 3)); // unwritten header false
        for i in 4..=6 {
            assert!(!c.tape_at(&m, i as i64), "mark at {} erased", i);
        }
        assert!(!c.tape_at(&m, 7)); // gap untouched
        assert!(c.tape_at(&m, 8)); // separator untouched
        assert!(!c.tape_at(&m, 15));
        assert!(!c.tape_at(&m, 16));
    }

    #[test]
    fn ctrl_cr_p6m0() {
        let m = consume_ruler_tm();
        let tape = gap_lay_tape(6, 0, 2);
        let c = run_exact(&m, &tape, 13);
        assert!(c.is_accepting(&m));
        assert_eq!(c.state, 5);
        assert_eq!(c.head, 13); // ends at 2p+1 (sentinel + blank)
        assert!(!c.tape_at(&m, 0));
        assert!(!c.tape_at(&m, 5)); // gap untouched
        assert!(c.tape_at(&m, 6)); // separator
        assert!(!c.tape_at(&m, 11));
        assert!(!c.tape_at(&m, 12)); // sentinel pair
        assert!(c.tape_at(&m, 13)); // c bit intact
    }

    #[test]
    fn ctrl_cr_p12m2() {
        let m = consume_ruler_tm();
        let tape = gap_lay_tape(12, 2, 2);
        let c = run_exact(&m, &tape, 17);
        assert!(c.is_accepting(&m));
        assert_eq!(c.state, 5);
        assert_eq!(c.head, 9); // p-m-1 = 9
        for i in 8..=11 {
            assert!(!c.tape_at(&m, i as i64), "cell {} erased/false", i);
        }
        assert!(c.tape_at(&m, 12)); // separator untouched
        assert!(c.tape_at(&m, 13)); // sea adjacent to sentinel
        assert!(!c.tape_at(&m, 23));
        assert!(!c.tape_at(&m, 24)); // sentinel pair
        assert!(c.tape_at(&m, 25)); // c bit intact
    }

    #[test]
    fn ctrl_cr_p6m0c0() {
        let m = consume_ruler_tm();
        let tape = gap_lay_tape(6, 0, 0); // empty c: tape ends at sentinel
        let c = run_exact(&m, &tape, 13);
        assert!(c.is_accepting(&m));
        assert_eq!(c.state, 5);
        assert_eq!(c.head, 13); // accepts on blank past the end
        assert!(c.tape_at(&m, 6)); // separator untouched
        assert!(!c.tape_at(&m, 11));
        assert!(!c.tape_at(&m, 12)); // sentinel pair
    }

    // ---- layRulerTM on post-parse geometry (§9.13 composition) --------------

    #[test]
    fn ctrl_lrpp_two() {
        let m = lay_ruler_tm();
        let tape = post_parse_tape(12, &[0, 6], 2);
        let c = run_exact(&m, &tape, 51);
        assert!(c.is_accepting(&m));
        assert_eq!(c.state, 5);
        assert_eq!(c.head, 25); // 2p+1
        assert!(!c.tape_at(&m, 9)); // unwritten header false
        for i in 10..=13 {
            assert!(c.tape_at(&m, i as i64), "mark at {} laid", i);
        }
        assert!(c.tape_at(&m, 19)); // sea adjacent to sentinel
        assert!(!c.tape_at(&m, 23));
        assert!(!c.tape_at(&m, 24)); // sentinel pair untouched
    }

    #[test]
    fn ctrl_lrpp_one() {
        let m = lay_ruler_tm();
        let tape = post_parse_tape(8, &[0], 2);
        let c = run_exact(&m, &tape, 23);
        assert!(c.is_accepting(&m));
        assert_eq!(c.state, 5);
        assert_eq!(c.head, 17); // 2p+1
        assert!(!c.tape_at(&m, 6)); // unwritten header false
        for i in 7..=9 {
            assert!(c.tape_at(&m, i as i64), "mark at {} laid", i);
        }
        assert!(!c.tape_at(&m, 15));
        assert!(!c.tape_at(&m, 16)); // sentinel pair untouched
    }

    #[test]
    fn ctrl_lrpp_none() {
        let m = lay_ruler_tm();
        let tape = post_parse_tape(6, &[], 2);
        let c = run_exact(&m, &tape, 13);
        assert!(c.is_accepting(&m));
        assert_eq!(c.state, 5);
        assert_eq!(c.head, 13); // 2p+1
        assert!(!c.tape_at(&m, 4));
        assert!(!c.tape_at(&m, 5)); // unwritten header false
        assert!(c.tape_at(&m, 6)); // separator untouched
        assert!(!c.tape_at(&m, 11));
        assert!(!c.tape_at(&m, 12)); // sentinel pair untouched
    }

    #[test]
    fn ctrl_lrpp_edge() {
        let m = lay_ruler_tm();
        let tape = post_parse_tape(6, &[0], 2);
        let c = run_exact(&m, &tape, 19);
        assert!(c.is_accepting(&m));
        assert_eq!(c.state, 5);
        assert_eq!(c.head, 13); // 2p+1
        assert!(!c.tape_at(&m, 4)); // unwritten header false
        for i in 5..=7 {
            assert!(c.tape_at(&m, i as i64), "mark at {} laid", i);
        }
        assert!(!c.tape_at(&m, 11));
        assert!(!c.tape_at(&m, 12)); // sentinel pair untouched
    }

    #[test]
    fn ctrl_lrpp_interior() {
        let m = lay_ruler_tm();
        let tape = post_parse_tape(12, &[4], 2);
        let c = run_exact(&m, &tape, 39);
        assert!(c.is_accepting(&m));
        assert_eq!(c.state, 5);
        assert_eq!(c.head, 25); // 2p+1
        assert!(!c.tape_at(&m, 10)); // unwritten header false
        assert!(c.tape_at(&m, 11)); // mark laid at p-m-1 = 11
        assert!(c.tape_at(&m, 17)); // sea adjacent to sentinel
        assert!(!c.tape_at(&m, 23));
        assert!(!c.tape_at(&m, 24)); // sentinel pair untouched
    }
}
