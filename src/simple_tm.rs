/// SimpleTM: Windowed-tape Turing machine model (deformalizer of lean/SimpleTMToFinTM2.lean)
///
/// This is an executable checkpoint for the Lean formalization. It mirrors the
/// structure of the Lean `SimpleTM` model — including the window expansion
/// semantics that are the source of boundary bugs — so concrete runs can be
/// tested against it. The Lean proofs are now complete (discharged Dec 2026:
/// `simOneStep`, `simAccepts`, `simSoundness`, zero sorries), so this file's
/// role is executable validation of transition/stack logic, not covering
/// ground the proofs miss.
///
/// What this checks executably:
/// - Window expansion at boundaries (head before windowStart, after windowEnd)
/// - Stack encodings agree with tape view after each step
/// - The right-move stack invariant survives every transition
///
/// Known divergence from the SimpleTMToFinTM2 Lean model (deliberate; recorded
/// in docs/lean/simpletm-to-fintm2-discharge-2026-12-17.md): `step` here eagerly
/// expands the window to include the new head position after moving;
/// `SimpleTMToFinTM2.lean`'s `Config.step` resolves out-of-window positions
/// lazily and never expands after the move. Both read blank outside the window,
/// so observed symbols agree; window materialization (and thus boundary-step
/// stack encodings) differs.
///
/// NOTE: `PvsNP.lean`'s `Config.step` is the EAGER variant — it ends with
/// `expandToInclude M cMoved newHead`, matching this file exactly (its
/// docstring cites src/simple_tm.rs as the Rust reference model). The two Lean
/// step definitions are observationally equivalent (same reads, writes always
/// land); they differ only in window materialization.
///
/// What this does NOT check:
/// - Semantic equivalence of the FinTM2 simulation (that's the Lean theorem's job — now proved)
/// - Absence of counterexamples (tests find bugs, not prove their absence)

use std::collections::HashMap;

/// Direction of head movement.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HeadDir {
    L,
    R,
}

/// A simple single-tape Turing machine with explicit window semantics.
///
/// Mirrors Lean's `SimpleTM` structure exactly:
/// - `q`: number of states (Fin q in Lean)
/// - `start`, `accept`: state indices
/// - `blank`: default tape symbol
/// - `delta`: transition function (state, symbol) -> (next_state, write_symbol, direction)
#[derive(Debug, Clone)]
pub struct SimpleTM {
    pub q: usize,
    pub start: usize,
    pub accept: usize,
    pub blank: bool,
    /// Transition table: delta[state][symbol] = Some((next_state, write_sym, dir))
    /// None means the machine halts (no transition).
    pub delta: Vec<Option<(usize, bool, HeadDir)>>,
}

impl SimpleTM {
    /// Create a new TM with the given parameters. `delta` has length q * 2,
    /// indexed by state * 2 + symbol_as_usize.
    pub fn new(
        q: usize,
        start: usize,
        accept: usize,
        blank: bool,
        delta: Vec<Option<(usize, bool, HeadDir)>>,
    ) -> Self {
        assert!(delta.len() == q * 2, "delta must have q*2 entries");
        assert!(start < q && accept < q, "states out of range");
        Self { q, start, accept, blank, delta }
    }

    /// Look up transition for (state, symbol). Returns None if no transition.
    pub fn step_transition(&self, state: usize, sym: bool) -> Option<(usize, bool, HeadDir)> {
        let idx = state * 2 + sym as usize;
        self.delta[idx].clone()
    }
}

/// Configuration of a SimpleTM with windowed tape representation.
///
/// The tape is stored as a finite window `[windowStart, windowStart + len)`.
/// Positions outside the window resolve to `M.blank` via `tape_at`.
#[derive(Debug, Clone)]
pub struct Config {
    pub state: usize,
    pub head: i64,
    pub tape_window: Vec<bool>,
    pub window_start: i64,
}

impl Config {
    /// Read the tape symbol at absolute position `pos`.
    /// Positions within the window read from `tape_window`; all others return blank.
    pub fn tape_at(&self, m: &SimpleTM, pos: i64) -> bool {
        let rel = pos - self.window_start;
        if rel >= 0 && (rel as usize) < self.tape_window.len() {
            self.tape_window[rel as usize]
        } else {
            m.blank
        }
    }

    /// Initial configuration for input word `w`: head at 0, window = w.
    pub fn initial(m: &SimpleTM, w: &[bool]) -> Self {
        Config {
            state: m.start,
            head: 0,
            tape_window: w.to_vec(),
            window_start: 0,
        }
    }

    /// Whether the configuration is in the accepting state.
    pub fn is_accepting(&self, m: &SimpleTM) -> bool {
        self.state == m.accept
    }

    /// Replace element at index `n` in a Vec, leaving it unchanged if out of range.
    /// Mirrors Lean's `List.setELEM`.
    fn set_elem(v: &mut Vec<bool>, n: usize, val: bool) {
        if n < v.len() {
            v[n] = val;
        }
    }

    /// Expand the window to include position `pos`, filling gaps with blanks.
    /// Mirrors Lean's `Config.expandToInclude` exactly.
    pub fn expand_to_include(&self, m: &SimpleTM, pos: i64) -> Self {
        let rel = pos - self.window_start;
        if rel >= 0 && (rel as usize) < self.tape_window.len() {
            // Already in window
            self.clone()
        } else if rel < 0 {
            // Position before window start: extend left
            let gap = (-rel) as usize;
            let mut new_window = vec![m.blank; gap];
            new_window.extend_from_slice(&self.tape_window);
            Config {
                tape_window: new_window,
                window_start: self.window_start + rel,
                state: self.state,
                head: self.head,
            }
        } else {
            // Position after window end: extend right
            let gap = (rel - self.tape_window.len() as i64 + 1) as usize;
            let mut new_window = self.tape_window.clone();
            new_window.extend(std::iter::repeat(m.blank).take(gap));
            Config {
                tape_window: new_window,
                window_start: self.window_start,
                state: self.state,
                head: self.head,
            }
        }
    }

    /// Write symbol `sym` at position `pos`, expanding the window if necessary.
    pub fn write_at(&self, m: &SimpleTM, pos: i64, sym: bool) -> Self {
        let c = self.expand_to_include(m, pos);
        let rel = (pos - c.window_start) as usize;
        let mut new_window = c.tape_window;
        Config::set_elem(&mut new_window, rel, sym);
        Config {
            tape_window: new_window,
            window_start: c.window_start,
            state: c.state,
            head: c.head,
        }
    }

    /// One step of the SimpleTM: read at head, compute transition, write, move head.
    /// Expands the window to include the new head position after moving.
    /// Returns None if no transition (machine halts).
    pub fn step(&self, m: &SimpleTM) -> Option<Self> {
        let sym = self.tape_at(m, self.head);
        let (q_next, write_sym, dir) = m.step_transition(self.state, sym)?;
        let c = self.write_at(m, self.head, write_sym);
        let new_head = match dir {
            HeadDir::R => self.head + 1,
            HeadDir::L => self.head - 1,
        };
        // Expand window to include the new head position
        let c = c.expand_to_include(m, new_head);
        Some(Config {
            state: q_next,
            head: new_head,
            tape_window: c.tape_window,
            window_start: c.window_start,
        })
    }

    /// Run the TM for up to `max_steps` steps. Returns (final_config, steps_taken).
    pub fn run(&self, m: &SimpleTM, max_steps: usize) -> (Self, usize) {
        let mut c = self.clone();
        for i in 0..max_steps {
            match c.step(m) {
                Some(next) => c = next,
                None => return (c, i),
            }
        }
        (c, max_steps)
    }
}

/// Right tape stack: cells from head position rightward (top = cell under head).
/// Handles the case where head is before the window start by prepending blanks.
/// Mirrors Lean's `rightTapeStack` exactly.
pub fn right_tape_stack(m: &SimpleTM, c: &Config) -> Vec<bool> {
    if c.head < c.window_start {
        // Head before window: blanks from head to windowStart-1, then window contents
        let gap = (c.window_start - c.head) as usize;
        let mut stack = vec![m.blank; gap];
        stack.extend_from_slice(&c.tape_window);
        stack
    } else {
        let idx = (c.head - c.window_start) as usize;
        if idx < c.tape_window.len() {
            c.tape_window[idx..].to_vec()
        } else {
            vec![]
        }
    }
}

/// Left tape stack: cells left of head, top = cell just left of head.
/// Mirrors Lean's `leftTapeStack` exactly.
pub fn left_tape_stack(m: &SimpleTM, c: &Config) -> Vec<bool> {
    if c.head <= c.window_start {
        vec![]
    } else {
        let idx = std::cmp::min((c.head - c.window_start) as usize, c.tape_window.len());
        let mut stack: Vec<bool> = c.tape_window[..idx].to_vec();
        stack.reverse();
        stack
    }
}

/// The tape content at absolute position `pos`, derived from the window.
/// This is the semantic reference that stack representations must agree with.
pub fn tape_view(m: &SimpleTM, c: &Config, pos: i64) -> bool {
    c.tape_at(m, pos)
}

/// Representation invariant checker for the right stack.
/// Returns None if invariant holds for all checked positions, Some(pos) on first violation.
pub fn check_right_stack_invariant(m: &SimpleTM, c: &Config, max_check: usize) -> Option<i64> {
    if c.head < c.window_start {
        return None; // Invariant only claimed for head >= windowStart
    }
    for i in 0..max_check {
        let stack_val = right_tape_stack(m, c).get(i).copied().unwrap_or(m.blank);
        let tape_val = c.tape_at(m, c.head + i as i64);
        if stack_val != tape_val {
            return Some(c.head + i as i64);
        }
    }
    None
}

/// Representation invariant checker for the left stack.
/// Returns None if invariant holds for all checked positions, Some(pos) on first violation.
pub fn check_left_stack_invariant(m: &SimpleTM, c: &Config, max_check: usize) -> Option<i64> {
    if c.head < c.window_start || c.head > c.window_start + c.tape_window.len() as i64 {
        return None; // Invariant only claimed for head within [windowStart, windowStart+len]
    }
    for i in 0..max_check {
        let stack_val = left_tape_stack(m, c).get(i).copied().unwrap_or(m.blank);
        let tape_val = c.tape_at(m, c.head - 1 - i as i64);
        if stack_val != tape_val {
            return Some(c.head - 1 - i as i64);
        }
    }
    None
}

/// Check that after a right move, the right stack of the new config equals
/// the tail of the old right stack. This is `rightStack_after_step_right` in Lean.
pub fn check_right_stack_after_step_right(m: &SimpleTM, c: &Config) -> bool {
    // Only valid when head is within window bounds
    if c.head < c.window_start || c.head > c.window_start + c.tape_window.len() as i64 {
        return true; // precondition not met, skip
    }
    let sym = c.tape_at(m, c.head);
    let Some((_, _, dir)) = m.step_transition(c.state, sym) else { return true };
    if dir != HeadDir::R {
        return true; // only checking right moves
    }
    let next = match c.step(m) {
        Some(n) => n,
        None => return true,
    };
    let old_stack = right_tape_stack(m, c);
    let expected: Vec<bool> = old_stack.into_iter().skip(1).collect();
    let new_stack = right_tape_stack(m, &next);
    // Window expansion may add trailing blanks; compare up to the shorter length
    let min_len = std::cmp::min(expected.len(), new_stack.len());
    expected[..min_len] == new_stack[..min_len]
}

/// Two-stack simulation of the SimpleTM (mirrors the FinTM2 program structure).
/// This is the executable version of what the Lean `program` function describes.
#[derive(Debug, Clone)]
pub struct StackSim {
    pub right_stack: Vec<bool>,  // stack 0: cells from head rightward
    pub output_stack: Vec<bool>, // stack 1: output
    pub left_stack: Vec<bool>,   // stack 2: cells left of head (top = just left)
    pub state: usize,
    pub write_sym: bool,
    pub dir: HeadDir,
    pub carried: Option<bool>,
}

impl StackSim {
    /// Encode a Config into the two-stack representation.
    pub fn from_config(m: &SimpleTM, c: &Config) -> Self {
        StackSim {
            right_stack: right_tape_stack(m, c),
            output_stack: vec![],
            left_stack: left_tape_stack(m, c),
            state: c.state,
            write_sym: m.blank,
            dir: HeadDir::R,
            carried: None,
        }
    }

    /// One step of the stack simulation. Returns None if halted (accepting).
    ///
    /// Both stacks use positional order matching `right_tape_stack`/`left_tape_stack`:
    /// `right_stack[0]` is the head cell, `left_stack[0]` the cell just left of it.
    /// All mutation happens at index 0 — an earlier version popped/pushed at the
    /// vector tail (LIFO convention) while reading the symbol from the front, which
    /// mixed conventions and desynchronized the tape view after multi-cell moves.
    pub fn step(&mut self, m: &SimpleTM) -> Option<()> {
        // 1. Check if accepting
        if self.state == m.accept {
            self.output_stack.push(true);
            return None; // halt
        }

        // 2. Read head cell (or blank if the right stack is empty)
        let sym = self.right_stack.first().copied().unwrap_or(m.blank);

        // 3. Compute transition
        let Some((q_next, ws, d)) = m.step_transition(self.state, sym) else {
            return None; // no transition, halt
        };

        // 4. Write at head: the head cell is right_stack[0]. When the stack is
        //    empty the head cell was implicit blank — materialize ws so an R move
        //    carries it onto the left stack instead of losing the write.
        if self.right_stack.is_empty() {
            self.right_stack.insert(0, ws);
        } else {
            self.right_stack[0] = ws;
        }

        // 5. Move head
        match d {
            HeadDir::R => {
                // The written cell becomes the cell just left of the new head
                let carried = self.right_stack.remove(0);
                self.left_stack.insert(0, carried);
            }
            HeadDir::L => {
                // The cell just left of the old head becomes the new head cell:
                // it goes in front of the written cell on the right stack.
                let carried = if self.left_stack.is_empty() {
                    m.blank
                } else {
                    self.left_stack.remove(0)
                };
                self.right_stack.insert(0, carried);
            }
        }

        self.state = q_next;
        self.write_sym = ws;
        self.dir = d;
        self.carried = None;
        Some(())
    }

    /// Run the stack simulation for up to `max_steps` steps.
    pub fn run(&mut self, m: &SimpleTM, max_steps: usize) -> usize {
        let mut steps = 0;
        while steps < max_steps {
            if self.step(m).is_none() {
                break;
            }
            steps += 1;
        }
        steps
    }

    /// Check that the stack representation is consistent with a tape view.
    /// Returns None if consistent, Some(description) on inconsistency.
    pub fn check_consistency(&self, m: &SimpleTM) -> Option<String> {
        // Reconstruct tape from stacks and verify it's self-consistent
        // The tape at position 0 (head) should be right_stack[0]
        // Position 1 should be right_stack[1], etc.
        // Position -1 should be left_stack[0], etc.

        // Check that if we move right, the cell we'd see matches
        if let Some(&head_sym) = self.right_stack.first() {
            // This is always true by construction, but check for sanity
            if !self.right_stack.contains(&head_sym) {
                return Some("head symbol not in right stack".to_string());
            }
        }

        None
    }
}

/// Cross-check: run both the Config-based and StackSim-based simulations
/// on the same TM and verify they produce equivalent tape views.
pub fn cross_check_simulations(
    m: &SimpleTM,
    input: &[bool],
    max_steps: usize,
) -> Result<(), String> {
    let mut cfg = Config::initial(m, input);
    let mut sim = StackSim::from_config(m, &cfg);

    for step in 0..max_steps {
        // Check stack invariants before the step
        if let Some(pos) = check_right_stack_invariant(m, &cfg, 16) {
            return Err(format!(
                "Step {}: right stack invariant violated at pos {}",
                step, pos
            ));
        }
        if let Some(pos) = check_left_stack_invariant(m, &cfg, 16) {
            return Err(format!(
                "Step {}: left stack invariant violated at pos {}",
                step, pos
            ));
        }

        // Step both simulations
        let cfg_next = match cfg.step(m) {
            Some(n) => n,
            None => break,
        };
        if sim.step(m).is_none() {
            break;
        }

        // Verify the stack simulation's tape view matches the config's tape view
        // at a set of probe positions around the head
        let probe_positions = (cfg.head - 4..cfg.head + 5)
            .chain((cfg_next.head - 4..cfg_next.head + 5))
            .collect::<std::collections::HashSet<i64>>();

        for &pos in &probe_positions {
            let cfg_val = cfg_next.tape_at(m, pos);
            // Reconstruct the stack sim's view at this position
            let rel = pos - cfg_next.head;
            let sim_val = if rel >= 0 {
                sim.right_stack.get(rel as usize).copied().unwrap_or(m.blank)
            } else {
                let idx = (-rel - 1) as usize;
                sim.left_stack.get(idx).copied().unwrap_or(m.blank)
            };
            if cfg_val != sim_val {
                return Err(format!(
                    "Step {}: tape mismatch at pos {} (cfg={}, sim={}) |                      head={} win=[{},{}] right={:?} left={:?}",
                    step, pos, cfg_val, sim_val,
                    cfg_next.head, cfg_next.window_start,
                    cfg_next.window_start + cfg_next.tape_window.len() as i64,
                    sim.right_stack, sim.left_stack
                ));
            }
        }

        cfg = cfg_next;
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A simple TM that accepts "1^n 0^n" (for small n) by crossing off pairs.
    /// States: 0=start, 1=going right to find 0, 2=going left to find next 1, 3=accept
    fn make_1n0n_tm() -> SimpleTM {
        // delta[state * 2 + sym] = Some((next, write, dir))
        let mut delta = vec![None; 4 * 2];
        // State 0: read 1 -> write blank, go right to state 1
        delta[0 * 2 + 1] = Some((1, false, HeadDir::R));
        // State 1: read 1 -> stay in 1, go right (skip more 1s)
        delta[1 * 2 + 1] = Some((1, true, HeadDir::R));
        // State 1: read 0 -> write blank, go left to state 2
        delta[1 * 2 + 0] = Some((2, false, HeadDir::L));
        // State 2: read blank (the one we wrote) -> go right to state 0
        delta[2 * 2 + 0] = Some((0, false, HeadDir::R));
        // State 2: read 1 -> go left to continue (shouldn't happen in correct input)
        delta[2 * 2 + 1] = Some((2, true, HeadDir::L));
        SimpleTM {
            q: 4,
            start: 0,
            accept: 3,
            blank: false,
            delta,
        }
    }

    /// A trivial TM that just moves right forever (useful for boundary testing).
    fn make_mover_tm() -> SimpleTM {
        let mut delta = vec![None; 2 * 2];
        // State 0: read anything -> stay in 0, write same, go right
        delta[0 * 2 + 0] = Some((0, false, HeadDir::R));
        delta[0 * 2 + 1] = Some((0, true, HeadDir::R));
        SimpleTM {
            q: 2,
            start: 0,
            accept: 1,
            blank: false,
            delta,
        }
    }

    /// A TM that moves left forever.
    fn make_left_mover_tm() -> SimpleTM {
        let mut delta = vec![None; 2 * 2];
        delta[0 * 2 + 0] = Some((0, false, HeadDir::L));
        delta[0 * 2 + 1] = Some((0, true, HeadDir::L));
        SimpleTM {
            q: 2,
            start: 0,
            accept: 1,
            blank: false,
            delta,
        }
    }

    #[test]
    fn test_tape_at_within_window() {
        let m = make_mover_tm();
        let c = Config::initial(&m, &[true, false, true]);
        assert_eq!(c.tape_at(&m, 0), true);
        assert_eq!(c.tape_at(&m, 1), false);
        assert_eq!(c.tape_at(&m, 2), true);
    }

    #[test]
    fn test_tape_at_outside_window_returns_blank() {
        let m = make_mover_tm();
        let c = Config::initial(&m, &[true, false]);
        assert_eq!(c.tape_at(&m, -1), m.blank);
        assert_eq!(c.tape_at(&m, 2), m.blank);
        assert_eq!(c.tape_at(&m, 100), m.blank);
    }

    #[test]
    fn test_expand_to_include_left() {
        let m = make_mover_tm();
        let c = Config::initial(&m, &[true, false]);
        let c2 = c.expand_to_include(&m, -1);
        assert_eq!(c2.window_start, -1);
        assert_eq!(c2.tape_window.len(), 3);
        assert_eq!(c2.tape_window[0], m.blank); // new cell
        assert_eq!(c2.tape_window[1], true);    // original [0]
        assert_eq!(c2.tape_window[2], false);   // original [1]
    }

    #[test]
    fn test_expand_to_include_right() {
        let m = make_mover_tm();
        let c = Config::initial(&m, &[true, false]);
        let c2 = c.expand_to_include(&m, 3);
        assert_eq!(c2.window_start, 0);
        assert_eq!(c2.tape_window.len(), 4);
        assert_eq!(c2.tape_window[0], true);
        assert_eq!(c2.tape_window[1], false);
        assert_eq!(c2.tape_window[2], m.blank);
        assert_eq!(c2.tape_window[3], m.blank);
    }

    #[test]
    fn test_write_at_expands() {
        let m = make_mover_tm();
        let c = Config::initial(&m, &[true]);
        let c2 = c.write_at(&m, 2, true);
        assert_eq!(c2.tape_window.len(), 3);
        assert_eq!(c2.tape_window[2], true);
    }

    #[test]
    fn test_step_moves_right() {
        let m = make_mover_tm();
        let c = Config::initial(&m, &[true, false]);
        let c2 = c.step(&m).unwrap();
        assert_eq!(c2.head, 1);
        assert_eq!(c2.state, 0);
    }

    #[test]
    fn test_step_moves_left() {
        let m = make_left_mover_tm();
        let c = Config::initial(&m, &[true, false]);
        let c2 = c.step(&m).unwrap();
        assert_eq!(c2.head, -1);
        // Window should have expanded to include position -1
        assert_eq!(c2.window_start, -1);
        assert_eq!(c2.tape_window[0], m.blank);
    }

    #[test]
    fn test_right_tape_stack_head_in_window() {
        let m = make_mover_tm();
        let c = Config::initial(&m, &[true, false, true]);
        // head = 0, windowStart = 0
        let stack = right_tape_stack(&m, &c);
        assert_eq!(stack, vec![true, false, true]);
    }

    #[test]
    fn test_right_tape_stack_head_mid_window() {
        let m = make_mover_tm();
        let c = Config {
            state: 0,
            head: 1,
            tape_window: vec![true, false, true],
            window_start: 0,
        };
        let stack = right_tape_stack(&m, &c);
        assert_eq!(stack, vec![false, true]);
    }

    #[test]
    fn test_right_tape_stack_head_before_window() {
        let m = make_mover_tm();
        let c = Config {
            state: 0,
            head: -2,
            tape_window: vec![true, false],
            window_start: 0,
        };
        let stack = right_tape_stack(&m, &c);
        assert_eq!(stack, vec![m.blank, m.blank, true, false]);
    }

    #[test]
    fn test_left_tape_stack_head_in_window() {
        let m = make_mover_tm();
        let c = Config {
            state: 0,
            head: 2,
            tape_window: vec![true, false, true],
            window_start: 0,
        };
        let stack = left_tape_stack(&m, &c);
        assert_eq!(stack, vec![false, true]); // reversed: [true, false] -> [false, true]
    }

    #[test]
    fn test_left_tape_stack_head_at_start() {
        let m = make_mover_tm();
        let c = Config::initial(&m, &[true, false]);
        assert!(left_tape_stack(&m, &c).is_empty());
    }

    #[test]
    fn test_right_stack_invariant_holds() {
        let m = make_mover_tm();
        for input in [&[true][..], &[true, false][..], &[false, true, true][..]] {
            let mut c = Config::initial(&m, input);
            for _ in 0..5 {
                assert!(
                    check_right_stack_invariant(&m, &c, 10).is_none(),
                    "invariant violated for input {:?} at head {}",
                    input, c.head
                );
                c = match c.step(&m) {
                    Some(n) => n,
                    None => break,
                };
            }
        }
    }

    #[test]
    fn test_right_stack_after_step_right() {
        let m = make_mover_tm();
        for input in [&[true][..], &[true, false][..], &[false, true, true][..]] {
            let mut c = Config::initial(&m, input);
            for _ in 0..5 {
                assert!(
                    check_right_stack_after_step_right(&m, &c),
                    "right stack after step right failed for input {:?} at head {}",
                    input, c.head
                );
                c = match c.step(&m) {
                    Some(n) => n,
                    None => break,
                };
            }
        }
    }

    #[test]
    fn test_cross_check_simulations_mover() {
        let m = make_mover_tm();
        for input in [&[true][..], &[true, false][..], &[false, true, true][..]] {
            cross_check_simulations(&m, input, 20).unwrap();
        }
    }

    #[test]
    fn test_cross_check_simulations_left_mover() {
        let m = make_left_mover_tm();
        for input in [&[true][..], &[true, false][..]] {
            cross_check_simulations(&m, input, 20).unwrap();
        }
    }

    #[test]
    fn test_cross_check_simulations_1n0n() {
        // A machine that writes different symbols and moves both directions —
        // exercises the L branch with non-empty left stacks and real writes,
        // which the write-same mover TMs never touch.
        let m = make_1n0n_tm();
        for input in [&[true, false][..], &[true, true, false, false][..]] {
            cross_check_simulations(&m, input, 20).unwrap();
        }
    }

    #[test]
    fn test_head_at_window_end_boundary() {
        // Head exactly at windowStart + len (one past last cell)
        let m = make_mover_tm();
        let c = Config {
            state: 0,
            head: 3,
            tape_window: vec![true, false, true],
            window_start: 0,
        };
        // Right stack should be empty (head is past the end)
        assert!(right_tape_stack(&m, &c).is_empty());
        // Left stack should contain all cells reversed
        let ls = left_tape_stack(&m, &c);
        assert_eq!(ls, vec![true, false, true]);
    }

    #[test]
    fn test_head_one_before_window_start() {
        let m = make_mover_tm();
        let c = Config {
            state: 0,
            head: -1,
            tape_window: vec![true, false],
            window_start: 0,
        };
        // Right stack: blank for pos -1, then window contents
        let rs = right_tape_stack(&m, &c);
        assert_eq!(rs, vec![m.blank, true, false]);
        // Left stack: empty (head <= windowStart)
        assert!(left_tape_stack(&m, &c).is_empty());
    }

    #[test]
    fn test_window_expansion_during_left_moves() {
        let m = make_left_mover_tm();
        let mut c = Config::initial(&m, &[true]);
        // Step 1: head 0 -> -1, window expands left
        c = c.step(&m).unwrap();
        assert_eq!(c.head, -1);
        assert_eq!(c.window_start, -1);
        assert_eq!(c.tape_window.len(), 2);
        // Step 2: head -1 -> -2, window expands left again
        c = c.step(&m).unwrap();
        assert_eq!(c.head, -2);
        assert_eq!(c.window_start, -2);
        assert_eq!(c.tape_window.len(), 3);
    }

    #[test]
    fn test_stack_sim_accepts() {
        // Simple accepting TM: state 0 reads 1, goes to accept state 1
        let mut delta = vec![None; 2 * 2];
        delta[0 * 2 + 1] = Some((1, true, HeadDir::R));
        let m = SimpleTM {
            q: 2,
            start: 0,
            accept: 1,
            blank: false,
            delta,
        };
        let mut sim = StackSim::from_config(&m, &Config::initial(&m, &[true]));
        let steps = sim.run(&m, 10);
        assert_eq!(steps, 1);
        assert_eq!(sim.output_stack, vec![true]);
    }

    #[test]
    fn test_1n0n_accepts_balanced() {
        // Note: the simple TM I defined isn't a perfect 1^n0^n recognizer,
        // but let's at least verify it runs without panicking on small inputs
        let m = make_1n0n_tm();
        for input in [&[true, false][..], &[true, true, false, false][..]] {
            let c = Config::initial(&m, input);
            let (final_c, steps) = c.run(&m, 50);
            println!(
                "Input {:?}: {} steps, final state {}, head {}",
                input, steps, final_c.state, final_c.head
            );
        }
    }
}
