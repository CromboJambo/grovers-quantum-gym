/// Label-parity checkpoint: owner-descent label counts vs. the ceil(n/2) threshold rule.
///
/// This is an executable checkpoint for the WalkLedger owner-descent roadmap. It mirrors
/// the regionOf mapping (Fin 168 → WalkRegion) and tests whether the parity of label
/// counts per region produces the threshold behavior described in the ChatGPT session
/// "Intuitive Math and AI": odd sets deviate above 50%, even sets sit exactly at 50%.
///
/// What this checks executably:
/// - Label count per region (prelude, L, A, B, rMat, rDrain) including the correction
///   cluster (159–166) that executes mid-flow
/// - Parity of each region's active label count (odd vs. even)
/// - ceil(n/2) threshold percentage for each region
/// - Coincidence gap: deviation from the 50% baseline for odd regions
///
/// Known divergence from WalkLedger.lean's regionOf (deliberate): label 167 is the dead
/// δ-default (unreachable). This checkpoint excludes it from active counts but notes
/// that the Lean mapping still assigns it to rDrain.
///
/// NOTE: The session's threshold formula (minimum known = ceil(n/2)) is a numerical
/// artifact, not an information-theoretic guarantee. This checkpoint tests the numerical
/// threshold against actual label structure; the formal proof (WalkLedger) is the guarantee.

use std::collections::HashMap;

/// WalkRegion enum mirroring WalkLedger.lean's region structure.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum WalkRegion {
    Prelude,
    L,
    A,
    B,
    RMat,
    RDrain,
    Halt,
}

impl std::fmt::Display for WalkRegion {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        match self {
            WalkRegion::Prelude => write!(f, "prelude"),
            WalkRegion::L => write!(f, "L"),
            WalkRegion::A => write!(f, "A"),
            WalkRegion::B => write!(f, "B"),
            WalkRegion::RMat => write!(f, "rMat"),
            WalkRegion::RDrain => write!(f, "rDrain"),
            WalkRegion::Halt => write!(f, "halt"),
        }
    }
}

impl WalkRegion {
    /// Phase rank (reverse of wlPhasesRemaining: halt = 0, prelude = 6).
    pub fn phase(&self) -> u32 {
        match self {
            WalkRegion::Halt => 0,
            WalkRegion::RDrain => 5,
            WalkRegion::RMat => 4,
            WalkRegion::B => 3,
            WalkRegion::A => 2,
            WalkRegion::L => 1,
            WalkRegion::Prelude => 6,
        }
    }
}

/// Map a label (0..167) to its region, mirroring WalkLedger.lean's regionOf.
/// Returns None for label 167 (dead δ-default, unreachable).
pub fn region_of(label: u32) -> Option<WalkRegion> {
    match label {
        0..=35 => Some(WalkRegion::Prelude),
        36..=60 => Some(WalkRegion::L),
        61..=116 => Some(WalkRegion::A),
        117..=131 => Some(WalkRegion::B),
        132..=136 => Some(WalkRegion::RMat),
        137..=158 => Some(WalkRegion::RDrain),
        159..=160 => Some(WalkRegion::L), // CTR_SEED correction cluster
        161..=166 => Some(WalkRegion::A), // CONST_DRAIN_A + GEN chain
        _ => None, // label 167: dead δ-default, unreachable
    }
}

/// Count active labels per region (excluding dead label 167).
pub fn active_label_counts() -> HashMap<WalkRegion, usize> {
    let mut counts = HashMap::new();
    for label in 0..=166 {
        if let Some(region) = region_of(label) {
            *counts.entry(region).or_insert(0) += 1;
        }
    }
    counts
}

/// Compute the ceil(n/2) threshold for a given label count.
pub fn ceil_threshold(n: usize) -> usize {
    (n + 1) / 2
}

/// Compute the threshold percentage (ceil(n/2)/n * 100).
pub fn threshold_percentage(n: usize) -> f64 {
    let k = ceil_threshold(n);
    (k as f64) / (n as f64) * 100.0
}

/// Compute the coincidence gap: deviation from the 50% baseline.
/// For odd n: gap = (threshold_pct - 50%) (positive, above 50%)
/// For even n: gap = 0 (exactly 50%)
pub fn coincidence_gap(n: usize) -> f64 {
    let pct = threshold_percentage(n);
    if n % 2 == 1 {
        pct - 50.0
    } else {
        0.0
    }
}

/// Check parity of a label count.
pub fn parity(n: usize) -> Parity {
    if n % 2 == 0 {
        Parity::Even
    } else {
        Parity::Odd
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Parity {
    Even,
    Odd,
}

impl std::fmt::Display for Parity {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        match self {
            Parity::Even => write!(f, "even"),
            Parity::Odd => write!(f, "odd"),
        }
    }
}

/// Run the label-parity checkpoint experiment.
pub fn run_label_parity_checkpoint() -> String {
    let counts = active_label_counts();
    let mut output = String::new();

    output.push_str("Label-Parity Checkpoint: Owner-Descent vs. ceil(n/2) Threshold\n\n");
    output.push_str("Region label counts (active, excluding dead 167):\n");

    for (region, count) in counts.iter() {
        let p = parity(*count);
        let threshold = ceil_threshold(*count);
        let pct = threshold_percentage(*count);
        let gap = coincidence_gap(*count);

        output.push_str(&format!(
            "  {}: {} labels ({} parity), ceil({}/{}) = {}, threshold {:.2}%{},\n",
            region,
            count,
            p,
            count,
            2,  // ceil denominator (always 2)
            threshold,
            pct,
            if gap > 0.0 {
                format!(" (gap +{:.2}% above 50%)", gap)
            } else {
                String::new()
            }
        ));
    }

    output.push_str("\nParity summary:\n");
    output.push_str("  Odd regions: threshold above 50% (deviation = 1/(2n))\n");
    output.push_str("  Even regions: threshold exactly 50% (no deviation)\n");

    output.push_str("\nCoincidence gap interpretation:\n");
    output.push_str("  Null model: 50% baseline (even regions)\n");
    output.push_str("  Observed: threshold percentage per region\n");
    output.push_str("  Gap: deviation from baseline for odd regions\n");

    output.push_str("\nNote: label 167 is dead δ-default (unreachable); Lean mapping\n");
    output.push_str("still assigns it to rDrain, but this checkpoint excludes it.\n");

    output
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_region_of_prelude() {
        assert_eq!(region_of(0), Some(WalkRegion::Prelude));
        assert_eq!(region_of(35), Some(WalkRegion::Prelude));
    }

    #[test]
    fn test_region_of_L_base() {
        assert_eq!(region_of(36), Some(WalkRegion::L));
        assert_eq!(region_of(60), Some(WalkRegion::L));
    }

    #[test]
    fn test_region_of_L_correction() {
        assert_eq!(region_of(159), Some(WalkRegion::L));
        assert_eq!(region_of(160), Some(WalkRegion::L));
    }

    #[test]
    fn test_region_of_A_base() {
        assert_eq!(region_of(61), Some(WalkRegion::A));
        assert_eq!(region_of(116), Some(WalkRegion::A));
    }

    #[test]
    fn test_region_of_A_correction() {
        assert_eq!(region_of(161), Some(WalkRegion::A));
        assert_eq!(region_of(166), Some(WalkRegion::A));
    }

    #[test]
    fn test_region_of_B() {
        assert_eq!(region_of(117), Some(WalkRegion::B));
        assert_eq!(region_of(131), Some(WalkRegion::B));
    }

    #[test]
    fn test_region_of_rMat() {
        assert_eq!(region_of(132), Some(WalkRegion::RMat));
        assert_eq!(region_of(136), Some(WalkRegion::RMat));
    }

    #[test]
    fn test_region_of_rDrain() {
        assert_eq!(region_of(137), Some(WalkRegion::RDrain));
        assert_eq!(region_of(158), Some(WalkRegion::RDrain));
    }

    #[test]
    fn test_region_of_dead() {
        assert_eq!(region_of(167), None);
    }

    #[test]
    fn test_parity_even() {
        assert_eq!(parity(36), Parity::Even);
        assert_eq!(parity(62), Parity::Even);
        assert_eq!(parity(22), Parity::Even);
    }

    #[test]
    fn test_parity_odd() {
        assert_eq!(parity(27), Parity::Odd);
        assert_eq!(parity(15), Parity::Odd);
        assert_eq!(parity(5), Parity::Odd);
    }

    #[test]
    fn test_threshold_even() {
        // Even: exactly 50%
        assert_eq!(threshold_percentage(36), 50.0);
        assert_eq!(threshold_percentage(62), 50.0);
        assert_eq!(threshold_percentage(22), 50.0);
    }

    #[test]
    fn test_threshold_odd() {
        // Odd: above 50%
        assert!(threshold_percentage(27) > 50.0);
        assert!(threshold_percentage(15) > 50.0);
        assert!(threshold_percentage(5) > 50.0);
    }

    #[test]
    fn test_coincidence_gap_odd() {
        // Odd regions have positive gap
        assert!(coincidence_gap(27) > 0.0);
        assert!(coincidence_gap(15) > 0.0);
        assert!(coincidence_gap(5) > 0.0);
    }

    #[test]
    fn test_coincidence_gap_even() {
        // Even regions have zero gap
        assert_eq!(coincidence_gap(36), 0.0);
        assert_eq!(coincidence_gap(62), 0.0);
        assert_eq!(coincidence_gap(22), 0.0);
    }

    #[test]
    fn test_active_label_counts() {
        let counts = active_label_counts();
        // Prelude: 36 (even)
        assert_eq!(counts.get(&WalkRegion::Prelude), Some(&36));
        // L: 25 base + 2 correction = 27 (odd)
        assert_eq!(counts.get(&WalkRegion::L), Some(&27));
        // A: 56 base + 6 correction = 62 (even)
        assert_eq!(counts.get(&WalkRegion::A), Some(&62));
        // B: 15 (odd)
        assert_eq!(counts.get(&WalkRegion::B), Some(&15));
        // rMat: 5 (odd)
        assert_eq!(counts.get(&WalkRegion::RMat), Some(&5));
        // rDrain: 22 (even, excluding dead 167)
        assert_eq!(counts.get(&WalkRegion::RDrain), Some(&22));
    }
}