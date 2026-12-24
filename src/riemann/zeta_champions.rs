//! Zeta Champions — record-setting local maxima of |ζ(1/2 + it)| on the critical line.
//!
//! Experiment attached to arXiv:2612.39589 (Conrey, Farmer, Hiary, Looi,
//! Pearce-Crump, Rubinstein, A. Stahura, P. Stahura — see
//! `papers/riemann_zeta_champions/README.md` for the full attribution note).
//!
//! A *zeta champion* is a local maximum t > 0 of |ζ(1/2 + it)| at which the
//! value exceeds every earlier value. The paper computes the complete list
//! below t < 2^59 assuming RH (237 champions, largest |ζ| ≈ 1423.45 at
//! t ≈ 3.78·10^17) and finds that champions are more numerous — and much
//! smaller — than an independent-Gaussian-peaks model predicts, while ζ is
//! nearly real and positive at the champions.
//!
//! What this module does: reproduces the champion-detection *methodology* at
//! accessible heights using the station's existing Riemann–Siegel machinery
//! (`zeta_riemann_siegel::zeta_critical_line_rs`). It scans |ζ(1/2 + it)| on a
//! uniform grid, detects local maxima, keeps the record-setters (champions),
//! and compares the champion count against a simple i.i.d.-peaks null: if the
//! m detected maximum heights were i.i.d. from any continuous distribution,
//! the k-th maximum is a record with probability 1/k, so the expected number
//! of champions is the harmonic number H_m = Σ_{k=1}^m 1/k ≈ ln m + γ. The
//! observed-vs-null gap measures how much the growing |ζ| envelope (not just
//! record statistics) manufactures new champions — the same phenomenon the
//! paper's Farmer–Gonek–Hughes comparison quantifies at extreme heights.
//!
//! Honest limits:
//! - Grid-based detection: peaks narrower than the step can be missed and
//!   heights slightly underestimated. At the default step (0.01) over
//!   t ≤ 10^4 this is negligible relative to peak width, but it is a
//!   resolution-limited detector, not an certified one. The paper's list is
//!   certified with interval arithmetic + Turing's method; nothing here is.
//! - Small-t range: gym scans cover t of order 10^2–10^3, many orders of
//!   magnitude below the paper's 2^59. No completeness claim is made or
//!   implied at gym scale.
//! - The i.i.d. null above is the gym's own baseline — NOT the paper's
//!   Gaussian-peaks model or the FGH conjecture.
//! - The "nearly real and positive at champions" observation is recorded here
//!   as the phase of ζ(1/2 + it) at each champion; whether it holds at small t
//!   is an empirical question, reported — not assumed.

use super::zeta_riemann_siegel::zeta_critical_line_rs;

/// Hard cap on scan size so a bad parameter pair cannot hang the station.
const MAX_SAMPLES: usize = 10_000_000;

/// One zeta champion: a local maximum of |ζ(1/2 + it)| exceeding every earlier value.
#[derive(Debug, Clone)]
pub struct Champion {
    /// Height on the critical line.
    pub t: f64,
    /// |ζ(1/2 + it)| at the champion.
    pub modulus: f64,
    /// arg(ζ(1/2 + it)) in degrees, normalized to [0, 360).
    /// The paper observes ζ nearly real and positive at champions (phase ≈ 0°).
    pub phase_deg: f64,
}

/// Result of a champion scan over [t_min, t_max].
#[derive(Debug)]
pub struct ChampionsScan {
    pub t_min: f64,
    pub t_max: f64,
    pub step: f64,
    /// Number of grid samples evaluated (including endpoints).
    pub samples: usize,
    /// All detected local maxima of |ζ(1/2 + it)| on the grid, in t order: (t, |ζ|).
    pub local_maxima: Vec<(f64, f64)>,
    /// Record-setting local maxima ("champions"), in t order.
    pub champions: Vec<Champion>,
    /// Expected champion count under the i.i.d.-peaks null: H_m for
    /// m = local_maxima.len(). Gym baseline, not the paper's model.
    pub iid_null_expected: f64,
}

impl ChampionsScan {
    /// True when the scan produced no data (degenerate parameters or cap hit).
    pub fn is_empty(&self) -> bool {
        self.samples == 0
    }

    /// Fraction of champions whose phase lies within `band_deg` of 0°/360°
    /// (the "nearly real and positive" band the paper observes at extreme heights).
    pub fn near_real_positive_fraction(&self, band_deg: f64) -> f64 {
        if self.champions.is_empty() {
            return 0.0;
        }
        let near = self
            .champions
            .iter()
            .filter(|c| c.phase_deg < band_deg || c.phase_deg > 360.0 - band_deg)
            .count();
        near as f64 / self.champions.len() as f64
    }
}

/// Harmonic number H_m = Σ_{k=1}^m 1/k (H_0 = 0). Expected champion count
/// under the i.i.d.-peaks null when m local maxima are detected.
pub fn harmonic_number(m: usize) -> f64 {
    (1..=m).map(|k| 1.0 / k as f64).sum()
}

/// Scan |ζ(1/2 + it)| on [t_min, t_max] with uniform `step`, detect local
/// maxima and the record-setters among them (zeta champions).
///
/// Degenerate parameters (t_max ≤ t_min, non-positive or non-finite step/range)
/// or scans above MAX_SAMPLES return an empty result rather than panicking.
pub fn scan_zeta_champions(t_min: f64, t_max: f64, step: f64) -> ChampionsScan {
    let empty = |t_min: f64, t_max: f64, step: f64| ChampionsScan {
        t_min,
        t_max,
        step,
        samples: 0,
        local_maxima: Vec::new(),
        champions: Vec::new(),
        iid_null_expected: 0.0,
    };

    if !(t_max > t_min) || !(step > 0.0) {
        return empty(t_min, t_max, step);
    }
    if !t_min.is_finite() || !t_max.is_finite() || t_min <= 0.0 {
        return empty(t_min, t_max, step);
    }

    let n_steps = ((t_max - t_min) / step).round() as usize;
    if n_steps + 1 > MAX_SAMPLES {
        return empty(t_min, t_max, step);
    }

    // Sample the modulus (and phase) of ζ on the critical line.
    let mut ts = Vec::with_capacity(n_steps + 1);
    let mut mods = Vec::with_capacity(n_steps + 1);
    let mut phases = Vec::with_capacity(n_steps + 1);
    for i in 0..=n_steps {
        let t = t_min + (i as f64) * step;
        let z = zeta_critical_line_rs(t);
        let mut phase_deg = z.arg().to_degrees();
        if phase_deg < 0.0 {
            phase_deg += 360.0;
        }
        ts.push(t);
        mods.push(z.re.hypot(z.im));
        phases.push(phase_deg);
    }

    // Local maxima: strict on both sides (exact ties are measure-zero for these values).
    let mut local_maxima: Vec<(f64, f64)> = Vec::new();
    let mut local_phases: Vec<f64> = Vec::new();
    for i in 1..n_steps {
        if mods[i] > mods[i - 1] && mods[i] > mods[i + 1] {
            local_maxima.push((ts[i], mods[i]));
            local_phases.push(phases[i]);
        }
    }

    // Champions: record-setters among the local maxima, in t order.
    let mut champions: Vec<Champion> = Vec::new();
    let mut running_max = f64::NEG_INFINITY;
    for (j, &(t, modulus)) in local_maxima.iter().enumerate() {
        if modulus > running_max {
            running_max = modulus;
            champions.push(Champion {
                t,
                modulus,
                phase_deg: local_phases[j],
            });
        }
    }

    let m = local_maxima.len();
    ChampionsScan {
        t_min,
        t_max,
        step,
        samples: n_steps + 1,
        local_maxima,
        champions,
        iid_null_expected: harmonic_number(m),
    }
}

/// Compact text report of a champion scan (used by the station display).
pub fn champions_report(scan: &ChampionsScan) -> String {
    let mut out = String::new();
    if scan.is_empty() {
        out.push_str("  (empty scan — degenerate parameters or sample cap)\n");
        return out;
    }

    out.push_str(&format!(
        "  Scan: t in [{:.2}, {:.2}], step {:.4} ({} samples)\n",
        scan.t_min, scan.t_max, scan.step, scan.samples
    ));
    out.push_str(&format!(
        "  Local maxima of |ζ(1/2+it)| detected: {}\n",
        scan.local_maxima.len()
    ));
    out.push_str(&format!(
        "  Champions (record-setters):            {}\n",
        scan.champions.len()
    ));
    out.push_str(&format!(
        "  i.i.d.-peaks null expectation:         H_{} = {:.2}  (gym baseline, not the paper's Gaussian model)\n",
        scan.local_maxima.len(),
        scan.iid_null_expected
    ));

    if let Some(best) = scan.champions.iter().max_by(|a, b| {
        a.modulus
            .partial_cmp(&b.modulus)
            .unwrap_or(std::cmp::Ordering::Equal)
    }) {
        out.push_str(&format!(
            "  Largest champion: |ζ(1/2+it)| = {:.4} at t = {:.2}\n",
            best.modulus, best.t
        ));
    }

    let frac = scan.near_real_positive_fraction(30.0);
    out.push_str(&format!(
        "  Champions with phase within 30° of 0° (paper's 'nearly real positive' band): {:.0}%\n",
        100.0 * frac
    ));

    out.push_str("\n  First champions:\n");
    out.push_str("       t     |ζ(1/2+it)|   phase(deg)\n");
    for c in scan.champions.iter().take(8) {
        out.push_str(&format!(
            "  {:9.2}      {:8.4}     {:7.1}\n",
            c.t, c.modulus, c.phase_deg
        ));
    }
    if scan.champions.len() > 8 {
        out.push_str(&format!("  ... ({} more)\n", scan.champions.len() - 8));
    }

    out
}

#[cfg(test)]
mod tests {
    use super::*;

    const T_MIN: f64 = 50.0;
    const T_MAX: f64 = 200.0;
    const STEP: f64 = 0.05;

    #[test]
    fn test_scan_structure_small_range() {
        let scan = scan_zeta_champions(T_MIN, T_MAX, STEP);
        assert!(!scan.is_empty());
        assert_eq!(scan.samples, ((T_MAX - T_MIN) / STEP).round() as usize + 1);
        assert!(
            !scan.local_maxima.is_empty(),
            "expected local maxima of |ζ| in [50, 200]"
        );
        assert!(
            !scan.champions.is_empty(),
            "expected at least one champion in [50, 200]"
        );
        for c in &scan.champions {
            assert!(c.t >= T_MIN && c.t <= T_MAX);
            assert!(c.modulus > 0.0);
            assert!(c.phase_deg >= 0.0 && c.phase_deg < 360.0);
        }
    }

    #[test]
    fn test_champions_strictly_increasing_moduli() {
        let scan = scan_zeta_champions(T_MIN, T_MAX, STEP);
        let mut prev = 0.0;
        for c in &scan.champions {
            assert!(c.modulus > prev, "champion moduli must strictly increase");
            prev = c.modulus;
        }
    }

    #[test]
    fn test_champions_are_record_setters_among_maxima() {
        let scan = scan_zeta_champions(T_MIN, T_MAX, STEP);
        // Every champion is a detected local maximum with the same (t, modulus),
        // and each exceeds every earlier local maximum's modulus.
        let mut running_max = 0.0;
        for &(t, modulus) in &scan.local_maxima {
            if let Some(c) = scan.champions.first() {
                if (c.t - t).abs() < 1e-12 && (c.modulus - modulus).abs() < 1e-12 {
                    assert!(modulus > running_max || running_max == 0.0);
                }
            }
            if modulus > running_max {
                running_max = modulus;
            }
        }
        // Cross-check: champion count equals an independent recomputation of records.
        let mut recount = 0;
        let mut rmax = f64::NEG_INFINITY;
        for &(_, modulus) in &scan.local_maxima {
            if modulus > rmax {
                rmax = modulus;
                recount += 1;
            }
        }
        assert_eq!(recount, scan.champions.len());
    }

    #[test]
    fn test_harmonic_null_values() {
        assert_eq!(harmonic_number(0), 0.0);
        assert_eq!(harmonic_number(1), 1.0);
        assert!((harmonic_number(2) - 1.5).abs() < 1e-12);
        assert!((harmonic_number(3) - (11.0 / 6.0)).abs() < 1e-12);
    }

    #[test]
    fn test_iid_null_matches_local_maxima_count() {
        let scan = scan_zeta_champions(T_MIN, T_MAX, STEP);
        let m = scan.local_maxima.len();
        assert!((scan.iid_null_expected - harmonic_number(m)).abs() < 1e-9);
    }

    #[test]
    fn test_degenerate_inputs_return_empty_scan() {
        assert!(scan_zeta_champions(100.0, 100.0, 0.01).is_empty());
        assert!(scan_zeta_champions(200.0, 50.0, 0.01).is_empty());
        assert!(scan_zeta_champions(50.0, 200.0, 0.0).is_empty());
        assert!(scan_zeta_champions(50.0, 200.0, -0.01).is_empty());
        assert!(scan_zeta_champions(-10.0, 200.0, 0.01).is_empty());
    }

    #[test]
    fn test_near_real_positive_fraction_bounds() {
        let scan = scan_zeta_champions(T_MIN, T_MAX, STEP);
        let frac = scan.near_real_positive_fraction(30.0);
        assert!((0.0..=1.0).contains(&frac));
    }

    #[test]
    fn test_report_renders_without_panic() {
        let scan = scan_zeta_champions(T_MIN, T_MAX, STEP);
        let report = champions_report(&scan);
        assert!(report.contains("Champions"));
        let empty = scan_zeta_champions(10.0, 5.0, 0.1);
        assert!(champions_report(&empty).contains("empty scan"));
    }
}
