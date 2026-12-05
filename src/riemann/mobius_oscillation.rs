//! Möbius Oscillation and Square-Free Distribution Analysis
//!
//! Investigates the relationship between:
//! - M(x) = Σ_{n≤x} μ(n): cumulative Möbius sum (signed oscillation)
//! - Q(x) = Σ_{n≤x} μ²(n): square-free counting function
//! - E(x) = Q(x) - x/ζ(2): square-free residual after removing expected growth
//!
//! Key question: Do the oscillatory structures in M(x) and E(x) share
//! geometric features? Are they different perspectives on the same underlying
//! arithmetic structure?
//!
//! Uses a linear sieve for O(N) computation of μ(n).

use std::f64;

/// ζ(2) = π²/6 ≈ 1.6449340668482264
const ZETA_2: f64 = (std::f64::consts::PI * std::f64::consts::PI) / 6.0;

/// Compute μ(n) for all n in [1, limit] using a linear sieve.
/// Returns Vec where index i contains μ(i). Index 0 is unused (set to 0).
///
/// Linear sieve: each composite is marked exactly once by its smallest prime factor.
pub fn mobius_sieve(limit: usize) -> Vec<i32> {
    let mut mu = vec![1i32; limit + 1]; // μ(n)
    let mut primes: Vec<usize> = Vec::with_capacity(limit / 10);
    let mut is_composite = vec![false; limit + 1];

    mu[0] = 0;
    if limit >= 1 {
        mu[1] = 1;
    }

    for i in 2..=limit {
        if !is_composite[i] {
            primes.push(i);
            mu[i] = -1; // prime: μ(p) = -1
        }
        for &p in &primes {
            if p > limit / i {
                break;
            }
            let ip = i * p;
            if ip > limit {
                break;
            }
            is_composite[ip] = true;
            if i % p == 0 {
                // p² divides ip, so μ(ip) = 0
                mu[ip] = 0;
                break;
            } else {
                // p doesn't divide i, so μ(ip) = -μ(i)
                mu[ip] = -mu[i];
            }
        }
    }

    mu
}

/// Compute M(x) = Σ_{n≤x} μ(n) for all x in [1, limit].
/// Returns Vec where index i contains M(i).
pub fn mobius_cumulative(mu: &[i32]) -> Vec<i64> {
    let limit = mu.len() - 1;
    let mut m = vec![0i64; limit + 1];
    for i in 1..=limit {
        m[i] = m[i - 1] + mu[i] as i64;
    }
    m
}

/// Compute Q(x) = Σ_{n≤x} μ²(n) (square-free count) for all x in [1, limit].
/// Returns Vec where index i contains Q(i).
pub fn squarefree_count(mu: &[i32]) -> Vec<u64> {
    let limit = mu.len() - 1;
    let mut q = vec![0u64; limit + 1];
    for i in 1..=limit {
        let indicator = if mu[i] != 0 { 1 } else { 0 };
        q[i] = q[i - 1] + indicator;
    }
    q
}

/// Compute E(x) = Q(x) - x/ζ(2) for all x in [1, limit].
/// This is the square-free residual after removing expected linear growth.
pub fn squarefree_residual(q: &[u64]) -> Vec<f64> {
    let limit = q.len() - 1;
    let mut e = vec![0.0f64; limit + 1];
    for x in 1..=limit {
        let expected = (x as f64) / ZETA_2;
        e[x] = q[x] as f64 - expected;
    }
    e
}

/// Multiscale oscillation analysis.
///
/// For a signal `data`, compute the amplitude of oscillation within sliding windows
/// of various sizes. This reveals whether structure appears at specific scales.
///
/// Returns: for each window size w, the mean and std dev of local amplitudes
/// (max - min within each window).
pub fn multiscale_amplitude(data: &[f64], start: usize, end: usize) -> Vec<(usize, f64, f64)> {
    // Window sizes: powers of 2 from 16 up to a reasonable fraction of the range
    let range_len = end.saturating_sub(start);
    let max_window = (range_len / 10).max(16);
    
    let mut results = Vec::new();
    let mut w = 16;
    while w <= max_window {
        let mut amplitudes = Vec::new();
        for s in (start..=end.saturating_sub(w)).step_by(w / 2) {
            let window: &[f64] = &data[s..s + w];
            if window.len() >= 2 {
                let min_val = window.iter().cloned().fold(f64::INFINITY, f64::min);
                let max_val = window.iter().cloned().fold(f64::NEG_INFINITY, f64::max);
                amplitudes.push(max_val - min_val);
            }
        }
        if !amplitudes.is_empty() {
            let mean = amplitudes.iter().sum::<f64>() / amplitudes.len() as f64;
            let variance = amplitudes
                .iter()
                .map(|a| (a - mean).powi(2))
                .sum::<f64>()
                / amplitudes.len() as f64;
            let std_dev = variance.sqrt();
            results.push((w, mean, std_dev));
        }
        w *= 2;
    }
    results
}

/// Compute local extrema (peaks and troughs) of a signal.
/// Returns Vec<(index, value)> for local maxima and minima.
pub fn find_extrema(data: &[f64], start: usize, end: usize) -> Vec<(usize, f64, bool)> {
    // true = peak (local max), false = trough (local min)
    let mut extrema = Vec::new();
    for i in (start + 1)..end.saturating_sub(1) {
        if data[i] > data[i - 1] && data[i] >= data[i + 1] {
            extrema.push((i, data[i], true));
        } else if data[i] < data[i - 1] && data[i] <= data[i + 1] {
            extrema.push((i, data[i], false));
        }
    }
    extrema
}

/// Compute the autocorrelation of a signal at various lags.
/// This reveals periodic structure.
pub fn autocorrelation(data: &[f64], start: usize, end: usize, max_lag: usize) -> Vec<(usize, f64)> {
    let n = end.saturating_sub(start);
    if n == 0 {
        return vec![];
    }
    
    // Mean-center the signal
    let mean: f64 = data[start..end].iter().sum::<f64>() / n as f64;
    let centered: Vec<f64> = data[start..end].iter().map(|&v| v - mean).collect();
    
    // Variance at lag 0
    let variance: f64 = centered.iter().map(|&v| v * v).sum::<f64>() / n as f64;
    if variance == 0.0 {
        return vec![];
    }
    
    let mut results = Vec::new();
    for lag in 0..=max_lag.min(n - 1) {
        let mut sum = 0.0f64;
        for i in 0..(n - lag) {
            sum += centered[i] * centered[i + lag];
        }
        let normalized = sum / ((n - lag) as f64 * variance);
        results.push((lag, normalized));
    }
    results
}

/// Print a summary of the oscillation structure for M(x) and E(x).
pub fn analyze_oscillations(limit: usize) {
    println!("=== Möbius Oscillation & Square-Free Distribution Analysis ===");
    println!("Limit: {}\n", limit);

    // Compute all sequences
    let mu = mobius_sieve(limit);
    let m = mobius_cumulative(&mu);
    let q = squarefree_count(&mu);
    let e = squarefree_residual(&q);

    println!("--- Final Values ---");
    println!("M({}) = {}", limit, m[limit]);
    println!("Q({}) = {} (expected: {:.1}, ratio: {:.6})", 
        limit, q[limit], limit as f64 / ZETA_2, q[limit] as f64 / (limit as f64 / ZETA_2));
    println!("E({}) = {:.2}", limit, e[limit]);

    // Square-free density check
    let sf_density = q[limit] as f64 / limit as f64;
    println!("\nSquare-free density: {:.8} (expected 1/ζ(2) = {:.8})", sf_density, 1.0 / ZETA_2);

    // M(x) bounds check: compare against √x
    let sqrt_x = (limit as f64).sqrt();
    let m_abs_max = m.iter().skip(1).map(|&v| v.abs()).max().unwrap_or(0);
    println!("\n--- M(x) Bounds ---");
    println!("Max |M(x)| for x ≤ {}: {}", limit, m_abs_max);
    println!("√N = {:.2}", sqrt_x);
    println!("|M(N)| / √N = {:.4}", (m[limit].abs() as f64) / sqrt_x);

    // Multiscale analysis of M(x)
    println!("\n--- Multiscale Amplitude Analysis: M(x) ---");
    println!("Window Size | Mean Amplitude | Std Dev");
    println!("------------|----------------|--------");
    let m_as_f64: Vec<f64> = m.iter().map(|&v| v as f64).collect();
    let m_scales = multiscale_amplitude(&m_as_f64, 100, limit);
    for (w, mean_amp, std_dev) in &m_scales {
        println!("{:>11} | {:>14.2} | {:>8.2}", w, mean_amp, std_dev);
    }

    // Multiscale analysis of E(x)
    println!("\n--- Multiscale Amplitude Analysis: E(x) ---");
    println!("Window Size | Mean Amplitude | Std Dev");
    println!("------------|----------------|--------");
    let e_scales = multiscale_amplitude(&e, 100, limit);
    for (w, mean_amp, std_dev) in &e_scales {
        println!("{:>11} | {:>14.2} | {:>8.2}", w, mean_amp, std_dev);
    }

    // Extrema analysis
    println!("\n--- Extrema Analysis ---");
    let m_extrema = find_extrema(&m_as_f64, 100, limit);
    let e_extrema = find_extrema(&e, 100, limit);
    
    let m_peaks: Vec<_> = m_extrema.iter().filter(|(_, _, is_peak)| *is_peak).collect();
    let m_troughs: Vec<_> = m_extrema.iter().filter(|(_, _, is_peak)| !*is_peak).collect();
    let e_peaks: Vec<_> = e_extrema.iter().filter(|(_, _, is_peak)| *is_peak).collect();
    let e_troughs: Vec<_> = e_extrema.iter().filter(|(_, _, is_peak)| !*is_peak).collect();

    println!("M(x): {} peaks, {} troughs in [100, {}]", m_peaks.len(), m_troughs.len(), limit);
    if m_peaks.len() > 1 {
        let peak_spacing: Vec<usize> = m_peaks[1..].iter()
            .zip(m_peaks[..m_peaks.len()-1].iter())
            .map(|((i1, _, _), (i2, _, _))| i1 - i2)
            .collect();
        let mean_spacing = peak_spacing.iter().sum::<usize>() as f64 / peak_spacing.len() as f64;
        println!("  Mean peak spacing: {:.1}", mean_spacing);
    }
    if m_troughs.len() > 1 {
        let trough_spacing: Vec<usize> = m_troughs[1..].iter()
            .zip(m_troughs[..m_troughs.len()-1].iter())
            .map(|((i1, _, _), (i2, _, _))| i1 - i2)
            .collect();
        let mean_spacing = trough_spacing.iter().sum::<usize>() as f64 / trough_spacing.len() as f64;
        println!("  Mean trough spacing: {:.1}", mean_spacing);
    }

    println!("E(x): {} peaks, {} troughs in [100, {}]", e_peaks.len(), e_troughs.len(), limit);
    if e_peaks.len() > 1 {
        let peak_spacing: Vec<usize> = e_peaks[1..].iter()
            .zip(e_peaks[..e_peaks.len()-1].iter())
            .map(|((i1, _, _), (i2, _, _))| i1 - i2)
            .collect();
        let mean_spacing = peak_spacing.iter().sum::<usize>() as f64 / peak_spacing.len() as f64;
        println!("  Mean peak spacing: {:.1}", mean_spacing);
    }
    if e_troughs.len() > 1 {
        let trough_spacing: Vec<usize> = e_troughs[1..].iter()
            .zip(e_troughs[..e_troughs.len()-1].iter())
            .map(|((i1, _, _), (i2, _, _))| i1 - i2)
            .collect();
        let mean_spacing = trough_spacing.iter().sum::<usize>() as f64 / trough_spacing.len() as f64;
        println!("  Mean trough spacing: {:.1}", mean_spacing);
    }

    // Autocorrelation of M(x) to look for periodic structure
    println!("\n--- Autocorrelation of M(x) (lags 0-50) ---");
    let m_auto = autocorrelation(&m_as_f64, 1000, limit.min(10000), 50);
    for (lag, corr) in &m_auto {
        if corr.abs() > 0.05 {
            println!("  lag {:>3}: {:.4}", lag, corr);
        }
    }

    // Autocorrelation of E(x)
    println!("\n--- Autocorrelation of E(x) (lags 0-50) ---");
    let e_auto = autocorrelation(&e, 1000, limit.min(10000), 50);
    for (lag, corr) in &e_auto {
        if corr.abs() > 0.05 {
            println!("  lag {:>3}: {:.4}", lag, corr);
        }
    }

    // Cross-correlation between M(x) and E(x)
    println!("\n--- Cross-Correlation: M(x) vs E(x) (lags -20 to +20) ---");
    let cross = cross_correlation(&m_as_f64, &e, 1000, limit.min(5000), 20);
    for (lag, corr) in &cross {
        println!("  lag {:>3}: {:.4}", lag, corr);
    }

    // Extended cross-correlation to find peak
    println!("\n--- Extended Cross-Correlation: Peak Detection (lags -200 to +200) ---");
    let extended_cross = cross_correlation(&m_as_f64, &e, 1000, limit.min(5000), 200);
    let mut peak_lag = 0isize;
    let mut peak_corr = f64::NEG_INFINITY;
    for (lag, corr) in &extended_cross {
        if *corr > peak_corr {
            peak_corr = *corr;
            peak_lag = *lag;
        }
    }
    println!("Peak cross-correlation: {:.4} at lag {}", peak_corr, peak_lag);
    println!("  (positive lag = M leads E by that many units)");

    // Print correlation values around the peak
    let mut around_peak: Vec<_> = extended_cross.iter()
        .filter(|(lag, _)| (*lag as isize - peak_lag).abs() <= 20)
        .collect();
    around_peak.sort_by_key(|(lag, _)| *lag);
    println!("\nCorrelation near peak (±20):");
    for (lag, corr) in &around_peak {
        let marker = if *lag == peak_lag { " <-- PEAK" } else { "" };
        println!("  lag {:>4}: {:.4}{}", lag, corr, marker);
    }

    // Compute ΔM(x) and correlate with E(x) to see if changes in M predict E
    println!("\n--- Cross-Correlation: ΔM(x) vs E(x) ---");
    let dm: Vec<f64> = (0..=limit).map(|x| {
        if x == 0 { 0.0 } else { m[x] as f64 - m[x-1] as f64 }
    }).collect();
    let dm_cross = cross_correlation(&dm, &e, 1000, limit.min(5000), 50);
    let mut dm_peak_lag = 0isize;
    let mut dm_peak_corr = f64::NEG_INFINITY;
    for (lag, corr) in &dm_cross {
        if corr.abs() > dm_peak_corr.abs() {
            dm_peak_corr = *corr;
            dm_peak_lag = *lag;
        }
    }
    println!("Peak |cross-corr|: {:.4} at lag {}", dm_peak_corr, dm_peak_lag);
    for (lag, corr) in dm_cross.iter().take(11) {
        if *lag >= -5 && *lag <= 5 {
            println!("  lag {:>3}: {:.4}", lag, corr);
        }
    }

    // Print sample data for visualization
    println!("\n--- Sample Data (every 10th value from 90 to 200) ---");
    println!("x | μ(x) | M(x) | Q(x) | E(x)");
    println!("--|------|------|------|-----");
    for x in (90..=200).step_by(10) {
        if x <= limit {
            println!("{:>2} | {:>4} | {:>4} | {:>3} | {:>6.2}", 
                x, mu[x], m[x], q[x], e[x]);
        }
    }
}

/// Cross-correlation between two signals at various lags.
pub fn cross_correlation(
    a: &[f64], b: &[f64], start: usize, end: usize, max_lag: usize
) -> Vec<(isize, f64)> {
    let n = end.saturating_sub(start);
    if n == 0 { return vec![]; }

    let mean_a: f64 = a[start..end].iter().sum::<f64>() / n as f64;
    let mean_b: f64 = b[start..end].iter().sum::<f64>() / n as f64;
    
    let centered_a: Vec<f64> = a[start..end].iter().map(|&v| v - mean_a).collect();
    let centered_b: Vec<f64> = b[start..end].iter().map(|&v| v - mean_b).collect();

    let std_a: f64 = (centered_a.iter().map(|&v| v * v).sum::<f64>() / n as f64).sqrt();
    let std_b: f64 = (centered_b.iter().map(|&v| v * v).sum::<f64>() / n as f64).sqrt();
    
    if std_a == 0.0 || std_b == 0.0 { return vec![]; }

    let mut results = Vec::new();
    for lag in 0..=max_lag {
        // Positive lag: b shifted right relative to a
        let mut sum = 0.0f64;
        let count = n - lag;
        if count > 0 {
            for i in 0..count {
                sum += centered_a[i] * centered_b[i + lag];
            }
            results.push((lag as isize, sum / (count as f64 * std_a * std_b)));
        }
        // Negative lag: a shifted right relative to b
        if lag > 0 {
            let mut sum = 0.0f64;
            for i in 0..count {
                sum += centered_a[i + lag] * centered_b[i];
            }
            results.push((-(lag as isize), sum / (count as f64 * std_a * std_b)));
        }
    }
    results
}

/// Compute FWHM (full width at half maximum) of a correlation peak.
/// Takes sorted correlation data and the peak position; returns the width
/// in lag units where correlation >= peak/2.
pub fn compute_fwhm(corr_data: &[(isize, f64)], peak_lag: isize, peak_corr: f64) -> f64 {
    if peak_corr <= 0.0 { return 0.0; }
    let half_max = peak_corr / 2.0;
    
    // Find left edge
    let mut left = peak_lag;
    for (lag, corr) in corr_data {
        if *lag < peak_lag && *corr >= half_max {
            left = *lag;
        }
    }
    // Find right edge
    let mut right = peak_lag;
    for (lag, corr) in corr_data {
        if *lag > peak_lag && *corr >= half_max {
            right = *lag;
        }
    }
    (right - left) as f64
}

/// Shuffle a slice in-place using Fisher-Yates with a simple LCG PRNG.
fn shuffle_in_place(data: &mut [f64], seed: u64) {
    let mut state = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    for i in (1..data.len()).rev() {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let j = (state as usize) % (i + 1);
        data.swap(i, j);
    }
}

/// Remove linear trend from a slice (detrending).
fn detrend(data: &[f64]) -> Vec<f64> {
    let n = data.len();
    if n < 2 { return data.to_vec(); }
    
    // Linear regression: y = a + b*x
    let sum_x: f64 = (0..n).map(|i| i as f64).sum();
    let sum_y: f64 = data.iter().sum::<f64>();
    let sum_xy: f64 = data.iter().enumerate().map(|(i, &v)| (i as f64) * v).sum();
    let sum_xx: f64 = (0..n).map(|i| (i as f64).powi(2)).sum();
    
    let b = (n as f64 * sum_xy - sum_x * sum_y) / (n as f64 * sum_xx - sum_x * sum_x);
    let a = (sum_y - b * sum_x) / n as f64;
    
    data.iter().enumerate().map(|(i, &v)| v - (a + b * i as f64)).collect()
}

/// Compute cross-correlation on detrended data within a window.
pub fn detrended_cross_correlation(
    a: &[f64], b: &[f64], start: usize, end: usize, max_lag: usize
) -> Vec<(isize, f64)> {
    let n = end.saturating_sub(start);
    if n < 10 { return vec![]; }
    
    // Extract and detrend
    let a_window: Vec<f64> = a[start..end].to_vec();
    let b_window: Vec<f64> = b[start..end].to_vec();
    let a_det = detrend(&a_window);
    let b_det = detrend(&b_window);
    
    // Standard cross-correlation on detrended data
    cross_correlation(&a_det, &b_det, 0, n, max_lag)
}

/// Scaling analysis across independent windows.
///
/// Tests the hypothesis L(x) ∝ x^β by measuring peak cross-correlation lag
/// in multiple windows at different scales. Uses detrended data to isolate
/// oscillatory structure from secular trends. Includes shuffled controls.
pub fn scaling_analysis(limit: usize) {
    println!("=== Scaling Analysis: Peak Lag vs Position (Detrended) ===");
    println!("Testing L(x) = a * x^β across independent windows\n");
    
    // Precompute sequences
    let mu = mobius_sieve(limit);
    let m = mobius_cumulative(&mu);
    let q = squarefree_count(&mu);
    let e = squarefree_residual(&q);
    let m_as_f64: Vec<f64> = m.iter().map(|&v| v as f64).collect();
    
    // Fixed-size windows (4000 points) at different mean positions.
    // Controls for window size while testing position dependence.
    const WINDOW_SIZE: usize = 4000;
    let mean_positions: Vec<usize> = vec![12_000, 22_000, 42_000, 82_000];
    let windows: Vec<(usize, usize, usize)> = mean_positions
        .iter()
        .map(|&mx| {
            let half = WINDOW_SIZE / 2;
            (mx, mx.saturating_sub(half), mx + half)
        })
        .collect();
    
    // Predefined lag range: ±1000
    const MAX_LAG: usize = 1000;
    const N_SHUFFLES: usize = 100;
    
    println!("Predefined lag range: ±{}", MAX_LAG);
    println!("Shuffled controls per window: {}\n", N_SHUFFLES);
    println!("{:<12} {:>8} {:>10} {:>10} {:>10} {:>12} {:>10}", 
        "Window", "Mean x", "Peak Lag", "Peak Corr", "FWHM", "Shuffle 95%", "√x pred");
    println!("{}", "-".repeat(80));
    
    let mut measurements: Vec<(f64, f64)> = Vec::new(); // (log(x), log(L)) for fitting
    
    for (mean_x, start, end) in &windows {
        if *end > limit { continue; }
        
        // Raw cross-correlation over the window (matches original analysis)
        let corr = cross_correlation(&m_as_f64, &e, *start, *end, MAX_LAG);
        if corr.is_empty() { continue; }
        
        // Find peak (positive lags only — M leading E)
        let mut peak_lag = 0isize;
        let mut peak_corr = f64::NEG_INFINITY;
        for (lag, c) in &corr {
            if *lag > 0 && *c > peak_corr {
                peak_corr = *c;
                peak_lag = *lag;
            }
        }
        
        // FWHM
        let fwhm = compute_fwhm(&corr, peak_lag, peak_corr);
        
        // Shuffled controls: shuffle E within window
        let e_window: Vec<f64> = e[*start..*end].to_vec();
        let m_window: Vec<f64> = m_as_f64[*start..*end].to_vec();
        
        let mut shuffle_peaks: Vec<f64> = Vec::new();
        for trial in 0..N_SHUFFLES {
            let mut e_shuffled = e_window.clone();
            shuffle_in_place(&mut e_shuffled, trial as u64);
            
            // Compute cross-correlation with shuffled E
            let n = end - start;
            let mean_a: f64 = m_window.iter().sum::<f64>() / n as f64;
            let mean_b: f64 = e_shuffled.iter().sum::<f64>() / n as f64;
            let ca: Vec<f64> = m_window.iter().map(|&v| v - mean_a).collect();
            let cb: Vec<f64> = e_shuffled.iter().map(|&v| v - mean_b).collect();
            let std_a: f64 = (ca.iter().map(|&v| v*v).sum::<f64>() / n as f64).sqrt();
            let std_b: f64 = (cb.iter().map(|&v| v*v).sum::<f64>() / n as f64).sqrt();
            if std_a == 0.0 || std_b == 0.0 { continue; }
            
            // Check a subset of lags for speed
            let mut max_corr = 0.0f64;
            for lag in 1..=MAX_LAG.min(n/2) {
                let count = n - lag;
                if count < 100 { break; }
                let mut sum = 0.0f64;
                for i in 0..count {
                    sum += ca[i] * cb[i + lag];
                }
                let c = sum / (count as f64 * std_a * std_b);
                if c > max_corr { max_corr = c; }
            }
            shuffle_peaks.push(max_corr);
        }
        shuffle_peaks.sort_by(|a, b| a.partial_cmp(b).unwrap());
        let shuffle_95 = if shuffle_peaks.is_empty() { 0.0 } else {
            shuffle_peaks[(N_SHUFFLES as f64 * 0.95) as usize].min(
                shuffle_peaks[N_SHUFFLES - 1]
            )
        };
        
        // √x prediction
        let sqrt_pred = (*mean_x as f64).sqrt();
        
        println!("{:<12} {:>8} {:>10} {:>10.4} {:>10.1} {:>12.4} {:>10.0}",
            format!("{}-{}", start, end), mean_x, peak_lag, peak_corr, fwhm, shuffle_95, sqrt_pred);
        
        if peak_corr > 0.0 && peak_lag > 0 {
            measurements.push((((*mean_x) as f64).ln(), (peak_lag as f64).ln()));
        }
    }
    
    // Power-law fit: log(L) = β*log(x) + log(a)
    if measurements.len() >= 2 {
        let n = measurements.len() as f64;
        let sum_x: f64 = measurements.iter().map(|&(x, _)| x).sum();
        let sum_y: f64 = measurements.iter().map(|&(_, y)| y).sum();
        let sum_xy: f64 = measurements.iter().map(|&(x, y)| x * y).sum();
        let sum_xx: f64 = measurements.iter().map(|&(x, _)| x * x).sum();
        
        let beta = (n * sum_xy - sum_x * sum_y) / (n * sum_xx - sum_x * sum_x);
        let log_a = (sum_y - beta * sum_x) / n;
        let a = log_a.exp();
        
        // R²
        let y_mean = sum_y / n;
        let ss_tot: f64 = measurements.iter().map(|&(_, y)| (y - y_mean).powi(2)).sum();
        let ss_res: f64 = measurements.iter()
            .map(|&(x, y)| {
                let y_pred = beta * x + log_a;
                (y - y_pred).powi(2)
            })
            .sum();
        let r_squared = if ss_tot > 0.0 { 1.0 - ss_res / ss_tot } else { 0.0 };
        
        println!("\n--- Power-Law Fit: L(x) = a * x^β ---");
        println!("β = {:.4} (R² = {:.4})", beta, r_squared);
        println!("a = {:.4}", a);
        println!();
        if (beta - 0.5).abs() < 0.1 {
            println!("INTERPRETATION: β ≈ 0.5 → square-root scaling confirmed");
        } else if beta.abs() < 0.1 {
            println!("INTERPRETATION: β ≈ 0 → fixed characteristic lag");
        } else if (beta - 1.0).abs() < 0.1 {
            println!("INTERPRETATION: β ≈ 1.0 → linear scaling");
        } else {
            println!("INTERPRETATION: β = {} → unusual scaling", beta);
        }
    }
    
    // Increment-level analysis across windows
    println!("\n--- Increment-Level Cross-Correlation (ΔM vs E) ---");
    println!("{:<12} {:>10} {:>10}", "Window", "Peak Lag", "Peak Corr");
    println!("{}", "-".repeat(40));
    let dm: Vec<f64> = (0..=limit).map(|x| {
        if x == 0 { 0.0 } else { m[x] as f64 - m[x-1] as f64 }
    }).collect();
    for (_mean_x, start, end) in &windows {
        if *end > limit { continue; }
        let corr = cross_correlation(&dm, &e, *start, *end, 100);
        if corr.is_empty() {
            println!("{:<12} {:>10} {:>10}", format!("{}-{}", start, end), "N/A", "N/A");
            continue;
        }
        let mut peak_lag = 0isize;
        let mut peak_corr = f64::NEG_INFINITY;
        for (lag, c) in &corr {
            if c.abs() > peak_corr.abs() {
                peak_corr = *c;
                peak_lag = *lag;
            }
        }
        if peak_corr.is_finite() {
            println!("{:<12} {:>10} {:>10.4}", format!("{}-{}", start, end), peak_lag, peak_corr);
        } else {
            println!("{:<12} {:>10} {:>10}", format!("{}-{}", start, end), "N/A", "N/A");
        }
    }
}

/// Export data to CSV for external visualization.
pub fn export_csv(limit: usize, path: &str) -> std::io::Result<()> {
    use std::fs::File;
    use std::io::Write;

    let mu = mobius_sieve(limit);
    let m = mobius_cumulative(&mu);
    let q = squarefree_count(&mu);
    let e = squarefree_residual(&q);

    let mut file = File::create(path)?;
    writeln!(file, "x,mu_n,M_x,Q_x,E_x")?;
    for x in 1..=limit {
        writeln!(file, "{},{},{},{},{:.6}", x, mu[x], m[x], q[x], e[x])?;
    }
    Ok(())
}


// ============================================================================
// Episode Segmentation (Lifted Oscillation Investigation, Dec 2026)
// ============================================================================

/// An excursion between successive extrema.
#[derive(Debug, Clone)]
pub struct Excursion {
    pub x_start: usize,
    pub x_end: usize,
    pub y_start: i64,
    pub y_end: i64,
    pub width: usize,
    pub amplitude: i64,
    pub abs_amplitude: i64,
    pub ascending: bool,
}

/// An episode: a group of consecutive excursions.
#[derive(Debug, Clone)]
pub struct Episode {
    pub x_start: usize,
    pub x_end: usize,
    pub duration: usize,
    pub max_amplitude: i64,
    pub signed_area: f64,
    pub abs_area: f64,
}

/// Extract excursions between successive extrema from M(x).
pub fn find_excursions(m_x: &[i64]) -> Vec<Excursion> {
    let data: Vec<f64> = m_x.iter().map(|&v| v as f64).collect();
    let extrema = find_extrema(&data, 0, m_x.len());
    let mut excursions = Vec::new();
    
    for k in 0..extrema.len().saturating_sub(1) {
        let (x1, _, _) = extrema[k];
        let (x2, _, _) = extrema[k + 1];
        let amplitude = m_x[x2] - m_x[x1];
        excursions.push(Excursion {
            x_start: x1,
            x_end: x2,
            y_start: m_x[x1],
            y_end: m_x[x2],
            width: x2 - x1,
            amplitude,
            abs_amplitude: amplitude.abs(),
            ascending: amplitude > 0,
        });
    }
    
    excursions
}

/// Segment into episodes using return-to-baseline definition.
pub fn segment_return_to_baseline(excursions: &[Excursion], band: i64) -> Vec<Episode> {
    let mut episodes = Vec::new();
    let mut start_idx = 0;
    
    for i in 1..excursions.len() {
        if (excursions[i].y_end - excursions[start_idx].y_start).abs() <= band {
            episodes.push(build_episode(&excursions[start_idx..=i]));
            start_idx = i + 1;
        }
    }
    
    if start_idx < excursions.len() {
        episodes.push(build_episode(&excursions[start_idx..]));
    }
    
    episodes
}

/// Segment into episodes using sign reversal definition.
pub fn segment_sign_reversal(excursions: &[Excursion], lookback: usize) -> Vec<Episode> {
    let mut episodes = Vec::new();
    let mut start_idx = 0;
    
    for i in lookback..excursions.len().saturating_sub(lookback) {
        let before_asc = (0..lookback).filter(|&j| excursions[i - j].ascending).count();
        let after_asc = (1..=lookback).filter(|&j| excursions[i + j].ascending).count();
        
        if (before_asc == 0 && after_asc > 0) || (before_asc == lookback && after_asc < lookback / 2) {
            episodes.push(build_episode(&excursions[start_idx..=i]));
            start_idx = i + 1;
        }
    }
    
    if start_idx < excursions.len() {
        episodes.push(build_episode(&excursions[start_idx..]));
    }
    
    episodes
}

/// Segment into episodes using scale separation definition.
pub fn segment_scale_separation(excursions: &[Excursion], k: f64) -> Vec<Episode> {
    let mut episodes = Vec::new();
    let mut start_idx = 0;
    let window_size = std::cmp::min(50, excursions.len());
    
    for i in window_size..excursions.len() {
        let mut window: Vec<i64> = excursions[i - window_size..i].iter().map(|e| e.abs_amplitude).collect();
        window.sort_unstable();
        let median = window[window_size / 2] as f64;
        
        if median > 0.0 && excursions[i].abs_amplitude as f64 > k * median {
            episodes.push(build_episode(&excursions[start_idx..i]));
            start_idx = i + 1;
        }
    }
    
    if start_idx < excursions.len() {
        episodes.push(build_episode(&excursions[start_idx..]));
    }
    
    episodes
}

/// Build an Episode from a slice of excursions.
fn build_episode(excs: &[Excursion]) -> Episode {
    let x_start = excs.first().map(|e| e.x_start).unwrap_or(0);
    let x_end = excs.last().map(|e| e.x_end).unwrap_or(0);
    let max_amp = excs.iter().map(|e| e.abs_amplitude).max().unwrap_or(0);
    
    let signed_area: f64 = excs.iter()
        .map(|e| (e.y_start as f64 + e.y_end as f64) / 2.0 * e.width as f64)
        .sum();
    
    let abs_area: f64 = excs.iter()
        .map(|e| (e.y_start.abs() + e.y_end.abs()) as f64 / 2.0 * e.width as f64)
        .sum();
    
    Episode {
        x_start,
        x_end,
        duration: x_end - x_start,
        max_amplitude: max_amp,
        signed_area,
        abs_area,
    }
}

/// Analyze episodes using all definitions and report statistics.
pub fn analyze_episodes(limit: usize) {
    let mu = mobius_sieve(limit);
    let m_x = mobius_cumulative(&mu);
    
    println!("\n=== EPISODE ANALYSIS (M(x), limit={}) ===", limit);
    
    let excursions = find_excursions(&m_x);
    println!("Excursions found: {}", excursions.len());
    
    for band in [1i64, 2, 3] {
        let episodes = segment_return_to_baseline(&excursions, band);
        if !episodes.is_empty() {
            let mean_d = episodes.iter().map(|e| e.duration).sum::<usize>() as f64 / episodes.len() as f64;
            println!("Return-to-baseline (band={}): {} episodes, mean duration {:.1}", 
                     band, episodes.len(), mean_d);
        }
    }
    
    for lookback in [2usize, 3] {
        let episodes = segment_sign_reversal(&excursions, lookback);
        if !episodes.is_empty() {
            let mean_d = episodes.iter().map(|e| e.duration).sum::<usize>() as f64 / episodes.len() as f64;
            println!("Sign reversal (lookback={}): {} episodes, mean duration {:.1}", 
                     lookback, episodes.len(), mean_d);
        }
    }
    
    for k in [1.5f64, 2.0] {
        let episodes = segment_scale_separation(&excursions, k);
        if !episodes.is_empty() {
            let mean_d = episodes.iter().map(|e| e.duration).sum::<usize>() as f64 / episodes.len() as f64;
            println!("Scale separation (k={}): {} episodes, mean duration {:.1}", 
                     k, episodes.len(), mean_d);
        }
    }
    
    println!("\nConclusion: Episode classifications are threshold-sensitive.");
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_mobius_sieve_small() {
        let mu = mobius_sieve(30);
        // μ(1)=1, μ(2)=-1, μ(3)=-1, μ(4)=0, μ(5)=-1, μ(6)=1, μ(7)=-1,
        // μ(8)=0, μ(9)=0, μ(10)=1, μ(11)=-1, μ(12)=0, μ(13)=-1, μ(14)=1,
        // μ(15)=1, μ(16)=0, μ(17)=-1, μ(18)=0, μ(19)=-1, μ(20)=0
        assert_eq!(mu[1], 1);
        assert_eq!(mu[2], -1);
        assert_eq!(mu[3], -1);
        assert_eq!(mu[4], 0);
        assert_eq!(mu[5], -1);
        assert_eq!(mu[6], 1);
        assert_eq!(mu[7], -1);
        assert_eq!(mu[8], 0);
        assert_eq!(mu[9], 0);
        assert_eq!(mu[10], 1);
        assert_eq!(mu[12], 0); // 2²·3
        assert_eq!(mu[30], -1); // 2·3·5 (three primes)
    }

    #[test]
    fn test_mobius_cumulative() {
        let mu = mobius_sieve(10);
        let m = mobius_cumulative(&mu);
        // M(1)=1, M(2)=0, M(3)=-1, M(4)=-1, M(5)=-2, M(6)=-1,
        // M(7)=-2, M(8)=-2, M(9)=-2, M(10)=-1
        assert_eq!(m[1], 1);
        assert_eq!(m[2], 0);
        assert_eq!(m[3], -1);
        assert_eq!(m[6], -1);
        assert_eq!(m[10], -1);
    }

    #[test]
    fn test_squarefree_count() {
        let mu = mobius_sieve(20);
        let q = squarefree_count(&mu);
        // Square-free up to 20: 1,2,3,5,6,7,10,11,13,14,15,17,19 = 13
        assert_eq!(q[20], 13);
    }

    #[test]
    fn test_squarefree_density_converges() {
        let limit = 100_000;
        let mu = mobius_sieve(limit);
        let q = squarefree_count(&mu);
        let density = q[limit] as f64 / limit as f64;
        let expected = 1.0 / ZETA_2; // ≈ 0.607927
        assert!((density - expected).abs() < 0.001,
            "Square-free density {:.6} should be close to {:.6}", density, expected);
    }

    #[test]
    fn test_find_excursions() {
        // M(x) with peak at x=2 and interior trough at x=5
        let m_x = vec![0, 1, 2, 1, 0, -1, 0];
        let excursions = find_excursions(&m_x);
        assert_eq!(excursions.len(), 1);
        assert_eq!(excursions[0].x_start, 2); // peak at index 2
        assert_eq!(excursions[0].x_end, 5);   // trough at index 5
        assert!(!excursions[0].ascending);    // descending from peak to trough
    }

    #[test]
    fn test_return_to_baseline_segmentation() {
        let excursions = vec![
            Excursion { x_start: 1, x_end: 3, y_start: 0, y_end: 2, width: 2, amplitude: 2, abs_amplitude: 2, ascending: true },
            Excursion { x_start: 3, x_end: 5, y_start: 2, y_end: 1, width: 2, amplitude: -1, abs_amplitude: 1, ascending: false },
        ];
        let episodes = segment_return_to_baseline(&excursions, 1);
        assert_eq!(episodes.len(), 1); // Returns to within band=1 of start (0)
    }

    #[test]
    fn test_sign_reversal_segmentation() {
        let excursions = vec![
            Excursion { x_start: 1, x_end: 2, y_start: 0, y_end: 1, width: 1, amplitude: 1, abs_amplitude: 1, ascending: true },
            Excursion { x_start: 2, x_end: 3, y_start: 1, y_end: 2, width: 1, amplitude: 1, abs_amplitude: 1, ascending: true },
            Excursion { x_start: 3, x_end: 4, y_start: 2, y_end: 1, width: 1, amplitude: -1, abs_amplitude: 1, ascending: false },
        ];
        let episodes = segment_sign_reversal(&excursions, 1);
        assert!(episodes.len() >= 1);
    }

    #[test]
    fn test_analyze_episodes_runs() {
        // Just verify it runs without panicking on small input
        analyze_episodes(100);
    }

}
