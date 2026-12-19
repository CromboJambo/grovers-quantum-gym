//! Pure-integer positional-tracing primitives — the Charon/Aeneas extraction target.
//!
//! Carved from `src/positional_tracing.rs` (Dec 2026) so that Lean proofs can be
//! about the compiled Rust itself rather than a hand-written model of it. The
//! station module re-exports these functions, so there is a single source of
//! truth and no drift between the two surfaces.
//!
//! Subset rules for extraction (con-ron report + Charon/Aeneas constraints):
//! no closures, no `?`, no `std::collections`, no unsafe, no f64, no iterator
//! pipelines — plain indexed loops and slice patterns only. The f64 cost-model
//! layer (`positional_compress` selection costs) deliberately stays behind in
//! the station module: it does not contaminate roundtrip correctness (costs
//! only choose which representation wins), but it would drag Real arithmetic
//! into every extracted proof. Bits/ratio claims are deferred for that reason.
//!
//! Semantics are byte-identical to the pre-carve originals, including edge-case
//! behavior (e.g. `anchor_trace` with zero anchors on non-empty input indexes
//! `anchors[0]` and panics — preserved, not fixed; behavior changes belong in
//! their own commit with tests).

// --- Delta Encoding (Displacement from Previous) -----------------------------

/// Represent a sorted sequence as [first_value, d2, d3, ..., dn] where di = vi - v(i-1).
/// This is the simplest form of positional tracing: each element is stored as
/// its displacement from the previous one.
pub fn delta_encode(values: &[usize]) -> Vec<i64> {
    if values.is_empty() {
        return vec![];
    }
    let mut encoded = Vec::with_capacity(values.len());
    encoded.push(values[0] as i64);
    for i in 1..values.len() {
        encoded.push((values[i] as i64) - (values[i - 1] as i64));
    }
    encoded
}

/// Reconstruct the original sequence from delta encoding.
pub fn delta_decode(encoded: &[i64]) -> Vec<usize> {
    if encoded.is_empty() {
        return vec![];
    }
    let mut decoded = Vec::with_capacity(encoded.len());
    let mut current = encoded[0];
    decoded.push(current as usize);
    for &delta in &encoded[1..] {
        current += delta;
        decoded.push(current as usize);
    }
    decoded
}

// --- Anchor-Based Tracing ----------------------------------------------------

/// Pick reference anchors from a sorted sequence and represent all elements
/// as offsets from their nearest anchor. This is positional tracing with
/// multiple reference points — like LZ77's sliding window but for spatial data.
///
/// Returns (anchors, offset_map) where offset_map maps each original index
/// to its nearest anchor index and the signed offset.
pub fn anchor_trace(values: &[usize], num_anchors: usize) -> (Vec<usize>, Vec<(usize, i64)>) {
    if values.is_empty() {
        return (vec![], vec![]);
    }

    let n = values.len();
    let actual_anchors = num_anchors.min(n);
    let mut anchors = Vec::with_capacity(actual_anchors);

    // Pick evenly spaced anchors
    for i in 0..actual_anchors {
        let idx = (i * n) / actual_anchors;
        anchors.push(values[idx]);
    }

    // For each value, find nearest anchor and compute signed offset.
    // Index loops only (extraction subset): no `.iter().enumerate()`.
    let mut offsets = Vec::with_capacity(n);
    for idx in 0..values.len() {
        let v = values[idx];
        let mut best_anchor_idx = 0;
        let mut best_dist = i64::MAX;
        for i in 0..anchors.len() {
            let dist = (v as i64 - anchors[i] as i64).abs();
            if dist < best_dist {
                best_dist = dist;
                best_anchor_idx = i;
            }
        }
        offsets.push((best_anchor_idx, v as i64 - anchors[best_anchor_idx] as i64));
    }

    (anchors, offsets)
}

/// Reconstruct values from anchor trace.
pub fn anchor_reconstruct(anchors: &[usize], offsets: &[(usize, i64)]) -> Vec<usize> {
    // Explicit loop (extraction subset): the original `.map().map().collect()`
    // pipeline is semantically identical to this.
    let mut result = Vec::with_capacity(offsets.len());
    for &(anchor_idx, offset) in offsets {
        result.push((anchors[anchor_idx] as i64 + offset) as usize);
    }
    result
}

// --- Relational Compression --------------------------------------------------

/// For a set of values with known structure (like primes), compute the
/// "relational signature": the multiset of pairwise displacements between
/// consecutive elements. This is the pure structural representation —
/// it discards absolute position entirely and keeps only relationships.
pub fn relational_signature(values: &[usize]) -> Vec<i64> {
    if values.len() < 2 {
        return vec![];
    }
    let mut sig = Vec::with_capacity(values.len() - 1);
    for i in 1..values.len() {
        sig.push((values[i] as i64) - (values[i - 1] as i64));
    }
    sig
}

/// Check if a relational signature can uniquely reconstruct the original set
/// given a starting point. Returns true if reconstruction is unambiguous.
pub fn signature_is_reconstructible(signature: &[i64], start: usize) -> Vec<usize> {
    let mut result = vec![start];
    let mut current = start as i64;
    for &delta in signature {
        current += delta;
        if current < 0 {
            return vec![]; // Invalid reconstruction
        }
        result.push(current as usize);
    }
    result
}

pub mod checks;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn delta_roundtrip_basic() {
        let values = vec![1, 4, 9, 16, 25];
        assert_eq!(delta_decode(&delta_encode(&values)), values);
    }

    #[test]
    fn delta_empty_and_single() {
        assert!(delta_encode(&[]).is_empty());
        assert!(delta_decode(&[]).is_empty());
        assert_eq!(delta_encode(&[42]), vec![42]);
        assert_eq!(delta_decode(&[42]), vec![42]);
    }

    #[test]
    fn anchor_roundtrip_bounded() {
        // Values within i64 range so the signed-offset arithmetic is exact.
        let values = vec![2, 3, 5, 7, 11, 13, 17, 19, 23, 29];
        for k in [1, 3, 10] {
            let (anchors, offsets) = anchor_trace(&values, k);
            assert_eq!(anchor_reconstruct(&anchors, &offsets), values);
        }
    }

    #[test]
    fn anchor_reconstruct_basic() {
        let anchors = vec![10];
        let offsets = vec![(0, 5), (0, -3)];
        assert_eq!(anchor_reconstruct(&anchors, &offsets), vec![15, 7]);
    }

    #[test]
    fn signature_reconstructible_primes() {
        // Hardcoded primes — the crate has no dependencies, so no sieve here.
        let primes = vec![2, 3, 5, 7, 11, 13];
        let sig = relational_signature(&primes);
        assert_eq!(sig, vec![1, 2, 2, 4, 2]);
        assert_eq!(signature_is_reconstructible(&sig, 2), primes);
    }

    #[test]
    fn signature_negative_returns_empty() {
        assert!(signature_is_reconstructible(&[-1], 0).is_empty());
    }
}