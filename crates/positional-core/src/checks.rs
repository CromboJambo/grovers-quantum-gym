//! Zero-argument cross-check harnesses for Aeneas's concrete interpreter.
//!
//! `-test-units` evaluates every transparent zero-argument function and fails
//! if it does not return normally — so a check that panics on mismatch is a
//! valid concrete-semantics cross-check of the extracted code against the Rust
//! original. Interpreter constraints observed 2026-12-19 (both hit before any
//! check could run; the six primitives' own translations are unaffected):
//! 1. No macros — `assert_eq!`'s Vec `PartialEq` expansion hits an
//!    `Unimplemented` builtin in `eval_statement`.
//! 2. Array-literal references at non-builtin call sites (`delta_encode(&[...])`)
//!    hit an internal error in `eval_non_builtin_function_call_concrete`
//!    (array→slice coercion). Workaround if upstream fixes land: build inputs
//!    with `Vec::new`/`push` (both appear in the translated bodies) instead of
//!    array literals.

use crate::{
    anchor_reconstruct, anchor_trace, delta_decode, delta_encode, relational_signature,
    signature_is_reconstructible,
};

pub fn check_delta_roundtrip() {
    let values = [1usize, 4, 9, 16, 25];
    let encoded = delta_encode(&values);
    let decoded = delta_decode(&encoded);
    if decoded.len() != values.len() {
        panic!();
    }
    for i in 0..values.len() {
        if decoded[i] != values[i] {
            panic!();
        }
    }
}

pub fn check_anchor_roundtrip() {
    let values = [2usize, 3, 5, 7, 11, 13, 17, 19, 23, 29];
    let (anchors, offsets) = anchor_trace(&values, 3);
    let reconstructed = anchor_reconstruct(&anchors, &offsets);
    if reconstructed.len() != values.len() {
        panic!();
    }
    for i in 0..values.len() {
        if reconstructed[i] != values[i] {
            panic!();
        }
    }
}

pub fn check_signature_reconstructible() {
    let primes = [2usize, 3, 5, 7, 11, 13];
    let sig = relational_signature(&primes);
    let reconstructed = signature_is_reconstructible(&sig, 2);
    if reconstructed.len() != primes.len() {
        panic!();
    }
    for i in 0..primes.len() {
        if reconstructed[i] != primes[i] {
            panic!();
        }
    }
}