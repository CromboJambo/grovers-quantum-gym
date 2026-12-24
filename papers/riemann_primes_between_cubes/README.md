# Primes Between Consecutive Cubes in Lean

## Bibliographic details

- **Title:** Primes Between Consecutive Cubes in Lean
- **Author:** Dian Chen (Alibaba Group; verified from PDF page 1)
- **Source:** https://arxiv.org/abs/2612.13952 (v1 submitted Mon, 8 Dec 2026).
  math.NT. GitHub artifact: https://github.com/okcd00/primes-between-cubes
  (not cloned/inspected in this pass). Short paper (~6 KB PDF).
- **Local files:** `paper.pdf` (original), `paper.txt` (`pdftotext -layout`
  extraction).

## Claim summary

A Lean 4 formalization of the assertion that between the cubes of any two
consecutive positive integers there is a prime: for every n ≥ 1, some prime
lies in (n³, (n+1)³).

- For n ≥ 511: an explicit bound of Schoenfeld for Chebyshev's function yields
  a prime in the interval.
- Below the threshold: the Lean kernel checks a finite family of Pratt
  certificates.
- The final declarations **do not assume the Riemann hypothesis** — but the
  imported Schoenfeld bound is derived from a pinned Lean formalization of that
  hypothesis (an indirect dependency chain, stated precisely here in both
  directions).
- A separate check with con-leche compares the exported proof against an
  independently built specification.

The paper's own positioning: "The contribution is the formalization and its
verification artifacts, rather than a new prime-gap theorem."

## Verification status

Abstract verified against arXiv on 2026-12-24; PDF vendored with extraction.
Full text not read in this pass (attachment sweep); the GitHub Lean artifact
was not cloned or built here — formalization claims are as stated by the paper.

## Scope caveats

- Existence of a prime in (n³, (n+1)³) for large n is classical territory
  (Schoenfeld-type explicit bounds give it unconditionally); the value here is
  machine-checked bookkeeping plus kernel-verified certificates below the
  asymptotic threshold — not a new theorem.
- Per gym policy, external formalizations do not change this station's version
  or `formalized` flag; the artifact is checkpointed as an attributed input.
- The RH dependency is indirect (via the pinned Schoenfeld formalization), and
  the final declarations are RH-free — do not overstate in either direction.

## Why it is attached here

Prime-existence-in-intervals results belong to this station's prime_gaps
module territory (Part 3 of the station display). It also joins the gym's
external-formalization narrative alongside the Alpöge RH/GRH development and
Eto's analysis (`papers/arithmetic_tensor_geometry/`): a small, verifiable
case study in what "formalized in Lean" means for a concrete number-theoretic
assertion.