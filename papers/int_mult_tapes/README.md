# Integer Multiplication on Tapes — OpenAI, Sept + Nov 2026

Two companion preprints from the OpenAI math release family, both about
deterministic integer multiplication on fixed-alphabet multitape Turing
machines. Downloaded from the `openai/math` GitHub repo (preprints/),
source LaTeX from `mathcommunity/oai-math-revised`.

## Papers

### 01 — Integer multiplication below n log n (Sept 23, 2026)

- PDF: `01-integer-multiplication-below-n-log-n.pdf`
- Text: `01-paper.txt` (pdftotext -layout)
- Source metadata: `01-README.md`

Theorem 1.1: a deterministic multitape TM computes the product of two
n-bit integers in O(n·(lg n)^(1−κ)) worst-case time, κ = 2^−182, with
constants C₁ = 20 and m = 10⁶. This refutes the Schönhage–Strassen
conjecture that n log n is optimal for exact multiplication machines on
fixed-alphabet tapes. The paper's own note: the constants are extremely
large — the result "intended to establish bit complexity upper bounds".

Practical reading (station Experiment 2): in f64, `1.0 − κ == 1.0`
exactly; the gain over plain n·lg n is one part in ~10^54 at n = 2^20
bits and never reaches double precision at any physically reachable size.

### 02 — The logarithmic exponent of integer multiplication on tapes (Nov 24, 2026)

- PDF: `02-logarithmic-exponent-integer-multiplication-on-tapes.pdf`
- Text: `02-paper.txt` (pdftotext -layout)
- Source metadata: `02-README.md`

Theorem 1.1: worst-case time n(1+log n)^(1/2+o(1)), visiting O(n) tape
cells. Theorem 1.2 (conditional): under variable-count Weak ETH for
3-SAT, every exact deterministic multitape multiplier requires at least
c·n√(log n) steps on some pair of n-bit operands — the log exponent ½ is
conditionally optimal. Open problem (verbatim from intro.tex): "Whether
O(n√log n) time is attainable remains open."

## Verification note

pdftotext corrupts the radical in 'O(n√log n)' — paper 02's text layer
reads 'O(n log n)' in the introduction, which superficially contradicts
Theorem 1.1. All verbatim quotes used by the `tape_multiplication`
station were checked against the LaTeX source:

    https://raw.githubusercontent.com/mathcommunity/oai-math-revised/main/build/intro.tex

The gap between Theorem 1.1's exponent and the open problem is the
o(1)/ε slack, not a different bound.

## Relation to Harvey–van der Hoeven

HvdH (Annals of Math 2021) achieves O(n log n) on the unit-cost RAM —
a different model. These papers work on fixed-alphabet tapes where every
cell touch is charged. Cross-model rows in the station compare asymptotic
shape only, never machine speed.

## Upstream Lean

The openai/math repo ships a Lean development for these results
(lean/docs/109.md). Not vendored here; the station's Rust experiments
are the executable checkpoint (repo pattern: Lean proves correctness,
Rust checkpoints test while proofs are incomplete).