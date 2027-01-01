# The Integers We Thought We Knew: Arithmetic Tensor Geometry through the Proofs of Alpöge and OpenAI

## Bibliographic details

- **Title:** The Integers We Thought We Knew: Arithmetic Tensor Geometry
  through the Proofs of Alpöge and OpenAI
- **Author:** Tokuhiro Eto (verified from PDF page 1)
- **Source:** https://arxiv.org/abs/2612.39031 (v1 submitted Wed, 23 Dec 2026).
  MSC 15A69, 11J68, 11M26, 68Q17, 81P40, 52A22, 03B35.
- **Local files:** `paper.pdf` (original), `paper.txt` (`pdftotext -layout`
  extraction).

## Claim summary

A meta-analysis of the recently announced proofs of the extended Riemann
hypothesis by Alpöge and collaborators and by OpenAI, which "measure placed
tensors by geometric functionals and need one arithmetic estimate for one such
functional." Main content (per the abstract):

- Without the sum law, the geometric axioms imply the mean-width law and
  determine every functional's value on a family of square tensors including
  the four-qubit cluster state; **the sum law is equivalent to Strassen's
  spectral structure**.
- A Crofton-type functional satisfies all axioms but the sum law and violates
  the arithmetic estimate for two primes; whether the full axioms imply the
  estimate is open.
- Alpöge's preorder coincides with OpenAI's on integral tensors; his functionals
  and OpenAI's local functionals at finite places are instances of one
  definition. The upper-bound form of OpenAI's product inequality implies
  Alpöge's estimate for restrictions to rational tensors (this does not prove
  such a functional exists).
- A positive answer to an open comparison problem for spectral points on nine
  points would give Alpöge's input from any functional satisfying his axioms.
- In OpenAI's proofs of this hypothesis, the abc conjecture, the Riemann
  hypothesis for elliptic curves, the Birch and Swinnerton-Dyer rank equality,
  and Beal's conjecture, arithmetic tensor geometry supplies a product
  inequality between local and global functionals applied to tensor powers with
  errors uniform in their size; the arithmetic constructions differ. It occurs
  in four forms, which the known implications do not arrange in one order of
  strength.
- Results on the axioms, the preorders, and the square are formalized in Lean,
  partly relative to Alpöge's development; **the comparison across the proofs is
  an analysis of the sources, not a formalization**.

## Verification status

- This paper **analyzes** recently announced proofs (Alpöge et al.'s extended
  RH proof and the OpenAI math program). The gym has **not** verified those
  underlying proofs; this attachment carries no verification of them either.
- Attached as connective tissue: the gym's `abc_conjecture`, `schanuel`, and
  `matmul_exponent` stations cover individual OpenAI Math Family results, and
  `tensor_rank_geometry` covers the Strassen/tensor-decomposition side; this
  paper is the published analysis tying those threads to the announced ERH
  proofs discussed in the riemann station's post-RH-proof anchor section.
  Family 389 (Dec 30, *The arithmetic tensor curve*, attached at
  `papers/arithmetic_tensor_curve/`) makes the machinery lineage explicit: its
  construction uses asymptotic tensor geometry with an admissible Euclidean
  tensor price on rational tensors — the same functional-theoretic input this
  paper analyzes — to build a unifying object claiming GRH + generalized
  Ramanujan for GL_n. Whether it cites these analyses was not checked.
- `pdftotext` extraction degrades math symbols in the usual way; load-bearing
  statements were checked against the arXiv abstract.

## Scope caveats (what this does NOT imply)

- Not a new theorem about ζ or about any single conjecture — it is structural
  analysis of proof programs.
- The Lean formalization covers the axioms/preorders/square results only
  (partly relative to Alpöge's development); do not cite it as formalizing the
  cross-proof comparison.
- "OpenAI's proofs" here refers to the announced program discussed in the
  gym's existing stations; see those stations' attribution notes for their own
  verification status (multi-kernel re-verification exists for Schanuel via
  A. Sutherland, not in-repo).

## Provenance

No AI-generation indication in the source; standard arXiv submission. Discovered
via the fleet math scanner (Discord #hermes, 2026-12-24) and verified against
the arXiv abstract and PDF on 2026-12-24.