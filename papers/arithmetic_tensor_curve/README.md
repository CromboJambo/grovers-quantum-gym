# The Arithmetic Tensor Curve (OpenAI Math Family 389) — Reading Guide Attachment

## Bibliographic details

- **Title:** The arithmetic tensor curve — A guide to Papers I–XXIX
- **Author:** OpenAI (institutional release; the guide carries no individual author list)
- **Source:** https://github.com/openai/math — family 389, released December 30, 2026
  (history.md entry; `preprints/The-arithmetic-tensor-curve-December-30-2026/`;
  CONTENTS.md#family-389).
- **Local files:** `guide.pdf` (original), `guide.tex` (self-contained LaTeX source,
  per the release), `paper-table.md` (the release's table of papers — its relative links
  resolve only against the upstream repo layout), `guide.txt` (`pdftotext -layout`
  extraction).
- **Not vendored:** the 37 paper PDFs themselves (hundreds of MB); fetch on demand from
  the paths recorded in `paper-table.md`.

## Claim summary (per history.md + guide overview)

The series claims to prove:

- the **Grand Riemann Hypothesis** and the **Generalized Ramanujan Conjecture** for unitary
  cuspidal representations of GL_n over number fields;
- a **global Langlands group** with reciprocity and functoriality for GL_n.

Listed applications: strong Artin conjecture, Hasse–Weil for smooth proper varieties,
Fontaine–Mazur in Hodge–Tate weights zero and one, Bloch–Kato on orders of vanishing.

Mechanism (guide overview): the "arithmetic tensor curve" C_F is a stack over a number
field F — not an algebraic curve in the usual sense — carrying a Deninger-style ℝ-action
(time flow): each prime v gives a closed orbit of period log q_v, archimedean places are
fixed points. Built via **asymptotic tensor geometry** from an admissible Euclidean tensor
price on rational tensors; compatible covers of C_Q with flows, arithmetic sections, and
degrees. The Hilbert–Pólya strategy is carried out for Hecke L-functions on a Hilbert space
whose inner product comes from a height pairing (Deninger's ½ + iD picture); the global
Langlands group is realized as the group Z_F of motions; each unitary cuspidal representation
of GL_n(A_F) attaches a flow-equivariant rank-n unitary local system on C_F. For abelian
varieties A/F: A(F) ⊗ C is realized as stationary harmonic one-forms on C_F with coefficients
in H₁(A); the polarization inner product recovers the Néron–Tate pairing (connects to family
387's full BSD, Dec 25).

**Priority N.B. (verbatim, history.md):** "Proofs of some of the results have also been
established elsewhere. We make no priority claim for those results. This series develops a
common geometric approach to them using the arithmetic tensor curve."

Paper map (guide sections): curve / local factors / zeros (I–VIII — VII is the GRH+GRC
capstone, VIII Langlands reciprocity/functoriality); global group and extensions (IX–X);
central zeros, heights, special values (XI–XVI — Bloch–Kato, Selmer heights, Abel–Jacobi);
summation, transfer, multiplicity (XIX–XXIV — XX: all cuspidal L-functions of bounded rank
in one quartic point count; XXIV: strict transfer reduced to two tests for split E₈);
local and integral theory (XXV–XXIX — XXV: integral packets in the p-adic local Langlands
correspondence, 1,473 pp.).

## Verification status

- The gym has **not** verified these proofs. The release entry carries **no Lean artifact
  mention** (unlike families 382/383, where A. Sutherland's rebuilds exist), and a grep of
  the guide for "Lean"/"formaliz" returns zero hits. The Dec-15 audit §8 "Alpöge RH+GRH"
  ftw3-pipeline item can be scoped against this series if desired.
- Connective tissue — machinery lineage, not just thematic rhyme: the Eto attachment
  (`papers/arithmetic_tensor_geometry/`, Dec 23) analyzes the tensor-geometry proof technique
  of the announced extended-RH proofs (sum law ≙ Strassen spectral structure; product
  inequality); this family's construction uses "asymptotic tensor geometry" with "an
  admissible Euclidean tensor price on rational tensors" — the same machinery family Eto
  analyzes, now applied to build a unifying geometric object. Whether family 389 cites those
  analyses was not checked.
- Second GRH track in the gym's engagement map: `src/riemann/rh_verification.rs` stress-tests
  Alpöge's Nov-20 Lean-formalized RH+GRH claim (17.4M lines, kernel + nanoda verified); this
  series is an independent Dec-30 OpenAI track claiming GRH for GL_n automorphic L-functions
  by different means (Deninger-style flow geometry). Release-window context: Dec 25 full BSD
  for abelian varieties (family 387) + synthetic arithmetic cohomology I–IV; Dec 19 BSD rank
  conjecture + Tate–Shafarevich finiteness (386); Dec 12 families 382–385.

## Scope caveats (what this does NOT imply)

- Deep arithmetic geometry / Langlands theory — the gym's exact-checkpoint station methodology
  has limited surface here. A deep-look pass (2027-01-01, paper.pdf fetched + extracted) examined
  both candidate hooks and found **no certifiable finite surface**:
  - **Paper XX** (92 pp.): Theorem 1.1 is an *existence* statement ("for each integer N ≥ 1 there
    is a smooth quartic hypersurface S over ℤ…"); the quartic is built inside the proof by
    Diophantine string-encoding (Lemma 2.2: integral polynomials Q_ℓ(m, y) whose positive integral
    solutions encode tagged strings with prescribed count asymptotics m^d + m^d·c_m + O(m^{d−A})),
    and no explicit small-N polynomial is given anywhere in the paper. The point count is over ℤ
    (not finite fields), and the theorem needs the full height zeta function's meromorphic
    continuation — poles at ½ + 1/(4j) ± i(y+1) encoding the L-function zeros, Re s = ½ a natural
    boundary. That is analysis, not decidable arithmetic; bounded point counts certify nothing
    about the zeros without it.
  - **Paper V**: weight–monodromy + Frobenius semisimplicity at every finite place from one
    coefficient prime — a universal p-adic Hodge theory theorem (sharp integrality bounds even for
    nonsplit extensions), no bounded computation.
  Family 389 therefore stays **attachment-only**; do not re-open a station decision without new
  material that changes this analysis.
- The priority N.B. means several results may have independent proofs elsewhere — cite the
  series as "a common geometric approach," not sole provenance.
- No station display wiring yet (attachment-only pass); `guide.txt` pdftotext extraction
  degrades display math in the usual way — load-bearing statements were checked against
  guide.pdf directly.

## Provenance

Discovered via owner pointer to openai/math history.md on 2027-01-01; verified against the
history.md family-389 entry, the release's guide README (paper table), and guide.pdf /
guide.txt (local extraction) same day. Paper XX deep-look same day (paper.pdf fetched +
extracted): resolved the attachment's open finitary-hook question in the negative — see Scope
caveats. Institutional release; no AI-generation indication observed in the guide source.
