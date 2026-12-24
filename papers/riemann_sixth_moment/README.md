# Coupling nearby heights in the sixth moment of the Riemann zeta function

## Bibliographic details

- **Title:** Coupling nearby heights in the sixth moment of the Riemann zeta function
- **Author:** Qihang Wang (verified from PDF page 1)
- **Source:** https://arxiv.org/abs/2612.15262 (v1 submitted Wed, 9 Dec 2026).
  14 pages. MSC 11M06 (primary), 11M50, 90C22. Ancillary files include rational
  certificates, verification scripts, and code for the numerical search.
- **Local files:** `paper.pdf` (original), `paper.txt` (`pdftotext -layout`
  extraction).

## Claim summary

Conrey and Ghosh conjectured that the sixth moment of ζ on the critical line,
divided by a₃·T·(log T)⁹/9! (a₃ the arithmetic factor), tends to **42**. The
paper proves **unconditionally** that the lower limit exceeds **41.7623**,
improving the previous bound of 41.6609.

Method: couple the values of Hardy's function at ten heights separated by
multiples of 1/log T. On fixed dyadic scales below heights realizing the lower
limit, these shifts change the normalized smoothly weighted sixth moments by
o(1). A polynomial identity expresses the sum of the ten sixth powers as a sum
of squares of mixed cubics; projecting those cubics onto a common space of
Dirichlet polynomials recovers nearly 30% of the gap between the one-height
bound on the same test region and the conjectured constant 42. For that region
the paper also proves an upper bound of 41.9342 for the projection obtained
from any finite set of heights.

## Verification status

Abstract verified against arXiv on 2026-12-24; PDF vendored with extraction.
Full text not read in this pass (attachment sweep) — claim summary is
abstract-level plus the arXiv abstract's method description.

## Scope caveats

- **Unconditional** — no RH assumption anywhere; that is the point of the
  result (a lower bound on the liminf of the moment, not the conjectured limit).
- 41.7623 < 42: the Conrey–Ghosh conjecture remains open. This improves the
  constant in the unconditional lower bound, not the structure of the conjecture.
- The ~30% gap recovery and the 41.9342 upper bound are stated for a specific
  test region / projection construction — do not read them as global results.

## Why it is attached here

Extremal statistics of ζ on the critical line, alongside the zeta champions
experiment (`papers/riemann_zeta_champions/`, `src/riemann/zeta_champions.rs`):
champions measure record values of |ζ|; this paper measures the sixth-moment
extremal behavior that those records feed. The station's GUE section covers
zero-spacing statistics — a third, distinct Gaussian story.