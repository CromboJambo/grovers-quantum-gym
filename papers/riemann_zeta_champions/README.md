# Champions of the Riemann zeta function

## Bibliographic details

- **Title:** Champions of the Riemann zeta function
- **Authors:** J. Brian Conrey, David Farmer, Ghaith Hiary, Sam Looi, Andrew
  Pearce-Crump, Michael Rubinstein, Anthony Stahura, Paul Stahura
  (author list verified from PDF page 1; the Discord scanner's summary omitted
  the two Stahuas)
- **Source:** https://arxiv.org/abs/2612.39589 (v1 submitted Wed, 23 Dec 2026;
  submitter Ghaith Hiary). 37 pages, 9 figures, 1 table. MSC 11M06, 11Y35.
- **Local files:** `paper.pdf` (original), `paper.txt` (`pdftotext -layout`
  extraction).

## Claim summary

A *zeta champion* is a local maximum t > 0 of |ζ(1/2 + it)| at which the value
exceeds every earlier value. Assuming the Riemann Hypothesis, the paper computes
the complete list of zeta champions with t < 2^59 ≈ 5.76·10^17: there are 237
of them, the largest being |ζ(1/2 + it)| = 1423.4498… at t ≈ 3.78·10^17.

Numerical findings:

- Champions are **more numerous, and much smaller**, than a model of independent
  Gaussian peaks predicts.
- The Farmer–Gonek–Hughes conjecture describes their size far better, although
  the champions stay below its main term.
- ζ(1/2 + it) is **nearly real and positive** at the champions.
- The average of ζ(1/2 + it) around the champions resembles ζ(1/2 + it) around
  t = 0, apart from a large central peak.
- The list confirms Kotnik's earlier "increasingly large extrema" for t ≤ 10^9;
  between 10^9 and 10^13 it contains 55 of his 62 values, shows the other seven
  are not champions, and adds eight new champions.

## Method (why the list is RH-conditional)

Three tools: (1) an explicit inequality (Theorem A.1) bounding log |ζ(1/2 + it)|
under RH in terms of a sum over prime powers — sharpening Simonič's explicit
version of a Soundararajan proposition; (2) an elementary lemma (B.1) bounding a
function on an interval by endpoint values plus a second-derivative bound;
(3) the Riemann–Siegel formula with Gabcke's explicit remainder. Tools 1–2
discard almost every interval without computing Z; Turing's method certifies no
missed zeros in surviving intervals. The completeness argument is RH-conditional
because, on RH, |Z| has a unique local maximum between consecutive distinct
positive zeros (Lemma B.10) — that uniqueness is what lets them isolate each
champion. Digits are certified with interval arithmetic.

## Verification status

- **RH-conditional numerical computation — not a proof of RH.** The champion
  list holds under the assumption that all non-trivial zeros lie on the critical
  line.
- The gym does **not** independently recompute the paper's list (their range,
  t < 2^59, is far beyond this station's reach). What the gym reproduces is the
  *methodology* at accessible heights: `src/riemann/zeta_champions.rs` scans
  |ζ(1/2 + it)| with the station's existing Riemann–Siegel machinery, detects
  record-setting local maxima, and compares champion counts against a simple
  i.i.d.-peaks null (expected champions = harmonic number H_m of the detected
  maximum count). That null is the gym's own baseline — **not** the paper's
  Gaussian-peaks model or the FGH conjecture.
- `pdftotext` extraction degrades math symbols in the usual way (½ renders as
  " 12 ", 2^59 as "259"). Load-bearing quotes were checked against the PDF text
  layer and the arXiv abstract; see the corruption caveat in the skill's
  external-artifacts reference.

## Scope caveats (what this does NOT imply)

- Nothing here is evidence for or against RH. The paper assumes RH throughout
  its completeness argument.
- Gym-scale scans (t of order 10^2–10^3) make no completeness claim and cannot
  reproduce the paper's statistics; champion density and sizes grow with t in
  ways a small-t scan cannot capture.
- The observation "ζ nearly real and positive at champions" is recorded by the
  gym experiment (phase of ζ at each detected champion) but only *checked* at
  small t — whether it holds there is an empirical question the docs report,
  not a claim imported from the paper.

## Provenance

No AI-generation indication in the source; standard arXiv submission by the
author team. Discovered via the fleet math scanner (Discord #hermes,
2026-12-24) and verified against the arXiv abstract and PDF on 2026-12-24.