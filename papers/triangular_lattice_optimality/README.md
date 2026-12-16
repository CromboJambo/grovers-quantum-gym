# Triangular-Lattice Optimality Cluster — vendored reference material

Vendored Dec 2026 from [openai/math](https://github.com/openai/math) (repo state as of the 2026-12-15 push).
Station planned in `docs/station-plans/lattice-energy-cluster.md` — no station code yet.

Covers family 090: universal energy minimality of the triangular lattice, the Cohn–Elkies sharpness conjecture
for planar circle packing, and the Sandier–Serfaty / Brauchart–Hardin–Saff resolutions via Coulomb and Riesz
renormalized energies. Strong gym fit: the proofs are certificate-shaped (finite Fourier-minorant objects,
rigorous interval arithmetic), and the material consolidates the already-vendored but not-yet-stationized
`kitaoka_universal_quadratic_forms/` and `theta_lift_dirichlet_grh/` references (the triangular lattice is the
A₂ root lattice; its Gram matrix is a quadratic form).

## Papers

| # | File | Title (upstream date) | Main result | Lean (090) |
|---|------|-----------------------|-------------|------------|
| 01 | `01-universal-optimality-triangular-lattice.pdf` | Universal optimality of the triangular lattice (Sep 23, 2026) | Among locally finite planar configurations of centered density one, the triangular lattice minimizes the lower limit of centered-ball energy averages for **every** nonnegative completely monotone function of squared distance (infinite energies included); also triangular minimality for planar logarithmic and Riesz renormalized energies (0 < s < 2) and the corresponding jellium minima. Method: sharp Gaussian Fourier bounds, positive mixtures, heat-kernel comparison | ✅ scope doc lists papers 02+04 as companions |
| 02 | `02-sharp-fourier-certificate-planar-circle-packing.pdf` | A sharp Fourier certificate for planar circle packing (Sep 23, 2026) | Resolves the Cohn–Elkies sharpness conjecture: the two-point Fourier method attains the optimal density π/(2√3). Explicit radial Schwartz f on ℝ² with f̂(0)=1, f(0)=2/√3, f̂ real and nonnegative everywhere, f(x) ≤ 0 whenever ‖x‖ ≥ 1; rigorous interval arithmetic; recovers Cohn–Elkies uniqueness of the triangular packing | ✅ certificate conditions are in the formalization scope |
| 03 | `03-triangular-minimality-planar-coulomb-energy.pdf` | Triangular minimality for planar Coulomb renormalized energy (Sep 23, 2026) | Proves the Sandier–Serfaty conjecture: the covolume-one triangular lattice minimizes planar Coulomb renormalized energy over all admissible curl-free fields with unit uniform background; via Bétermin–Sandier asymptotics also proves the Brauchart–Hardin–Saff conjecture for the linear term of optimal ordered-pair logarithmic energy on S². Method: direct Voronoi-cell comparison with rigorous interval arithmetic | — (not in 090 scope excerpt) |
| 04 | `04-atomic-certificate-triangular-lattice-optimality.pdf` | An atomic certificate for triangular-lattice universal optimality (Sep 26, 2026) | Sharp Gaussian Fourier minorants constructed via an **atomic interpolation certificate**; density-one triangular lattice minimizes lower energy per particle for every nonnegative completely monotone function of squared distance, infinite energies included | ✅ "for the stated parameter range, the formalization includes the explicit atomic interpolation construction" |

Each PDF has a `.txt` sibling (`pdftotext -layout`) for search. Papers 02–04 ship upstream `verification/`
directories with Python programs (e.g. `interpolation-check.py`, `scalar-analytic.py`) — not vendored; fetch on
demand during station build. Upstream directories also carry per-manuscript citation/build READMEs and LaTeX
`build/` sources.

## Verification status (external Lean formalization)

**090** (`lean/docs/090.md`) scope, verbatim key clauses:

- Proves the density-one triangular lattice minimizes lower energy per particle among all locally finite planar
  configurations of centered-disk density one, for every nonnegative completely monotone function of squared
  distance; infinite energies allowed in the comparison.
- Constructs sharp radial Schwartz minorants for every Gaussian potential: each lies below the Gaussian, has
  nonnegative real Fourier transform, agrees with the Gaussian at nonzero triangular-lattice points, and vanishes
  on nonzero dual-lattice points after Fourier transformation; "for the stated parameter range, the formalization
  includes the explicit atomic interpolation construction."
- Cohn–Elkies: constructs a radial Schwartz f on ℝ² with f̂(0)=1, f(0)=2/√3, f̂ real and nonnegative everywhere,
  and f(x) ≤ 0 whenever ‖x‖ ≥ 1 — "the sharp Fourier certificate conditions yielding density π/(2√3)." The
  separate uniqueness statement for periodic equality cases is **outside** the selected theorem.

Comparator statements under upstream `lean/ComparatorChallenges/` (named in the doc's table); proofs under
`lean/OAI/`.

## Scope caveats

1. AI-generated raw research data (see provenance); the repo README warns "some unformalized results may
   contain errors."
2. The Lean scope covers papers 01–02–04 material; paper 03 (Coulomb/Sandier–Serfaty) is not listed as a
   formalization companion in the 090 scope excerpt — its claims rest on the paper alone until checked.
3. "For the stated parameter range" (atomic construction) — the exact range must be read from the full scope doc
   and paper 04 before any checkpoint mirrors it.
4. `.txt` extractions can mangle math symbols; verify verbatim quotes against `build/` sources (house rule).
5. Claim summaries derive from the CONTENTS.md family index, `lean/docs/090.md`, and paper abstracts in the
   extracted texts (paper 03's abstract was truncated in the index; taken from its PDF text directly).

## Provenance & attribution

**These results were generated by an unnamed internal OpenAI model.** Per the upstream repo README: each result
consumed roughly three hours of ChatGPT Pro thinking compute across a pool of ~4000 posed problems in algebra,
geometry, and number theory; the collection is presented as "raw research data rather than polished academic
papers"; about 42% of top-level results have Lean formalizations. Every manuscript's upstream citation README
lists `**Author:** OpenAI` (bibtex `@misc{openai2026…, author = {OpenAI}, publisher = {GitHub}}`). Upstream
defers credit and priority to the mathematics community.

Upstream source paths (`preprints/`, stable directory identifiers):

- `Universal-optimality-of-the-triangular-lattice-September-23-2026/paper.pdf`
- `A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf` (+ `verification/`)
- `Triangular-minimality-for-planar-Coulomb-renormalized-energy-September-23-2026/paper.pdf` (+ `verification/`)
- `An-atomic-certificate-for-triangular-lattice-universal-optimality-September-26-2026/paper.pdf` (+ `verification/`)