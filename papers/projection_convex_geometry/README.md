# Projection & Convex Geometry Cluster — vendored reference material

Vendored Dec 2026 from [openai/math](https://github.com/openai/math) (repo state as of the 2026-12-15 push).
Station planned in `docs/station-plans/projection-convex-cluster.md` — no station code yet.

Covers three result families forming the projection/convex-geometry thread of the gym arc
(local metric estimation → distance geometry → projection/Gram algebra):

- **Family 087** — Mahler volume-product conjectures (symmetric + general), equality cases, symplectic width of polar products
- **Family 088** — Petty projection-volume conjecture (n ≥ 4) + counterexample to Brannen's simplex-maximization conjecture
- **Family 095** — hyperbolicity cones: nonspectrahedral counterexample, Projected-Lax and generalized-Lax disproofs, exact SDP lift with auxiliary variables

## Papers

| # | File | Title (upstream date) | Family | Main result |
|---|------|-----------------------|--------|-------------|
| 01 | `01-symmetric-mahler-conjecture-equality-cases.pdf` | The symmetric Mahler conjecture and its equality cases (Sep 22, 2026) | 087 | For origin-symmetric convex bodies K ⊂ ℝⁿ: \|K\|·\|K°\| ≥ 4ⁿ/n!; equality exactly for invertible linear images of Hanner polytopes |
| 02 | `02-mahler-conjecture-general-convex-bodies.pdf` | The Mahler Conjecture for General Convex Bodies (Sep 22, 2026) | 087 | \|K\|·\|(K−s(K))°\| ≥ (n+1)ⁿ⁺¹/(n!)² for every convex body with Santaló point s(K); equality exactly for simplices |
| 03 | `03-symplectic-balls-symmetric-polar-products.pdf` | Symplectic Balls in Symmetric Polar Products (Sep 22, 2026) | 087 | Every symmetric polar product K×K° in dimension 2n has Gromov width 4; symplectic embeddings preserve volume, yielding a new proof of the symmetric Mahler conjecture |
| 04 | `04-petty-projection-volume-conjecture-ngeq4.pdf` | Petty's projection-volume conjecture in dimensions at least four (Sep 24, 2026) | 088 | Ellipsoids uniquely minimize projection-body volume at fixed body volume: \|ΠK\|/\|K\|ⁿ⁻¹ ≥ κₙ₋₁ⁿκₙ²⁻ⁿ, equality exactly for ellipsoids (n ≥ 4) |
| 05 | `05-product-counterexample-simplex-maximum.pdf` | A product counterexample to the simplex maximum for projection-body volume (Sep 24, 2026) | 088 | Δ₁₀×Δ₁₀ exceeds Δ₂₀ in normalized projection-body volume — disproves Brannen's conjecture that simplices maximize it |
| 06 | `06-nonspectrahedral-hyperbolicity-cone.pdf` | A nonspectrahedral hyperbolicity cone (Sep 24, 2026) | 095 | Explicit homogeneous polynomial (degree 16 in 23 variables per the paper abstract; the Lean scope doc says degree 20 — see caveat 1), hyperbolic, whose closed cone admits no finite LMI representation at any size |
| 07 | `07-hyperbolicity-cones-without-semidefinite-lifts.pdf` | Hyperbolicity cones without semidefinite lifts (Oct 5, 2026) | 095 | Disproves the Projected Lax conjecture: some hyperbolicity cones are not spectrahedral shadows — no exact finite affine SDP lift regardless of auxiliary variables or real coefficients |
| 08 | `08-exact-semidefinite-lift-nonspectrahedral-cone.pdf` | An exact semidefinite lift of a nonspectrahedral hyperbolicity cone (Oct 5, 2026) | 095 | A size-100 symmetric pencil with 307 auxiliary variables represents the entire closed lifted cone of paper 06's polynomial: no representation in original coordinates, but one exists with auxiliary variables |
| 09 | `09-reasoning-trace-mahler-conjectures.pdf` | Reasoning trace: symmetric + general Mahler conjectures (undated) | 087 | Abridged summary of the model's reasoning for papers 01–02 (upstream `reasoning_traces/`) |

Each PDF has a `.txt` sibling (`pdftotext -layout`) for search. Upstream directories also carry per-manuscript
citation/build READMEs and LaTeX `build/` sources; paper 02 ships an upstream `verification/` directory with
Python programs (`interpolation-check.py`, `scalar-analytic.py`, …) — not vendored, fetch on demand during station build.

## Verification status (external Lean formalization)

- **087** (`lean/docs/087.md`): the formalization establishes the symmetric Mahler inequality for every n ≥ 1
  and characterizes equality exactly by invertible linear images of Hanner bodies "built from intervals using
  Cartesian products and convex-hull joins." Explicitly **not included**: the nonsymmetric Mahler conjecture
  and the functional inequalities. Whether the symplectic-width statement (paper 03) is formalized is not
  stated in the scope excerpt — verify against the full doc during station build.
- **088** (`lean/docs/088.md`): establishes \|ΠK\|/\|K\|ⁿ⁻¹ ≥ κₙ₋₁ⁿκₙ²⁻ⁿ for every convex body K ⊂ ℝⁿ and
  every n ≥ 4; both papers (04, 05) are listed as formalization companions.
- **095** (`lean/docs/095.md`): the formalized counterexample is "an explicit homogeneous polynomial of degree
  20 in 23 real variables" — hyperbolic, but its closed cone cannot be represented as the PSD region of any
  finite real symmetric linear matrix pencil at any positive size. The scope excerpt covers paper 06 only;
  papers 07–08 (Projected-Lax disproof, exact lift) are not listed as formalization companions.

Comparator statements live under upstream `lean/ComparatorChallenges/` (per-family doc tables name the exact
files); full proofs under `lean/OAI/`, organized by area (`Geometry/`, `Optimization/`, …).

## Scope caveats

1. **Degree discrepancy — flagged, unresolved.** Paper 06's abstract says degree **16** in 23 variables;
   `lean/docs/095.md` says degree **20**. Possible revision between the September and October releases, or
   differing objects. Resolve against upstream `build/` LaTeX sources before quoting either number anywhere.
2. AI-generated raw research data (see provenance below); the repo README warns "some unformalized results
   may contain errors."
3. `.txt` extractions can mangle math symbols; verify any verbatim quote against `build/` sources (house rule).
4. Claim summaries derive from the openai/math CONTENTS.md family index and `lean/docs/` scope docs,
   cross-checked against abstracts in the extracted texts.

## Provenance & attribution

**These results were generated by an unnamed internal OpenAI model.** Per the upstream repo README: each result
consumed roughly three hours of ChatGPT Pro thinking compute across a pool of ~4000 posed problems in algebra,
geometry, and number theory; the collection is presented as "raw research data rather than polished academic
papers"; about 42% of top-level results have Lean formalizations. Every manuscript's upstream citation README
lists `**Author:** OpenAI` (bibtex `@misc{openai2026…, author = {OpenAI}, publisher = {GitHub}}`). Upstream
defers credit and priority to the mathematics community.

Upstream source paths (`preprints/`, stable directory identifiers):

- `The-symmetric-Mahler-conjecture-and-its-equality-cases-September-22-2026/paper.pdf`
- `The-Mahler-Conjecture-for-General-Convex-Bodies-September-22-2026/paper.pdf` (+ `verification/`)
- `Symplectic-Balls-in-Symmetric-Polar-Products-September-22-2026/paper.pdf`
- `Pettys-projection-volume-conjecture-in-dimensions-at-least-four-September-24-2026/paper.pdf`
- `A-product-counterexample-to-the-simplex-maximum-for-projection-body-volume-September-24-2026/paper.pdf`
- `A-Nonspectrahedral-Hyperbolicity-Cone-September-24-2026/nonspectrahedral-hyperbolicity-cone.pdf`
- `Hyperbolicity-Cones-Without-Semidefinite-Lifts-October-5-2026/nonliftable-hyperbolicity.pdf`
- `An-Exact-Semidefinite-Lift-of-a-Nonspectrahedral-Hyperbolicity-Cone-October-5-2026/Exact-Semidefinite-Lift-of-a-Nonspectrahedral-Hyperbolicity-Cone.pdf`
- `reasoning_traces/symmetric-and-general-mahler-conjectures.pdf`