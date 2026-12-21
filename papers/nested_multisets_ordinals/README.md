# Nested Multisets & Syntactic Ordinals — AFP reference copy

**Artifact:** *Formalization of Nested Multisets, Hereditary Multisets, and Syntactic Ordinals* (91 pp, pdfinfo-verified)
**Authors:** Jasmin Christian Blanchette, Mathias Fleury, Dmitriy Traytel
**Provenance:** Human-authored Isabelle/HOL development; Archive of Formal Proofs (peer-reviewed, ISSN 2150-914x), entry November 2016 (Isabelle2016-1 release, Dec 17 2016). Not AI-generated.
**Source:** <https://isa-afp.org/entries/Nested_Multisets_Ordinals.html> · document PDF: <https://isa-afp.org/browser_info/current/AFP/Nested_Multisets_Ordinals/document.pdf>
**Vendored:** 2026-12-20, attached to the `turing` station (termination theme).

Files here: `document.pdf` (original AFP rendering; no text extraction — math-symbol-heavy content risks pdftotext corruption per the repo pitfall log).

## What it contains

- A **nested multiset** datatype (multisets whose elements are themselves multisets) and **Dershowitz–Manna's nested multiset order**, proved **well-founded and linear**.
- **Hereditary multisets** (one constructor removed), shown **isomorphic to syntactic ordinals < ε₀** in Cantor normal form; addition, subtraction, multiplication, and linear orders on the type.
- **Signed (hybrid) multisets/ordinals** — negative multiplicities, e.g. ω² − 2ω + 1.
- Applications: termination of **McCarthy's 91 function**, the **Hydra battle**, **Goodstein sequences / Goodstein's theorem** (§10–12); decidability of behavioral equivalence for unary PCF (§13).
- Bridge to Isabelle's Huffman ordinal library (§9).

## Why it's in the gym

Complements the `turing` station's halting-problem story from the proof-theoretic side: the halting problem says termination is *undecidable in general*; Goodstein/Hydra show that even for processes that plainly *do* terminate, Peano Arithmetic may not suffice — ordinals below ε₀ with the Dershowitz–Manna order are exactly the extra well-founded machinery. Resonates with the `godel`/`chaitin` stations (Goodstein's theorem is a canonical "true but unprovable in PA" statement).

## Relevance notes (WalkLedger arc)

The WalkLedger B.2 measure (`wlMeasure`: phases ⊙ fuel ⊙ mode-tagged cellWork) is CNF-*shaped* — descending exponents with coefficients — but lives entirely in finite lex descent on ℕ; every landed WF assembly is `WellFounded.fix` over a finite measure. This entry's transfinite machinery is therefore not load-bearing for item 7's assembly, and design doc §5.1's settled ruling explicitly rejects forcing a unified cross-mode order on the measure ("the measure describes the machine's actual progress, not a forced flat scalar chain"). An ordinal-valued rank map would be optional post-hoc elegance, not a shorter proof path. If a future obligation has genuinely nested fuel (recursive cell structure), the Lean-native route is mathlib's `SetTheory/Ordinal/` (incl. `CantorNormalForm`) + `Data/Multiset/DershowitzManna.lean` (flat DM order + `wellFounded_isDershowitzMannaLT`) — not an Isabelle port.

## Verification status

- Vendored artifact; **not formalized in-repo** (no Lean mirror; no station claim depends on it).
- AFP entries are peer-reviewed and kernel-checked by Isabelle; the development builds against Isabelle2016-1 upstream.
- PDF integrity: valid PDF 1.5, 91 pages, downloaded from isa-afp.org 2026-12-20 (755,772 bytes).

## Caveats

- Isabelle/HOL, not Lean — no import path into this repo's toolchain without a port.
- The entry targets ordinals < ε₀ (syntactic/Cantor-normal-form); it is not a general set-theoretic ordinal development.
- Applications (§10–13) are termination *proofs*; none feeds WalkLedger B.2/B.4 obligations as scoped (AC-5d keeps numeric bounds separate; finite descent suffices for the current walk).