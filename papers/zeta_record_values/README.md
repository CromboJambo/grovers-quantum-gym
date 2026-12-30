# Computed values of the Riemann zeta function on the critical line larger than the previously published maximum

## Bibliographic details

- **Title:** Computed values of the Riemann zeta function on the critical line larger than the previously published maximum
- **Authors:** Anthony Stahura (independent researcher, anthony@stahura.net) and Paul Stahura (independent researcher, paul+zeta@stahura.net) — both marked "Independent researcher" on the PDF title page; author list verified from the PDF, not from the scanner digest. The Discord digest's "Stahura & Stahura" line is correct for this paper; the earlier arXiv-API-summary reading (single author) was wrong — the feed collapsed the two-author list.
- **Source:** https://arxiv.org/abs/2612.42136 (v1 submitted 25 Dec 2026 13:34 UTC; PDF date stamp 24 Dec 2026). Subject math.NT. 348-line pdftotext extraction; ~915 KB PDF.
- **Local files:** `paper.pdf` (original), `paper.txt` (`pdftotext -layout` extraction).

## Claim summary

A computational record for large critical-line zeta values. The largest *published* value of Hardy's function |Z(t)| = |ζ(½+it)| known before this paper is due to Tihanyi, Kovács, and Kovács: |Z(t)| ≈ 16874.202 at t ≈ 3.106788336290840 × 10³² (exact abscissa t = 310678833629083965667540576593682.05). The paper reports **twenty-two larger sample values** of |Z(t)|, each a grid maximum of |Z| in a short interval about a lattice candidate. The largest is |Z| ≈ 28994.307 at t ≈ 2.039598903838916 × 10³³. **Seven of the twenty-two occur at smaller t than the published record** — i.e. they are not new record-setters at their own height, only larger absolute values.

Record progression (Table 1/2 of the PDF):

| Date | \|Z(t)\| | t (approx.) | Reference |
|------|----------|--------------|-----------|
| 1989 | 1581.7 | 5.033 × 10¹⁸ | Odlyzko |
| 2018 | 16244.87 | 3.925 × 10³¹ | Bober–Hiary |
| 2017 | 16874.202 | 3.107 × 10³² | Tihanyi–Kovács–Kovács |
| 2026 | 28994.307 | 2.040 × 10³³ | Stahura–Stahura |

Method: Odlyzko/Bober–Hiary lattice reduction (LLL via fplll) on simultaneous-approximation lattices over the logarithms of the first m primes; truncated Euler products E_y (through primes up to y) rank candidates; γ = 1/2 weight exponent, q = 32 height denominator; centers kept only if E10007 ≥ 1.2 × 10⁴ and the product still grows when more primes are included; ranking score = geometric mean of E10007 and E100003; UCB1 multi-armed bandit schedules the discrete m values (Explore/Exploit/Escape moves); Z evaluated on short intervals by Hiary's algorithm with the height carried in multiprecision. Lower-height variant (t ~ 10¹²–10¹⁷, no known abscissae): same lattice construction with centers ranked by E541 places a candidate within 0.5 of 45 of the 85 successive maxima of |Z| in 10¹² ≤ t ≲ 3.4 × 10¹⁷ in about 1.3 hours on four GPUs.

## Verification status

- **Computational record — NOT a proof of RH, and not RH-conditional.** Computing |Z(t)| values at these heights needs no RH assumption; the paper is pure computation (lattice search + Hiary evaluation), unlike the champions paper (2612.39589) whose completeness argument IS RH-conditional.
- The gym does **not** independently recompute the paper's heights (10³²–10³³, far beyond this station's reach). What the station reproduces is the champion-detection *methodology* at accessible heights (`src/riemann/zeta_champions.rs`, t ∈ [50, 1000]); that experiment cannot touch these record values.
- `pdftotext` extraction degrades math symbols in the usual way (½ renders as " 12 ", exponents mangled, √ radical lost). Load-bearing quotes (the 16874.202 / 28994.307 values, the abscissa, the E10007 threshold) were checked against the PDF text layer and the arXiv abstract; see the corruption caveat in the skill's external-artifacts reference.

## Scope caveats (what this does NOT imply)

- Nothing here is evidence for or against RH. The paper assumes no hypothesis; it computes values.
- The twenty-two values are **grid maxima in short intervals about lattice candidates**, not certified champions. The champions paper (2612.39589) computes a *certified* champion list under RH — unique local maximum between consecutive distinct positive zeros (Lemma B.10), certified with interval arithmetic + Turing's method. **These two record stories must not be conflated**: the record paper computes large |Z| values via lattice search at extreme heights; the champions paper computes a certified champion list below 2^59 under RH. Different methods, different claims, different heights.
- Gym-scale scans (t of order 10²–10³) make no claim about these heights and cannot reproduce the record values; champion density and sizes grow with t in ways a small-t scan cannot capture.
- "Seven of the twenty-two at smaller t than the published record" means those seven are larger absolute values but NOT new record-setters at their own height — they do not extend the champion sequence.

## Provenance

No AI-generation indication in the source (grep count 0 over the text layer); standard arXiv submission by two independent researchers. Discovered via the fleet math scanner (Discord #hermes, 2026-12-29) and verified against the arXiv abstract and PDF on 2026-12-29. Author-list correction recorded: the scanner digest's "Stahura & Stahura" is correct; the arXiv-API summary's single-author reading was wrong.

## Station attachment

Attached to the **Riemann Hypothesis** station's zeta-champions theme (`src/riemann/zeta_champions.rs`, `papers/riemann_zeta_champions/`). This paper is the natural sequel to the champions paper: it computes the extreme-height record values that the champions paper's RH-conditional list below 2^59 cannot reach. Credit block wired into `show_riemann_station` after the ZETA CHAMPIONS section. No station version/formalized flag change per policy (external artifacts never earn 0.1.0).