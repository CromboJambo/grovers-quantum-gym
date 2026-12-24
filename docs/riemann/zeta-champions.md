# Zeta Champions: Record Values on the Critical Line

## Question

Where does |ζ(1/2 + it)| set new records, and what do those record-setters
("zeta champions") say about the growth of |ζ| on the critical line?

Attached paper: Conrey, Farmer, Hiary, Looi, Pearce-Crump, Rubinstein,
A. Stahura, P. Stahura — *Champions of the Riemann zeta function*
(arXiv:2612.39589, Dec 2026). A champion is a local maximum t > 0 of
|ζ(1/2 + it)| exceeding every earlier value. Assuming RH, the paper computes
the complete list below t < 2^59 ≈ 5.76·10^17: 237 champions, largest
|ζ| = 1423.4498… at t ≈ 3.78·10^17. Full attribution + verification status:
`papers/riemann_zeta_champions/README.md`.

## Protocol

`src/riemann/zeta_champions.rs::scan_zeta_champions(t_min, t_max, step)`:

1. Sample ζ(1/2 + it) on a uniform grid via the station's existing
   Riemann–Siegel machinery (`zeta_riemann_siegel::zeta_critical_line_rs`;
   Euler–Maclaurin below t = 50), recording modulus (via `hypot`) and phase.
2. Detect local maxima: strict inequality against both grid neighbors.
3. Keep record-setters among the maxima, in t order — the champions.
4. Compare the champion count against an i.i.d.-peaks null: if the m detected
   maximum heights were i.i.d. from any continuous distribution, the k-th
   maximum is a record with probability 1/k, so E[champions] = H_m (harmonic
   number). This null is the gym's own baseline — NOT the paper's
   Gaussian-peaks model or the Farmer–Gonek–Hughes conjecture.

Display scan: t ∈ [50, 1000], step 0.01 (95,001 samples). Tests use
t ∈ [50, 200], step 0.05 and assert structure only (record monotonicity,
independent recount, degenerate-input guards) — no exact values.

## Results (run of 2026-12-24, release build)

- **Local maxima detected: 639** in [50, 1000].
- **Champions: 13**, vs i.i.d.-peaks null expectation H_639 = **7.04**.
  Observed exceeds null by ~85%: the growing |ζ| envelope — not record
  statistics alone — manufactures new champions. This is directionally the
  paper's finding that champions are *more numerous* than independent-peak
  models predict (their comparison uses a Gaussian-peaks model + FGH at
  t up to 2^59; ours is a small-t harmonic null).
- **Largest champion: |ζ(1/2 + it)| = 9.4060 at t = 897.84.**
- **Phase observation: 100% of gym champions lie within 30° of phase 0°** —
  the paper's "ζ(1/2 + it) is nearly real and positive at the champions"
  holds at small t too. First eight champions (phase in degrees):

  | t | \|ζ\| | phase |
  |---|---|---|
  | 51.52 | 2.0621 | 347.1 |
  | 54.71 | 2.9159 | 2.2 |
  | 63.06 | 4.1686 | 357.2 |
  | 90.72 | 4.4783 | 357.5 |
  | 108.99 | 5.1943 | 4.4 |
  | 171.76 | 5.9811 | 355.3 |
  | 199.65 | 6.0630 | 0.1 |
  | 245.53 | 6.0699 | 6.7 |

## Cross-validation

1. **Independent ζ evaluation** (eta-function identity ζ(s) = η(s)/(1 − 2^(1−s)),
   alternating series to N = 4·10^5, plain Python complex arithmetic — no shared
   code with the station): at t = 199.65, |ζ| = 6.0631 vs gym 6.0630 (4-decimal
   agreement), phase 359.9° ≡ −0.1° vs gym 0.1° (same point on the circle).
   At t = 897.84: |ζ| = 9.4076 vs gym 9.4060 (~0.02%, grid-step + truncation),
   phase 352.1° — inside the 30° band.
2. **Detector consistency against zero counts**: under RH, |Z(t)| has a unique
   local maximum between consecutive distinct positive zeros (paper Lemma
   B.10), so maxima count ≈ zeros count in range. Riemann–von Mangoldt:
   N(1000) − N(50) = (θ(1000) − θ(50))/π + S-difference ≈ 648 − 10 ≈ 638,
   vs 639 detected maxima — agreement within ±1 (grid resolution + endpoint
   effects). The detector is finding the inter-zero peaks, not noise.

## Honest limits

- Grid-based detection: peaks narrower than the step can be missed; heights
  slightly underestimated. Resolution-limited, not certified — the paper's
  list uses interval arithmetic + Turing's method to certify completeness.
- Small-t range only (10^2–10^3 vs the paper's 2^59). Champion density and
  sizes grow with t; no completeness claim at gym scale, and the harmonic-null
  excess is a qualitative reproduction, not a measurement of the FGH regime.
- The champions list is RH-conditional in the paper (Lemma B.10 uniqueness);
  the gym scan makes no such dependency — it detects what the grid shows on
  the critical line regardless.

## Direction this points

Higher-t scans are bounded by RS evaluation cost, not by anything structural;
a certified version would need interval arithmetic + zero-counting (Turing's
method) like the paper's appendices. The phase-clustering observation invites
a Gram-point connection study: champions sitting at θ(t) ≈ 0 (mod 2π) tie
record-setting to the anchor-Gram structure already explored in
`papers/riemann_anchor_gram_intervals/`.