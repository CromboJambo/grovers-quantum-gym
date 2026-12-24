# Bernhard Riemann, the Imprecise Probabilist

## Bibliographic details

- **Title:** Bernhard Riemann, the Imprecise Probabilist
- **Author:** Michele Caprio, Department of Computer Science, University of
  Warwick, UK (verified from PDF page 1)
- **Source:** https://arxiv.org/abs/2612.15215 (v1 submitted Tue, 9 Dec 2026).
  Primary math.PR; cross-listed cs.AI, cs.LG, math.NT. MSC 62G35 (primary),
  11M26, 62G20, 62C20, 62B15, 60A05. In the spirit of Broughan's work.
- **Local files:** `paper.pdf` (original), `paper.txt` (`pdftotext -layout`
  extraction).

## Claim summary

A new equivalent formulation of the Riemann Hypothesis within the theory of
imprecise probabilities. The paper constructs a statistical experiment: estimate
the probability of success under an input distribution different from the one
used to collect observations, given a convex set of plausible population
distributions (a *credal set*). Neither the true distribution nor the response
function is known; nevertheless a single procedure estimates the success
probability with arbitrarily small expected absolute error for each distribution
in the credal set, and for any prescribed accuracy a common sample size suffices
for all admissible response functions.

**Key equivalence:** the guarantee can be extended uniformly across the entire
credal set **if and only if the Riemann Hypothesis holds**. For more general
families of population distributions, the paper characterizes when such uniform
guarantees are possible and determines exactly how much estimation error remains
unavoidable even with arbitrarily many observations.

The equivalence and its principal supporting results are formally verified in
Lean, without additional mathematical axioms (per the abstract; artifact not
inspected in this pass).

## Verification status

Abstract verified against arXiv on 2026-12-24; PDF vendored with extraction.
Full text not read in this pass (attachment sweep); Lean verification scope is
as stated by the abstract — the formalization artifact was not inspected.

## Scope caveats

- The **biconditional** is unconditional: "uniform estimability ⟺ RH" is a
  theorem about the equivalence. RH itself remains open; nothing here proves it.
- This is a probability-theory paper (math.PR primary; author in a CS
  department) using RH as an equivalent formulation — not analytic number
  theory, and not progress on RH itself.
- "Formally verified in Lean" covers the equivalence and principal supporting
  results per the abstract; which declarations exactly, unverified here.

## Why it is attached here

RH-equivalences thread on this station, alongside the post-RH-proof anchor
section (Alpöge) and Eto's analysis of the announced extended-RH proofs
(`papers/arithmetic_tensor_geometry/`). A credal-set characterization joins the
station's collection of "what RH is equivalent to" material — each equivalence
is a different lens on the same open problem.