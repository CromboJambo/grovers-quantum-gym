# Simultaneous Fermat Pseudoprimes with Two Prime Factors

**Paper:** *Simultaneous Fermat pseudoprimes with two prime factors: rank-dependent logarithmic savings and sifted base-3 proportions*
**Authors:** Santiago Pineda Montoya, Johan Heriberto Rúa Muñoz, Jaiberth Porras Barrera, Edisson Gallego González
**Date:** November 29, 2026 (arXiv:2611.40082v1 [math.NT])
**Source:** <https://arxiv.org/abs/2611.40082>

Files here: `paper.pdf` (original preprint), `paper.txt` (`pdftotext -layout` extraction).

## What it claims

Counts products of two distinct primes pq ≤ X that pass the Fermat test in prescribed bases. For base 2 and for bases {2,3} simultaneously, obtains rank-dependent logarithmic savings at powers X^(3/4) and X^(2/3) respectively. Under GRH for associated Kummer fields, the two-base bound improves to O_ε(X^(13/20+ε)).

Key results:
- **Theorem A (Rank-dependent bounds):** For a fixed multiplicative group Γ of rank r, Q_Γ(X) ≪ X^((1+β)/2) W_r(X) where β = 1/(r+1). In base 2: Q₂(X) ≪ X^(3/4) / (L_X^(2+δ_F/2) H_X^(3/4)). For bases {2,3}: Q_{2,3}(X) ≪ X^(2/3) / (L_X^√(2+δ_F/3) H_X).
- **Theorem B (Base-3 acceptance on five rays):** On rays where (q-1)/(p-1) = 3, 3/2, 4, 6, or 8, gives exact congruence criteria for when a prime pair passing base 2 also passes base 3. Base 3 is automatic on ray (1,2). Sifted proportions ρ_{a,b} ∈ {1/b, 2/b, 1/(2b)} depending on parity and mod-3 residue of b.
- **Theorem C (Equal-order products):** Products of k primes of equal order for base 2 are bounded by Z^((k+1)/(2k)) / (L_Z^(k+δ_F/2) H_Z)^(3/2). Overpseudoprimes Ov₂(Z) ≪ Z^(3/4) / (L_Z^(2+δ_F/2) H_Z)^(3/2).
- **Equivalence:** A power saving below 3/4 for Q₂(X) is equivalent to bounding the number of primes p ≤ y with ord_p(2) ≤ p^(1/2+δ) by O(y^(1-η)).
- **Empirical:** In the factored catalog up to 10^16, six rays account for 315,497 of 394,131 simultaneous semiprimes.

## Verification status

- Theorems A and C: unconditional (use Ford's shifted-prime divisor bound, Pappalardi's reciprocal-order bound, sieve methods)
- Theorem B: unconditional for sifted proportions; prime-pair proportions require Bateman-Horn / Hardy-Littlewood type conjectures
- GRH improvement to 13/20 exponent is conditional on GRH for Kummer fields
- Empirical data from Feitsma-Galway factored catalog (up to 2^64)

## Caveats

- The 3/4 exponent barrier for base 2 is tied to the best known bound on primes with small multiplicative order (Erdős-Murty, exponent 1/2). Breaking it requires progress on that problem.
- Power-residue criteria on fixed rays are explicit but only cover a sparse set of ratios; global asymptotics require uniform control across all rays.
- The connection to RSA: these are exactly the semiprimes that would fool a Fermat-based primality test during key generation. Understanding their density informs how many bases are needed for reliable primality testing.

## References

- arXiv: <https://arxiv.org/abs/2611.40082>
- Feitsma & Galway factored catalog: <https://www.elliottevens.net/pseudoprimes/> (referenced in paper)
- Related: Kapitonets (arXiv:2612.01871) — zeta zero statistics on anchor Gram intervals
