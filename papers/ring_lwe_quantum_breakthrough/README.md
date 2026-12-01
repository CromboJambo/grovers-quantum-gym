# Ring-LWE Quantum Breakthrough — Anthropic Formal-Math Lattices (Nov 2026)

**What happened:** Anthropic's internal research Claude model discovered quasi-polynomial-time quantum algorithms for structured lattice problems — specifically RingLWE and ModuleLWE over power-of-two cyclotomic rings. This is the exact algebraic structure used by NIST's standardized PQC schemes (ML-KEM/Crystals-Kyber, ML-DSA/Dilithium). The results are formalized in Lean 4 with full proofs.

**Date:** November 2026
**Provider:** Anthropic
**Source repo:** <https://github.com/anthropics/formal-math/tree/main/lattices>
**Announcement:** Scott Aaronson, "Now It Can Be Told" (Nov 30, 2026) — <https://scottaaronson.blog/?p=10405>

Files here: PDFs and text extractions of the four papers from Anthropic's formal-math lattices repo.

## The Four Papers

| # | Title | Main Result |
|---|-------|-------------|
| 1 | Galactic quasi-polynomial quantum algorithms for integral and module lattices | Quasi-poly (npolylog(n)) quantum algorithms for SVP/SIVP/CVP on module lattices over power-of-two cyclotomic rings; solves search Module-LWE with short secret/error |
| 2 | Approximate search SVP reduces to SIS and SIVP and, quantumly, to LWE and GapSVP | Extends Ajtai/Regev reductions below smoothing parameter; answers Lyubashevsky-Micciancio question for SIS-based primitives |
| 3 | A converse of the dual attack, and a quantum equivalence of SIVP and LWE at small noise rates | Bases IND-CPA security of Regev's LWE on worst-case quantum hardness of search CVP within Õ(n^3/2) |
| 4 | Public-key encryption from GapSVP within Õ(n), classically | Classical reductions from GapSVP to decision LWE with better approximation factors than previously known |

## What It Claims (Paper 1 — the big one)

**Main tool:** A quantum sampler for discrete Gaussians at widths down to O(√m) on the dual of any integral lattice of rank m. With this:

- Find orthonormal basis of any rotation of ℤ^m
- Decompose lattices into indecomposable orthogonal summands
- Approximate shortest vectors in ideals of cyclotomic fields within polynomial factors

**For module lattices of polylogarithmic rank over power-of-two cyclotomic rings:**
- Approximate SVP, SIVP, CVP within a factor linear in dimension
- Solve random instances of search Module-LWE with short secret and error (polynomial-size moduli)
- For NTRU lattices mod q with key norm below √q: find the densest rank-one submodule containing the key

**Formalization:** 132 main theorems + 190 intermediate statements + 63 machine theorems, all checked by Lean's kernel plus independent comparators. The quantum word RAM model is defined in ~1,000 lines of Lean.

## Why It Matters

### For Cryptography
This is the **quantum analog of Shor's breakthrough**. Shor showed algebraic structure (abelian group periodicity) lets quantum algorithms break RSA/ECC in polynomial time. This result shows ring structure in lattices can similarly be exploited — at quasi-polynomial cost rather than polynomial, but still devastating asymptotically.

**What breaks (asymptotically):**
- ML-KEM (Crystals-Kyber) — NIST FIPS 203
- ML-DSA (Dilithium) — NIST FIPS 204
- Any scheme built on structured lattices over cyclotomic rings

**What survives:**
- Generic LWE (no ring structure)
- Code-based crypto (McEliece, etc.)
- Hash-based signatures (SPHINCS+)

### For Our Work (pesti/crabjar structural embeddings)
The key insight: **structure is both the strength and the weakness**. Kyber's efficiency comes from ring multiplication in cyclotomic rings — that same structure is what the quantum algorithm exploits. This mirrors our own work:

- `pesti-embeddings`: structural tokenizers encode algebraic relationships between tokens
- The "diligent guard is better than a lock" principle: transparency (making structure visible) is more robust than hiding it
- If we're building embeddings that capture algebraic structure, we should expect that structure to be both exploitable (for compression, retrieval) and vulnerable (to adversarial attacks that find the hidden subgroups)

### The "Galactic" Caveat
The paper explicitly states these are **galactic** algorithms: asymptotic bounds that are not practical for current ML-KEM/ML-DSA parameter sets. But Shor's algorithm was also "impractical" when first published — and here we are. The structural insight is the breakthrough; engineering will follow.

## Related Papers (same arXiv batch, Nov 27 2026)

These two papers were shared alongside the lattices work but address different problems:

- **Kitaoka's Conjecture on Universal Quadratic Forms** (arXiv:2611.37744) — Kala, Kominers, Oller, Yatsyna. Proves the only totally real number fields admitting universal classical ternary quadratic forms are Q(√2), Q(√3), Q(√5).
- **Letzter-Morrison Conjecture on Reduced Multisets** (arXiv:2611.37002) — Yang, Lei. Proves h_p(2) = 2p−2 for every prime p, settling a conjecture about zero-sum cycles in complete digraphs.

Both are number-theoretic results that could feed into the broader formal-math effort but are not directly about lattice crypto.

## Verification Status

- Lean 4 formalization by Anthropic (AI-written, human-supervised)
- Checked by: Lean kernel + independent comparators (comparator-machine.json, comparator-paper1.json, comparator-papers2to4.json in the repo)
- No conjectures assumed — all cited results are formalized with proofs
- 132 main statements + 190 intermediate + 63 machine theorems verified

## References

- Anthropic formal-math lattices: <https://github.com/anthropics/formal-math/tree/main/lattices>
- Paper 1 (PDF): <https://github.com/anthropics/formal-math/blob/main/lattices/papers/01-quasi-polynomial-quantum-algorithms.pdf>
- Scott Aaronson announcement: <https://scottaaronson.blog/?p=10405>
- NIST FIPS 203 (ML-KEM): <https://csrc.nist.gov/pubs/fips/203/final>
- NIST FIPS 204 (ML-DSA): <https://csrc.nist.gov/pubs/fips/204/final>
