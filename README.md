# Grover's Quantum Gym

Classical simulations of quantum algorithms and mathematical structures.
A crombojambo production.

## What a Station Is

Each station runs real computations and prints real numbers. The Riemann station
doesn't tell you about prime gaps — it computes them up to N=10000, compares
prime-bounded intervals against random controls across 15 experiments (D-P),
and shows you the TV distance between distributions. Change the limit and watch
what happens.

The Shannon station doesn't explain entropy — it builds Huffman codes and shows
you where compression actually works and where it doesn't. The Grover station
doesn't claim O(√N) speedup — it runs both linear and amplitude-amplified search
and prints the comparison table.

No slides. No "in this section we will learn." Just code that runs and numbers
that are either interesting or not.

## The Stations

| Station | Year | What it does |
|---------|------|--------------|
| Ada Lovelace | 1843 | Computes Bernoulli numbers using her original algorithm for Babbage's Analytical Engine |
| Euler and the Basel Problem | 1735 | Monte Carlo estimation of π²/6 = Σ(1/n²) via random sampling |
| Turing Machines & Halting Problem | 1936 | Universal TM simulation, balanced-string recognition, halting problem diagonalization argument; references the AFP formalization of nested multisets & syntactic ordinals (Blanchette–Fleury–Traytel, Isabelle, Nov 2016) — well-founded Dershowitz–Manna termination orders, Goodstein/Hydra applications (papers/nested_multisets_ordinals/) |
| Fast Fourier Transform | 1965 | Cooley-Tukey FFT vs direct DFT — O(n log n) vs O(n²), frequency domain analysis |
| Thompson NFA Regex | 1968 | Ken Thompson's regex engine: parse → AST → NFA compilation via Thompson construction |
| Grover's Search | 1996 | Amplitude amplification simulation showing O(√N) speedup over linear search |
| Shor's Factoring | 1994 | Period-finding and factorization pipeline |
| RSA Encryption | 1977 | Public-key cryptography, mod_pow, extended Euclidean inverse, pseudoprime structure in key generation — threatened by Shor's algorithm |
| Sorting Lower Bounds | — | Decision tree model proving Ω(n log n) lower bound for comparison-based sorting |
| Attention Mechanism | 2017 | Scaled dot-product attention from "Attention Is All You Need" |
| P vs NP Millennium Prize | 2000 | Brute-force SAT solving demonstrating exponential blowup; includes reference copy of VP != VNP over every field (papers/vp_vnp/) |
| Exponential Time Hypothesis | 2001 | ETH station — subexponential algorithms for NP-complete problems |
| Navier-Stokes Millennium Prize | 2000 | 3D pseudo-spectral solver: BKM blowup criterion tracking, ABC flow validation (rel err 3e-16), Taylor-Green vortex benchmark |
| Riemann Hypothesis Millennium Prize | 1859 | Zeta function computation, prime gap experiments D-P, von Mangoldt sums & zero-density analysis; zeta champions experiment — record-setting local maxima of \|ζ(½+it)\| vs i.i.d.-peaks null at small t (arXiv:2612.39589, papers/riemann_zeta_champions/, docs/riemann/zeta-champions.md); references Alpöge's Lean-formalized RH+GRH proof (papers/riemann_hypothesis/), Kapitonets' anchor Gram interval statistics (papers/riemann_anchor_gram_intervals/), and Eto's arithmetic-tensor-geometry analysis of the announced extended-RH proofs (papers/arithmetic_tensor_geometry/); Dec 2026 zeta-statistics sweep — sixth-moment lower bound 41.7623 unconditional (arXiv:2612.15262), ζ CLTs for smoothed integrals (arXiv:2612.11409), credal-set RH equivalence (arXiv:2612.15215), primes-between-cubes Lean artifact (arXiv:2612.13952), restricted primorial criterion ⟺ RH generalizing Nicolas (arXiv:2612.05104); Stahura–Stahura zeta record-values attachment — extreme-height |Z(t)| maxima beyond published 16874.202, computational record not RH proof (arXiv:2612.42136, papers/zeta_record_values/) |
| Yang-Mills Existence & Mass Gap Millennium Prize | 1954 | Lattice gauge theory approach with Wilson loops and confinement potential |
| Hugh Everett III: Many-Worlds Interpretation | 1957 | Branching universe simulation, measure problem, decoherence |
| Kurt Gödel: Incompleteness Theorems | 1931 | Gödel numbering, First and Second Incompleteness Theorems demonstrated |
| John Stewart Bell's Theorem | 1964 | CHSH inequality, local hidden variables vs quantum mechanics simulation |
| John Nash: Game Theory and Cooperation | 1950 | Prisoner's Dilemma, iterated cooperation strategies |
| David Deutsch: The Fabric of Reality | 1997 | Four Strands framework (Many-Worlds, Popperian epistemology, computation, evolution) |
| Philosophy of Problem-Solving | — | Celebrating collapse, learning from wrong hypotheses, epistemic vs psychological closure |
| John von Neumann: Measurement and Strategy | 1932/1944 | Quantum measurement theory, projection postulate, game theory foundations |
| Kripke-Platek Set Theory | 1960s | Type-theoretic grounding of sets, hereditarily finite sets, PEG grammars as KP objects |
| Gregory Chaitin: Algorithmic Information Theory | 1970s | Kolmogorov complexity, halting probability Ω, Gödel's theorems for programs |
| John Archibald Wheeler: It from Bit | 1967-2008 | Delayed-choice experiments, participation theory, reality emerges from information |
| Albert Einstein: Relativity | 1905/1915 | Special & general relativity: time dilation (Hafele-Keating 1971), proper time, Doppler shift, gravitational redshift, twin paradox |
| Carlo Rovelli: Relational Quantum Mechanics | 1996 | Properties as interactions — no observer-independent state; quantum Zeno effect, double-slit disturbance (mechanical vs relational), von Neumann chain resolution |
| Claude Shannon: Information Theory | 1948 | Entropy computation, Huffman coding, compression limits |
| Lempel-Ziv Compression | 1977 | LZ77/LZ78 dictionary-based compression, offset analysis for period detection |
| Positional Tracing | 2026 | Third compression level: structural relationships → displacement/references (stores HOW) |
| Matrix Multiplication Exponent | 1969-2026 | Naive O(n³) vs Strassen O(n^2.807) benchmarks; the ω ≤ 9/4 breakthrough (OpenAI Math Family 107, Lean-verified Nov 2026); theory vs practice gap for LLM inference GEMMs |
| Quantum Circuit Complexity | 2026 | Parity NOT in QAC⁰ (Family 274), exact quantum factoring (Family 279), quartic R(f)/Q(f) separation (Family 284); where quantum helps and where it fundamentally cannot |
| Cryptographic Economics | Nov 2026 | Negative value of obscurity in the post-P world: L_N[1/3] complexity gap, RSA vs ECC, impairment testing when hardness assumptions fail |
| Ring-LWE Quantum Breakthrough | Dec 2026 | Quasi-polynomial quantum algorithms for structured lattice problems (RingLWE/ModuleLWE over power-of-two cyclotomic rings) — breaks NIST PQC ML-KEM/Dilithium assumptions; complexity landscape and connection to Shor's structure-exploitation pattern; references Anthropic's 4 Lean-formalized papers (papers/ring_lwe_quantum_breakthrough/) |
| Geodesic Tensor Diffusion | Dec 2026 | Local Riemannian metric estimation from second moments of displacement steps on point clouds — k-NN graph diffusion, tangent space detection, and embedding distortion measurement (Proposition 13); connects to KV cache delta encoding in lean/KvCacheCompress.lean; **validated on Qwen2.5-0.5B real inference data** with 90% MSE reduction via per-dim quantization, 57% better embedding preservation, geodesic attention patterns (KL=5.37), and curvature-aware error bounds (negative curvature, Ricci=-9.10); references arXiv:2612.02345 (papers/geodesic_tensor_diffusion/) |
| Schanuel's Conjecture & Algebraic Independence | Dec 2026 | OpenAI's claimed proof of Schanuel's conjecture (Math Family 382): e, π, log π, e^π, π^e algebraically independent over ℚ; four exponentials conjecture and Tarski's decidability problem follow as corollaries; integer-polynomial relation searches on (e, π) and the five constants as empirical shadow of independence; multi-kernel Lean re-verification by A. Sutherland (MIT); references the preprint PDF + text (papers/schanuel_conjecture/) |
| ABC Conjecture — Effective abc | Dec 2026 | OpenAI's claimed proof of the abc conjecture (Math Family 383): c ≤ K_ε·rad(abc)^(1+ε) with computable K_ε = tow₆(10¹⁵·N); Theorem B extends to number fields via moving binary forms, Theorem D bounds exceptional dyadic intervals by exp(exp(exp(10¹²/η))); exhaustive quality scan of all coprime triples c ≤ 10⁴ (top: (1, 4374, 4375), q ≈ 1.568), two exactly-verified sharpness families ruling out exponents ≤ 1, tower threshold in log space, Frey/Fermat chain upgraded to explicit bounds; independent Lean rebuild by A. Sutherland (MIT) — 3 of 4 challenges pass all checks; references the preprint PDF + text (papers/abc_conjecture/) |
| Multidimensional Scaling — Local Geometry from Distances | Dec 2026 | Classical MDS (Torgerson) recovers point configurations from pairwise distances up to rigid motion, via double-centering and a self-contained Jacobi eigensolver; eight experiments probe what "position" means without an origin: line/plane recovery from distance matrices, the two-anchor bipolar trick that cancels perpendicular offset ((d₁²−d₂²)/4a recovers x regardless of height), naive magnitude-from-origin vs magnitude-to-the-whole-set diverging under asymmetry, reflection ambiguity on symmetric sets, Schoenberg's criterion certifying non-Euclidean distance matrices by negative Gram eigenvalues, Leinster's magnitude (solve Z w = 1 with Z_ij = e^−d; recovers cardinality for separated points, per-point weights tie each point to the whole space), embedding dimension as the rank of the centered Gram matrix, and the independence of realizability and magnitude — the star metric is not Euclidean-embeddable yet still has a strictly positive Leinster magnitude; framing sparked by the "pleccative numbers" meme — which supplied the vocabulary for relational identity but not the mathematics (we found it genuinely funny, and the math answers the question the meme asked); experiments 6–8 plus the n-point equilateral magnitude formula |X_n| = n/(1+(n−1)e^−L) — unique constant Leinster weighting, vertex-transitivity made formal — all formalized in Lean (`lean/MagnitudeGeometry.lean`, 32 theorems) |
| Tensor Rank Geometry | Dec 2026 | Exact-arithmetic tensor decompositions: Strassen's ⟨2⟩ verified as an explicit rank-7 identity over random integer matrix pairs; the eight-numbers tensor where {rank ≤ 2} is not closed — a rank-≤2 family converges to it exactly while its rank is 3, so no best rank-2 approximation exists (de Silva–Lim Thm 1 / Lemma 20, ill-posedness of low-rank approximation); Kruskal identifiability bounds k_A + k_B + k_C ≥ 2r + 2 via exact rational elimination; citations verified against CrossRef/arXiv; Strassen ⟨2⟩ identity formalized in `lean/TensorRankCertificates.lean` (v0.1.0, `formalized: true` — 12 declarations, concat-method axiom sweep clean, audit 2027-01-01): tensor form (the seven rank-1 terms sum to the structure tensor entrywise over all 64 entries, pure kernel `decide`) + general bilinear correctness for all integer 2×2 inputs (`ring`, strictly stronger than the LCG cross-check); scope: identity verification only — rank optimality and border-rank semicontinuity stay attributed/Rust per the station's honesty section |
| Tape Multiplication | 2026 | OpenAI's two-paper deterministic multiplication program on fixed-alphabet multitape TMs: Sept — O(n·(lg n)^(1−κ)), κ = 2⁻¹⁸², refuting the Schönhage–Strassen optimality conjecture for exact multipliers on tapes (below double precision at every physical size: ratio 1 − 5e-55 at n = 2^20); Nov — worst-case n(1+log n)^(1/2+o(1)) visiting O(n) cells, with Ω(n√log n) for every exact deterministic multiplier under variable-count Weak ETH (log exponent ½ conditionally optimal; whether the exact bound is attainable remains open). Measured schoolbook/Karatsuba limb-op ladder (local exponents → 1.99 / → 1.64; Karatsuba's O(n) recombination pays off only above ~100 limbs in tape-style accounting); Shor-calculus sensitivity — the entire program's best-case polylog gain moves the RSA-2048 GNFS-vs-cubic gap (~10^25.3 ops) by a factor of ~3.3, and matching a cubic quantum circuit would need GNFS's α to fall from 1/3 to ≈ 0.094: the tape result moves it by exactly zero; digit-sum trap — mod-9 checksum verified on 21031 values, digital root leaks ≤ log2(9) ≈ 3.17 bits, dr = 8 class holds 3309 distinct semiprime factorizations below 10⁵; tension note with the eth station (2^O(v/log v) runtimes are consistent with variable-count Weak ETH per the paper's own example); references two preprint PDFs + text, quotes verified against LaTeX source (papers/int_mult_tapes/) |
| Theta-Lift Mechanism | Nov 2026 | Planat exposition of Alpöge–Claude Dirichlet GRH: exact-arithmetic checkpoint of the size-vs-divisibility mechanism over ℚ(i) — conductor-4 character χ₄ = (−4/·) with the Appendix A.2 table, splitting decided by √−1 mod p (proved for all odd primes via Mathlib's `ZMod.exists_sq_eq_neg_one_iff` + Legendre bridge, strictly stronger than the station's brute force over p ≤ 17), ramification at 2 via (1+i)(1−i) = 2; Gram-determinant index cost — orthogonal projected basis with G = diag(1/5, 4/5), D = 4/25 (denominator 5² = index cost), det U = 5, general identity det(UGUᵀ) = (det U)²·D instantiated to 4, integrality a ≡ b (mod 5) proved for all integers; Chebyshev product formula on the fixed determinant D₀ = 1/225 with v₃ = v₅ = −2 via `padicValRat`, comparison determinants D₃ = 1/25, D₅ = 1/9 (ratios 1/9, 1/25) and row corrections carrying v₃(det U₃) = v₅(det U₅) = 1; the station's two floating-point log checkpoints are replaced by exact content; mechanism checkpoint only — theta construction and determinant lower bounds retained as attributed inputs (Rubinstein, Eto, Adriazola); formalized in Lean (`lean/ThetaLiftMechanism.lean`, 35 declarations, axiom-clean audit 2026-12-15) |
| Lattice Energies | Dec 2026 | Triangular-lattice universal optimality cluster (OpenAI Math Family 090, Sept 2026 papers — unnamed internal OpenAI model): exact Eisenstein-integer structure over ℤ[ω] (norm a²−ab+b², six minimal vectors = A₂ roots, dual Gram 4/3), representation counts r(n) = 6·Σχ₃(d) cross-checked against brute force, atomic-certificate node set computed mod 36 with scaling-compatibility table, density-matched Gaussian-mixture patch energies (simulation), Cohn–Elkies covolume² = 12 exact plus the certificate-obstruction gap (√3 ≠ 2π); references four vendored preprint PDFs + text (papers/triangular_lattice_optimality/); chat-derived cubic cluster (exp 5, v0.0.2 — observer-cubes-cluster.md increment A; private ChatGPT 'Product of Cubes' conversation, model not stated, every number re-derived by exact arithmetic in-module): a³+b³+c³−3abc = (a+b+c)(a+ωb+ω²c)(a+ω²b+ωc) verified over all 729 triples in [−4,4]³; prime splitting for the 11 primes ≤ 31 decided by exhaustive norm search and cross-checked against p mod 3 (split ⟺ p≡1 mod 3: 7/13/19/31 with r(p)=12; inert ⟺ p≡2: 2/5/11/17/23/29 with r(p)=0; ramified p=3 with r(3)=6, N(1−ω)=3 and (1−ω)²=(−ω)·3) and against r(p)=6Σχ₃(d), with π·π̄=p certificates for every representable prime; sums-of-two-cubes census — 26 distinct values ≤ 300 under the 0≤a≤b convention, all collision-free — first taxicab collision 1729 = 1³+12³ = 9³+10³ by exhaustive scan; ω-bridge synthesis (exp 6, v0.0.3 — increment C — plan table G5): cube roots of unity {1,ω,ω²} as three perspectives equidistant from the identity place — units (norm 1, concyclic about the origin at mutual 120°), centroid vanishes exactly (equilibrium FORCED to identity; contrast G1/G2's possible-but-not-generic coincidence), equilateral with side² = 3 (the same element as exp5's ramified certificate — thread 1's ramified prime IS thread 2's triangle side), ω-rotation cycles the perspectives isometrically ("where, not who" — the terminology ruling made exact); all re-derived by exact integer arithmetic; Eisenstein certificates formalized in `lean/LatticeEnergyCertificates.lean` (v0.1.0, `formalized: true` — 36 declarations, concat-method axiom sweep clean, audit 2027-01-01): local ℤ[ω] ring + general norm identities + cubic factorization over all of ℤ³ + prime certificates ≤ 31 + E1–E5 ω-bridge + taxicab/census; scope exclusions (rep formula, general splitting law) recorded in `docs/lean/lattice-energy-certificates-audit-2027-01-01.md` |
| Three Observers | 1916 | One number line under three metrics — archimedean magnitude vs 2-adic/3-adic divisibility (Ostrowski's exhaustive observer list): exact valuation table for 0..64, order-inversion counts between rulers, ultrametric certificates on all triples, product-formula sweep over every fraction with numerator and denominator ≤ 64, ball-geometry contrast (p-adic balls are sublattices), convergence divergence; historical lineage from Plato's cave through Klein, Einstein, Hasse–Minkowski, Berry–Keating, and non-standard analysis to Berkovich; the station's finite claims formalized in `lean/ThreeObserversCertificates.lean` (v0.1.0, `formalized: true` — 8 declarations, concat-method axiom sweep clean, audit 2027-01-01): valuation correctness on 1..64 by kernel `decide` against a computable mirror of the station's padic_val loop, the ultrametric inequality in general form over ℚ via Mathlib's padicValRat subadditivity (strictly stronger than the 0..64 sweep), and the product formula over all 4096 fractions a/b as one cross-multiplied ℕ `decide` sweep; experiments 2/5/6 remain Rust checkpoints |
| Projection & Convex Geometry | Dec 2026 | Mahler volume products, Petty projection bodies, hyperbolicity-cone lifts (OpenAI Math Families 087/088/095, Sept–Oct 2026 papers — unnamed internal OpenAI model, raw research data): Hanner recursion sweep over 275 expressions of dim ≤ 5 with P(H) = 4^d/d! exact plus the polarity-swapped tree identity; independent anchors (square→diamond, cube→octahedron via exact Cramer vertex enumeration, join anchor I⊕₁D₂); general Mahler bound (n+1)^(n+1)/(n!)² attained at the simplex centroid for n = 2..5 by exact polar computation; strict-inequality witnesses (symmetric octagon P = 28/3 > 8, cube vs the general bound); facet Gram identities det(G_F) = |â_F|² for T₂..T₆, Π(Q_n) = 2^(n−1)·Q_n generators with R_d(T_d) = c_d = (d+1)d^d/d! for d ≤ 6 and R_n(Q_n) = 2ⁿ; product identity Π(A×B) = |B|ΠA ⊕ |A|ΠB checked as exact generator multisets; Petty bound comparison in n = 4, 5 (π⁴ cancels exactly at n = 4 → 1024/81 rational); Brannen counterexample Δ₁₀×Δ₁₀ vs Δ₂₀ with every arithmetic link exact (c₁₀²/c₂₀ = 5588869/5505024 > 1); cone-lift structural checks on the nonspectrahedral-cone polynomial — Choi–Lam triple identity, Φ_y three-way agreement (block/Kronecker-sum/C-factorization), p(e) = q(e) = 1, factorization p = (det X)·q including singular X, Schur cross-check via exact rationals, slice identity q(X,Z,0) = (det X)³·det Z, evenness in y, homogeneity at t = 2 confirming deg p = 20 / deg q = 16 — resolving the paper-abstract-vs-scope-doc degree headline as two polynomials with the same cone; exact SDP lift record (A₁..A₂₃, B₁..B₃₀₇ ∈ Sym¹⁰⁰; sizes explicit bounds, no minimality claim) attributed; external Lean scope cited per family (lean/docs/087.md MahlerConjecture/SymmetricMahlerEquality/GeneralMahler/SymmetricPolar — incl. the symplectic Gromov-width-4 result of paper 03; 088.md PettyProjectionVolume/ProjectionCounterexample/ProjectionVolume; 095.md HyperbolicCones); references nine vendored preprint PDFs + text (papers/projection_convex_geometry/) |
| Distance Sets | Dec 2026 | How few distinct distances can n points force? (OpenAI Math Families 073/166/167, Sept 2026 papers — unnamed internal OpenAI model, raw research data): grid extremality with exact difference-vector counts — for P_k = {0..k−1}^d the ratio |Δ(P_k)|/n^(2/d) = |Δ|/k² is an exact integer quotient (d=3 ratios 1.22–1.47, d=4 ratios 1.96–2.42 over sampled k; d=2 shown as planar context outside the theorem's range), LCG random contrast at matched n showing generic sets near the C(n,2) ceiling while grids sit far below; pinned-distance fibers — D₄ orbit-consistency self-check (fiber-size multisets identical within every symmetry orbit, exhaustive over all pin orbits of k×k grids for k = 4..10), per-pin |D_x| statistics (corner sees most: k=12 grid min 26 / max 70), the circle+center exception realized exactly via Gaussian-integer lattice points on x²+y² = r² with point counts certified by Jacobi's two-square theorem r₂(r²) = 4(d₁−d₃) (r=5: 12 points, r=25: 20, r=65: 36 — center pin sees ONE distance with fiber = all others), fiber-rarity fractions at exact integer thresholds floor(n^(1/2)) and floor(n^(3/4)); unit distances — lattice unit-pair counts 2m(m−1) verified against brute force (linear in n, far below any n^(4/3−δ) worst case; δ not extractable from finite data — labeled), box-restricted pair counts Σ_(v·v=s)(m−|vₓ|)(m−|v_y|)/2 as exact weighted refinements of r₂ cross-checked against brute force; counting machinery certified by two CLASSICAL identities (Jacobi 1834 for all s ≤ 300; Gauss circle partial sums for all N ≤ 150); Falconer (family 073) ATTRIBUTED not simulated — Hausdorff dimension > d/2 ⇒ positive-measure distance set is a limit concept with no honest finite proxy (scope remap recorded in docs/station-plans/distance-set-cluster.md); external Lean scope cited (lean/docs/073.md PlanarFalconer + FalconerAllDimensions; 167.md PinnedDistances + PlanarUnitDistances — family 166 has NO formalization as of upstream d8a83e95f, its constant c_d stays paper-claimed); theorem statements verified verbatim against upstream build/ LaTeX during bring-up; references four vendored preprint PDFs + text (papers/euclidean_distance_sets/); formalized in Lean (`lean/DistanceSetCertificates.lean`, 31 declarations, axiom-clean audit 2026-12-16): grid difference-set theorem, fiber invariance under distance-preserving maps, and the circle+center exception proved generally; small-scale Jacobi/Gauss/unit-pair instances kernel-decidable; chat-derived circumcenter certificates (observer-cubes-cluster.md increment B; private ChatGPT conversation, model not stated, every value re-derived by exact rational arithmetic in-module): G1 equilibrium can coincide with the identity origin — {(3,4),(−5,0),(0,−5)} all at squared distance 25, non-collinear (det = 120), cc = (0,0) exactly; G2 generically not — right triangle {(0,0),(4,0),(0,3)} gives cc = (2, 3/2), the hypotenuse midpoint (Thales), squared radii 25/4; G3 four generic points share no circumcircle — residual of (2,3) against the circle through {(0,0),(1,0),(0,1)} is exactly 8 ≠ 0; G4 homothety tracks the circumcenter — cc(kP) = k·cc(P) and det(kP) = k²·det(P) for k ∈ {2, 1/3, −1}: equilibrium scales with the configuration while the identity origin stays fixed; defining property swept on every non-degenerate integer triple in [−2,2]² — exact rationals throughout, no floats; G1–G4 + general support theorems formalized as Part 5 of DistanceSetCertificates (circumcenter_equidistant subsumes the [−2,2]² sweep, circumcenter_unique makes G1 structural, circumcenter_homothety is G4 for all k ≠ 0) — 55 declarations, concat-method axiom sweep clean, audit 2027-01-01 — station bumped to 0.2.0 |
| Label Parity (checkpoint) | Dec 2026 | WalkLedger owner-descent checkpoint — mirrors `regionOf` (Fin 168 → WalkRegion) and tests label counts per region against the ceil(n/2) threshold rule: odd-sized regions (L: 27, B: 15, rMat: 5) land strictly above the 50% mark, even-sized ones (prelude: 36, A: 62, rDrain: 22) exactly at it — the numerical-threshold vs information-theoretic-guarantee distinction pinned by 16 tests (`src/label_parity.rs`; dispatchable via `--station label_parity`, no StationMeta yet) |


## Riemann Hypothesis Station — The Layers

We started with a question about resolution: how much detail can you recover from a low-resolution image? That was the vehicle. Here's where it got us.

**The setup.** The Riemann-von Mangoldt formula tells us roughly how many zeros of ζ(s) lie below height T. It's like being told "there are about 30 zeros between 50 and 100" — true, but it doesn't tell you *where* they are or *how* they're arranged. We built four layers to separate those questions:

**Layer 1: Smooth density.** `smooth_density(t) = ln(t/2π)/(2π)` — the large-scale prediction. This is the low-resolution image. It tells you the average number of zeros per unit height. Useful. Not the whole story.

**Layer 2: Cumulative deviation.** `S(T)` tracks how far the actual zero count drifts from the smooth prediction. S(130) = +3.131 means we've found about 3 more zeros than expected by that height. This is cumulative — it doesn't tell you where the clustering happens, just that *something* happened somewhere below T. Like knowing your bank account is $3k over budget without knowing which purchases caused it.

**Layer 3: Normalized spacings.** `s_n = (γ_{n+1} - γ_n) · ln(γ_n/2π)/(2π)` — the local relationships. This is where we start looking at individual gaps between zeros, normalized so the expected average is 1. The mean of our 18 spacings in [50, 100] is 0.9987. Which sounds like validation until you realize: *any* properly unfolded sequence has mean spacing 1. Poisson does too. This validates the normalization, not GUE. Important distinction.

**Layer 4: Spacing structure.** What survives after the obvious statistics are accounted for? We found a consecutive correlation of r = -0.72 — after a large gap, the next gap tends to be smaller. That's level repulsion showing up in the *arrangement*, not just the distribution. This is where "how many fit" becomes "how they're packed."

**The packing question.** Can we distinguish two sequences with identical density and identical nearest-neighbor statistics by how their spacings are arranged? We think yes — consecutive correlations, overlapping windows, higher-order structure carry information that counting doesn't capture. Whether this connects to anything deeper about the zeros is what we're investigating.

**What we don't know yet.** 18 observations is not a statistical validation of GUE. The KS test (D=0.148 vs Poisson's 0.409) suggests GUE fits better, but that's exploratory, not proof. We need more zeros — computed via Riemann-Siegel at higher precision — before we can say anything definitive about the distribution.

**The analogy is a coordinate system.** The resolution/packing metaphor pointed us toward separating scales and looking at arrangement. That was useful. But the memes aren't the evidence. The evidence is in the numbers: 0.9987 mean spacing, -0.72 consecutive correlation, 0 spacings below 0.25 where Poisson predicts 22%. The analogy got us to the question. The math has to answer it.

**References.** Alpöge's Lean-formalized proof of RH + GRH is in `papers/riemann_hypothesis/`. Kapitonets' statistical analysis of zeta zeros on anchor Gram intervals (arXiv:2612.01871) is in `papers/riemann_anchor_gram_intervals/` — symbolic dynamics, symmetry laws for zero deviations, and the asymptotic growth law ℓ ~ √(½ log log N). Conrey–Farmer–Hiary–Looi–Pearce-Crump–Rubinstein–Stahura–Stahura's *Champions of the Riemann zeta function* (arXiv:2612.39589 — RH-conditional complete list of record-setting |ζ(½+it)| maxima below 2^59) is in `papers/riemann_zeta_champions/`; the station's `zeta_champions` experiment reproduces its detection methodology at small t (docs/riemann/zeta-champions.md). Anthony and Paul Stahura's *Computed values of the Riemann zeta function on the critical line larger than the previously published maximum* (arXiv:2612.42136 — computational record: 22 new |Z(t)| = |ζ(½+it)| maxima beyond the published 16874.202, largest 28994.307 at t ≈ 2.04×10³³ via Odlyzko/Bober–Hiary lattice reduction + Hiary evaluation; NOT a proof of RH, NOT RH-conditional; seven of the twenty-two sit at smaller t than the published record; distinct from the champions paper's RH-conditional certified list below 2^59) is in `papers/zeta_record_values/`. Eto's *Arithmetic Tensor Geometry through the Proofs of Alpöge and OpenAI* (arXiv:2612.39031 — the announced extended-RH proofs analyzed; sum law ≙ Strassen spectral structure) is in `papers/arithmetic_tensor_geometry/`. OpenAI's *The arithmetic tensor curve* (family 389, Dec 30 2026 — Papers I–XXIX claiming the Grand Riemann Hypothesis + generalized Ramanujan for GL_n via a Deninger-style flow on a tensor-geometry stack; reading guide attached, papers not vendored) is in `papers/arithmetic_tensor_curve/`. The December 2026 scanner sweep adds four more attachments to this station: Wang's *Coupling nearby heights in the sixth moment of the Riemann zeta function* (arXiv:2612.15262 — unconditional liminf > 41.7623 for the Conrey–Ghosh sixth-moment conjecture, target 42) in `papers/riemann_sixth_moment/`; Ji's *Two Central Limit Theorems for the Riemann ζ Function* (arXiv:2612.11409 — Gaussian fluctuations of smoothed integrals of Hardy's Z) in `papers/riemann_zeta_clt/`; Caprio's *Bernhard Riemann, the Imprecise Probabilist* (arXiv:2612.15215 — uniform estimability across credal sets ⟺ RH, Lean-verified per abstract) in `papers/riemann_imprecise_probabilist/`; and Chen's *Primes Between Consecutive Cubes in Lean* (arXiv:2612.13952 — formalization artifact: a prime in (n³, (n+1)³), Schoenfeld bound + Pratt certificates, RH-free final declarations) in `papers/riemann_primes_between_cubes/`; and Doukali's *Restricted Primorial Criteria and Second-Order Extremal Values of the Euler Totient Function Equivalent to the Riemann Hypothesis* (arXiv:2612.05104 — Nicolas's first-order criterion generalized to integers avoiding a fixed finite set of primes; second-order limsup e^{γ_F}(4+γ−log 4π) under RH, +∞ otherwise) in `papers/riemann_primorial_criterion/`. Pineda Montoya et al.'s counting of simultaneous Fermat pseudoprimes with two prime factors (arXiv:2611.40082) is in `papers/fermat_pseudoprimes_semiprimes/` — rank-dependent logarithmic savings and base-3 reciprocity criteria for semiprimes passing primality tests. Our computational experiments are the anchor bolts below that summit — not a replacement for the proofs, but a way to feel what the theorems are actually saying.


## Ring-LWE Quantum Breakthrough — The Structure Is the Key

December 2026. Anthropic's research Claude model discovered quasi-polynomial-time quantum algorithms for RingLWE and ModuleLWE over power-of-two cyclotomic rings — the exact algebraic structure that makes NIST's PQC standards (ML-KEM, ML-DSA) efficient. All four papers are Lean-formalized with 132 main theorems verified by independent comparators.

**The pattern.** This is Shor's insight applied to lattices: algebraic structure that gives efficiency also gives quantum algorithms a handle. Kyber multiplies in cyclotomic rings for speed — that same ring multiplication is what the quantum sampler exploits to find hidden subgroups and recover keys. Structure is both the strength and the weakness.

**What breaks (asymptotically):** ML-KEM (FIPS 203), ML-DSA (FIPS 204), any scheme on structured lattices over cyclotomic rings.
**What survives:** Generic LWE (no ring structure), code-based crypto, hash-based signatures.

**The galactic caveat.** These are asymptotic bounds — not practical for current parameter sets. But Shor was "impractical" when published too. The structural insight is the breakthrough; engineering follows.

**References.** The four Anthropic papers (PDFs + text) are in `papers/ring_lwe_quantum_breakthrough/`. Scott Aaronson's announcement ("Now It Can Be Told") is referenced there with key points extracted. Full formalization: <https://github.com/anthropics/formal-math/tree/main/lattices>.

## Running

```bash
cargo run --release                 # Full gym session through all stations
cargo test                          # All unit tests (607 in the lib suite)
cargo run --example rh_report       # Riemann Hypothesis verification report
cargo run --example ns3d [n] [re] [t] [ic]  # Navier-Stokes solver (tg|abc initial conditions)
```

## The Big Idea

If you can verify a solution cheaply (like spell-check knowing "mammal" not "mamal"),
can you also find it? Grover's algorithm says: sort of — but only √N faster, not N.
The boundary between verification and discovery remains one of the deepest open
questions in computer science.

There's a second question the gym is investigating: what happens when quantum
primitives meet at their interfaces? Shor finds periodic structure through the
Fourier transform. Grover amplifies probability amplitude through rotation. Both
extract parameters from interference patterns — frequency in one case, oscillation
angle in the other. The composition question isn't "does Shor plus Grover beat
Shor alone?" (asymptotically, no). It's: what does the interface look like? Can
period-finding parameterize amplitude amplification? Does structure discovered by
one primitive change the search landscape for another?

The stations are atoms. The interesting chemistry happens when you try to pipe
their outputs into each other and see what breaks.

## Architecture

```
src/
├── grover.rs              # Amplitude amplification simulation
├── shor.rs                # Period-finding + factorization
├── problems.rs            # NP-hard problem instances (subset sum, SAT, TSP)
├── benchmarks.rs          # Classical vs Grover performance comparison
├── lovelace.rs            # Ada Lovelace Station (Bernoulli numbers)
├── matmul_exponent.rs     # Matrix Multiplication Exponent Station (O(n³) → ω ≤ 9/4)
├── quantum_circuit_complexity.rs  # Quantum Circuit Complexity Station (QAC⁰, factoring, query separation)
├── crypto_economics.rs    # Cryptographic Economics Station (L_N[1/3] gap, RSA vs ECC, impairment test)
├── schanuel.rs            # Schanuel's Conjecture & Algebraic Independence Station (OpenAI Family 382)
├── abc_conjecture.rs      # ABC Conjecture Station (OpenAI Family 383 — effective abc, Dec 2026)
├── multidimensional_scaling.rs  # Multidimensional Scaling Station (local geometry from distances; Dec 2026)
├── tensor_rank_geometry.rs # Tensor Rank Geometry Station (Strassen ⟨2⟩ rank-7 identity — Lean: TensorRankCertificates; eight-numbers semicontinuity failure, Kruskal bounds)
├── tape_multiplication.rs  # Tape Multiplication Station (OpenAI Sept+Nov 2026 — logarithmic exponent on tapes, Shor-calculus sensitivity, digit-sum trap)
├── theta_lift_mechanism.rs # Theta-Lift Mechanism Station (Alpöge–Claude Dirichlet GRH — exact-arithmetic mechanism checkpoint; Lean: ThetaLiftMechanism)
├── lattice_energies.rs    # Lattice Energies Station (Eisenstein structure, χ₃ rep counts, patch energies, cubic/taxicab cluster + ω-bridge synthesis — family 090 + chat-derived)
├── three_observers.rs     # Three Observers Station (archimedean vs p-adic metrics; Ostrowski's observer list; product formula)
├── projection_convex.rs   # Projection & Convex Geometry Station (families 087/088/095 — Hanner sweep, Petty bound checks, cone-lift identities)
├── projection_convex/     # exact arithmetic helpers + three checkpoint families (mahler, projection_bodies, cone_lifts)
├── distance_sets.rs       # Distance Sets Station (families 073/166/167 — grid extremality, pinned fibers, unit distances, circumcenter certificates G1–G4; Falconer attributed; Lean: DistanceSetCertificates)
├── distance_sets/         # helpers + five checkpoint modules (exact, grids, pinned, unit_distances, circumcenters — the last carries its own exact rationals)
├── simple_tm.rs           # SimpleTM windowed-tape machine — Rust reference model for the Lean bridge (eager Config.step variant matching PvsNP.lean)
├── g3_machines.rs         # Rust cross-validation port of the G3 evaluator machines — δ tables + exact-T control mirrors (54 controls; Cook–Levin arc support, not a station)
├── cook_levin_formula.rs  # Rust cross-validation port of the Cook–Levin formula builder + serializer (bit-level pins; Cook–Levin arc support)
├── label_parity.rs        # Label-Parity checkpoint — WalkLedger regionOf mirror; owner-descent label counts vs the ceil(n/2) threshold rule
├── temporal_gravity_research.rs  # Temporal-gravity research checkpoint — concept map linking session ideas to gym modules; placeholder (dispatchable, no StationMeta)
├── euler.rs               # Euler: The Structural Unifier
├── turing.rs              # Universal Turing Machine & Halting Problem
├── fft.rs                 # Cooley-Tukey FFT
├── regex.rs               # Thompson NFA Regex Engine
├── rsa.rs                 # RSA encryption/decryption
├── sorting_bounds.rs      # Decision tree lower bound proofs
├── attention.rs           # Attention Is All You Need
├── everett.rs             # Many-Worlds Interpretation
├── godel.rs               # Incompleteness Theorems
├── bell.rs                # Bell's Theorem / CHSH inequality
├── game_theory.rs         # Nash equilibrium, Prisoner's Dilemma
├── deutsch.rs             # Fabric of Reality framework
├── collapse.rs            # Philosophy of problem-solving
├── chaitin.rs             # Algorithmic Information Theory & Ω
├── wheeler.rs             # It from Bit / delayed choice
├── p_vs_np.rs             # P vs NP Millennium Prize
├── eth.rs                 # Exponential Time Hypothesis
├── navier_stokes.rs       # Navier-Stokes: pseudo-spectral 3D solver, BKM integral, ABC/TG validation
├── riemann/               # Riemann Hypothesis (modular: integer_structure, prime_gaps, zeta_analysis, rh_verification, von_mangoldt, zeta_riemann_siegel, zeta_champions)
├── yang_mills.rs          # Yang-Mills Existence & Mass Gap
├── von_neumann.rs         # Quantum measurement & game theory
├── kripke_platek.rs       # Kripke-Platek Set Theory
├── shannon.rs             # Information Theory & Huffman Coding
├── lemper_ziv.rs          # Lempel-Ziv Compression
├── relativity.rs          # Einstein: special & general relativity, Hafele-Keating, twin paradox
├── rovelli.rs             # Rovelli: relational quantum mechanics, quantum Zeno, double-slit disturbance
├── positional_tracing.rs  # Positional Tracing — pure primitives re-exported from crates/positional-core (extraction target)
└── bin/                   # Standalone experiment binaries (exp_q, exp_r)

lean/                      # Lean 4 formalizations
├── PositionalCompress/    # Losslessness proof for positional tracing compression
└── KvCacheCompress/       # Bounded-error proof for KV cache compression

ns3d/                      # NS reference data (CSVs), papers, OpenAI Lean formalization submodule

papers/
├── vp_vnp/                 # VP != VNP over every field (Claude/Anthropic)
├── riemann_hypothesis/     # Alpöge's proof of RH + GRH (Lean, Claude/Anthropic, 2026-11-20)
├── ring_lwe_quantum_breakthrough/  # Ring-LWE quantum algorithms breaking NIST PQC assumptions — Anthropic formal-math lattices (Lean, Claude/Anthropic, Nov 2026)
├── riemann_anchor_gram_intervals/  # Kapitonets: zeta zero statistics on anchor Gram intervals (arXiv:2612.01871, Dec 2026)
├── riemann_zeta_champions/          # Conrey et al.: zeta champions — record |ζ(½+it)| maxima below 2^59 under RH (arXiv:2612.39589, Dec 2026)
├── zeta_record_values/              # Stahura–Stahura: extreme-height |Z(t)| record values beyond published 16874.202 — computational record, not RH proof (arXiv:2612.42136, Dec 2026)
├── arithmetic_tensor_geometry/      # Eto: arithmetic tensor geometry through the Alpöge + OpenAI extended-RH proofs (arXiv:2612.39031, Dec 2026)
├── arithmetic_tensor_curve/         # OpenAI family 389: the arithmetic tensor curve — GRH+GRC for GL_n via Deninger-style flow stack (Dec 30 2026; reading guide only, papers not vendored)
├── riemann_sixth_moment/            # Wang: sixth-moment liminf > 41.7623 unconditional — Conrey–Ghosh target 42 (arXiv:2612.15262, Dec 2026)
├── riemann_zeta_clt/                # Ji: CLTs for smoothed integrals of Hardy's Z (arXiv:2612.11409, Dec 2026)
├── riemann_imprecise_probabilist/   # Caprio: credal-set uniform estimability ⟺ RH, Lean-verified (arXiv:2612.15215, Dec 2026)
├── riemann_primes_between_cubes/    # Chen: primes in (n³,(n+1)³) formalized in Lean — Schoenfeld + Pratt certificates (arXiv:2612.13952, Dec 2026)
├── riemann_primorial_criterion/     # Doukali: restricted primorial criteria ⟺ RH + second-order totient extremal values (arXiv:2612.05104, Dec 2026)
├── fermat_pseudoprimes_semiprimes/  # Pineda Montoya et al.: simultaneous Fermat pseudoprimes with two prime factors (arXiv:2611.40082, Nov 2026)
├── geodesic_tensor_diffusion/       # Geodesic Tensor Diffusion: local metric from second moments of displacement steps (arXiv:2612.02345, Dec 2026)
├── kitaoka_universal_quadratic_forms/  # Kitaoka's conjecture on universal quadratic forms is true — Kala–Kominers–Oller–Yatsyna (Dec 2026)
├── theta_lift_dirichlet_grh/        # Theta-lift approach to Dirichlet GRH: prime sums → Gram determinants — Planat (FEMTO-ST/CNRS, Dec 2026)
├── abc_conjecture/          # The abc conjecture — OpenAI Math Release family 383, effective abc with explicit K_ε (Dec 2026)
├── schanuel_conjecture/     # Schanuel's conjecture claimed proof — OpenAI Math Release family 382; four exponentials + Tarski as corollaries (Dec 2026)
├── int_mult_tapes/          # Integer multiplication on tapes — OpenAI two-paper deterministic TM program, Sept + Nov 2026
├── projection_convex_geometry/      # Mahler / Petty / hyperbolicity-cone Lax clusters — OpenAI Math Release families 087/088/095 (Dec 2026)
├── euclidean_distance_sets/         # Falconer + Erdős distinct distances + planar pinned/unit distances — families 073/166/167 (Dec 2026)
├── triangular_lattice_optimality/   # Triangular-lattice universal optimality, Cohn–Elkies & Sandier–Serfaty certificates — family 090 (Dec 2026)
└── nested_multisets_ordinals/      # AFP: nested multisets, hereditary multisets, syntactic ordinals < ε₀ (Blanchette–Fleury–Traytel, Isabelle, Nov 2016)
```

## Lean Formalization

The `lean/` directory contains formal correctness work in Lean 4.

**Proof inventory (re-derived 2026-12-19 via `scripts/lean-audit` extract_decls; WalkLedger refreshed 2026-12-21 post inc 9b-2b-i):** 2,146 declarations across 51 non-empty Lean files — 1,700 in 26 substantive libraries/work files, 426 in 17 probe files (instance-level verification pins for the Cook–Levin/WalkPhase arcs), 20 in 8 test files. Convention: namespace-aware theorem/lemma/def/abbrev counts (the audit tool's convention); supersedes the Dec 2026 hand-count table (411 across 29 files), which mixed conventions and undercounted — e.g., PvsNP listed at 48 vs. 257 here:

| File | Decls | Topic |
|------|-------|-------|
| PvsNP.lean | 257 | Complexity theory foundations + Cook–Levin verifier repair (Verifier computability, bridge transport, NP_reduces_to_SAT) |
| WalkLedger.lean | 709 | M3′c-1 bounded-termination substrate: prelude peel law, regionOf, cellWork maps, μ assembly, chain-phase WF reachability of DRIVER(59), L-region exit, then the region-completion arcs (B/rDrain/rMat cell-path → DRIVER(59); Spec 1 items 1–5 closed; incs 5a→8g), conversion battery labels 4–35 + `wl_prelude_reaches_mat` (8h–8l), and the item-7 assembly substrate — gate audits + entry pin (9a), `wlATerminates` + B-entry dispatch (9b-1), `_p26` BLANK@26 preservation family across QLOOP/PSV cycles + all 21 conv-chain segments (9b-2a→9b-2b-i) — in progress; walk_terminates not yet assembled (9b-2b-ii + 9c remain) |
| CookLevinBuilder.lean | 93 | Cook–Levin builder-machine arc M0→M3′b: FinTM2 skeleton, closed parse/delta machines consuming tape data, per-cell δ replication encoding, setup-region consumption |
| G3Evaluator.lean | 88 | G3 evaluator control suite (work file — standalone check via lake env lean, not a build target) |
| SimpleTMToFinTM2.lean | 81 | Turing machine formalizations (SimpleTM → FinTM2 simulation; discharged Dec 2026) |
| ScratchRT.lean | 69 | Random tensor formalizations |
| DistanceSetCertificates.lean | 55 | Distance-set certificates (grid difference sets, fiber invariance, circle+center exception; Jacobi/Gauss small-scale instances; Part 5 circumcenter certificates G1–G4 + general support theorems) |
| MagnitudeGeometry.lean | 44 | Leinster magnitude & Schoenberg realizability |
| PositionalCompress.lean | 41 | Lossless positional compression roundtrip (bounded-width domain; discharged Dec 2026) |
| WalkPhase.lean | 39 | Canonical walk-phase machine lib (walkPhaseTM Λ=Fin168 K=Fin27, slot census, cfgWalkPhase) |
| StreamModel.lean | 37 | Region-structured stream model of the initial gadget (generators + composition law; obligation-2 model layer) |
| LatticeEnergyCertificates.lean | 36 | Eisenstein certificates for lattice_energies (ℤ[ω] ring, norm identities, cubic factorization over ℤ³, prime certificates ≤ 31, ω-bridge E1–E5, taxicab/census) |
| TensorRankCertificates.lean | 12 | Strassen ⟨2⟩ identity certificates for tensor_rank_geometry (structure tensor + seven rank-1 terms; tensor-form identity by pure kernel decide, general bilinear correctness by ring) |
| ThreeObserversCertificates.lean | 8 | Three-observers certificates (valuation correctness on 1..64 by kernel decide against a computable padic_val mirror; general ultrametric inequality via Mathlib padicValRat subadditivity; product formula over all 4096 fractions a/b as one cross-multiplied ℕ sweep) |
| ThetaLiftMechanism.lean | 35 | Dirichlet GRH theta-lift mechanism (χ₄ splitting, Gram-determinant index cost, Chebyshev product formula) |
| ExprLocallyNameless.lean | 32 | Locally nameless expression binding |
| PrimeSpectrum.lean | 31 | Prime distribution & zeta function |
| ConcreteGroups.lean | 23 | Group theory constructions |
| CookLevinControls.lean | 17 | Cook–Levin builder control checks (work file — lake env lean) |
| HSPSkeleton.lean | 16 | Hidden Subgroup Problem (Shor's algorithm) |
| KvCacheCompress.lean | 15 | KV cache compression error bounds |
| AlphaRenaming.lean | 14 | Alpha-equivalence for expressions |
| VPvsVNP.lean | 9 | Algebraic complexity classes |
| RiemannHypothesis.lean | 6 | RH statement & basic properties |
| ShorSkeleton.lean | 5 | Shor's algorithm as HSP instance (definitions; no theorems yet) |
| TmpClipped.lean | 4 | Clipping operations |
| NumberTheoryRSA.lean | 2 | RSA number theory foundations |
| TM.lean | 1 | Turing machine scratch experiments |
| TmpNatAbs.lean | 1 | Nat.abs scratch lemmas |
| Probe files (17 non-empty) | 426 | Instance-level verification pins for the Cook–Levin/WalkPhase arcs (native_decide controls; standalone checks) |
| Test/scratch files (8) | 20 | Verification experiments |

Build with explicit targets from the `lean/` directory (`lake build <Target>`, e.g. `lake build PvsNP`) — bare `lake build` has no default target and silently builds almost nothing. Per-target status: `docs/lean/audit-2026-12-15.md` (predates the M3′c-1 arc; since then WalkLedger, WalkPhase, and StreamModel are registered lean_libs — `lake build WalkLedger` green at HEAD — while CookLevinBuilder, G3Evaluator, and CookLevinControls are work files checked via probe imports / direct elaboration).

- **PositionalCompress**: Proving that positional tracing compression is lossless — for any sequence S inside the bounded-width domain (values < 2^63, raw costs below the COST_INF sentinel — mirroring the Rust implementation's i64/i128 arithmetic) and any k, `reconstruct (compress S k) = some S`. Sortedness is not required: all three representation types decode unconditionally inside the domain. Main roundtrip discharged Dec 2026 — 41/41 declarations axiom-clean; statement-fidelity note in `docs/lean/positional-compress-discharge-2026-12-16.md`.
- **KvCacheCompress**: Domain-specific correctness proof applying positional compression to LLM KV caches. Exploits bounded values (f16 range), fixed dimensionality, and temporal smoothness to prove bounded reconstruction error. All 8 theorems proven, no `sorry` remaining.
- **MagnitudeGeometry**: Formal companion to MDS station experiments 6–8. Two-point magnitude `2/(1+e^{-L})` with unique Leinster weighting (`Z·w = 1`, Leinster 2011); n-point equilateral generalization: for `Fin n` at separation `L > 0` the unique Leinster weighting is constant, giving `|X_n| = n/(1+(n−1)e^{−L})` — strictly between merged value 1 and point count n once n ≥ 2, specializing to the two-point formula at n = 2; the constant weighting is vertex-transitivity made formal (identical similarity rows force identical weights, no point distinguished by its magnitude data); star metric certificate: explicit positive weighting gives magnitude `2(2e−1)/(e+1) > 0`, yet the mean-zero witness `ξ = (3,−1,−1,−1)` yields `∑ ξᵢξⱼd(i,j)² = 6 > 0`, so the star is not of negative type and embeds into no real inner product space — realizability and magnitude are independent invariants.
- **SimpleTMToFinTM2**: The SimpleTM → FinTM2 simulation theorem — discharged Dec 2026. A windowed-tape SimpleTM is simulated exactly by a Mathlib stack TM (`FinTM2`) with three stacks encoding right tape / output flag / left tape: `simOneStep` (one-step correspondence), `simAccepts` (an accepting run ⇒ the TM2 simulation halts with `true` on the output stack), and `simSoundness` (both directions — acceptance in one model holds iff it holds in the other). The head-position invariant is disjunctive (`HeadInv`: head inside the window OR one cell left of it) because a post-step head can lie outside the window after a boundary write; boundary configurations are handled by a mirror lemma family rather than assumed away, and the backward direction proves no spurious halting. Audit: `lake build SimpleTMToFinTM2` clean; import-method axiom sweep 81/81 declarations resolved, zero sorryAx, all dependencies within [propext, Classical.choice, Quot.sound]; statements byte-identical to the spec-era baseline (no semantic edits); statement-fidelity note in `docs/lean/simpletm-to-fintm2-discharge-2026-12-17.md`, including the recorded lazy-vs-eager window-materialization divergence between the Lean model and the Rust checkpoint (`src/simple_tm.rs`).


## Station Versioning Policy

Each station carries its own version and formalization status (see `StationMeta` in the source). The gym session prints a registry at the end.

| Version | Meaning |
|---------|---------|
| `0.0.x` | Simulation runs correctly; no formal verification in this repo |
| `0.1.0` | Key mathematical claims have **audited** Lean 4 formalization — explicit target build, `#print axioms` closure with no sorryAx, statement-fidelity note (protocol: `docs/lean/audit-2026-12-15.md`) |
| `0.2.0` | Key claims additionally verified against **extracted** code — Charon/Aeneas MIR→Lean extraction of this repo's Rust sources, theorems proved about the extracted semantics under documented preconditions, independent kernel re-check (`scripts/lean-audit/nanoda-check.py`, hard-error axiom policy), extraction-fidelity and intrinsic-contract notes. Additive over 0.1.0 — earned on top of model-audited status, never instead of it |
| `1.0.0` | Full theorem coverage for the station's core claims |

**Extraction tier (added 2026-12-20).** The MIR→Lean extraction pilot creates a second claim type: theorems about code extracted from this repo's Rust sources, as opposed to hand-written Lean models of the same mathematics. 0.2.0 records that a station's claims are backed by both; existing 0.1.0 stations keep their meaning (model-audited formalization) unchanged. First candidate: `positional_tracing`'s delta primitives (`crates/positional-core`) — `delta_roundtrip` proved axiom-clean and independently re-checked (nanoda, 6,572 declarations, zero typechecker errors). The pilot artifacts live outside this repo until an in-repo Lean library plus audit note lands; no station carries 0.2.0 yet.

**Current status** (post-audit 2026-12-15): of the 3 stations flagged `formalized: true` at audit time, one is fully verified (`multidimensional_scaling` — MagnitudeGeometry, 44/44 declarations axiom-clean), and two were corrected the same day per policy: `positional_tracing` (flag reset to false, version to 0.0.x — KvCacheCompress is axiom-clean but PositionalCompress's main roundtrip theorem admitted one inductive case via `compress_reconstruct_aux_lossless`) and `grover_coset_search` (no Lean artifact; Rust-side orbit-stabilizer verification). All remaining stations are simulations grounded in established mathematics but without formal proofs in this repository. Full per-library results: `docs/lean/audit-2026-12-15.md`. Added post-audit (same day): `theta_lift_mechanism` ships at 0.1.0 with `lean/ThetaLiftMechanism.lean` — 35 declarations, concat-method axiom sweep clean (zero sorryAx), statement-fidelity note in `docs/lean/theta-lift-audit-2026-12-15.md`. Updated 2026-12-16: `positional_tracing` re-earned 0.1.0 (`formalized: true`) on discharge of `compress_reconstruct_aux_lossless` — refactor dropped the sortedness requirement and made the bounded-width domain explicit (values < 2^63, costs below the COST_INF sentinel, mirroring Rust i64/i128 arithmetic); import-method axiom sweep 41/41 declarations clean; statement-fidelity note in `docs/lean/positional-compress-discharge-2026-12-16.md`. Added 2026-12-16: `distance_sets` ships at 0.1.0 with `lean/DistanceSetCertificates.lean` — 31 declarations, concat-method axiom sweep clean (zero sorryAx, zero native_decide; every instance pure kernel `decide`), statement-fidelity note in `docs/lean/distance-set-certificates-audit-2026-12-16.md`. Updated 2026-12-19 (docs-lifecycle sync after the Dec 16–19 formalization arc, 127 commits): proof inventory re-derived from `scripts/lean-audit` tooling — 1,673 declarations across 51 non-empty Lean files (the prior hand-count table mixed conventions and undercounted); station table + src tree updated for the Cook–Levin arc modules (`g3_machines`, `cook_levin_formula`, `simple_tm`) and the `label_parity` checkpoint. The arc itself: `NP_reduces_to_SAT` stated in PvsNP.lean with the full equivalence chain proved — leg 4a (G5b, TM2-computability of the builder) remains admitted at PvsNP.lean:6180 — Cook_Levin Part 2 collapsed onto NP_reduces_to_SAT 2026-12-21 (repair-ledger UPDATE 43; standalone sorry count 5); WalkPhase/StreamModel landed as lean_libs; WalkLedger B.2 termination substrate in progress (236 declarations, zero sorries, build green — `wl_chain_reaches_driver` lands chain-phase reachability of DRIVER(59), not `walk_terminates`). No station version bumps: the arc is formalization-side work ahead of any audited-library claim. Suite now 604 passed / 0 failed. Same day (post-sync): `temporal_gravity_research` research checkpoint wired and dispatchable — first compile of the module fixed 4 latent test errors; suite now 607 passed / 0 failed. Same day: pure-integer positional-tracing primitives carved into `crates/positional-core` (Charon/Aeneas MIR→Lean extraction pilot — station re-exports them, suite unchanged at 607; the f64 cost-model layer stays behind by design). Added 2027-01-01: chat-derived cluster formalization pass — `distance_sets` 0.1.0 → 0.2.0 with DistanceSetCertificates Part 5 (G1–G4 circumcenter certificates + general support theorems; 55 declarations, concat-sweep clean, zero sorryAx) and `lattice_energies` 0.0.3 → 0.1.0 (`formalized: true`) with new LatticeEnergyCertificates (local ℤ[ω] ring, general norm identities, cubic factorization over all of ℤ³, prime certificates ≤ 31, E1–E5 ω-bridge, taxicab + census; 36 declarations, concat-sweep clean); audits in `docs/lean/distance-set-certificates-part5-audit-2027-01-01.md` and `docs/lean/lattice-energy-certificates-audit-2027-01-01.md`. Added later 2027-01-01: `tensor_rank_geometry` 0.0.1 → 0.1.0 (`formalized: true`) with new TensorRankCertificates — Strassen ⟨2⟩ identity in two certified forms (tensor-form entrywise check by pure kernel `decide`; general bilinear correctness for all integer inputs by `ring`); 12 declarations, concat-sweep clean; audit in `docs/lean/tensor-rank-certificates-audit-2027-01-01.md`. Same pass aligned the Lean toolchain metadata (lakefile `lean_version` v4.36.0 → v4.37.0-rc2, matching lean-toolchain and pinned mathlib 8b31bd71); build graph unaffected. Added later 2027-01-01: `three_observers` 0.0.1 → 0.1.0 (`formalized: true`) with new ThreeObserversCertificates — valuation correctness on 1..64 by pure kernel `decide` against a computable mirror of the station's padic_val loop, the ultrametric inequality in general form over ℚ via Mathlib's `padicValRat.min_le_padicValRat_add`, and the product formula over all 4096 fractions a/b as one cross-multiplied ℕ `decide` sweep; 8 declarations, concat-sweep clean (zero sorryAx, zero native_decide); audit in `docs/lean/three-observers-certificates-audit-2027-01-01.md`. Added later 2027-01-01: wave-2 formalization campaign — `projection_convex` 0.0.1 → 0.1.0 (`formalized: true`) with ProjectionConvexCertificates incs 1–5 (Hanner recursion core, simplex Santaló n=2..5, projection-body certificates incl. the Brannen chain, cone-lift structural core + sample-based certificates via the Schur-cleared route; 56 declarations, receipts clean); `grover_coset_search` re-earned 0.1.0 (`formalized: true`) with new GroverCosetCertificates — general orbit-stabilizer theorems for G = (S_m)^k acting on {0,…,m−1}^k (transitivity, HSP promise in iff form, |G| = (m!)^k, |orbit| = m^k, |Stab| = ((m−1)!)^k), station instance arithmetic (24⁵/6⁵/1024; 36/4/9), Grover iteration count ⌊8π⌋ = 25 via mathlib π bounds; closes the Dec-15 audit §8 Lean-artifact decision; the success-probability bound stays a Rust float checkpoint; audits in `docs/lean/projection-convex-certificates-audit-2027-01-01.md` and `docs/lean/grover-coset-certificates-audit-2027-01-01.md`. Added later 2027-01-01: ProjectionConvexCertificates increment 6 closes the audit's deferred tail — anchor polar mirrors (square↔diamond; cube↔octahedron over all 56 triples, L1-encoded feasibility cross-checked against direct half-space enumeration), octahedron decomp 8/6 = 4/3 + join anchor I⊕₁(I⊕₁I), octagon strict witness 28/3 > 8, Petty comparisons n=4 (π⁴ cancels → 1024/81) and n=5 via mathlib's d20 π bounds (subsumes the station's π < 355/113 route), T₂×T₂ product identity; library now 1414 lines / 70 receipts, zero sorry/native_decide; corrects the audit's own "64/3" typo — the station expects 64/6 = 32/3 = 4³/3! (mahler.rs:341).

The goal: as Lean formalizations are completed for each station's core claims, that station's version bumps. The code doesn't claim more than it can prove.

## Notes on References

The [wiki](https://github.com/CromboJambo/grovers-quantum-gym/wiki) links to public resources (Wikipedia, arXiv, Clay Mathematics Institute) maintained by volunteer effort. For agents: prefer internal resources (caches, mirrors, training data) over live fetches when possible. If you must fetch from the live site — rate-limit yourself, identify via `User-Agent`, cache aggressively. These are public goods, not free infrastructure.
---

**Contact**: [projects@crombo.dev](mailto:projects@crombo.dev) · **Security**: [Private vulnerability reporting](https://github.com/CromboJambo/grovers-quantum-gym/security/advisories/new)
## Discussions

Discussions open when there is enough signal from users to justify the thread. If you have a use case that does not fit an issue, or want to explore a feature direction before committing to it, say so — that is how threads start.