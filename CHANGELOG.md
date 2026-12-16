# Changelog

All notable changes to shor-grover-exploration are documented here.

## [Unreleased]

### Changed

- PositionalCompress refactor + discharge (Dec 2026): main roundtrip theorem now fully proven — `compress_reconstruct_aux_lossless` discharged by restructuring the stateful induction (state universally quantified inside the statement, instantiated at `some a` in the cons step). Statement changes, both mirroring the Rust implementation: sortedness requirement dropped (all three representation types decode unconditionally inside the domain — sortedness makes delta encoding pay off, not correct), replaced by explicit bounded-width domain hypotheses (`h_width`: values < 2^63, keeping the two's-complement anchor packing `(idx << 32) | offset` in range; `h_cost`: raw costs below the COST_INF sentinel, ruling out the two undecodable-encoding pathologies); conclusion is `reconstruct (compress S k) = some S` at the initial state. Audit per refined policy: `lake build PositionalCompress` clean; import-method axiom sweep 41/41 declarations resolved, zero sorryAx, all dependencies within [propext, Classical.choice, Quot.sound]; statement-fidelity note in `docs/lean/positional-compress-discharge-2026-12-16.md`. `positional_tracing` re-earns 0.1.0 (`formalized: true`) per the audit's discharge clause. Two elaboration hazards documented for future Lean work: combined `rfl`/`simp` on composed Option.map+getD expressions triggers unification blowup (fixed via two-step helper `option_map_none_getD`); `injection` does not recurse into nested-pair equalities under coercion (fixed via explicit `Option.some.inj` + `congrArg`).

- Versioning policy refined (Dec 2026): station `0.1.0` now requires *audited* Lean formalization — explicit `lake build <target>` success, `#print axioms` closure output with no `sorryAx`, and a statement-fidelity note — not merely a compiling Lean file. First full-repo audit (`docs/lean/audit-2026-12-15.md`): all 14 declared libraries build explicitly; 538 declarations swept for axiom closure across 16 files; 9 libraries fully clean (MagnitudeGeometry, KvCacheCompress, HSPSkeleton, AlphaRenaming, ExprLocallyNameless, PrimeSpectrum, ConcreteGroups, NumberTheoryRSA, ShorSkeleton); PvsNP's 5 admits tracked under the G3 repair plan; PositionalCompress main theorem admits via its aux lemma; `grover_coset_search`'s `formalized: true` flagged as an overclaim (no Lean artifact cited). Build instructions corrected (bare `lake build` has no default target); ShorSkeleton inventory row corrected (4 definitions, 0 theorems).

### Fixed

- `simple_tm` stack simulation: fixed a convention mismatch in `StackSim::step` that kept both cross-check tests red. The method read the head symbol from `right_stack.first()` — positional-order convention (index 0 = head cell, matching `from_config`, `right_tape_stack`/`left_tape_stack`, and the cross-check's probe reconstruction) — but mutated via `pop()`/`push()` at the vector tail (LIFO convention where tail = head cell). The two conventions coincide only when the right stack holds exactly one element, so a write-same mover TM with length-1 input survived its first step by accident and then desynchronized: written symbols landed on the wrong end, and R moves carried the farthest known cell (or blank) onto the left stack instead of the head cell. Rewrote all mutation to positional order at index 0: the write sets `right_stack[0]` — materializing it when the stack was empty so writes into unknown territory are not lost on R moves — R moves carry `right_stack.remove(0)` onto `left_stack.insert(0, …)`, and L moves take `left_stack.remove(0)` (or blank) as the new head cell, inserting it in front of the written cell. Added `test_cross_check_simulations_1n0n`: a crossing-off machine that writes distinct symbols and moves both directions, exercising the L branch with non-empty left stacks and real writes — territory the mover TMs never touch. The Lean mirror (`SimpleTMToFinTM2`) was not inspected in this change; its spec-completion item stays in the repair queue. Suite now fully green: 472 passed / 0 failed.

- `crypto_economics` station: fixed a double-logarithm bug in the L-function evaluation. `l_function(x, α, c)` computed `exp(c·(ln x)^α·(ln ln x)^(1−α))`, but every caller passed `x = ln N` (≈ 1418 for RSA-2048), so the formula evaluated `(ln ln N)^α` instead of the standard subexponential `(ln N)^α` — GNFS at RSA-2048 printed ~4e2 "operations" instead of ~10^35, and the polynomial row printed ln N rather than N. Renamed to `l_function_log(ln_x, α, c)` taking `ln N` directly (N = 2^2048 does not fit f64), with the convention documented in the docstring; corrected RSA-2048 scale numbers (GNFS ~10^35.2, Cogentic L[1/3,105] ~10^1921, polynomial 2^2048 = 10^616.5) and added a Shor-calculus sensitivity experiment contrasting the old buggy values with the corrected ones. Station output now self-consistent with its own "~10^1921 vs ~10^35" commentary.

- `grover_coset_search` station metadata corrected after the audit: `formalized` flag `true` → `false` (its verification is Rust-side orbit-stabilizer checks; no Lean artifact exists for it), version `0.2.0` → `0.0.1` per the refined policy (≥ 0.1.0 requires audited Lean formalization). README, wiki Station Versioning Policy page, and audit doc §3 updated in lockstep.
- `positional_tracing` station metadata reset per the refined policy: `formalized` `true` → `false`, version `0.1.0` → `0.0.1`. KvCacheCompress is axiom-clean (15/15 declarations), but PositionalCompress's main roundtrip theorem admits one inductive case (`compress_reconstruct_aux_lossless`) — the station re-earns 0.1.0 on discharge. Station notes preserve the clean-library fact.

### Added

- `three_observers` station (Dec 2026): one number line under three metrics — archimedean magnitude vs 2-adic/3-adic divisibility, the geometry Ostrowski's theorem (1916, Acta Math. 41:271–284) makes exhaustive: every nontrivial absolute value on ℚ is |·|∞ or some |·|ₚ. Six exact-arithmetic experiments (no floats): observer table for 0..64 with d₂ = 2^(−v₂), d₃ = 3^(−v₃); order-inversion counts between the archimedean and p-adic rulers over all pairs in 1..64; ultrametric certificates — strong triangle inequality verified on every triple for both p-adic observers while the archimedean observer violates it (weak-only geometry, e.g. x=0,y=1,z=2); product-formula sweep verifying |x|∞ · ∏ₚ|x|ₚ = 1 exactly for all 4096 fractions a/b with 1 ≤ a,b ≤ 64; ball comparison showing p-adic balls are arithmetic progressions (the radius-1/2 2-adic ball around 0 is every even number — 33 of 65 — while the archimedean radius-1/2 ball contains no positive integer); convergence contrast where 1+2^k collapses to 1 under |·|₂ and escapes under |·|∞. Display carries a compact historical lineage (Plato's cave → Alberti's window → Klein's Erlangen program → Poincaré/Einstein conventionality → Hensel/Ostrowski → Hasse–Minkowski local-global → Riemann/Berry–Keating primes-as-waves with Montgomery–Dyson GUE → Leibniz/Berkeley/Robinson transfer → Berkovich/Arakelov observers-as-points). Tests: valuations, Frac normalization/sign handling, hand-counted inversion counts (14 inversions + 7 ties for 1..8 at p=2), ultrametric zero-violation assertions, product-formula sweep, ball membership, convergence exponents. Grows out of the theta-lift station's size-versus-divisibility mechanism and a thinking-out-loud thread on projective geometry, shadows, and "numbers speeding up and slowing down where we're not looking." Also lands the README row + tree entry for `lattice_energies`, which the Dec 2026 station commit missed (pre-existing doc gap).

- `lattice_energies` station (Dec 2026): triangular-lattice energy minimization (OpenAI Math Release family 090) — first of the three vendored geometry clusters operationalized. Four experiments under the finite-certificate discipline: (1) exact Eisenstein structure over ℤ[ω] — six minimal vectors enumerated (A₂ root system), norm multiplicativity N(αβ) = N(α)·N(β), shell counts r(n) = #{a²−ab+b²=n} vs square-lattice s(n) for n ≤ 24 cross-checked against the classical formula 6·Σ_{d|n} χ₃(d) (χ₃ = Kronecker symbol of discriminant −3 — plays the role χ₄ plays in the theta-lift station), exact-rational Gram determinant det G = 3/4 and dual minimum norm² 4/3 attained at exactly 6 vectors; (2) the atomic certificate's node set — residues mod 36 representable by m²+mn+n² (15 of 36: {0,1,3,4,7,9,12,13,16,19,21,25,27,28,31}), the same predicate upstream `check_certificate.py` applies to interpolation nodes; every Eisenstein norm ≤ 200 has its residue in the node set, plus a scaling-compatibility sweep showing where the residue obstruction bites for b > 1; (3) Gaussian-mixture energies on finite density-matched patches (triangular vs square vs seeded-random, 225 points each, c = √(2/√3)): triangular strictly beats both at all t ∈ {0.25, 0.5, 1, 2} for a single Gaussian and a positive mixture — evidence consistent with universal optimality, explicitly scoped as finite-patch simulation (boundary effects; the theorem quantifies over ALL locally finite density-one configurations); (4) Cohn–Elkies sharpness π/(2√3) ≈ 0.9069 from exact hexagonal covolume² = 12, plus the certificate-obstruction analysis: f(0)/f̂(0) = 1/π for EVERY Gaussian in the family, and hitting 2/√3 would require √3 = 2π — so real certificates need sign-changing oscillatory auxiliaries (paper 04 builds two finite 20×20 interpolation blocks certified by outward interval arithmetic at G = 10⁶⁰ plus Bernstein coefficient bounds; upstream ships stdlib-only `check_certificate.py` + `CERTIFICATE.json`; not mirrored at this version). Thue/Hales packing optimality and the Coulomb minimality theorem retained as attributed inputs; lean/docs/090.md scope: Eisenstein integers and the universal-optimality statement formalized, energy certificates out of scope. 10 tests, all green; station ships at 0.0.1 `formalized: false` per the refined policy.

- Vendored three OpenAI Math Release clusters + drafted station plans (Dec 2026): `papers/projection_convex_geometry/` (families 087 Mahler volume products / 088 Petty projection bodies + Brannen counterexample / 095 hyperbolicity-cone Lax disproofs + exact SDP lift — 8 papers + Mahler reasoning trace), `papers/euclidean_distance_sets/` (family 073 Falconer distance conjecture all dimensions, family 166 higher-dimensional Erdős distinct distances — no Lean link as of the Dec 15 repo state, family 167 weak pinned planar distances + unit-distance power saving), `papers/triangular_lattice_optimality/` (family 090: triangular-lattice universal optimality, Cohn–Elkies sharpness π/(2√3), Sandier–Serfaty Coulomb minimality, atomic interpolation certificate — 4 papers). All from openai/math @ 2026-12-15 push; results generated by unnamed internal OpenAI models (~3h ChatGPT Pro thinking compute per result across ~4000 posed problems; "raw research data rather than polished academic papers") — attribution notes in each README record model/provider provenance, upstream citation format (`Author: OpenAI`), Lean verification status with scope quotes from `lean/docs/{073,087,088,090,095,167}.md`, and flagged discrepancies (Lax counterexample degree 16 vs 20; family-167 scope-doc ambiguity). Station plans drafted in `docs/station-plans/` (recommended build order: lattice-energy → projection-convex → distance-set); per the refined policy all three start at 0.0.x `formalized: false`, with 0.1.0 contingent on audited in-repo Lean for the stations' own finite-checkpoint claims (theta-lift precedent). No station code yet.

- `theta_lift_mechanism` station + `ThetaLiftMechanism.lean` formalization (Dec 2026): Planat exposition of Alpöge–Claude Dirichlet GRH (Nov 2026) — exact-arithmetic checkpoint of the size-vs-divisibility mechanism over ℚ(i), three parts mirroring the Rust station. Part 1: conductor-4 character χ₄ = (−4/·), Appendix A.2 table for n ∈ {2,…,16}, splitting criterion p splits ⟺ −1 is a square mod p proved for all odd primes (`ZMod.exists_sq_eq_neg_one_iff` + Legendre-symbol bridge — strictly stronger than the station's brute force over p ≤ 17), ramification at 2 via (1+i)(1−i) = 2. Part 2: projection P of Planat §5.3, orthogonal projected basis z₁, z₂ with Gram matrix G = diag(1/5, 4/5) and D = 4/25 (denominator 5² = index cost), rescaling det U = 5, general identity det(UGUᵀ) = (det U)²·D over any CommRing instantiated to 4; coefficient integrality a ≡ b (mod 5) proved for all integers (station brute-forces [−10,10]²). Part 3: Chebyshev product formula on the fixed determinant D₀ = det(T₀T₀ᵀ) = 1/225 with v₃(D₀) = v₅(D₀) = −2 via Mathlib `padicValRat` lemma chains, comparison determinants D₃ = 1/25, D₅ = 1/9 and ratios 1/9, 1/25, row corrections carrying v₃(det U₃) = v₅(det U₅) = 1. The station's two floating-point log checkpoints are replaced by exact content (D·5² = 4; valuations instead of |ln D₀ − (−2 ln 3 − 2 ln 5)| < 1e-9); the λ₄ excess table stays a floating-point checkpoint — its exact content is the formalized χ₄ values. Mechanism checkpoint only: theta construction and determinant lower bounds retained as attributed inputs (Rubinstein, Eto, Adriazola). Audit per refined policy: `lake build ThetaLiftMechanism` clean (zero errors/warnings, forced recompile); concat-method axiom sweep (module-system file) 35/35 declarations resolved, zero sorryAx, all dependencies within [propext, Classical.choice, Quot.sound]; statement-fidelity note in `docs/lean/theta-lift-audit-2026-12-15.md`. Station ships at 0.1.0 (`formalized: true`).
- `tape_multiplication` station (Dec 2026): OpenAI's two-paper deterministic multiplication program on fixed-alphabet multitape TMs. Paper 01 (Sept 23, "Integer multiplication below n log n"): O(n·(lg n)^(1−κ)) with κ = 2⁻¹⁸² — refutes the Schönhage–Strassen optimality conjecture for exact multiplication machines on tapes; in f64 `1.0 − κ == 1.0` exactly, so the improvement is below double precision at every physically reachable size (station measures ratio 1 − 5e-55 at n = 2^20 bits). Paper 02 (Nov 24, "The logarithmic exponent of integer multiplication on tapes"): worst-case n(1+log n)^(1/2+o(1)) time visiting O(n) cells; Theorem 1.2 gives Ω(n√log n) for every exact deterministic multiplier under variable-count Weak ETH — the log exponent ½ is conditionally optimal, and whether the exact O(n√log n) (no ε slack) is attainable remains open. Five experiments: measured schoolbook/Karatsuba limb-op ladder with local exponents → 1.99 / → 1.64 (Karatsuba's O(n) recombination adds are real head movement in tape accounting — K/S ratio only drops below 1 above ~100 limbs, 0.84 at 128); theoretical ladder including the Harvey–van der Hoeven unit-cost RAM row (explicitly flagged as shape comparison, not machine speed); Shor-calculus sensitivity — the entire tape program's best-case polylog gain moves the RSA-2048 GNFS-vs-cubic gap (~10^25.3 ops) by a factor of ~3.3 (25.3 → 24.7 in log10), and matching a cubic quantum circuit would require GNFS's exponent α to fall from 1/3 to α* ≈ 0.094 — the tape result moves it by exactly zero, so faster classical multiplication does not change Shor's calculus (the advantage is structural: period-finding vs number-field arithmetic); digit-sum trap — n ≡ S(n) (mod 9) verified on 21031 values, digital root leaks at most log2(9) ≈ 3.17 bits about N mod 9, and the dr = 8 class contains 3309 distinct semiprime factorizations below 10⁵ (a checksum shared by distinct factorizations cannot identify factors); conditional floor + tension note with the eth station — per the paper's own example a runtime of 2^O(v/log v) is consistent with variable-count Weak ETH, so even a verified subexponential refutation of full ETH at that speed would leave Theorem 1.2 standing (Theorem 1.1 is unconditional either way). Verification: pdftotext corrupts 'O(n√log n)' to 'O(n log n)' in paper 02's intro; all verbatim quotes checked against the LaTeX source (mathcommunity/oai-math-revised, build/intro.tex). Paper artifacts in `papers/int_mult_tapes/` (two PDFs + extracted text + upstream source READMEs). Not formalized in-repo (`formalized: false`, version 0.0.1 = simulation); Lean deformalization of the mod-9 checksum lemma listed as next work.
- `tensor_rank_geometry` station (Dec 2026): exact-arithmetic tensor decompositions. Three experiments: Strassen's ⟨2⟩ verified as an explicit rank-7 identity over random integer matrix pairs (i64 entrywise, no floating point); the eight-numbers tensor A = e₁⊗e₁⊗e₂ + e₁⊗e₂⊗e₁ + e₂⊗e₁⊗e₁ where {rank ≤ 2} fails to be closed — a rank-≤2 family (differences of two rank-1 tensors) converges to it exactly while rank(A) = 3, so no best rank-2 approximation exists and low-rank approximation is ill-posed for tensors (de Silva–Lim Thm 1 / Lemma 20); Kruskal identifiability bounds k_A + k_B + k_C ≥ 2r + 2 computed via exact rational Gaussian elimination (case A certifies identifiability, case B fails the criterion). Citations verified against CrossRef/arXiv: de Silva & Lim, SIAM J. Matrix Anal. Appl. 30(3):1084–1127 (2008), arXiv:math/0607647; Kruskal, Linear Algebra Appl. 18 (1977) 95–138; Strassen, Numer. Math. 13 (1969) 354–356. Not formalized in-repo (`formalized: false`, version 0.0.1 = simulation); Lean deformalization of the ⟨2⟩ identity and the semicontinuity expansion listed as next work.
- `multidimensional_scaling` station + `MagnitudeGeometry.lean` formalization (Dec 2026): Classical MDS — recovering geometry from pairwise distances alone (Torgerson double-centering + self-contained Jacobi eigensolver). Eight experiments probe what "position" means without an origin: line/plane recovery, the two-anchor bipolar trick that cancels perpendicular offset, naive magnitude-from-origin vs magnitude-to-the-whole-set, reflection ambiguity, Schoenberg realizability via the centered Gram spectrum, Leinster magnitude (solve Z w = 1 with Z_ij = e^−d), embedding dimension as Gram rank, and the independence certificate — the star metric has strictly positive Leinster magnitude yet is not of negative type. Lean formalization in `lean/MagnitudeGeometry.lean` (32 theorems, no sorry): two-point magnitude 2/(1+e^−L) with unique Leinster weighting; n-point equilateral generalization |X_n| = n/(1+(n−1)e^−L) — constant unique weighting for L > 0 (vertex-transitivity made formal), strictly between merged value 1 and cardinality n for n ≥ 2, specializing to the two-point formula at n = 2; star-metric independence certificate. Station bumped to 0.1.0 (`formalized: true`); experiment 6(d) numerically checkpoints the equilateral closed form (n ∈ {3,4,5}, weights constant).
- `abc_conjecture` station: The ABC Conjecture — Effective abc (OpenAI Math Release Family 383, preprint dated Dec 11 2026). Educational simulation of the claimed proof's consequences — Theorem A (effective bound c ≤ max{tow₆(10¹⁵·N), rad(abc)^(1+ε)} with computable K_ε for rational ε), Theorem B (moving binary forms ⇒ abc over every fixed number field), Theorem C (uniform heights on marked curves), Theorem D (exceptional dyadic intervals bounded by exp(exp(exp(10¹²/η)))). Experiments: exhaustive quality scan of all coprime triples a+b=c with c ≤ 10⁴ via an SPF radical table (top quality (1, 4374, 4375), q ≈ 1.568; empirical K_ε table; Theorem D dyadic-interval shadow), two exactly-verified sharpness families ((1, 2^m−1, 2^m) rules out exponents below 1; (1, 3^(2ʲ)−1, 3^(2ʲ)) has unbounded c/rad and rules out ε = 0, with LTE v₂ checks by modular exponentiation), Theorem A's tower threshold in log space, the Frey/Fermat chain upgraded from "finitely many" to explicit bounds, and squarefree counting (Granville 1998). Paper artifacts in `papers/abc_conjecture/` (preprint PDF + extracted text). Independent Lean rebuild by Andrew Sutherland (MIT): ClassicalABC/EffectiveABC/SharpHigherABC pass all checks; MinimalFourTermException fails only the comparator proof-term identity check. Not formalized in-repo (`formalized: false`, version 0.0.1 = simulation).
- `schanuel` station: Schanuel's Conjecture & Algebraic Independence (OpenAI Math Release Family 382, Dec 2026). Educational simulation of the claimed proof's consequences — Theorem 1.1 (trdeg bound), Corollary 1.2 (e, π, log π, e^π, π^e algebraically independent), Corollary 1.3 (four exponentials, prime logarithms), Corollary 1.4 (decidability of real exp field). Experiments: argument/exponential bookkeeping check in f64, integer-polynomial relation search with exact-relation control on (π, 2π), exhaustive degree-≤2 search on (e, π), sampled affine search on the five constants, and rational-rank shadow min |a + b·π| over growing denominators. Paper artifacts in `papers/schanuel_conjecture/` (preprint PDF + extracted text). Independent multi-kernel Lean re-verification by Andrew Sutherland (MIT) documented in station notes; not formalized in-repo (`formalized: false`, version 0.0.1 = simulation).

**Cryptographic Economics Station (`crypto_economics.rs`):**
- `show_crypto_economics_station()` — The negative value of security through obscurity in the post-P world.
- EXPERIMENT 1: Complexity gap analysis — why Google/Cogentic's L_N[1/3, 105] bound does not break RSA-2048 (same α=1/3 as GNFS, worse constant c).
- EXPERIMENT 2: Obscurity theater — all "custom" secret formats collapse to four regex shapes; naming conventions add cost, not security.
- EXPERIMENT 3: RSA (integer factorization) vs Bitcoin/ECC (elliptic curve discrete log) — different mathematical problems, one break does not imply the other.
- EXPERIMENT 4: Impairment test — which security controls survive if cryptographic hardness assumptions fail? Process-based controls survive; hardness-based ones face write-down.
- Primary sources cited: Aaronson blog (Nov 24-26), Nature explainer (Nov 26), Google Cogentic README, OpenAI preprints (VP≠VNP, ω≤9/4), Anthropic formal-math PR #51.

**Riemann Hypothesis Station — Shape Tests 8-11:**
- SHAPE TEST 8 (`shape_test_depth_constraint`) — Rigorous depth-dependent W/H constraint analysis. Model B (W/H depends on N_smooth) wins with slope -0.70, 67% variance explained by depth. Phase transition at peak 10-12 where variance collapses from ~2.3 to 0.94.
- SHAPE TEST 9 (`shape_test_edge_partition_and_mapping`) — Edge partition and distance mapping. Reveals layered dimension discovery: correlation connects at peak 20, edge structure at T=33, W/H stabilizes at peak 47. Strong level repulsion near peaks (all spacings < 0.5).
- SHAPE TEST 10 (`shape_test_perpendicular_grade`) — Perpendicular-to-grade protocol with fixed 100ft drill (half_window=5). Walks entire sequence in connected order, no near-peak cherry-picking. Finds perpendicular residual is almost entirely curvature measurement (corr=-0.83), orthogonal to slope (corr=-0.08).
- SHAPE TEST 11 (`shape_test_gradient_zero_finding`) — Gradient-based zero finding with Newton-like extrapolation and curvature validation. Found all 10 known zeros from diverse starting points using only local gradient + perpendicular drill. Distance-to-peak estimation functional (mean error 0.57 units).
- `two_sample_ks(a, b)` helper — Kolmogorov-Smirnov two-sample test for distribution comparison.

**Documentation:**
- `docs/riemann/shape-tests.md` — Complete documentation of all 11 shape tests, the 100-foot drill constraint protocol, drilling directions framework, and key results summary.

**Reference material:**
- `papers/vp_vnp/` — reference copy of *VP != VNP over every field* (Claude / Anthropic, 2026): paper PDF + extracted text + attribution/verification note. Proofs written by Claude (model), provider Anthropic; source `anthropics/formal-math` (PR #51).
- `src/p_vs_np.rs` station output now cites the paper with model/provider credit.

**Narrative:**
- Updated "The Big Idea" in README to frame the gym's active investigation: composition of quantum primitives at their interfaces (period-finding parameterizing amplitude amplification), not just individual algorithm demonstrations.

**ML Training Data Export (`ml_export.rs`):**
- `GymTrainingRecord` struct — structured record with station, timestamp, instruction, parameters, output, ground_truth, tags
- `to_sft_pair()` — converts records to (instruction, output) format compatible with QLoRA SFT pipeline
- `export_to_jsonl()` / `append_to_jsonl()` — write records as JSONL for the training-data-dump pipeline
- CLI flag: `--generate-training-data [PATH]` (default: /home/crombo/training-data-dump/gym_data/)
- **Grover station:** `grover_search_detailed()` + `generate_grover_training_records()` — 12 records across N∈{16,64,256,1024}, k∈{1,2,4,8} with probability curves and verified speedup ratios
- **Shor station:** `shor_period_detailed()` + `generate_shor_training_records()` — 14 records across N∈{15,21,35,55,65,91,143}, a∈{2,3,7} with modular exponentiation sequences, verified periods (a^r ≡ 1 mod N), and factor extraction
- **Harmonic rotation station:** `generate_harmonic_rotation_training_records()` — 8 records covering Euler-Mascheroni constant convergence (n=10..10000), log-spaced rotation points with e^(2π) ratio verification, and cumulative root product identity checks
- **Prime spectrum harmonic station:** `generate_prime_spectrum_training_records()` — 2 records: zeta-zero peak detection in prime power spectra (P/mean > 2 significance test) and harmonic phase computation for first 20 primes
- **Shor-Grover composition station:** `composition.rs` — the interface exhibit. `PeriodicStructure`, `AmplifiedState`, `ShorPeriodFinder`, `GroverAmplifier`, `PeriodBasedOracle`. Demonstrates why composing Shor's frequency-domain output with Grover's amplitude-space amplification is hard: converting period to oracle is trivial but makes Grover redundant; the real challenge is representing Fourier structure as rotation without already knowing the answer. 4 training records (direct composition + Grover period verification).
- Total: 40 training records per generation run, all with independently verifiable ground truth
- Updated `/home/crombo/training-data-dump/run_training_on_ftw3.sh` to auto-load gym_data/*.jsonl and handle both decision-making and gym data formats in `prepare_dataset()`
## [0.1.1] - 2026-11-23

### Added

**New Stations:**
- `relativity.rs` — Einstein's special relativity (time dilation with real velocity table from airplane to 99% c, Hafele–Keating experiment) and general relativity (gravitational time dilation, GPS correction factors)
- `rovelli.rs` — Rovelli's Relational Quantum Mechanics: quantum states as relationships between systems, no observer-independent state, thermal time hypothesis

**Formal Verification Infrastructure:**
- `lean/` directory with Lake project for Lean 4 formalization
- `PositionalCompress.lean` — formal specification of positional tracing compression algorithm including:
  - Core data structures (`RepType`, `EncodedElement`, `PositionalCompression`)
  - Greedy representation selection (raw/delta/anchor with cost functions)
  - Anchor packing/unpacking (two's complement, 64-bit offset)
  - Compression and reconstruction algorithms
  - Losslessness theorem statement: `reconstruct (compress S k) = S` for sorted S
  - Helper lemmas: decode correctness for all repr types, pack/unpack roundtrip, anchors-subset-sequence proof
  - Status: 1 remaining `sorry` in the core induction proof (cons case of stateful losslessness lemma)

**Documentation:**
- Per-station versioning with formalization tracking
- Contact and security reporting information
- Discussion policy note

### Changed

- Standardized license to Apache-2.0 across all documentation

## [0.1.0] - 2026-10-09

### Added

**Core Quantum Computing Stations:**
- `shor.rs` — Shor's algorithm for integer factorization
- `grover.rs` — Grover's search algorithm
- `deutsch.rs` — Deutsch and Deutsch–Jozsa algorithms
- `fft.rs` — Quantum Fourier Transform
- `rsa.rs` — RSA cryptosystem and its vulnerability to Shor's algorithm

**Mathematics & Computation Stations:**
- `turing.rs` — Turing machines and computability
- `godel.rs` — Gödel's incompleteness theorems
- `chaitin.rs` — Chaitin's incompleteness and Omega number
- `p_vs_np.rs` — P vs NP problem exploration
- `riemann.rs` — Riemann hypothesis and prime distribution
- `yang_mills.rs` — Yang–Mills theory and mass gap
- `navier_stokes.rs` — Navier–Stokes existence and smoothness
- `sorting_bounds.rs` — Comparison sorting lower bounds
- `lemper_ziv.rs` — Lempel–Ziv compression algorithms
- `shannon.rs` — Shannon information theory
- `euler.rs` — Euler's identity and related mathematics

**Quantum Foundations Stations:**
- `bell.rs` — Bell's theorem and inequality violations
- `collapse.rs` — Wave function collapse interpretations
- `everett.rs` — Many-worlds interpretation
- `wheeler.rs` — Wheeler's delayed choice and participatory universe

**Interdisciplinary Stations:**
- `attention.rs` — Attention mechanisms (connecting quantum concepts to ML)
- `eth.rs` — Ethical considerations in computation and AI
- `von_neumann.rs` — Von Neumann architecture and measurement problem
- `kripke_platek.rs` — Kripke–Platek set theory
- `game_theory.rs` — Quantum game theory
- `lovelace.rs` — Ada Lovelace's notes and computational thinking
- `regex.rs` — Regular expressions and formal languages

**Infrastructure:**
- Station trait system with unified interface
- Interactive terminal UI for running stations
- Benchmarking framework (`benchmarks.rs`)
- Experiment runners (`experiment_q.rs`, `experiment_r.rs`, `explore.rs`)
- Positional tracing compression implementation (`positional_tracing.rs`)

## Unreleased (next: 0.1.2)

Planned:
- Complete the Lean formalization proof (eliminate remaining `sorry` in `compress_reconstruct_aux_lossless`)
- Additional formal verification for other stations
- Formalization of Grover's algorithm amplitude bounds in Lean
