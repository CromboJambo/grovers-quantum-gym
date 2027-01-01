# Station Plan: Observer-Cubes Cluster (chat-derived)

Status: **all three increments landed** (2027-01-01 — A: lattice_energies 0.0.2 exp 5; B: distance_sets circumcenter certificates G1–G4; C: lattice_energies exp 6 ω-bridge synthesis G5; see Build outcomes). Cluster complete.
Source: private ChatGPT conversation "Product of Cubes" (`chatgpt.com/c/6b35a8ed-08c0-83ea-a5af-7ceefcf2a316`), extracted 2026-12-31 via Hermes browser control (three scroll passes; the page lazy-loads older messages). Provider: OpenAI ChatGPT. **Model not stated in the extracted page content** — recorded as an attribution gap, not guessed. Earliest visible timestamp "Yesterday 6:59 PM" relative to extraction date → thread opened ~2026-12-30. User images attached in-thread: DTU Math 1b extremum demo, StudySmarter *Mittelsenkrechte* (perpendicular-bisector/circumcenter construction), TeXwelt *Gitter aus gleichseitigen Dreiecken* (triangular lattice) — the user's own attachments already point at both threads' gym homes.

## What the chat contains (two threads, one conversation)

**Thread 1 — cubes and Eisenstein integers.** The user asked whether there is a "product of cubes" analogue of sums of two squares / Gaussian primes. ChatGPT answered with Eisenstein integers ℤ[ω], ω = e^{2πi/3}: the triangular lattice; the identity a³+b³+c³−3abc = (a+b+c)(a+ωb+ω²c)(a+ω²b+ωc); products of cubes are themselves cubes; the quadratic form a²−ab+b² as the Eisenstein norm. It left an open fork: "number-theoretic equivalent of Gaussian primes for cubes" vs "special class of numbers expressible as products of cubes." The user's voice-input reply was garbled ("the sum of squares is the Fermi, no Gaussian primes? Whatever") and did not resolve the fork.

**Thread 2 — three observers and the circumcenter.** The bulk of the conversation. Three anchors G (Geometric), A (Arithmetic), S (Structural) are investigative perspectives observing the same object, explicitly *not* constants. A fixed invariant is established: identity I ≠ 0 as origin — user's words: "Identity is the origin. Perspective is the reference frame." The observer's position changes continuously; P(t) = (G(t), A(t), S(t)) is a curve embedded in three dimensions, each coordinate the relationship to one observer. ChatGPT's key methodological warnings, preserved because they are the honest core:

- "A curve that looks like an S from one angle might look like a loop, crossing, or even a straight line from another. So I wouldn't assume the S is the underlying object."
- Model A (moving observer, fixed reference geometry) vs Model B (moving reference geometry); the user reaches toward B *plus* a moving observer — four points total, and "a single circumcircle generally cannot pass through all four."
- The identity/equilibrium distinction: "Identity is the point from which you observe. Equilibrium is the point at which the three observations balance. They might coincide at certain moments, but they don't have to."

The user's closing voice message (preserved verbatim in spirit): the wave connecting the three looks very different depending on relative position; you can never definitively be on any one; "somehow equidistant from all three"; S-shaped with a high and low point between each pair; "the top view doesn't exist"; the circumcenter "would expand and contract based on how close and far you get away from your perspective."

## Verification (all exact arithmetic, no floats, 2026-12-31)

Every load-bearing claim in the chat was re-derived independently. All green.

| # | Claim | Method | Result |
|---|-------|--------|--------|
| C1 | N(a+bω) = a²−ab+b² equals α·ᾱ in ℤ[ω] | exact integer pairs, −10..10 | ✓ |
| C2 | a³+b³ = (a+b)(a²−ab+b²); the quadratic factor IS an Eisenstein norm | exact, −15..15 | ✓ |
| C3 | a³+b³+c³−3abc = (a+b+c)(a+ωb+ω²c)(a+ω²b+ωc) | exact over ℤ[ω], all 729 triples in −4..4 | ✓ |
| C4 | norm multiplicativity N(αβ) = N(α)N(β) | exact, 13⁴ pairs | ✓ |
| C5 | prime splitting: p≡1 (mod 3) split / p≡2 inert / p=3 ramified, via norm-representability | exact search, all 11 primes ≤ 31; N(1−ω)=3, (1−ω)² an associate of 3 | ✓ matches classical theory |
| C6 | sums of two cubes: 26 values ≤ 300; taxicab 1729 = 1³+12³ = 9³+10³ | exact enumeration | ✓ |
| C7 | product of two cubes is a cube, in ℤ and ℤ[ω] | exact | ✓ |
| G1 | circumcenter CAN coincide with identity origin | (3,4),(−5,0),(0,−5) all at squared distance 25 from 0 → cc = (0,0) | ✓ |
| G2 | circumcenter ≠ identity in general | right triangle (0,0),(4,0),(0,3) → cc = (2, 3/2), the hypotenuse midpoint | ✓ |
| G3 | four generic points share no circumcircle | circle through first three; fourth point (2,3) residual 8 ≠ 0 | ✓ |
| G4 | homothety tracks the circumcenter: cc({kP}) = k·cc({P}) | exact rationals, k ∈ {2, 1/3, −1} | ✓ — formalizes "expansion/contraction around identity" |
| G5 | cube roots of unity are Eisenstein units (norm 1) → concyclic about identity; ω² = −1−ω | exact integer arithmetic in ℤ[ω] basis | ✓ — the bridge between the two threads |

G4 is the one genuinely new formal content: it says the equilibrium point scales with the configuration while the identity origin stays fixed — exactly the chat's "circumcenter expands and contracts around you," made precise. G5 is the synthesis: the three cube roots of unity are an exact algebraic model of "three observers equidistant from identity" (they sit at 120° on the unit circle, all norm 1). The two threads the user experienced as separate converge on ω.

## Mapping onto existing stations

- **`lattice_energies`** (shipped 0.0.1): already operationalizes exact Eisenstein structure over ℤ[ω] — norm a²−ab+b², six minimal vectors = A₂ roots, r(n) = 6Σχ₃(d) representation counts, patch energies. Thread 1's core is *already in the gym*; what the chat adds is the cubic-factorization identity (C3), prime-splitting-via-norms (C5), and taxicab numbers (C6) — none of which are there today (grep: zero hits for taxicab/1729 in src/).
- **`projection_convex`** (shipped): projection bodies, "shadows discard information." The chat's "the S might be a projection artifact" is this station's theme restated; no new machinery needed, only a cross-reference.
- **`three_observers`** (shipped 0.0.1): ⚠️ **NAME COLLISION.** This station is about p-adic/archimedean *places* of ℚ (Ostrowski's exhaustive observer list). The chat's "three observers" are G/A/S *epistemic perspectives*. A future session grepping "three observers" will hit the p-adic station and conflate the two. They share nothing but the word. Any new material must not reuse that name; this doc is the disambiguation record.

  **Terminology ruling (owner, 2026-12-31).** Verbatim: *"emphasize place and perspective over observation and observer... where not who from the point of view it looks the same to anyone in that same place and position so it is not necessarily a problem of observer as much at the point at which is it observed."* Gloss (interpretation, correctable): foreground **place** and **perspective**, not *observer*. "Where, not who" — appearance at a given place/position is identical for anyone occupying it, so observer identity drops out of the mathematics. The "observer" framing misdescribes both stations: the p-adic station's real content is **places** of ℚ (Ostrowski), and the chat's G/A/S are **perspectives** (reference positions), not observing subjects. Consequence for this cluster: new material (increment-B certificates, wiki entries, experiment names) uses place/perspective vocabulary; "observer" survives only in historical references to the source chat and the p-adic station's shipped name. The cluster's own file name (`observer-cubes-cluster.md`) is retained as a historical label.
- **`abc_conjecture`** (shipped): Fermat adjacency lives here (Fermat mentions at abc_conjecture.rs:61,692,747). Thread 1's "Gaussian primes for cubes" fork touches FLT territory; the abc station is the natural cross-link, not a new home.
- **`distance_sets`** (shipped): distance geometry, exact difference-vector counts. Candidate host for the G1–G4 circumcenter certificates if increment B proceeds.

## Proposed increments (owner-steerable)

**A — lattice_energies experiment: cubic factorization + prime splitting.** Add an experiment module to the existing station: C3 identity verified over ℤ[ω] on an explicit range, C5 prime-splitting table via norm-representability cross-checked against the p mod 3 classification, C6 taxicab enumeration. Small, exact, certificate-shaped — the gym's native discipline. Reuses the station's existing Eisenstein arithmetic; no new station. *Ready to build.*

**B — circumcenter/identity certificates (G1–G4).** Finite exact-rational checks: coincidence (G1), generic distinction (G2), four-point non-cocircularity (G3), homothety tracking (G4). These are the only claims in the chat with genuinely new formal content. *Named gap:* no existing station owns "equilibrium vs origin" geometry; distance_sets is the closest fit but its scope is distinct-distance extremality, not circumcenter dynamics. Owner decision needed: extend distance_sets, or a thin new station. Do not build until the home is decided. **(RESOLVED 2027-01-01: owner chose extend `distance_sets`; landed as section module `src/distance_sets/circumcenters.rs` — see Build outcome B.)**

**C — the ω-bridge (G5) as synthesis.** The Eisenstein unit circle {1, ω, ω²} as the exact model of three observers equidistant from identity. This is what makes the two threads one object rather than two. *Dependency:* only worth building after B lands; it is a cross-link, not standalone material. **(Dependency satisfied with B; landed 2027-01-01 as `lattice_energies` exp 6 — see Build outcome C.)**

## Blocked / not gym-shaped (recorded so later sessions don't retry)

- **The philosophical frame** (identity-as-fixed-invariant, perspective-as-reference-frame) is motivational context, not executable content. It earns no checkpoint on its own.
- **The oscillation claim** ("the system naturally oscillates around dG = dA = dS") has *no falsifiable content yet*: the chat never specifies a dynamical system for P(t). Without a deformation rule there is nothing to simulate or certify. Per representation-earns-its-place: the G/A/S coordinate lift is currently a visualization frame, not a predictive representation — it adds no information beyond the observable distances. It would have to earn predictive power (e.g., a specified flow under which the oscillation claim becomes a theorem) before it belongs in the gym.
- **The S-curve-as-underlying-object** reading is already retracted by ChatGPT in-thread and is contradicted by the projection_convex station's existence. Not resurrected.

## Version path (per refined policy)

Any increment lands at **0.0.x, `formalized: false`**. The 0.1.0 path for increment B would be audited in-repo Lean for the finite certificates (G1–G4 are decidable exact-rational statements — the theta-lift / LatticeEnergyCertificates precedent applies). External AI assistance is graded against re-derived claims throughout: every number above was re-computed from scratch on 2026-12-31, none carried over from the conversation.

## Build outcome (increment A, landed 2027-01-01)

Increment A shipped as experiment 5 in `src/lattice_energies.rs` (`exp5_product_of_cubes`, wired into the station display and consistency gate), station version 0.0.1 → 0.0.2 per owner direction — the repo's first patch-level bump; `formalized` stays false (no in-repo Lean for the new claims, per policy). Decisions and conventions it fixed:

- **Census convention.** The verification table's "26 values ≤ 300" counts pairs (a,b) with 0 ≤ a ≤ b (allowing 0³ = 0); all 26 sums are distinct, so the collision-free claim holds under this convention. The experiment states the convention in its output header; the first-taxicab scan uses positive cubes exclusively (bases ≤ 12, sum ≤ 2000), so the 1729 certificate is convention-independent.
- **Taxicab scan bound.** 1729 is certified as the smallest collision within the scanned bound (sum ≤ 2000), not proven minimal beyond it.
- **Terminology ruling** (recorded above) governs increments B/C naming: place/perspective vocabulary; "observer" survives only in historical references. The cluster's file name stays as a historical label.
- **Increment B home.** Owner decision (2027-01-01): extend `distance_sets` with the G1–G4 circumcenter certificates rather than a thin new station. Not built yet.
- **Verification.** 6 new tests (station suite 16/16 green); full station run verified end-to-end — every displayed value matches this doc's verification table.

## Build outcome (increment B, landed 2027-01-01)

Increment B shipped as section 4 of `distance_sets` (new module `src/distance_sets/circumcenters.rs`; Falconer attribution renumbered to section 5), station version stays **0.1.0** — policy-faithful: minor bumps are tied to new *formalized* sections, and G1–G4 ship as Rust-only exact-rational checkpoints. A Lean pass over the four certificates (all decidable exact-rational statements) would be the **0.2.0 trigger** and should extend the wiki's version-policy line per policy. Decisions and conventions it fixed:

- **Certificates.** G1 coincidence with the identity origin ({(3,4),(−5,0),(0,−5)}, all at squared distance 25, det = 120, cc = (0,0)); G2 generic distinction via the right-triangle hypotenuse midpoint (cc = (2, 3/2), squared radii 25/4); G3 four-point non-cocircularity with exact integer residual 8; G4 homothety tracking cc(kP) = k·cc(P) for k ∈ {2, 1/3, −1} plus det(kP) = k²·det(P). Defining property additionally swept on every non-degenerate integer triple in [−2,2]².
- **Arithmetic.** The station's `exact` core is integer-only by design; these certificates need genuine rationals, so the module carries its own normalized i128 Rat (checked ops, gcd-normalized, den > 0). No floats anywhere; degenerate configurations panic loudly rather than slip through.
- **Terminology ruling applied.** Section text uses place/perspective vocabulary: identity = fixed origin place, equilibrium = balance point (circumcenter), G/A/S = perspectives. "Observer" appears only in the historical source-chat quote.
- **Verification.** 7 new tests (station suite 29/29, full lib 628/628 green); station run verified end-to-end — every displayed value matches this doc's verification table (G1 cc = (0,0); G2 cc = (2, 3/2); G3 residual 8; G4 k-table with det scaling).

## Build outcome (increment C, landed 2027-01-01 — cluster complete)

Increment C shipped as experiment 6 in `src/lattice_energies.rs` (`exp6_omega_bridge`, wired into the station display and consistency gate). Decisions and conventions it fixed:

- **Home.** lattice_energies — the station owns the ℤ[ω] arithmetic, and C is a cross-link rather than new machinery (per this plan's own framing); `distance_sets` was not touched. The synthesis lives in exp6's E3/E4/cross-link text: thread 1's ramified-prime element (1−ω), N = 3, IS thread 2's equilateral-triangle side, and the vanishing centroid forces equilibrium onto identity.
- **Checks.** E1 cube roots exact (ω³ = 1, (ω²)³ = 1, ω·ω = (−1,−1) — the basis relation as an integer pair); E2 units concyclic about the identity (norms all 1, mutual 120°); E3 equilateral, sides² all 3 — the ramified certificate ((1−ω)² = −3ω = (−ω)·3, N(−ω) = 1) re-derived independently of exp5; E4 centroid vanishes exactly (equilibrium FORCED to identity — structural, vs G1/G2's possible-but-not-generic coincidence); E5 ω-rotation is an origin-fixing isometry cycling the perspectives ("where, not who" made exact).
- **Arithmetic.** New `Eis::sub` completes the arithmetic surface; no floats, all exact integer pairs.
- **Version.** Landed within unreleased 0.0.2; owner directed the cluster-level bump 0.0.2 → 0.0.3 on 2027-01-01 (covering increments A + C; `formalized` stays false — no in-repo Lean for the new claims).
- **Terminology ruling applied.** Exp6 text uses place/perspective vocabulary throughout; "observer" appears only in the historical source-chat reference. E5 is the ruling's mathematical content: transitive ω-symmetry means perspective identity drops out of the mathematics.
- **Verification.** 5 new tests (station suite 21/21, full lib 633/633 green); station run verified end-to-end — every displayed value matches this doc's G5 row.


## Post-cluster: Lean formalization pass (2027-01-01)

Owner-commissioned after the cluster landed ("go for #1 and #2" — the two ranked
formalization candidates from the post-0.0.3 survey):

- **#1 distance_sets G1–G4 → DistanceSetCertificates Part 5**: circumcenter
  certificates over exact ℚ mirroring `src/distance_sets/circumcenters.rs`,
  plus three general support theorems (equidistance subsumes the [−2,2]²
  sweep; uniqueness makes G1 structural; homothety is G4 for all k ≠ 0).
  55 declarations, concat-sweep clean (zero sorryAx). Station 0.1.0 → 0.2.0 —
  the trigger named in the December audit.
- **#2 lattice_energies exp5/exp6 → new LatticeEnergyCertificates**: local
  ℤ[ω] ring + general norm identities + cubic factorization over all of ℤ³ +
  prime certificates ≤ 31 + E1–E5 ω-bridge + taxicab/census. 36 declarations,
  concat-sweep clean. Station 0.0.3 → 0.1.0, `formalized: true`.

Audits: `docs/lean/distance-set-certificates-part5-audit-2027-01-01.md`,
`docs/lean/lattice-energy-certificates-audit-2027-01-01.md`. Scope exclusions
(rep formula, general splitting law, patch energies, universal optimality)
recorded in the lattice audit. The cluster's Rust checkpoints remain as
executable cross-validation; the Lean pass adds kernel-checked content on top.
