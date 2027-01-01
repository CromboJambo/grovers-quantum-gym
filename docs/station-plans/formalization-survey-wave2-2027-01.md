# Formalization Survey — Wave 2 (2027-01-01)

Status: **complete** — item 1 closed (incs 1–6, commits a422814..HEAD; inc 6 closes the deferred tail Jan 2027); item 2 closed Jan 2027 (GroverCosetCertificates, path (b) landed — see below); item 3 deferred to the external track as ranked.
Supersedes the December survey whose four options are fully consumed
(#1+#2 distance_sets Part 5 + LatticeEnergyCertificates `9545bad`, #4 tensor_rank
`cdc4fe4`, #3 three_observers `fdf7ba2`).

Method: mechanical scan of all 46 station metas (`pub const STATION`), keyword
triage, deep reads of top candidates' headers/structure/tests, cross-checked
against the Dec-15 audit (`docs/lean/audit-2026-12-15.md`) and the cluster plans.

## Registry state

46 stations: **7 formalized:true** (distance_sets 0.2.0, multidimensional_scaling
0.2.0, lattice_energies, positional_tracing*, tensor_rank_geometry,
theta_lift_mechanism, three_observers), 39 unformalized — including one policy
inconsistency (`shor_grover_composition` 0.1.0 + `formalized: false`, see below)
and one test stub (`rust_refactoring_test`).

*positional_tracing re-earns 0.1.0 on the PositionalCompress aux-lemma discharge
(Dec-15 audit reset; KvCacheCompress itself axiom-clean 15/15).

## Tier 1 — own finite exact claims, certifiable

### 1. `projection_convex` → `ProjectionConvexCertificates` (top pick)

The cluster plan already names the library and scope
(`docs/station-plans/projection-convex-cluster.md`, "Version path"):

> Earn **0.1.0** only with audited in-repo Lean for the station's *own* claims —
> candidate library `ProjectionConvexCertificates`: volume-product identities and
> equality-case checks for explicit small polytopes (finite, decidable, exact).
> Theta-lift precedent: formalize the mechanism checkpoint, attribute the inputs.

- **Surface**: four-module cluster (~2.9k lines) — `exact.rs` (normalized `Rat`
  over i128 with checked ops, fraction-free Bareiss determinants, integer Cramer
  solves, angular sort + shoelace/polygon areas, adjugate, Kronecker products),
  `mahler.rs` (708), `projection_bodies.rs` (675), `cone_lifts.rs` (966);
  19 station tests; suite 501 green at ship.
- **Claims**: Hanner-body + simplex volume products |K|·|K°| for n ≤ 5 with the
  Mahler bounds 4ⁿ/n! (symmetric) and (n+1)ⁿ⁺¹/(n!)² (general) + equality
  characterization; Petty projection-body volumes for n = 4, 5 against κ bounds;
  cone-lift structural checks (size/signature obstruction tests on candidate
  pencils). All exact rational/integer — the station header says so explicitly.
- **Lean path**: mirror the Rat checkpoint identities. The i128 num/den pair is
  *already* the cross-multiplied ℕ/ℤ shape — Wave-1's decide lessons (ℚ division
  opaque to kernel `decide`; state rational identities cross-multiplied) apply
  directly. Hanner/simplex witnesses for n ≤ 5 are concrete-list data → List
  machinery, not Finset (Quot-chain opacity).
- **Effort**: medium-large (richest surface of the wave), highest certification
  yield. The plan's own ordering note ("second — after lattice_energies") is
  satisfied; this is now the natural next cluster.

### 2. `grover_coset_search` → Lean-artifact decision (audit §8 open item)

Dec-15 audit flagged the station **overclaim** (notes described a Rust suite; no
Lean artifact) → reset to 0.0.1/`formalized: false`; "grover_coset_search
Lean-artifact decision" sits in the repair queue (§8 Next targets).

- **Content**: orbit-stabilizer for G = (S_m)^k acting on A = {0,…,m−1}^k;
  concrete instances (m=4, k=5: |G| = 24⁵, |A| = 4⁵ = 1024, |H| = 6⁵,
  |G|/|H| = m^k); 873 lines, 9 tests.
- **Lean path**: (a) concrete instance arithmetic — pure Nat statements, `decide`
  territory (trivial); (b) general product-symmetric-group orbit-stabilizer via
  mathlib's group-action/orbit machinery; or the audit's alternative close — cite
  the existing related libraries (ExprLocallyNameless `orbitFunction`, HSPSkeleton
  `mem_refactoring_stabilizer`) explicitly.
- **Effort**: small-medium. Closes an audit-mandated decision point either way.
- **CLOSED (Jan 2027)**: path (b) landed — the general machinery came nearly free
  once mathlib's orbit-stabilizer theorem (`MulAction.card_orbit_mul_card_stabilizer_eq_
  card_group`) and HSPSkeleton's `Program`/`RefactoringGroup` abbreviations were found.
  New `lean/GroverCosetCertificates.lean`: transitivity (single orbit, all k/m via
  per-slot `Equiv.swap`), HSP promise in general iff form, the full cardinality chain
  |G| = (m!)^k / |orbit| = m^k / |Stab| = ((m−1)!)^k, station instance arithmetic as
  pure `decide`, and ⌊8π⌋ = 25 via mathlib π bounds. Station re-earned 0.1.0/
  `formalized: true` (audit §8's condition satisfied); success-probability bound stays
  a Rust float checkpoint. Audit: `docs/lean/grover-coset-certificates-audit-2027-01-01.md`.

### 3. `abc_conjecture` (deferred)

Own content = scan infrastructure (SPF sieve, radical tables, gcd/powmod over
bounded ranges, quality leaderboard, Mersenne sharpness family) — a decidable core
exists, but the station is attribution-heavy: Theorems A–D are external (OpenAI
Family 383), and the audit §8 routes abc to the **external ftw3 pipeline** for the
paper's own Lean solution (Sutherland rebuild shows a known comparator failure on
`MinimalFourTermException` worth investigating — external track, not station
formalization). Effort medium, yield moderate; revisit only after 1–2.
**Verdict recorded 2027-01-01**: `docs/lean/abc-sutherland-verdict-2027-01-01.md`
(deferral is a decision; bounded pipeline task + statement-fidelity caveat defined).

## Tier 2 — partial / adjacent (not station formalization)

- **riemann**: `integer_structure` (Möbius, prime powers over bounded ranges) has
  a decidable core, but the station is exploration-centric with no own-certificate
  framing in its header; the repo already carries zeta Lean infrastructure
  elsewhere (`docs/riemann/zeta-champions.md`). No wave-2 claim.
- **Repair queue (audit §8)**: PvsNP G3 `?sim` sorry (`SAT_in_NP`) — library repairs,
  separate track from station formalization. Re-scoped 2027-01-01 (repair ledger
  UPDATE 44): SimpleTMToFinTM2 discharged Dec 17 and PositionalCompress aux lemma
  discharged Dec 16; the remaining item is exactly PvsNP G3's 5 sorries, mapped with
  a dependency order in `docs/state/cooklevin-verifier-repair.md`.

## Tier 3 — not certifiable (reasons recorded)

- **External proofs / attributed input**: schanuel (Family 382 — Sutherland
  multi-kernel re-check; ftw3 pipeline item), matmul_exponent (upstream Lean-verified
  ω result; station = benchmark + theory curves), quantum_circuit_complexity
  (Families 274/279/284 attributed; station simulates QAC⁰ parity attempts).
- **Float numerics**: geodesic_tensor_diffusion (second-moment metric-tensor
  estimation — no exact claims to certify).
- **Exposition/commentary, no own finite claims (~25 stations)**: p_vs_np,
  navier_stokes, harmonic_rotation, crypto_economics, eth, euler, lemper_ziv,
  deutsch, relativity, godel, prime_spectrum_harmonic, ring_lwe, shannon,
  von_neumann, kripke_platek, lovelace, attention, bell, chaitin, collapse,
  everett, game_theory, grover, regex, rovelli, shor, wheeler, yang_mills.

## Policy note

`shor_grover_composition` sat at **0.1.0 + `formalized: false`** — born at 0.1.0
in its first commit (Dec 5, `10af12e`), predating the refined versioning policy;
same class as the Dec-15 audit's positional_tracing/grover_coset_search resets.
**Resolved 2027-01-01** (owner-approved, commit `9ce8708`): reset to 0.0.1,
notes updated with the re-earn condition; README/wiki carry no stale references
(station absent from both tables).

## Recommendation

Wave-2 order: **ProjectionConvexCertificates** (plan-scoped, richest yield; Wave-1
decide lessons apply directly — the Rat layer is already cross-multiplied) →
**grover_coset_search artifact decision** (closes audit §8 item; small) → abc
deferred to the external pipeline track. If deep-proof mode is preferred over
campaign mode instead, the WalkLedger B.4 arc's remaining T+1 items (endpoint-gate
discharge + R-phase consumption) are the adjacent work — see spec-tmark2 inc-8
amendment.
