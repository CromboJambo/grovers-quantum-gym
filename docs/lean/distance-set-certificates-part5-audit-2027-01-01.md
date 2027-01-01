# DistanceSetCertificates Part 5 Audit — 2027-01-01

Protocol: `docs/lean/audit-2026-12-15.md` (refined versioning policy) and the
original Parts 1–4 audit `docs/lean/distance-set-certificates-audit-2026-12-16.md`.
Station: `distance_sets` (`src/distance_sets.rs`). This audit covers **Part 5** —
the chat-derived circumcenter certificates G1–G4 (observer-cubes-cluster.md
increment B; private ChatGPT conversation "Product of Cubes" thread 2, model not
stated) plus their general support theorems — and the station bump 0.1.0 → 0.2.0
that the December audit named as the trigger ("a Lean pass over G1–G4 would be
the 0.2.0 trigger").

## 1. Build results

- `lake build DistanceSetCertificates`: **clean — zero errors, zero warnings**, verified via
  forced recompile (`touch` + rebuild; `✔ Built DistanceSetCertificates`, 18359 jobs).
- The file begins with the `module` keyword (house style), so its constants are not visible
  via classic import: the axiom sweep uses the concat method (source + `#print axioms` in one
  elaboration), per `scripts/lean-audit/concat-sweep.py`.

## 2. Axiom closure sweep

- Tool: `scripts/lean-audit/concat-sweep.py` (whole-suite re-run; `LatticeEnergyCertificates`
  added to `TARGETS` the same day).
- Result: **55/55 named declarations extracted and resolved; rc=0; 0 unknown identifiers;
  0 other errors; 0 flagged** — every dependency lies within
  `[propext, Classical.choice, Quot.sound]`. **Zero `sorryAx`, zero `native_decide`** —
  the Part 5 instances use kernel `decide`/`norm_num` on concrete rationals only.
- Machine-readable record: `~/.hermes/cache/scratch/gym-audit/axioms-summary.json` (merged);
  log: `axioms-concat-DistanceSetCertificates.log`.

## 3. Statement fidelity

- Definitions mirror `src/distance_sets/circumcenters.rs` one-for-one over exact ℚ:
  `dist2Q` ↔ the squared-distance checks, `det2Q` ↔ the collinearity determinant,
  `circumcenterQ` ↔ the Cramer's-rule circumcenter. `uxNum`/`uyNum` expose the Cramer
  numerators as rewrite atoms (the homothety proof rewrites them under cubed scaling);
  non-degeneracy is an explicit hypothesis where the Rust module panics on collinear input.
- G1–G4 instances carry the same exact values as the Rust tests: G1 cc = (0,0) with
  det = 120; G2 cc = (2, 3/2), squared radii 25/4; G3 residual exactly 8 ≠ 0;
  G4 cc(P) = (97/38, 163/38), det(P) = 38, instances at k ∈ {2, 1/3, −1}.
- The general theorems are strictly stronger than the station's finite claims:
  `circumcenter_equidistant` subsumes the [−2,2]² defining-property sweep;
  `circumcenter_unique` makes G1 structural (the identity origin IS the circumcenter
  exactly when equidistant from all three vertices); `circumcenter_homothety` is G4
  for every k ≠ 0 rather than the station's three instances.
- Provenance caveat per house policy: the source chat is private and model-unstated;
  every value was re-derived by exact rational arithmetic in-module, none carried over.
  Vocabulary per the owner ruling: identity = fixed origin place, equilibrium = balance
  point, G/A/S = perspectives ("where, not who").

## 4. Version bump

- `distance_sets` 0.1.0 → **0.2.0**, `formalized: true` retained — minor bump tied to the
  new formalized section, per the refined policy. Rust checkpoints unchanged (633/633 lib
  tests green after the metadata edit).
