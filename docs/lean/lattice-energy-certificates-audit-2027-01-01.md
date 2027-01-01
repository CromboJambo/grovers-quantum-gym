# LatticeEnergyCertificates Audit — 2027-01-01

Protocol: `docs/lean/audit-2026-12-15.md` (refined versioning policy); theta-lift precedent
(`docs/lean/theta-lift-audit-2026-12-15.md`). Station: `lattice_energies`
(`src/lattice_energies.rs`). New library `lean/LatticeEnergyCertificates.lean` formalizing
the Eisenstein certificates behind the chat-derived cubic cluster (observer-cubes-cluster.md
increments A + C; private ChatGPT conversation "Product of Cubes", model not stated) and the
station's own ℤ[ω] structure claims. This is the 0.1.0 path named in the station's doc
header ("candidate library `LatticeEnergyCertificates`").

## 1. Build results

- `lake build LatticeEnergyCertificates`: **clean — zero errors, zero warnings**, verified via
  forced recompile (the initial classic-import draft produced two module-system warnings;
  resolved by adding the house-standard `module` keyword). Full target build with
  DistanceSetCertificates: 18363 jobs.
- Module-system file; axiom sweep uses the concat method per `scripts/lean-audit/concat-sweep.py`.

## 2. Axiom closure sweep

- Tool: `scripts/lean-audit/concat-sweep.py` (whole-suite re-run; library added to `TARGETS`).
- Result: **36/36 named declarations extracted and resolved; rc=0; 0 unknown identifiers;
  0 other errors; 0 flagged** — every dependency lies within
  `[propext, Classical.choice, Quot.sound]`. **Zero `sorryAx`, zero `native_decide`** —
  every decidable instance is kernel `decide` on pure ℤ arithmetic (`maxRecDepth` raised to
  40000 for the Finset inert-box and census computations, house precedent).
- Machine-readable record: `~/.hermes/cache/scratch/gym-audit/axioms-summary.json` (merged);
  log: `axioms-concat-LatticeEnergyCertificates.log`.

## 3. Statement fidelity

- The local ring mirrors the Rust `Eis` surface exactly: `mul` = (a₁a₂ − b₁b₂) +
  (a₁b₂ + a₂b₁ − b₁b₂)ω via ω² = −1−ω, `conj` = (a−b) − bω, `norm` = a² − ab + b².
  Mathlib carries `GaussianInt` but **no Eisenstein integers** (checked Jan 2027), hence the
  local structure; `Zsqrtd(-3)` would be the wrong order (index 2 in ℤ[ω]).
- General theorems are strictly stronger than the station's finite claims:
  `norm_mul` (N(αβ) = N(α)N(β)) and `norm_eq_mul_conj` (N(α) = α·ᾱ) ground every prime
  certificate; `cubic_identity` states a³+b³+c³−3abc = (a+b+c)(a+ωb+ω²c)(a+ω²b+ωc) for
  **all** integers a, b, c — the 729-triple [−4,4]³ sweep remains as the executable
  checkpoint; `norm_ge_half_sq` (2N ≥ a²+b² via (a−b)²) is the completeness inequality
  behind the station's exhaustive norm search.
- Prime certificates: splitting witnesses with π·π̄ = p for 7/13/19/31; inert boxes
  |a|,|b| ≤ 8 for 2/5/11/17/23/29 — strictly stronger than the station's bound-7 search
  (bound 8 ⊋ bound 7, and `norm_ge_half_sq` proves bound 7 complete for p ≤ 31).
- E1–E5 ω-bridge certificates match increment C's checks one-for-one (cube roots exact,
  units concyclic, equilateral side² = 3, ramified (1−ω)² = −3ω, centroid vanishes,
  perspective cycling + isometry). Taxicab 1729 and the collision-free census (26 pairs,
  26 distinct sums ≤ 300, station's 0 ≤ a ≤ b convention) certified by kernel `decide`.
- Development note: an initial ramified-identity draft (conj(ω)·3 = −3ω) was **false** —
  conj(ω) = ω² and 3ω² = −3−3ω; the kernel `decide` gate caught it, corrected to
  ω·(−3). Recorded as evidence the audit chain is load-bearing.
- Provenance caveat per house policy: source chat private and model-unstated; every value
  re-derived in-module. Vocabulary per the owner ruling (place/perspective, "where, not who").

## 4. Scope exclusions (not formalized here)

- Representation formula r(n) = 6·Σχ₃(d) — needs Dirichlet-character machinery.
- General splitting law p ≡ 1 mod 3 ⟺ split — quadratic reciprocity.
- Patch energies — f64 simulation, honestly labeled upstream; not certificate material.
- Universal optimality (Cohn–Elkies) — stays upstream per `lean/docs/090.md`.
- exp1–exp4 finite claims remain executable Rust checkpoints.

## 5. Version bump

- `lattice_energies` 0.0.3 → **0.1.0**, `formalized: false` → **true** — first minor bump
  for this station, tied to the new audited library per the refined policy. Rust checkpoints
  unchanged (633/633 lib tests green after the metadata edit).
