# TensorRankCertificates Audit — 2027-01-01

Protocol: `docs/lean/audit-2026-12-15.md` (refined versioning policy); same-day precedents
(`docs/lean/distance-set-certificates-part5-audit-2027-01-01.md`,
`docs/lean/lattice-energy-certificates-audit-2027-01-01.md`). Station:
`tensor_rank_geometry` (`src/tensor_rank_geometry.rs`). New library
`lean/TensorRankCertificates.lean` formalizing the Strassen ⟨2⟩ identity behind the
station's experiment 1. Unlike the two same-day certificate libraries, nothing here is
chat-derived: the content is Strassen's public 1969 decomposition (Numer. Math.
13:354–356) as vendored in the station, cross-checked line-for-line against the Rust
source during formalization.

## 1. Build results

- `lake build TensorRankCertificates`: **clean — zero errors, zero warnings**, verified via
  forced recompile. Full target build: 18359 jobs.
- Module-system file (house-standard `module` keyword); axiom sweep uses the concat method
  per `scripts/lean-audit/concat-sweep.py`.
- Toolchain metadata aligned in the same pass: lakefile `lean_version` v4.36.0 →
  v4.37.0-rc2, matching `lean-toolchain` and pinned mathlib 8b31bd71's own requirement
  (commit `1c9fd7b`); build graph unaffected.

## 2. Axiom closure sweep

- Tool: `scripts/lean-audit/concat-sweep.py` (whole-suite re-run; library added to `TARGETS`).
- Result: **12/12 named declarations extracted and resolved; rc=0; 0 unknown identifiers;
  0 other errors; 0 flagged** — every dependency lies within
  `[propext, Classical.choice, Quot.sound]`. **Zero `sorryAx`, zero `native_decide`** —
  the tensor identity is pure kernel `decide` over ℤ (64 entries × 7 terms, no recursion-depth
  issues at this size); the bilinear theorem is `ring`-closed.
- Whole-suite context unchanged: DistanceSetCertificates 55/55 and LatticeEnergyCertificates
  36/36 still clean; the only flagged declarations remain the documented pre-existing
  artifacts (RiemannHypothesis 2, VPvsVNP 1 — the admitted leg 4a; G3Evaluator/CookLevinControls
  orphans).
- Machine-readable record: `~/.hermes/cache/scratch/gym-audit/axioms-summary.json` (merged);
  log: `axioms-concat-TensorRankCertificates.log`.

## 3. Statement fidelity

- The seven rank-1 terms mirror `strassen_rank7_terms` one-for-one: each `mNTerm` applies the
  same three integer vectors (flat order a,b,c,d / e,f,g,h for A/B; C₀₀,C₀₁,C₁₀,C₁₁ for the
  output slot) via `List.getD`, so every literal is checkable against the Rust source line.
- The structure tensor mirrors `matmul_structure_tensor_2`: `legalSlot2` lists the eight flat
  triples (2i+k, 2k+j, 2i+j) for (i,j,k) ∈ {0,1}³; `matmulTensor2` is 1 exactly on those slots.
- `strassen_tensor_identity` (∀ p q r : Fin 4, strassenSum = matmulTensor2, kernel `decide`)
  is the exact finite content of experiment 1's entrywise check — it exhibits rank(⟨2⟩) ≤ 7
  constructively.
- `strassen_bilinear` states the seven products combined per Strassen's recipe equal A·B for
  **all** integer 2×2 inputs (degree-2 polynomial identities, `ring`) — strictly stronger than
  the station's LCG cross-check over random matrix pairs, which remains as the executable
  checkpoint (same pattern as `cubic_identity` in LatticeEnergyCertificates). The two forms
  are equivalent by trilinear-form duality; no bridge theorem is claimed.
- **Cross-validation findings** (the gate working as designed):
  - A stale comment in `src/tensor_rank_geometry.rs` labeled M6 as `(c−a)(e+g)` while the
    code's vector `v = [1,1,0,0]` and `strassen_2x2`'s `m6 = (a10−a00)*(b00+b01)` are both
    `(c−a)(e+f)`, matching standard Strassen M6 = (A₂₁−A₁₁)(B₁₁+B₁₂). Comment corrected;
    no code behavior changed (tests green).
  - The first bilinear draft carried the same `(e+g)` error; hand-expansion of C11 caught a
    residual `−ag` term before elaboration.
  - Two legal-slot transcription errors during probe development (`(3,2,3)` for `(3,2,2)`,
    `(3,3,2)` for `(3,3,3)`) were rejected outright by the kernel's `decide` — the identity
    proposition is false under either slip, so no wrong slot list can land.

## 4. Scope exclusions (per the station's honesty section)

- **Rank optimality** (rank(⟨2⟩) = 7 exactly): a lower-bound question; stays attributed.
- **Border-rank semicontinuity** (experiment 2 — the eight-numbers tensor, the Aₙ family,
  de Silva–Lim Thm 1/Lemma 20): involves limits and the non-closedness of {rank ≤ 2};
  remains a Rust checkpoint. The station's integer identity
  v_n^⊗3 − n³·e₁^⊗3 = n²·A + n·T₂ + e₂^⊗3 is a natural follow-up candidate (ℚ[n] ring
  identities), not attempted here.
- **Kruskal identifiability** (experiment 3): remains a Rust checkpoint with exact rational
  Gaussian elimination.

## 5. Version policy

Station bumped 0.0.1 → 0.1.0, `formalized: true` — "Lean-backed core" per the station's own
version policy line (wiki Station-Tensor-Rank-Geometry), on the lattice_energies precedent:
a formalized section earns the minor bump with the unformalized experiments explicitly
recorded as remaining Rust checkpoints.

## 6. Reproduction

```sh
cd lean && lake build TensorRankCertificates          # zero warnings (forced recompile)
python3 ../scripts/lean-audit/concat-sweep.py         # TensorRankCertificates 12/12, flagged=0
cargo test --lib                                      # station suite + full lib green
```
