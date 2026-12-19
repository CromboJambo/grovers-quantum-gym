# Station Plan: Triangular-Lattice Optimality Cluster

Status: **shipped** as `lattice_energies` 0.0.1 (Dec 2026, commit 3b7405e) · sources vendored in `papers/triangular_lattice_optimality/` · see Build outcome below
Family: OAI 090 (universal optimality, Cohn–Elkies sharpness, Sandier–Serfaty / Brauchart–Hardin–Saff)

## Arc fit

Strongest gym-shape fit of the three clusters: the proofs are certificate-shaped — finite Fourier-minorant
objects checked by rigorous interval arithmetic — which is exactly the gym's executable-checkpoint pattern.
Also consolidates vendored-but-unstationized material: the triangular lattice is the A₂ root lattice, its Gram
matrix is a quadratic form, so `kitaoka_universal_quadratic_forms/` and `theta_lift_dirichlet_grh/` machinery
(Gram algebra, theta series, representation counts) applies directly.

## Source material

See `papers/triangular_lattice_optimality/README.md` for the paper table, verbatim Lean scope quotes, and
caveats. Lean entry point: `lean/docs/090.md` → upstream comparator files + `lean/OAI/`.

## Proposed station design

Working name: `lattice_energies`.

### Executable checkpoints (exact arithmetic, Rust)

1. **Eisenstein integers.** Implement ℤ[ω] (a+bω, ω = e^{2πi/3}) with exact norm form — small, natural in
   Rust; the triangular lattice is its plane embedding. All lattice/dual-lattice point arithmetic downstream
   stays exact.
2. **Finite-patch energy comparisons.** Centered-ball energy averages per particle for triangular vs square vs
   rotated-hexagonal vs random configurations at finite N patches; verify minimality ordering for completely
   monotone potentials via the papers' own method — positive mixtures: checking a finite Gaussian mixture +
   monotonicity covers the potential class ("sharp Gaussian Fourier bounds, positive mixtures").
3. **Cohn–Elkies certificate mirror.** Construct candidate radial Schwartz minorants (truncated series); check
   the formalized certificate conditions pointwise on lattice/dual-lattice samples: f̂(0)=1 normalization,
   f(0) vs 2/√3, f̂ real ≥ 0 (interval arithmetic or verified numerics), f(x) ≤ 0 for ‖x‖ ≥ 1; recover density
   π/(2√3) from the two-point bound; triangular packing density from the exact lattice determinant.
4. **Atomic interpolation certificate (paper 04).** The certificate is a finite object (atoms = nodes +
   weights): verify interpolation conditions exactly at rational sample points — minorant ≤ Gaussian, agreement
   at nonzero lattice points, vanishing on nonzero dual-lattice points after Fourier transformation. Most
   gym-shaped checkpoint in the cluster; read "the stated parameter range" from the full scope doc first.

### Experiments (simulation-level, honestly labeled)

- Coulomb/Riesz renormalized energies (paper 03): Ewald-type sums over finite patches with explicit error
  bounds (interval arithmetic); Voronoi-cell comparison structure as in the paper. Simulation-level evidence
  of triangular minimality — not proof; label accordingly.
- Jellium minima and logarithmic-energy linear terms on S² (paper 01/03 corollaries): numeric spot checks.

### Cross-links to existing material

- Gram matrix of the triangular lattice = A₂ quadratic form → theta series / representation-count machinery
  from `theta_lift_dirichlet_grh/` and `kitaoka_universal_quadratic_forms/` applies; investigate the
  Eisenstein theta ↔ representation-density connection during build (do not assert specifics now). This is
  the consolidation value: one station, three vendored reference sets.

### External formalization engagement

Engage `lean/docs/090.md` comparator statements; cite scope quotes verbatim in station output (they are
precise about what is and isn't formalized — e.g., periodic equality-case uniqueness is outside the selected
theorem). Paper 03 (Coulomb/Sandier–Serfaty) is not a formalization companion in the scope excerpt — its
claims rest on the paper alone until checked.

## Version path (per refined policy)

- Start **0.0.x**, `formalized: false`.
- Earn **0.1.0** only with audited in-repo Lean for the station's own claims — candidate library
  `LatticeEnergyCertificates`: finite-sum energy identities for explicit mixture potentials over Eisenstein
  lattice patches (decidable, exact). Theta-lift precedent applies.

## Verification tasks before build

1. Read full `lean/docs/090.md` + comparator files: exact "stated parameter range" of the atomic construction;
   whether paper 03 material appears anywhere in the formalization.
2. Fetch upstream `verification/` Python programs for papers 02–04 and compare their certificate checks
   against the planned Rust checkpoints (mirror, don't duplicate blindly).
3. pdftotext math-mangle check on minorant/certificate conditions before quoting in station output or wiki.
4. Confirm the Cohn–Elkies statement form (two-point Fourier method attains π/(2√3)) against paper 02's text.

## Effort & ordering

Medium: exact Eisenstein arithmetic is natural in Rust, certificates are finite objects, and the consolidation
value with Kitaoka/theta-lift material is unique. Recommended build order: **first** of the three clusters.

## Build outcome (Dec 2026, commit 3b7405e)

Shipped as ONE station `lattice_energies` at 0.0.1 `formalized: false`, per the version path
above. Decisions the plan left open or conditional, resolved at build time:

- **Cohn–Elkies certificate mirror**: NOT reproduced — upstream ships stdlib-only
  `check_certificate.py` + `CERTIFICATE.json`; the station cites rather than mirrors, and carries
  the certificate-obstruction analysis instead (f(0)/f̂(0) = 1/π for every Gaussian in the family;
  hitting 2/√3 would require √3 = 2π — real certificates need sign-changing oscillatory
  auxiliaries, interval arithmetic at G = 10⁶⁰ upstream). Paper 04's two finite 20×20
  interpolation blocks stay attributed.
- **Atomic certificate (paper 04)**: reduced to its finite core — the node-set predicate
  (residues mod 36 representable by m²+mn+n², 15 of 36) that upstream's checker applies, plus a
  scaling-compatibility sweep showing where the residue obstruction bites for b > 1.
- **Eisenstein structure**: exact ℤ[ω] arithmetic as planned — six minimal vectors (A₂ roots),
  norm multiplicativity, r(n) = 6·Σχ₃(d) cross-checked against brute force for n ≤ 24, Gram
  det 3/4, dual minimum 4/3 at exactly 6 vectors.
- **Patch energies**: density-matched Gaussian mixtures (triangular vs square vs seeded-random,
  225 points each) — triangular strictly beats both at all t ∈ {0.25, 0.5, 1, 2}; explicitly
  scoped as finite-patch simulation (boundary effects), per the plan's honest-labeling
  requirement.
- **Thue/Hales packing optimality + Coulomb minimality**: retained as attributed inputs, per
  lean/docs/090.md scope.

10 tests, all green at ship. The 0.1.0 path stands as planned: audited in-repo Lean
(`LatticeEnergyCertificates` candidate) for the station's own finite claims — not started.