module
import Mathlib

/-! # TensorRankCertificates — Strassen ⟨2⟩ identity certificates for `tensor_rank_geometry`

Provenance: the station's experiment 1, whose content is Strassen's public
1969 decomposition (Numer. Math. 13:354–356) as vendored in
`src/tensor_rank_geometry.rs` — unlike the distance-set and lattice-energy
certificate libraries, nothing here originates from a chat thread; every
number below is cross-checked against the Rust source line-for-line.

Scope (per the station's honesty section): **identity verification only**.
The tensor theorem exhibits rank(⟨2⟩) ≤ 7 constructively; optimality
(rank = 7 exactly) and border-rank semicontinuity (experiment 2) and
Kruskal identifiability (experiment 3) stay attributed inputs / Rust
checkpoints and are deliberately not claimed here.

The two theorem forms are equivalent by trilinear-form duality (the tensor
identity is the coefficient-wise reading of the bilinear identity); both are
certified because they play different roles — the tensor form is the exact
finite content of experiment 1's entrywise check, the bilinear form is
strictly stronger than the station's LCG cross-check (it holds for ALL
integer inputs, mirroring the `cubic_identity` pattern in
LatticeEnergyCertificates).

Cross-validation note: elaborating this library caught a stale comment in
the Rust source — the M6 label read `(c−a)(e+g)` while the code's vector
`v = [1,1,0,0]` and `strassen_2x2`'s `m6 = (a10−a00)*(b00+b01)` are both
`(c−a)(e+f)`, matching standard Strassen M6 = (A₂₁−A₁₁)(B₁₁+B₁₂). The
comment was corrected; no code behavior changed. Two legal-slot
transcription errors during probe development were likewise rejected by the
kernel's `decide` before landing — the statement-fidelity gate working as
designed.
-/

namespace TensorRankCertificates

/-- The eight legal product slots of ⟨2⟩: flat triples (2i+k, 2k+j, 2i+j)
for (i, j, k) ∈ {0,1}³ — A-entry, B-entry, C-entry indices. -/
def legalSlot2 : List (ℤ × ℤ × ℤ) :=
  [(0, 0, 0), (0, 1, 1), (1, 2, 0), (1, 3, 1),
   (2, 0, 2), (2, 1, 3), (3, 2, 2), (3, 3, 3)]

/-- The matrix-multiplication structure tensor ⟨2⟩: T[p][q][r] = 1 exactly at
the legal slots, 0 elsewhere. Mirrors `matmul_structure_tensor_2`. -/
def matmulTensor2 (p q r : Fin 4) : ℤ :=
  cond (legalSlot2.contains (p.val, q.val, r.val)) 1 0

/-! ## Strassen's seven products as rank-1 terms

Each term is u ⊗ v ⊗ w over the flat index order (a, b, c, d) = A[0][0],
A[0][1], A[1][0], A[1][1] and likewise for B; w runs over output slots
(C₀₀, C₀₁, C₁₀, C₁₁). Mirrors `strassen_rank7_terms` one-for-one:

    M1 = (a+d)(e+h)   M2 = (c+d)e    M3 = a(f−h)    M4 = d(g−e)
    M5 = (a+b)h       M6 = (c−a)(e+f)  M7 = (b−d)(g+h)

    C00 = M1 + M4 − M5 + M7      C01 = M3 + M5
    C10 = M2 + M4                C11 = M1 − M2 + M3 + M6
-/

def m1Term (p q r : Fin 4) : ℤ :=
  [1, 0, 0, 1].getD p.val 0 * [1, 0, 0, 1].getD q.val 0 * [1, 0, 0, 1].getD r.val 0

def m2Term (p q r : Fin 4) : ℤ :=
  [0, 0, 1, 1].getD p.val 0 * [1, 0, 0, 0].getD q.val 0 * [0, 0, 1, -1].getD r.val 0

def m3Term (p q r : Fin 4) : ℤ :=
  [1, 0, 0, 0].getD p.val 0 * [0, 1, 0, -1].getD q.val 0 * [0, 1, 0, 1].getD r.val 0

def m4Term (p q r : Fin 4) : ℤ :=
  [0, 0, 0, 1].getD p.val 0 * [-1, 0, 1, 0].getD q.val 0 * [1, 0, 1, 0].getD r.val 0

def m5Term (p q r : Fin 4) : ℤ :=
  [1, 1, 0, 0].getD p.val 0 * [0, 0, 0, 1].getD q.val 0 * [-1, 1, 0, 0].getD r.val 0

def m6Term (p q r : Fin 4) : ℤ :=
  [-1, 0, 1, 0].getD p.val 0 * [1, 1, 0, 0].getD q.val 0 * [0, 0, 0, 1].getD r.val 0

def m7Term (p q r : Fin 4) : ℤ :=
  [0, 1, 0, -1].getD p.val 0 * [0, 0, 1, 1].getD q.val 0 * [1, 0, 0, 0].getD r.val 0

/-- The rank-7 decomposition sum: Σₘ (uₘ ⊗ vₘ ⊗ wₘ)[p,q,r]. -/
def strassenSum (p q r : Fin 4) : ℤ :=
  m1Term p q r + m2Term p q r + m3Term p q r + m4Term p q r +
    m5Term p q r + m6Term p q r + m7Term p q r

/-- **Strassen's ⟨2⟩ identity** (tensor form — the exact finite content of
experiment 1): the seven rank-1 terms sum to the structure tensor entrywise.
Exhibits rank(⟨2⟩) ≤ 7 constructively; pure kernel `decide` over ℤ, no floats. -/
theorem strassen_tensor_identity :
    ∀ p q r : Fin 4, strassenSum p q r = matmulTensor2 p q r := by decide

/-! ## Bilinear semantics — general form -/

/-- **Strassen's algorithm is correct for ALL integer 2×2 matrices**: with
A = [[a,b],[c,d]], B = [[e,f],[g,h]], the seven products combined per the
recipe give C = A·B entrywise. Strictly stronger than the station's LCG
cross-check (which remains as the executable checkpoint); each component is a
degree-2 polynomial identity, `ring` closes all four. -/
theorem strassen_bilinear (a b c d e f g h : ℤ) :
    ((a + d) * (e + h) + d * (g - e) - (a + b) * h + (b - d) * (g + h),
     a * (f - h) + (a + b) * h,
     (c + d) * e + d * (g - e),
     (a + d) * (e + h) - (c + d) * e + a * (f - h) + (c - a) * (e + f))
      = (a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h) := by
  simp only [Prod.mk.injEq]
  repeat' constructor
  all_goals ring

end TensorRankCertificates
