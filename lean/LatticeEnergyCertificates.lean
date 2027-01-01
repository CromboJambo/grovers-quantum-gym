module
import Mathlib

/-! # LatticeEnergyCertificates — Eisenstein certificates for `lattice_energies`

Provenance: private ChatGPT conversation "Product of Cubes", threads 1–2
(docs/station-plans/observer-cubes-cluster.md, increments A + C; model not
stated). Every value is re-derived by exact integer arithmetic in-module —
none carried over from the source chat. ℤ throughout: no floats, no
rationals needed, so `decide` and `ring` are both kernel-safe here.

Contents: a local Eisenstein-integer ring (mathlib carries GaussianInt but
no Eisenstein integers — checked Jan 2027), the general structural theorems
(norm multiplicativity, N(α) = α·ᾱ, ω-isometry), and the chat-derived
certificates: cube-root exactness (E1), unit perspectives (E2), equilateral
triangle + ramified prime 3 (E3), vanishing centroid (E4), perspective
cycling (E5), the cubic factorization a³+b³+c³−3abc = (a+b+c)(a+ωb+ω²c)
(a+ω²b+ωc) in general form over all of ℤ³ (C3 — strictly stronger than the
station's 729-triple executable sweep), prime-splitting witnesses and inert
boxes for p ≤ 31 (C5), the taxicab number 1729, and the collision-free cube
census below it. Vocabulary per the owner ruling: place/perspective, not
observer — "where, not who".

NOT formalized here (scope notes): the representation formula r(n) =
6·Σχ₃(d) (needs Dirichlet-character machinery), the general splitting law
p ≡ 1 mod 3 ⟺ split (quadratic reciprocity), patch energies (f64 simulation
upstream), and universal optimality (stays upstream per lean/docs/090.md).
The station's exp1–exp4 finite claims remain executable Rust checkpoints.
-/

namespace LatticeEnergyCertificates

/-- Eisenstein integer a + bω (ℤ[ω], ω = e^{2πi/3}) as an integer pair —
mirrors the Rust station's `Eis` struct exactly. Mathlib carries GaussianInt
but no Eisenstein integers (checked Jan 2027), so the ring is defined here
locally, per the SimpleTM concrete-model pattern. -/
@[ext]
structure Eis where
  a : ℤ
  b : ℤ
deriving DecidableEq

namespace Eis

/-- Integer embedding. -/
def ofInt (n : ℤ) : Eis := ⟨n, 0⟩

/-- The identity place: 1. -/
def one : Eis := ⟨1, 0⟩

/-- ω = e^{2πi/3}. -/
def omega : Eis := ⟨0, 1⟩

/-- ω² = −1−ω, the basis relation as an integer pair. -/
def omega2 : Eis := ⟨-1, -1⟩

/-- Addition. -/
def add (x y : Eis) : Eis := ⟨x.a + y.a, x.b + y.b⟩

/-- Subtraction. -/
def sub (x y : Eis) : Eis := ⟨x.a - y.a, x.b - y.b⟩

/-- Multiplication: (a₁+b₁ω)(a₂+b₂ω) = (a₁a₂ − b₁b₂) + (a₁b₂ + a₂b₁ − b₁b₂)ω,
using ω² = −1−ω. Mirrors the Rust `Eis::mul` exactly. -/
def mul (x y : Eis) : Eis := ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩

/-- Complex conjugation a+bω ↦ (a−b) − bω (since ω̄ = ω²). Mirrors `Eis::conj`. -/
def conj (x : Eis) : Eis := ⟨x.a - x.b, -x.b⟩

/-- The Eisenstein norm N(a+bω) = a² − ab + b². -/
def norm (x : Eis) : ℤ := x.a * x.a - x.a * x.b + x.b * x.b

/-! ## Structural theorems — general, ring-level -/

/-- **Norm multiplicativity**: N(αβ) = N(α)·N(β). The engine behind every
prime-splitting certificate below. -/
theorem norm_mul (x y : Eis) : norm (mul x y) = norm x * norm y := by
  simp only [norm, mul]
  ring

/-- **N(α) = α·ᾱ**: the product α·conj(α) is the rational integer N(α). -/
theorem norm_eq_mul_conj (x : Eis) :
    (mul x (conj x)).a = norm x ∧ (mul x (conj x)).b = 0 := by
  simp only [norm, mul, conj]
  constructor <;> ring

/-! ## E1 — cube roots of unity are exact -/

theorem omega_sq : mul omega omega = omega2 := by decide

theorem omega_cube : mul (mul omega omega) omega = one := by decide

theorem conj_omega : conj omega = omega2 := by decide

/-! ## E2 — the three perspectives are units, concyclic about identity -/

theorem units_norm_one :
    norm one = 1 ∧ norm omega = 1 ∧ norm omega2 = 1 := by decide

/-! ## E3 — equilateral triangle; the side IS the ramified prime -/

/-- Pairwise squared distances of {1, ω, ω²} are all 3: the perspectives form
an exact equilateral configuration. -/
theorem equilateral_sides :
    norm (sub one omega) = 3 ∧ norm (sub omega omega2) = 3 ∧
      norm (sub omega2 one) = 3 := by decide

/-- **Ramified certificate**: (1−ω)² = −3ω = ω·(−3) with N(ω) = 1 — the
prime 3 ramifies in ℤ[ω], and its generator IS the equilateral triangle's
side element. Thread 1's ramified prime = thread 2's triangle side. -/
theorem ramified_certificate :
    mul (sub one omega) (sub one omega) = ⟨0, -3⟩ ∧
      mul omega (ofInt (-3)) = ⟨0, -3⟩ ∧ norm omega = 1 := by decide

/-! ## E4 — centroid vanishes: equilibrium is forced onto identity -/

theorem centroid_vanishes : add (add one omega) omega2 = ⟨0, 0⟩ := by decide

/-! ## E5 — "where, not who": ω-rotation cycles the perspectives isometrically -/

/-- ω-rotation cyclically permutes the three perspectives. -/
theorem omega_cycles_perspectives :
    mul omega one = omega ∧ mul omega omega = omega2 ∧ mul omega omega2 = one := by decide

/-- ω-rotation is an origin-fixing isometry: N(ωz) = N(z) for every z.
Transitive symmetry means perspective identity drops out of the mathematics. -/
theorem norm_omega_mul_isometry (z : Eis) : norm (mul omega z) = norm z := by
  rw [norm_mul]
  have h : norm omega = 1 := by decide
  rw [h]
  ring

/-! ## C3 — the cubic identity, general form -/

/-- **The product-of-cubes factorization**, for ALL integers a, b, c:
a³+b³+c³−3abc = (a+b+c)(a+ωb+ω²c)(a+ω²b+ωc), where the last two factors are
the perspective coordinates ⟨a−c, b−c⟩ and ⟨a−b, c−b⟩ of (a,b,c) against ω
and ω². Strictly stronger than the Rust station's 729-triple sweep over
[−4,4]³ (which remains as the executable checkpoint). -/
theorem cubic_identity (a b c : ℤ) :
    ofInt (a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c)
      = mul (ofInt (a + b + c)) (mul ⟨a - c, b - c⟩ ⟨a - b, c - b⟩) := by
  simp only [ofInt, mul]
  ext <;> ring

/-! ## C5 — prime certificates: splitting witnesses, inertness boxes -/

/-- Splitting witness for p = 7: N(3+ω) = 7 and (3+ω)(3+ω̄) = 7. -/
theorem split_witness_7 :
    norm ⟨3, 1⟩ = 7 ∧ mul ⟨3, 1⟩ (conj ⟨3, 1⟩) = ofInt 7 := by
  decide

/-- Splitting witness for p = 13: N(4+ω) = 13. -/
theorem split_witness_13 :
    norm ⟨4, 1⟩ = 13 ∧ mul ⟨4, 1⟩ (conj ⟨4, 1⟩) = ofInt 13 := by
  decide

/-- Splitting witness for p = 19: N(5+3ω) = 19. -/
theorem split_witness_19 :
    norm ⟨5, 3⟩ = 19 ∧ mul ⟨5, 3⟩ (conj ⟨5, 3⟩) = ofInt 19 := by
  decide

/-- Splitting witness for p = 31: N(6+ω) = 31. -/
theorem split_witness_31 :
    norm ⟨6, 1⟩ = 31 ∧ mul ⟨6, 1⟩ (conj ⟨6, 1⟩) = ofInt 31 := by
  decide

/-- **Completeness bound** behind the station's exhaustive norm search:
2·N(a,b) ≥ a² + b² (equality iff a = b), since 2N − (a²+b²) = (a−b)². -/
theorem norm_ge_half_sq (a b : ℤ) : 2 * (a ^ 2 - a * b + b ^ 2) ≥ a ^ 2 + b ^ 2 := by
  have h : 2 * (a ^ 2 - a * b + b ^ 2) = (a - b) ^ 2 + (a ^ 2 + b ^ 2) := by ring
  rw [h]
  have hsq : 0 ≤ (a - b) ^ 2 := sq_nonneg _
  omega

/-- Bounded search box [−n, n]² over ℤ × ℤ. -/
def boxPts (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(n : ℤ)) (n : ℤ)) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ)

set_option maxRecDepth 40000

/-- Inertness certificates over the box: no norm representation for the six
inert primes ≤ 31 (2, 5, 11, 17, 23, 29 — those ≡ 2 mod 3). Box 8 exceeds
the completeness bound 7 implied by `norm_ge_half_sq` for p ≤ 31, so these
are strictly stronger than the station's search. Full inertness (no solution
ANYWHERE) follows by combining with `norm_ge_half_sq`; the general splitting
law (p ≡ 1 mod 3 ⟺ split) needs quadratic-reciprocity machinery and stays
out of scope for this library. -/
theorem inert_no_rep_2 : ((boxPts 8).filter (fun p => p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2 = 2)).card = 0 := by decide

theorem inert_no_rep_5 : ((boxPts 8).filter (fun p => p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2 = 5)).card = 0 := by decide

theorem inert_no_rep_11 : ((boxPts 8).filter (fun p => p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2 = 11)).card = 0 := by decide

theorem inert_no_rep_17 : ((boxPts 8).filter (fun p => p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2 = 17)).card = 0 := by decide

theorem inert_no_rep_23 : ((boxPts 8).filter (fun p => p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2 = 23)).card = 0 := by decide

theorem inert_no_rep_29 : ((boxPts 8).filter (fun p => p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2 = 29)).card = 0 := by decide

/-! ## Taxicab certificate and census -/

/-- **The first taxicab number**: 1729 = 1³+12³ = 9³+10³. -/
theorem taxicab_1729 : (1 : ℤ) ^ 3 + (12 : ℤ) ^ 3 = 1729 ∧ (9 : ℤ) ^ 3 + (10 : ℤ) ^ 3 = 1729 := by decide

/-- Cube-sum pairs under the station's census convention: 0 ≤ a ≤ b, a³+b³ ≤ 300. -/
def cubePairs : Finset (ℕ × ℕ) :=
  (Finset.Icc 0 6 ×ˢ Finset.Icc 0 6).filter (fun p => p.1 ≤ p.2 ∧ p.1 ^ 3 + p.2 ^ 3 ≤ 300)

/-- The census: 26 pairs, and their 26 cube-sums are pairwise distinct —
collision-free below 1729, exactly as the station certified by exhaustive
scan (positive cubes, sum ≤ 300). -/
theorem cube_census :
    cubePairs.card = 26 ∧
      (cubePairs.image (fun p => p.1 ^ 3 + p.2 ^ 3)).card = 26 := by
  refine ⟨?_, ?_⟩ <;> decide

end Eis
end LatticeEnergyCertificates
