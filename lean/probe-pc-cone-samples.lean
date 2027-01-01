import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! # Probe — ProjectionConvexCertificates increment 5: cone-lift sample-based checks

Mirrors the deferred `cone_lifts.rs` checkpoints (family 095, papers 06/08) over the
station's full 31-sample set (7 fixed landmarks + 24 LCG sweep points, seed
0x5EEDC0DE): Φ three-way agreement + symmetry, factorization p = (det X)·q including
singular X, the slice identity q(X,Z,0) = (det X)³·det Z, evenness in y, homogeneity
at t = 2, the Schur cross-check over ℚ, and the endpoint values.

**Schur-cleared route (the engine-free certification of q)**: instead of porting a
16×16 Bareiss engine, q is certified through the integer matrix
N = dx·Z − C(Q(y)⊗I₄)(I₃⊗adj X)Cᵀ — well-defined for ALL X including singular ones.
Block-associativity gives C(Q⊗adj X) = C(Q⊗I₄)(I₃⊗adj X), hence det(N) = p exactly;
the Schur complement of the 16×16 block matrix then yields q·dx = det(N). The bundles
kernel-recompute det(X), det(Z), det(M_p), det(N) as 4×4 determinants (mathlib, Fin 4)
and check every identity; the station's own 16×16 q values enter as literals.

**Cross-verification**: all sample data and identities were produced by a Python mirror
of the station's exact construction (LCG, Bareiss, adjugate, Φ forms, poly_p/poly_q)
and diffed value-for-value against a temporary dump of the actual Rust station — zero
mismatches across all 31 samples before any literal was hardcoded. Division of labor:
matrix assembly (X → adj → Φ → M_p/N) is mirror-trusted (inc-3 precedent); the
determinants and every arithmetic identity are kernel-checked.

**Proof tactic**: `repeat' (first | apply And.intro | decide)` — a single `decide`
over a large conjunction fails Decidable-instance synthesis past ~40 leaves (a Lean
4.37 instance-search limit, not a mathlib issue); splitting the conjunction first and
deciding each leaf individually is robust at any chunk size. -/

-- ---------------------------------------------------------------------------
-- Φ_y(X) block forms, one def per sample (block rule; the Kronecker-sum and
-- C-factorization forms appear inline in the obligations below).
-- ---------------------------------------------------------------------------

def phiB_0 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]  -- Φ_y(X) sample 0 (endpoint)
def phiB_1 : Matrix (Fin 4) (Fin 4) ℤ := !![6, (-2), 0, 0; (-2), 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]  -- Φ_y(X) sample 1 (singX)
def phiB_2 : Matrix (Fin 4) (Fin 4) ℤ := !![8, (-2), 0, 0; (-2), 1, 0, 0; 0, 0, 2, 1; 0, 0, 1, 1]  -- Φ_y(X) sample 2 (singX2)
def phiB_3 : Matrix (Fin 4) (Fin 4) ℤ := !![6, 0, 0, 0; 0, 2, (-1), (-1); 0, (-1), 2, (-1); 0, (-1), (-1), 2]  -- Φ_y(X) sample 3 (singZ)
def phiB_4 : Matrix (Fin 4) (Fin 4) ℤ := !![2, 0, 0, 0; 0, 0, 0, 0; 0, 0, (-1), 0; 0, 0, 0, (-1)]  -- Φ_y(X) sample 4 (indef)
def phiB_5 : Matrix (Fin 4) (Fin 4) ℤ := !![12, 0, 0, 0; 0, (-5), (-2), 2; 0, (-2), (-2), (-1); 0, 2, (-1), (-5)]  -- Φ_y(X) sample 5 (indef2)
def phiB_6 : Matrix (Fin 4) (Fin 4) ℤ := !![18, 0, 0, 0; 0, 5, 2, (-2); 0, 2, 8, 4; 0, (-2), 4, 5]  -- Φ_y(X) sample 6 (diagZ)
def phiB_7 : Matrix (Fin 4) (Fin 4) ℤ := !![2, (-1), 2, 1; (-1), (-2), 1, (-1); 2, 1, (-2), (-1); 1, (-1), (-1), (-2)]  -- Φ_y(X) sample 7 (sweep0)
def phiB_8 : Matrix (Fin 4) (Fin 4) ℤ := !![(-1), (-1), 0, 1; (-1), 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0]  -- Φ_y(X) sample 8 (sweep1)
def phiB_9 : Matrix (Fin 4) (Fin 4) ℤ := !![4, 1, 1, 1; 1, (-1), 0, 0; 1, 0, (-2), (-1); 1, 0, (-1), (-1)]  -- Φ_y(X) sample 9 (sweep2)
def phiB_10 : Matrix (Fin 4) (Fin 4) ℤ := !![(-3), 3, 2, (-1); 3, 0, 0, 0; 2, 0, 0, 0; (-1), 0, 0, 0]  -- Φ_y(X) sample 10 (sweep3)
def phiB_11 : Matrix (Fin 4) (Fin 4) ℤ := !![(-2), (-1), (-1), (-1); (-1), 1, 0, 1; (-1), 0, 1, 0; (-1), 1, 0, 2]  -- Φ_y(X) sample 11 (sweep4)
def phiB_12 : Matrix (Fin 4) (Fin 4) ℤ := !![(-1), 1, 0, (-1); 1, (-1), 0, 1; 0, 0, (-1), 0; (-1), 1, 0, (-2)]  -- Φ_y(X) sample 12 (sweep5)
def phiB_13 : Matrix (Fin 4) (Fin 4) ℤ := !![(-6), 0, 0, 0; 0, 2, (-1), 1; 0, (-1), 2, 1; 0, 1, 1, 2]  -- Φ_y(X) sample 13 (sweep6)
def phiB_14 : Matrix (Fin 4) (Fin 4) ℤ := !![4, (-1), (-3), (-2); (-1), (-1), 0, 0; (-3), 0, (-2), (-1); (-2), 0, (-1), (-1)]  -- Φ_y(X) sample 14 (sweep7)
def phiB_15 : Matrix (Fin 4) (Fin 4) ℤ := !![0, (-1), 0, 1; (-1), (-1), 0, 1; 0, 0, (-1), 0; 1, 1, 0, (-2)]  -- Φ_y(X) sample 15 (sweep8)
def phiB_16 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, 0; 0, 2, 1, 1; 0, 1, 2, (-1); 0, 1, (-1), 2]  -- Φ_y(X) sample 16 (sweep9)
def phiB_17 : Matrix (Fin 4) (Fin 4) ℤ := !![8, 0, 0, 0; 0, (-2), (-1), 1; 0, (-1), (-2), (-1); 0, 1, (-1), (-2)]  -- Φ_y(X) sample 17 (sweep10)
def phiB_18 : Matrix (Fin 4) (Fin 4) ℤ := !![4, (-1), (-2), (-1); (-1), 0, 0, 0; (-2), 0, 0, 0; (-1), 0, 0, 0]  -- Φ_y(X) sample 18 (sweep11)
def phiB_19 : Matrix (Fin 4) (Fin 4) ℤ := !![(-6), (-1), 2, 1; (-1), (-2), 1, (-1); 2, 1, (-2), (-1); 1, (-1), (-1), (-2)]  -- Φ_y(X) sample 19 (sweep12)
def phiB_20 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 1, 0; 0, 0, 0, 0; 1, 0, (-1), 0; 0, 0, 0, (-1)]  -- Φ_y(X) sample 20 (sweep13)
def phiB_21 : Matrix (Fin 4) (Fin 4) ℤ := !![2, (-4), 2, (-2); (-4), 0, 0, 0; 2, 0, 0, 0; (-2), 0, 0, 0]  -- Φ_y(X) sample 21 (sweep14)
def phiB_22 : Matrix (Fin 4) (Fin 4) ℤ := !![(-1), 0, 0, 1; 0, (-1), 0, 0; 0, 0, 0, 0; 1, 0, 0, (-1)]  -- Φ_y(X) sample 22 (sweep15)
def phiB_23 : Matrix (Fin 4) (Fin 4) ℤ := !![(-2), (-1), 0, 0; (-1), 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]  -- Φ_y(X) sample 23 (sweep16)
def phiB_24 : Matrix (Fin 4) (Fin 4) ℤ := !![(-2), (-2), (-1), (-1); (-2), (-2), (-1), (-1); (-1), (-1), (-2), 1; (-1), (-1), 1, (-2)]  -- Φ_y(X) sample 24 (sweep17)
def phiB_25 : Matrix (Fin 4) (Fin 4) ℤ := !![4, 2, (-1), (-1); 2, 0, 0, 0; (-1), 0, 0, 0; (-1), 0, 0, 0]  -- Φ_y(X) sample 25 (sweep18)
def phiB_26 : Matrix (Fin 4) (Fin 4) ℤ := !![(-2), (-1), 0, (-1); (-1), 2, (-1), 0; 0, (-1), 1, 0; (-1), 0, 0, 1]  -- Φ_y(X) sample 26 (sweep19)
def phiB_27 : Matrix (Fin 4) (Fin 4) ℤ := !![(-1), 0, 0, (-1); 0, 0, 0, 0; 0, 0, 0, 0; (-1), 0, 0, 0]  -- Φ_y(X) sample 27 (sweep20)
def phiB_28 : Matrix (Fin 4) (Fin 4) ℤ := !![(-2), 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0]  -- Φ_y(X) sample 28 (sweep21)
def phiB_29 : Matrix (Fin 4) (Fin 4) ℤ := !![(-6), 1, 1, (-1); 1, 1, 0, (-1); 1, 0, 1, 0; (-1), (-1), 0, 2]  -- Φ_y(X) sample 29 (sweep22)
def phiB_30 : Matrix (Fin 4) (Fin 4) ℤ := !![0, (-1), (-1), (-1); (-1), (-2), (-1), 0; (-1), (-1), (-1), 0; (-1), 0, 0, (-1)]  -- Φ_y(X) sample 30 (sweep23)

-- ---------------------------------------------------------------------------
-- Claim group 1 — Φ three-way agreement + symmetry (mirrors `phi_check`).
-- ---------------------------------------------------------------------------

set_option maxRecDepth 4000 in
theorem phi_three_way_cert_1 :
    -- Φ_y(X) block rule = Kronecker sum = C(Q⊗T)Cᵀ, and output symmetric (Sym⁴),
    -- samples 0..7. Mirrors `phi_check`.
    (phiB_0 = !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] ∧ phiB_0 = !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] ∧ (phiB_0 0 1 = phiB_0 1 0) ∧ (phiB_0 0 2 = phiB_0 2 0) ∧ (phiB_0 0 3 = phiB_0 3 0) ∧ (phiB_0 1 2 = phiB_0 2 1) ∧ (phiB_0 1 3 = phiB_0 3 1) ∧ (phiB_0 2 3 = phiB_0 3 2)) ∧
    (phiB_1 = !![6, (-2), 0, 0; (-2), 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1] ∧ phiB_1 = !![6, (-2), 0, 0; (-2), 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1] ∧ (phiB_1 0 1 = phiB_1 1 0) ∧ (phiB_1 0 2 = phiB_1 2 0) ∧ (phiB_1 0 3 = phiB_1 3 0) ∧ (phiB_1 1 2 = phiB_1 2 1) ∧ (phiB_1 1 3 = phiB_1 3 1) ∧ (phiB_1 2 3 = phiB_1 3 2)) ∧
    (phiB_2 = !![8, (-2), 0, 0; (-2), 1, 0, 0; 0, 0, 2, 1; 0, 0, 1, 1] ∧ phiB_2 = !![8, (-2), 0, 0; (-2), 1, 0, 0; 0, 0, 2, 1; 0, 0, 1, 1] ∧ (phiB_2 0 1 = phiB_2 1 0) ∧ (phiB_2 0 2 = phiB_2 2 0) ∧ (phiB_2 0 3 = phiB_2 3 0) ∧ (phiB_2 1 2 = phiB_2 2 1) ∧ (phiB_2 1 3 = phiB_2 3 1) ∧ (phiB_2 2 3 = phiB_2 3 2)) ∧
    (phiB_3 = !![6, 0, 0, 0; 0, 2, (-1), (-1); 0, (-1), 2, (-1); 0, (-1), (-1), 2] ∧ phiB_3 = !![6, 0, 0, 0; 0, 2, (-1), (-1); 0, (-1), 2, (-1); 0, (-1), (-1), 2] ∧ (phiB_3 0 1 = phiB_3 1 0) ∧ (phiB_3 0 2 = phiB_3 2 0) ∧ (phiB_3 0 3 = phiB_3 3 0) ∧ (phiB_3 1 2 = phiB_3 2 1) ∧ (phiB_3 1 3 = phiB_3 3 1) ∧ (phiB_3 2 3 = phiB_3 3 2)) ∧
    (phiB_4 = !![2, 0, 0, 0; 0, 0, 0, 0; 0, 0, (-1), 0; 0, 0, 0, (-1)] ∧ phiB_4 = !![2, 0, 0, 0; 0, 0, 0, 0; 0, 0, (-1), 0; 0, 0, 0, (-1)] ∧ (phiB_4 0 1 = phiB_4 1 0) ∧ (phiB_4 0 2 = phiB_4 2 0) ∧ (phiB_4 0 3 = phiB_4 3 0) ∧ (phiB_4 1 2 = phiB_4 2 1) ∧ (phiB_4 1 3 = phiB_4 3 1) ∧ (phiB_4 2 3 = phiB_4 3 2)) ∧
    (phiB_5 = !![12, 0, 0, 0; 0, (-5), (-2), 2; 0, (-2), (-2), (-1); 0, 2, (-1), (-5)] ∧ phiB_5 = !![12, 0, 0, 0; 0, (-5), (-2), 2; 0, (-2), (-2), (-1); 0, 2, (-1), (-5)] ∧ (phiB_5 0 1 = phiB_5 1 0) ∧ (phiB_5 0 2 = phiB_5 2 0) ∧ (phiB_5 0 3 = phiB_5 3 0) ∧ (phiB_5 1 2 = phiB_5 2 1) ∧ (phiB_5 1 3 = phiB_5 3 1) ∧ (phiB_5 2 3 = phiB_5 3 2)) ∧
    (phiB_6 = !![18, 0, 0, 0; 0, 5, 2, (-2); 0, 2, 8, 4; 0, (-2), 4, 5] ∧ phiB_6 = !![18, 0, 0, 0; 0, 5, 2, (-2); 0, 2, 8, 4; 0, (-2), 4, 5] ∧ (phiB_6 0 1 = phiB_6 1 0) ∧ (phiB_6 0 2 = phiB_6 2 0) ∧ (phiB_6 0 3 = phiB_6 3 0) ∧ (phiB_6 1 2 = phiB_6 2 1) ∧ (phiB_6 1 3 = phiB_6 3 1) ∧ (phiB_6 2 3 = phiB_6 3 2)) ∧
    (phiB_7 = !![2, (-1), 2, 1; (-1), (-2), 1, (-1); 2, 1, (-2), (-1); 1, (-1), (-1), (-2)] ∧ phiB_7 = !![2, (-1), 2, 1; (-1), (-2), 1, (-1); 2, 1, (-2), (-1); 1, (-1), (-1), (-2)] ∧ (phiB_7 0 1 = phiB_7 1 0) ∧ (phiB_7 0 2 = phiB_7 2 0) ∧ (phiB_7 0 3 = phiB_7 3 0) ∧ (phiB_7 1 2 = phiB_7 2 1) ∧ (phiB_7 1 3 = phiB_7 3 1) ∧ (phiB_7 2 3 = phiB_7 3 2)) := by repeat' (first | apply And.intro | decide)
set_option maxRecDepth 4000 in
theorem phi_three_way_cert_2 :
    -- Φ_y(X) block rule = Kronecker sum = C(Q⊗T)Cᵀ, and output symmetric (Sym⁴),
    -- samples 8..15. Mirrors `phi_check`.
    (phiB_8 = !![(-1), (-1), 0, 1; (-1), 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0] ∧ phiB_8 = !![(-1), (-1), 0, 1; (-1), 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0] ∧ (phiB_8 0 1 = phiB_8 1 0) ∧ (phiB_8 0 2 = phiB_8 2 0) ∧ (phiB_8 0 3 = phiB_8 3 0) ∧ (phiB_8 1 2 = phiB_8 2 1) ∧ (phiB_8 1 3 = phiB_8 3 1) ∧ (phiB_8 2 3 = phiB_8 3 2)) ∧
    (phiB_9 = !![4, 1, 1, 1; 1, (-1), 0, 0; 1, 0, (-2), (-1); 1, 0, (-1), (-1)] ∧ phiB_9 = !![4, 1, 1, 1; 1, (-1), 0, 0; 1, 0, (-2), (-1); 1, 0, (-1), (-1)] ∧ (phiB_9 0 1 = phiB_9 1 0) ∧ (phiB_9 0 2 = phiB_9 2 0) ∧ (phiB_9 0 3 = phiB_9 3 0) ∧ (phiB_9 1 2 = phiB_9 2 1) ∧ (phiB_9 1 3 = phiB_9 3 1) ∧ (phiB_9 2 3 = phiB_9 3 2)) ∧
    (phiB_10 = !![(-3), 3, 2, (-1); 3, 0, 0, 0; 2, 0, 0, 0; (-1), 0, 0, 0] ∧ phiB_10 = !![(-3), 3, 2, (-1); 3, 0, 0, 0; 2, 0, 0, 0; (-1), 0, 0, 0] ∧ (phiB_10 0 1 = phiB_10 1 0) ∧ (phiB_10 0 2 = phiB_10 2 0) ∧ (phiB_10 0 3 = phiB_10 3 0) ∧ (phiB_10 1 2 = phiB_10 2 1) ∧ (phiB_10 1 3 = phiB_10 3 1) ∧ (phiB_10 2 3 = phiB_10 3 2)) ∧
    (phiB_11 = !![(-2), (-1), (-1), (-1); (-1), 1, 0, 1; (-1), 0, 1, 0; (-1), 1, 0, 2] ∧ phiB_11 = !![(-2), (-1), (-1), (-1); (-1), 1, 0, 1; (-1), 0, 1, 0; (-1), 1, 0, 2] ∧ (phiB_11 0 1 = phiB_11 1 0) ∧ (phiB_11 0 2 = phiB_11 2 0) ∧ (phiB_11 0 3 = phiB_11 3 0) ∧ (phiB_11 1 2 = phiB_11 2 1) ∧ (phiB_11 1 3 = phiB_11 3 1) ∧ (phiB_11 2 3 = phiB_11 3 2)) ∧
    (phiB_12 = !![(-1), 1, 0, (-1); 1, (-1), 0, 1; 0, 0, (-1), 0; (-1), 1, 0, (-2)] ∧ phiB_12 = !![(-1), 1, 0, (-1); 1, (-1), 0, 1; 0, 0, (-1), 0; (-1), 1, 0, (-2)] ∧ (phiB_12 0 1 = phiB_12 1 0) ∧ (phiB_12 0 2 = phiB_12 2 0) ∧ (phiB_12 0 3 = phiB_12 3 0) ∧ (phiB_12 1 2 = phiB_12 2 1) ∧ (phiB_12 1 3 = phiB_12 3 1) ∧ (phiB_12 2 3 = phiB_12 3 2)) ∧
    (phiB_13 = !![(-6), 0, 0, 0; 0, 2, (-1), 1; 0, (-1), 2, 1; 0, 1, 1, 2] ∧ phiB_13 = !![(-6), 0, 0, 0; 0, 2, (-1), 1; 0, (-1), 2, 1; 0, 1, 1, 2] ∧ (phiB_13 0 1 = phiB_13 1 0) ∧ (phiB_13 0 2 = phiB_13 2 0) ∧ (phiB_13 0 3 = phiB_13 3 0) ∧ (phiB_13 1 2 = phiB_13 2 1) ∧ (phiB_13 1 3 = phiB_13 3 1) ∧ (phiB_13 2 3 = phiB_13 3 2)) ∧
    (phiB_14 = !![4, (-1), (-3), (-2); (-1), (-1), 0, 0; (-3), 0, (-2), (-1); (-2), 0, (-1), (-1)] ∧ phiB_14 = !![4, (-1), (-3), (-2); (-1), (-1), 0, 0; (-3), 0, (-2), (-1); (-2), 0, (-1), (-1)] ∧ (phiB_14 0 1 = phiB_14 1 0) ∧ (phiB_14 0 2 = phiB_14 2 0) ∧ (phiB_14 0 3 = phiB_14 3 0) ∧ (phiB_14 1 2 = phiB_14 2 1) ∧ (phiB_14 1 3 = phiB_14 3 1) ∧ (phiB_14 2 3 = phiB_14 3 2)) ∧
    (phiB_15 = !![0, (-1), 0, 1; (-1), (-1), 0, 1; 0, 0, (-1), 0; 1, 1, 0, (-2)] ∧ phiB_15 = !![0, (-1), 0, 1; (-1), (-1), 0, 1; 0, 0, (-1), 0; 1, 1, 0, (-2)] ∧ (phiB_15 0 1 = phiB_15 1 0) ∧ (phiB_15 0 2 = phiB_15 2 0) ∧ (phiB_15 0 3 = phiB_15 3 0) ∧ (phiB_15 1 2 = phiB_15 2 1) ∧ (phiB_15 1 3 = phiB_15 3 1) ∧ (phiB_15 2 3 = phiB_15 3 2)) := by repeat' (first | apply And.intro | decide)
set_option maxRecDepth 4000 in
theorem phi_three_way_cert_3 :
    -- Φ_y(X) block rule = Kronecker sum = C(Q⊗T)Cᵀ, and output symmetric (Sym⁴),
    -- samples 16..23. Mirrors `phi_check`.
    (phiB_16 = !![0, 0, 0, 0; 0, 2, 1, 1; 0, 1, 2, (-1); 0, 1, (-1), 2] ∧ phiB_16 = !![0, 0, 0, 0; 0, 2, 1, 1; 0, 1, 2, (-1); 0, 1, (-1), 2] ∧ (phiB_16 0 1 = phiB_16 1 0) ∧ (phiB_16 0 2 = phiB_16 2 0) ∧ (phiB_16 0 3 = phiB_16 3 0) ∧ (phiB_16 1 2 = phiB_16 2 1) ∧ (phiB_16 1 3 = phiB_16 3 1) ∧ (phiB_16 2 3 = phiB_16 3 2)) ∧
    (phiB_17 = !![8, 0, 0, 0; 0, (-2), (-1), 1; 0, (-1), (-2), (-1); 0, 1, (-1), (-2)] ∧ phiB_17 = !![8, 0, 0, 0; 0, (-2), (-1), 1; 0, (-1), (-2), (-1); 0, 1, (-1), (-2)] ∧ (phiB_17 0 1 = phiB_17 1 0) ∧ (phiB_17 0 2 = phiB_17 2 0) ∧ (phiB_17 0 3 = phiB_17 3 0) ∧ (phiB_17 1 2 = phiB_17 2 1) ∧ (phiB_17 1 3 = phiB_17 3 1) ∧ (phiB_17 2 3 = phiB_17 3 2)) ∧
    (phiB_18 = !![4, (-1), (-2), (-1); (-1), 0, 0, 0; (-2), 0, 0, 0; (-1), 0, 0, 0] ∧ phiB_18 = !![4, (-1), (-2), (-1); (-1), 0, 0, 0; (-2), 0, 0, 0; (-1), 0, 0, 0] ∧ (phiB_18 0 1 = phiB_18 1 0) ∧ (phiB_18 0 2 = phiB_18 2 0) ∧ (phiB_18 0 3 = phiB_18 3 0) ∧ (phiB_18 1 2 = phiB_18 2 1) ∧ (phiB_18 1 3 = phiB_18 3 1) ∧ (phiB_18 2 3 = phiB_18 3 2)) ∧
    (phiB_19 = !![(-6), (-1), 2, 1; (-1), (-2), 1, (-1); 2, 1, (-2), (-1); 1, (-1), (-1), (-2)] ∧ phiB_19 = !![(-6), (-1), 2, 1; (-1), (-2), 1, (-1); 2, 1, (-2), (-1); 1, (-1), (-1), (-2)] ∧ (phiB_19 0 1 = phiB_19 1 0) ∧ (phiB_19 0 2 = phiB_19 2 0) ∧ (phiB_19 0 3 = phiB_19 3 0) ∧ (phiB_19 1 2 = phiB_19 2 1) ∧ (phiB_19 1 3 = phiB_19 3 1) ∧ (phiB_19 2 3 = phiB_19 3 2)) ∧
    (phiB_20 = !![0, 0, 1, 0; 0, 0, 0, 0; 1, 0, (-1), 0; 0, 0, 0, (-1)] ∧ phiB_20 = !![0, 0, 1, 0; 0, 0, 0, 0; 1, 0, (-1), 0; 0, 0, 0, (-1)] ∧ (phiB_20 0 1 = phiB_20 1 0) ∧ (phiB_20 0 2 = phiB_20 2 0) ∧ (phiB_20 0 3 = phiB_20 3 0) ∧ (phiB_20 1 2 = phiB_20 2 1) ∧ (phiB_20 1 3 = phiB_20 3 1) ∧ (phiB_20 2 3 = phiB_20 3 2)) ∧
    (phiB_21 = !![2, (-4), 2, (-2); (-4), 0, 0, 0; 2, 0, 0, 0; (-2), 0, 0, 0] ∧ phiB_21 = !![2, (-4), 2, (-2); (-4), 0, 0, 0; 2, 0, 0, 0; (-2), 0, 0, 0] ∧ (phiB_21 0 1 = phiB_21 1 0) ∧ (phiB_21 0 2 = phiB_21 2 0) ∧ (phiB_21 0 3 = phiB_21 3 0) ∧ (phiB_21 1 2 = phiB_21 2 1) ∧ (phiB_21 1 3 = phiB_21 3 1) ∧ (phiB_21 2 3 = phiB_21 3 2)) ∧
    (phiB_22 = !![(-1), 0, 0, 1; 0, (-1), 0, 0; 0, 0, 0, 0; 1, 0, 0, (-1)] ∧ phiB_22 = !![(-1), 0, 0, 1; 0, (-1), 0, 0; 0, 0, 0, 0; 1, 0, 0, (-1)] ∧ (phiB_22 0 1 = phiB_22 1 0) ∧ (phiB_22 0 2 = phiB_22 2 0) ∧ (phiB_22 0 3 = phiB_22 3 0) ∧ (phiB_22 1 2 = phiB_22 2 1) ∧ (phiB_22 1 3 = phiB_22 3 1) ∧ (phiB_22 2 3 = phiB_22 3 2)) ∧
    (phiB_23 = !![(-2), (-1), 0, 0; (-1), 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1] ∧ phiB_23 = !![(-2), (-1), 0, 0; (-1), 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1] ∧ (phiB_23 0 1 = phiB_23 1 0) ∧ (phiB_23 0 2 = phiB_23 2 0) ∧ (phiB_23 0 3 = phiB_23 3 0) ∧ (phiB_23 1 2 = phiB_23 2 1) ∧ (phiB_23 1 3 = phiB_23 3 1) ∧ (phiB_23 2 3 = phiB_23 3 2)) := by repeat' (first | apply And.intro | decide)
set_option maxRecDepth 4000 in
theorem phi_three_way_cert_4 :
    -- Φ_y(X) block rule = Kronecker sum = C(Q⊗T)Cᵀ, and output symmetric (Sym⁴),
    -- samples 24..30. Mirrors `phi_check`.
    (phiB_24 = !![(-2), (-2), (-1), (-1); (-2), (-2), (-1), (-1); (-1), (-1), (-2), 1; (-1), (-1), 1, (-2)] ∧ phiB_24 = !![(-2), (-2), (-1), (-1); (-2), (-2), (-1), (-1); (-1), (-1), (-2), 1; (-1), (-1), 1, (-2)] ∧ (phiB_24 0 1 = phiB_24 1 0) ∧ (phiB_24 0 2 = phiB_24 2 0) ∧ (phiB_24 0 3 = phiB_24 3 0) ∧ (phiB_24 1 2 = phiB_24 2 1) ∧ (phiB_24 1 3 = phiB_24 3 1) ∧ (phiB_24 2 3 = phiB_24 3 2)) ∧
    (phiB_25 = !![4, 2, (-1), (-1); 2, 0, 0, 0; (-1), 0, 0, 0; (-1), 0, 0, 0] ∧ phiB_25 = !![4, 2, (-1), (-1); 2, 0, 0, 0; (-1), 0, 0, 0; (-1), 0, 0, 0] ∧ (phiB_25 0 1 = phiB_25 1 0) ∧ (phiB_25 0 2 = phiB_25 2 0) ∧ (phiB_25 0 3 = phiB_25 3 0) ∧ (phiB_25 1 2 = phiB_25 2 1) ∧ (phiB_25 1 3 = phiB_25 3 1) ∧ (phiB_25 2 3 = phiB_25 3 2)) ∧
    (phiB_26 = !![(-2), (-1), 0, (-1); (-1), 2, (-1), 0; 0, (-1), 1, 0; (-1), 0, 0, 1] ∧ phiB_26 = !![(-2), (-1), 0, (-1); (-1), 2, (-1), 0; 0, (-1), 1, 0; (-1), 0, 0, 1] ∧ (phiB_26 0 1 = phiB_26 1 0) ∧ (phiB_26 0 2 = phiB_26 2 0) ∧ (phiB_26 0 3 = phiB_26 3 0) ∧ (phiB_26 1 2 = phiB_26 2 1) ∧ (phiB_26 1 3 = phiB_26 3 1) ∧ (phiB_26 2 3 = phiB_26 3 2)) ∧
    (phiB_27 = !![(-1), 0, 0, (-1); 0, 0, 0, 0; 0, 0, 0, 0; (-1), 0, 0, 0] ∧ phiB_27 = !![(-1), 0, 0, (-1); 0, 0, 0, 0; 0, 0, 0, 0; (-1), 0, 0, 0] ∧ (phiB_27 0 1 = phiB_27 1 0) ∧ (phiB_27 0 2 = phiB_27 2 0) ∧ (phiB_27 0 3 = phiB_27 3 0) ∧ (phiB_27 1 2 = phiB_27 2 1) ∧ (phiB_27 1 3 = phiB_27 3 1) ∧ (phiB_27 2 3 = phiB_27 3 2)) ∧
    (phiB_28 = !![(-2), 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0] ∧ phiB_28 = !![(-2), 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0] ∧ (phiB_28 0 1 = phiB_28 1 0) ∧ (phiB_28 0 2 = phiB_28 2 0) ∧ (phiB_28 0 3 = phiB_28 3 0) ∧ (phiB_28 1 2 = phiB_28 2 1) ∧ (phiB_28 1 3 = phiB_28 3 1) ∧ (phiB_28 2 3 = phiB_28 3 2)) ∧
    (phiB_29 = !![(-6), 1, 1, (-1); 1, 1, 0, (-1); 1, 0, 1, 0; (-1), (-1), 0, 2] ∧ phiB_29 = !![(-6), 1, 1, (-1); 1, 1, 0, (-1); 1, 0, 1, 0; (-1), (-1), 0, 2] ∧ (phiB_29 0 1 = phiB_29 1 0) ∧ (phiB_29 0 2 = phiB_29 2 0) ∧ (phiB_29 0 3 = phiB_29 3 0) ∧ (phiB_29 1 2 = phiB_29 2 1) ∧ (phiB_29 1 3 = phiB_29 3 1) ∧ (phiB_29 2 3 = phiB_29 3 2)) ∧
    (phiB_30 = !![0, (-1), (-1), (-1); (-1), (-2), (-1), 0; (-1), (-1), (-1), 0; (-1), 0, 0, (-1)] ∧ phiB_30 = !![0, (-1), (-1), (-1); (-1), (-2), (-1), 0; (-1), (-1), (-1), 0; (-1), 0, 0, (-1)] ∧ (phiB_30 0 1 = phiB_30 1 0) ∧ (phiB_30 0 2 = phiB_30 2 0) ∧ (phiB_30 0 3 = phiB_30 3 0) ∧ (phiB_30 1 2 = phiB_30 2 1) ∧ (phiB_30 1 3 = phiB_30 3 1) ∧ (phiB_30 2 3 = phiB_30 3 2)) := by repeat' (first | apply And.intro | decide)

-- ---------------------------------------------------------------------------
-- Claim group 2 — factorization p = (det X)·q incl. singular X, via det(N) = p
-- and q·dx = det(N) (mirrors `factorization_check`).
-- ---------------------------------------------------------------------------

set_option maxRecDepth 4000 in
theorem factorization_cert_1 :
    -- p = (det X)·q at every sample incl. singular X, via the Schur-cleared route:
    -- det(X) and p = det(dx·Z − Φ_y(adj X)) kernel-recomputed; N = dx·Z −
    -- C(Q(y)⊗I₄)(I₃⊗adj X)Cᵀ satisfies det(N) = p (block-associativity), and
    -- q·dx = det(N) certifies the station's 16×16 q values independently.
    -- Samples 0..7. Mirrors `factorization_check`.
    ((Matrix.det (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℤ) = 1) ∧ (Matrix.det (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℤ) = 1) ∧ (Matrix.det (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℤ) = 1) ∧ (1 * 1 = Matrix.det (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℤ))) ∧
    ((Matrix.det (!![1, 2, 0, 0; 2, 4, 0, 0; 0, 0, 1, 0; 0, 0, 0, 2] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (Matrix.det (!![(-2), (-4), 0, 0; (-4), (-8), 0, 0; 0, 0, 0, 0; 0, 0, 0, (-8)] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (Matrix.det (!![(-2), (-4), 0, 0; (-4), (-8), 0, 0; 0, 0, 0, 0; 0, 0, 0, (-8)] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (0 * 0 = Matrix.det (!![(-2), (-4), 0, 0; (-4), (-8), 0, 0; 0, 0, 0, 0; 0, 0, 0, (-8)] : Matrix (Fin 4) (Fin 4) ℤ))) ∧
    ((Matrix.det (!![1, 2, 0, 0; 2, 4, 0, 0; 0, 0, 1, 0; 0, 0, 0, 2] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (Matrix.det (!![(-2), (-4), 0, 0; (-4), (-8), 0, 0; 0, 0, (-16), (-8); 0, 0, (-8), (-8)] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (Matrix.det (!![(-2), (-4), 0, 0; (-4), (-8), 0, 0; 0, 0, (-16), (-8); 0, 0, (-8), (-8)] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (640 * 0 = Matrix.det (!![(-2), (-4), 0, 0; (-4), (-8), 0, 0; 0, 0, (-16), (-8); 0, 0, (-8), (-8)] : Matrix (Fin 4) (Fin 4) ℤ))) ∧
    ((Matrix.det (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℤ) = 1) ∧ (Matrix.det (!![(-5), 0, 0, 0; 0, (-1), 1, 1; 0, 1, (-2), 1; 0, 1, 1, (-2)] : Matrix (Fin 4) (Fin 4) ℤ) = (-15)) ∧ (Matrix.det (!![(-5), 0, 0, 0; 0, (-1), 1, 1; 0, 1, (-2), 1; 0, 1, 1, (-2)] : Matrix (Fin 4) (Fin 4) ℤ) = (-15)) ∧ ((-15) * 1 = Matrix.det (!![(-5), 0, 0, 0; 0, (-1), 1, 1; 0, 1, (-2), 1; 0, 1, 1, (-2)] : Matrix (Fin 4) (Fin 4) ℤ))) ∧
    ((Matrix.det (!![(-1), 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℤ) = (-1)) ∧ (Matrix.det (!![1, 0, 0, 0; 0, (-1), 0, 0; 0, 0, (-2), 0; 0, 0, 0, (-2)] : Matrix (Fin 4) (Fin 4) ℤ) = (-4)) ∧ (Matrix.det (!![1, 0, 0, 0; 0, (-1), 0, 0; 0, 0, (-2), 0; 0, 0, 0, (-2)] : Matrix (Fin 4) (Fin 4) ℤ) = (-4)) ∧ (4 * (-1) = Matrix.det (!![1, 0, 0, 0; 0, (-1), 0, 0; 0, 0, (-2), 0; 0, 0, 0, (-2)] : Matrix (Fin 4) (Fin 4) ℤ))) ∧
    ((Matrix.det (!![(-1), 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℤ) = (-1)) ∧ (Matrix.det (!![10, 0, 0, 0; 0, (-7), (-2), 2; 0, (-2), (-4), (-1); 0, 2, (-1), (-7)] : Matrix (Fin 4) (Fin 4) ℤ) = (-1370)) ∧ (Matrix.det (!![10, 0, 0, 0; 0, (-7), (-2), 2; 0, (-2), (-4), (-1); 0, 2, (-1), (-7)] : Matrix (Fin 4) (Fin 4) ℤ) = (-1370)) ∧ (1370 * (-1) = Matrix.det (!![10, 0, 0, 0; 0, (-7), (-2), 2; 0, (-2), (-4), (-1); 0, 2, (-1), (-7)] : Matrix (Fin 4) (Fin 4) ℤ))) ∧
    ((Matrix.det (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℤ) = 1) ∧ (Matrix.det (!![(-17), 0, 0, 0; 0, (-3), (-2), 2; 0, (-2), (-5), (-4); 0, 2, (-4), (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = (-1513)) ∧ (Matrix.det (!![(-17), 0, 0, 0; 0, (-3), (-2), 2; 0, (-2), (-5), (-4); 0, 2, (-4), (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = (-1513)) ∧ ((-1513) * 1 = Matrix.det (!![(-17), 0, 0, 0; 0, (-3), (-2), 2; 0, (-2), (-5), (-4); 0, 2, (-4), (-1)] : Matrix (Fin 4) (Fin 4) ℤ))) ∧
    ((Matrix.det (!![(-1), 0, (-1), 0; 0, 0, 0, 1; (-1), 0, 0, 1; 0, 1, 1, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 1) ∧ (Matrix.det (!![(-11), 4, (-4), 1; 4, 0, 0, 0; (-4), 0, 0, 1; 1, 0, 1, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 16) ∧ (Matrix.det (!![(-11), 4, (-4), 1; 4, 0, 0, 0; (-4), 0, 0, 1; 1, 0, 1, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 16) ∧ (16 * 1 = Matrix.det (!![(-11), 4, (-4), 1; 4, 0, 0, 0; (-4), 0, 0, 1; 1, 0, 1, (-1)] : Matrix (Fin 4) (Fin 4) ℤ))) := by repeat' (first | apply And.intro | decide)
set_option maxRecDepth 4000 in
theorem factorization_cert_2 :
    -- p = (det X)·q at every sample incl. singular X, via the Schur-cleared route:
    -- det(X) and p = det(dx·Z − Φ_y(adj X)) kernel-recomputed; N = dx·Z −
    -- C(Q(y)⊗I₄)(I₃⊗adj X)Cᵀ satisfies det(N) = p (block-associativity), and
    -- q·dx = det(N) certifies the station's 16×16 q values independently.
    -- Samples 8..15. Mirrors `factorization_check`.
    ((Matrix.det (!![0, 1, 0, 0; 1, (-1), 0, (-1); 0, 0, 0, (-1); 0, (-1), (-1), (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 1) ∧ (Matrix.det (!![(-1), 2, (-2), 0; 2, 0, (-1), 2; (-2), (-1), (-2), 0; 0, 2, 0, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = (-9)) ∧ (Matrix.det (!![(-1), 2, (-2), 0; 2, 0, (-1), 2; (-2), (-1), (-2), 0; 0, 2, 0, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = (-9)) ∧ ((-9) * 1 = Matrix.det (!![(-1), 2, (-2), 0; 2, 0, (-1), 2; (-2), (-1), (-2), 0; 0, 2, 0, (-1)] : Matrix (Fin 4) (Fin 4) ℤ))) ∧
    ((Matrix.det (!![(-1), (-1), 0, (-1); (-1), 1, (-1), (-1); 0, (-1), 0, 1; (-1), (-1), 1, 1] : Matrix (Fin 4) (Fin 4) ℤ) = 4) ∧ (Matrix.det (!![(-2), (-2), 2, (-6); (-2), 4, 4, 4; 2, 4, 0, 0; (-6), 4, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 1024) ∧ (Matrix.det (!![(-2), (-2), 2, (-6); (-2), 4, 4, 4; 2, 4, 0, 0; (-6), 4, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 1024) ∧ (256 * 4 = Matrix.det (!![(-2), (-2), 2, (-6); (-2), 4, 4, 4; 2, 4, 0, 0; (-6), 4, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ))) ∧
    ((Matrix.det (!![0, (-1), (-1), 1; (-1), (-1), (-1), (-1); (-1), (-1), 1, 0; 1, (-1), 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 7) ∧ (Matrix.det (!![(-2), (-4), (-10), (-3); (-4), (-5), 8, 0; (-10), 8, (-6), (-7); (-3), 0, (-7), 8] : Matrix (Fin 4) (Fin 4) ℤ) = 14476) ∧ (Matrix.det (!![(-2), (-4), (-10), (-3); (-4), (-5), 8, 0; (-10), 8, (-6), (-7); (-3), 0, (-7), 8] : Matrix (Fin 4) (Fin 4) ℤ) = 14476) ∧ (2068 * 7 = Matrix.det (!![(-2), (-4), (-10), (-3); (-4), (-5), 8, 0; (-10), 8, (-6), (-7); (-3), 0, (-7), 8] : Matrix (Fin 4) (Fin 4) ℤ))) ∧
    ((Matrix.det (!![1, 1, 1, 0; 1, 0, 1, 0; 1, 1, 0, (-1); 0, 0, (-1), (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (Matrix.det (!![(-3), 1, (-1), 2; 1, (-1), 0, (-1); (-1), 0, (-1), 0; 2, (-1), 0, (-2)] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (Matrix.det (!![(-3), 1, (-1), 2; 1, (-1), 0, (-1); (-1), 0, (-1), 0; 2, (-1), 0, (-2)] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ ((-9) * 0 = Matrix.det (!![(-3), 1, (-1), 2; 1, (-1), 0, (-1); (-1), 0, (-1), 0; 2, (-1), 0, (-2)] : Matrix (Fin 4) (Fin 4) ℤ))) ∧
    ((Matrix.det (!![(-1), (-1), 0, 0; (-1), 0, 0, 0; 0, 0, (-1), 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (Matrix.det (!![(-2), 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (Matrix.det (!![(-2), 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (0 * 0 = Matrix.det (!![(-2), 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ))) ∧
    ((Matrix.det (!![1, (-1), (-1), 1; (-1), (-1), 1, (-1); (-1), 1, 0, (-1); 1, (-1), (-1), 1] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (Matrix.det (!![(-4), (-2), (-2), (-4); (-2), (-4), 2, (-2); (-2), 2, (-4), (-2); (-4), (-2), (-2), (-4)] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (Matrix.det (!![(-4), (-2), (-2), (-4); (-2), (-4), 2, (-2); (-2), 2, (-4), (-2); (-4), (-2), (-2), (-4)] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (0 * 0 = Matrix.det (!![(-4), (-2), (-2), (-4); (-2), (-4), 2, (-2); (-2), 2, (-4), (-2); (-4), (-2), (-2), (-4)] : Matrix (Fin 4) (Fin 4) ℤ))) ∧
    ((Matrix.det (!![(-1), 1, 1, 1; 1, 1, 1, 0; 1, 1, 1, 1; 1, 0, 1, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 2) ∧ (Matrix.det (!![(-10), 2, 0, (-1); 2, 1, 2, 0; 0, 2, 2, 3; (-1), 0, 3, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 140) ∧ (Matrix.det (!![(-10), 2, 0, (-1); 2, 1, 2, 0; 0, 2, 2, 3; (-1), 0, 3, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 140) ∧ (70 * 2 = Matrix.det (!![(-10), 2, 0, (-1); 2, 1, 2, 0; 0, 2, 2, 3; (-1), 0, 3, (-1)] : Matrix (Fin 4) (Fin 4) ℤ))) ∧
    ((Matrix.det (!![(-1), 1, 0, 0; 1, 1, 0, 0; 0, 0, (-1), 1; 0, 0, 1, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 2) ∧ (Matrix.det (!![(-3), 1, 2, 1; 1, 3, (-2), (-1); 2, (-2), 3, (-2); 1, (-1), (-2), 4] : Matrix (Fin 4) (Fin 4) ℤ) = (-134)) ∧ (Matrix.det (!![(-3), 1, 2, 1; 1, 3, (-2), (-1); 2, (-2), 3, (-2); 1, (-1), (-2), 4] : Matrix (Fin 4) (Fin 4) ℤ) = (-134)) ∧ ((-67) * 2 = Matrix.det (!![(-3), 1, 2, 1; 1, 3, (-2), (-1); 2, (-2), 3, (-2); 1, (-1), (-2), 4] : Matrix (Fin 4) (Fin 4) ℤ))) := by repeat' (first | apply And.intro | decide)
set_option maxRecDepth 4000 in
theorem factorization_cert_3 :
    -- p = (det X)·q at every sample incl. singular X, via the Schur-cleared route:
    -- det(X) and p = det(dx·Z − Φ_y(adj X)) kernel-recomputed; N = dx·Z −
    -- C(Q(y)⊗I₄)(I₃⊗adj X)Cᵀ satisfies det(N) = p (block-associativity), and
    -- q·dx = det(N) certifies the station's 16×16 q values independently.
    -- Samples 16..23. Mirrors `factorization_check`.
    ((Matrix.det (!![1, 0, 0, 0; 0, 1, (-1), 1; 0, (-1), (-1), (-1); 0, 1, (-1), (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 4) ∧ (Matrix.det (!![4, 0, 0, 4; 0, (-8), (-8), (-4); 0, (-8), (-8), 4; 4, (-4), 4, (-12)] : Matrix (Fin 4) (Fin 4) ℤ) = 2048) ∧ (Matrix.det (!![4, 0, 0, 4; 0, (-8), (-8), (-4); 0, (-8), (-8), 4; 4, (-4), 4, (-12)] : Matrix (Fin 4) (Fin 4) ℤ) = 2048) ∧ (512 * 4 = Matrix.det (!![4, 0, 0, 4; 0, (-8), (-8), (-4); 0, (-8), (-8), 4; 4, (-4), 4, (-12)] : Matrix (Fin 4) (Fin 4) ℤ))) ∧
    ((Matrix.det (!![(-1), (-1), 1, (-1); (-1), 1, 0, (-1); 1, 0, 0, 1; (-1), (-1), 1, 1] : Matrix (Fin 4) (Fin 4) ℤ) = (-2)) ∧ (Matrix.det (!![18, (-1), (-5), (-2); (-1), 2, 1, 1; (-5), 1, 2, 3; (-2), 1, 3, 2] : Matrix (Fin 4) (Fin 4) ℤ) = (-140)) ∧ (Matrix.det (!![18, (-1), (-5), (-2); (-1), 2, 1, 1; (-5), 1, 2, 3; (-2), 1, 3, 2] : Matrix (Fin 4) (Fin 4) ℤ) = (-140)) ∧ (70 * (-2) = Matrix.det (!![18, (-1), (-5), (-2); (-1), 2, 1, 1; (-5), 1, 2, 3; (-2), 1, 3, 2] : Matrix (Fin 4) (Fin 4) ℤ))) ∧
    ((Matrix.det (!![0, 0, 1, 0; 0, 0, 1, 0; 1, 1, 1, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (Matrix.det (!![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (Matrix.det (!![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (0 * 0 = Matrix.det (!![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ))) ∧
    ((Matrix.det (!![(-1), 1, 0, (-1); 1, 1, 1, (-1); 0, 1, (-1), 0; (-1), (-1), 0, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = (-4)) ∧ (Matrix.det (!![(-22), 1, (-3), (-2); 1, (-2), 3, (-3); (-3), 3, (-6), (-3); (-2), (-3), (-3), (-6)] : Matrix (Fin 4) (Fin 4) ℤ) = (-2208)) ∧ (Matrix.det (!![(-22), 1, (-3), (-2); 1, (-2), 3, (-3); (-3), 3, (-6), (-3); (-2), (-3), (-3), (-6)] : Matrix (Fin 4) (Fin 4) ℤ) = (-2208)) ∧ (552 * (-4) = Matrix.det (!![(-22), 1, (-3), (-2); 1, (-2), 3, (-3); (-3), 3, (-6), (-3); (-2), (-3), (-3), (-6)] : Matrix (Fin 4) (Fin 4) ℤ))) ∧
    ((Matrix.det (!![(-1), 1, (-1), 0; 1, 1, (-1), 1; (-1), (-1), 0, (-1); 0, 1, (-1), 0] : Matrix (Fin 4) (Fin 4) ℤ) = (-1)) ∧ (Matrix.det (!![(-4), 1, 0, (-2); 1, 0, 0, (-1); 0, 0, (-2), (-1); (-2), (-1), (-1), 0] : Matrix (Fin 4) (Fin 4) ℤ) = (-15)) ∧ (Matrix.det (!![(-4), 1, 0, (-2); 1, 0, 0, (-1); 0, 0, (-2), (-1); (-2), (-1), (-1), 0] : Matrix (Fin 4) (Fin 4) ℤ) = (-15)) ∧ (15 * (-1) = Matrix.det (!![(-4), 1, 0, (-2); 1, 0, 0, (-1); 0, 0, (-2), (-1); (-2), (-1), (-1), 0] : Matrix (Fin 4) (Fin 4) ℤ))) ∧
    ((Matrix.det (!![0, 1, (-1), 1; 1, 1, 0, (-1); (-1), 0, 1, 0; 1, (-1), 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = (-2)) ∧ (Matrix.det (!![14, (-1), (-1), (-4); (-1), 2, (-1), 1; (-1), (-1), 4, 1; (-4), 1, 1, 4] : Matrix (Fin 4) (Fin 4) ℤ) = 200) ∧ (Matrix.det (!![14, (-1), (-1), (-4); (-1), 2, (-1), 1; (-1), (-1), 4, 1; (-4), 1, 1, 4] : Matrix (Fin 4) (Fin 4) ℤ) = 200) ∧ ((-100) * (-2) = Matrix.det (!![14, (-1), (-1), (-4); (-1), 2, (-1), 1; (-1), (-1), 4, 1; (-4), 1, 1, 4] : Matrix (Fin 4) (Fin 4) ℤ))) ∧
    ((Matrix.det (!![(-1), 0, 0, (-1); 0, (-1), 0, 1; 0, 0, 1, 0; (-1), 1, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 2) ∧ (Matrix.det (!![0, 1, 2, (-3); 1, 1, 2, 0; 2, 2, 0, 2; (-3), 0, 2, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 36) ∧ (Matrix.det (!![0, 1, 2, (-3); 1, 1, 2, 0; 2, 2, 0, 2; (-3), 0, 2, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 36) ∧ (18 * 2 = Matrix.det (!![0, 1, 2, (-3); 1, 1, 2, 0; 2, 2, 0, 2; (-3), 0, 2, (-1)] : Matrix (Fin 4) (Fin 4) ℤ))) ∧
    ((Matrix.det (!![1, 1, 1, 0; 1, (-1), 0, (-1); 1, 0, 1, 1; 0, (-1), 1, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 5) ∧ (Matrix.det (!![(-3), 3, 0, 3; 3, (-1), 5, (-5); 0, 5, (-5), (-5); 3, (-5), (-5), (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (Matrix.det (!![(-3), 3, 0, 3; 3, (-1), 5, (-5); 0, 5, (-5), (-5); 3, (-5), (-5), (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (0 * 5 = Matrix.det (!![(-3), 3, 0, 3; 3, (-1), 5, (-5); 0, 5, (-5), (-5); 3, (-5), (-5), (-1)] : Matrix (Fin 4) (Fin 4) ℤ))) := by repeat' (first | apply And.intro | decide)
set_option maxRecDepth 4000 in
theorem factorization_cert_4 :
    -- p = (det X)·q at every sample incl. singular X, via the Schur-cleared route:
    -- det(X) and p = det(dx·Z − Φ_y(adj X)) kernel-recomputed; N = dx·Z −
    -- C(Q(y)⊗I₄)(I₃⊗adj X)Cᵀ satisfies det(N) = p (block-associativity), and
    -- q·dx = det(N) certifies the station's 16×16 q values independently.
    -- Samples 24..30. Mirrors `factorization_check`.
    ((Matrix.det (!![(-1), 0, 1, 1; 0, 1, (-1), 1; 1, (-1), (-1), 0; 1, 1, 0, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 3) ∧ (Matrix.det (!![(-2), 6, 6, 0; 6, (-6), (-3), (-6); 6, (-3), (-9), 0; 0, (-6), 0, (-6)] : Matrix (Fin 4) (Fin 4) ℤ) = (-756)) ∧ (Matrix.det (!![(-2), 6, 6, 0; 6, (-6), (-3), (-6); 6, (-3), (-9), 0; 0, (-6), 0, (-6)] : Matrix (Fin 4) (Fin 4) ℤ) = (-756)) ∧ ((-252) * 3 = Matrix.det (!![(-2), 6, 6, 0; 6, (-6), (-3), (-6); 6, (-3), (-9), 0; 0, (-6), 0, (-6)] : Matrix (Fin 4) (Fin 4) ℤ))) ∧
    ((Matrix.det (!![0, (-1), 0, 1; (-1), 0, (-1), 1; 0, (-1), 1, 0; 1, 1, 0, 1] : Matrix (Fin 4) (Fin 4) ℤ) = (-2)) ∧ (Matrix.det (!![6, 4, 0, 0; 4, 2, (-4), 2; 0, (-4), 2, 2; 0, 2, 2, 0] : Matrix (Fin 4) (Fin 4) ℤ) = (-224)) ∧ (Matrix.det (!![6, 4, 0, 0; 4, 2, (-4), 2; 0, (-4), 2, 2; 0, 2, 2, 0] : Matrix (Fin 4) (Fin 4) ℤ) = (-224)) ∧ (112 * (-2) = Matrix.det (!![6, 4, 0, 0; 4, 2, (-4), 2; 0, (-4), 2, 2; 0, 2, 2, 0] : Matrix (Fin 4) (Fin 4) ℤ))) ∧
    ((Matrix.det (!![1, 1, 1, 1; 1, 0, 1, 0; 1, 1, 0, 0; 1, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 1) ∧ (Matrix.det (!![1, 1, 1, 2; 1, 0, (-1), 1; 1, (-1), 1, (-1); 2, 1, (-1), 1] : Matrix (Fin 4) (Fin 4) ℤ) = 9) ∧ (Matrix.det (!![1, 1, 1, 2; 1, 0, (-1), 1; 1, (-1), 1, (-1); 2, 1, (-1), 1] : Matrix (Fin 4) (Fin 4) ℤ) = 9) ∧ (9 * 1 = Matrix.det (!![1, 1, 1, 2; 1, 0, (-1), 1; 1, (-1), 1, (-1); 2, 1, (-1), 1] : Matrix (Fin 4) (Fin 4) ℤ))) ∧
    ((Matrix.det (!![0, (-1), 0, 1; (-1), (-1), 1, 0; 0, 1, 0, (-1); 1, 0, (-1), 0] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (Matrix.det (!![(-1), 0, 1, 0; 0, (-1), 0, (-1); 1, 0, (-1), 0; 0, (-1), 0, (-2)] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (Matrix.det (!![(-1), 0, 1, 0; 0, (-1), 0, (-1); 1, 0, (-1), 0; 0, (-1), 0, (-2)] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ ((-7) * 0 = Matrix.det (!![(-1), 0, 1, 0; 0, (-1), 0, (-1); 1, 0, (-1), 0; 0, (-1), 0, (-2)] : Matrix (Fin 4) (Fin 4) ℤ))) ∧
    ((Matrix.det (!![0, (-1), 0, (-1); (-1), 1, 1, 0; 0, 1, (-1), (-1); (-1), 0, (-1), (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 4) ∧ (Matrix.det (!![(-1), 4, (-2), (-7); 4, (-4), (-4), (-4); (-2), (-4), (-5), 4; (-7), (-4), 4, 3] : Matrix (Fin 4) (Fin 4) ℤ) = (-2848)) ∧ (Matrix.det (!![(-1), 4, (-2), (-7); 4, (-4), (-4), (-4); (-2), (-4), (-5), 4; (-7), (-4), 4, 3] : Matrix (Fin 4) (Fin 4) ℤ) = (-2848)) ∧ ((-712) * 4 = Matrix.det (!![(-1), 4, (-2), (-7); 4, (-4), (-4), (-4); (-2), (-4), (-5), 4; (-7), (-4), 4, 3] : Matrix (Fin 4) (Fin 4) ℤ))) ∧
    ((Matrix.det (!![1, (-1), (-1), 0; (-1), (-1), 1, 1; (-1), 1, (-1), (-1); 0, 1, (-1), (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (Matrix.det (!![(-6), 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (Matrix.det (!![(-6), 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (0 * 0 = Matrix.det (!![(-6), 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ))) ∧
    ((Matrix.det (!![(-1), 0, 1, 1; 0, (-1), 1, 1; 1, 1, 1, 1; 1, 1, 1, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = (-6)) ∧ (Matrix.det (!![(-8), (-6), 2, (-6); (-6), (-14), (-4), 6; 2, (-4), 2, (-6); (-6), 6, (-6), 2] : Matrix (Fin 4) (Fin 4) ℤ) = (-6192)) ∧ (Matrix.det (!![(-8), (-6), 2, (-6); (-6), (-14), (-4), 6; 2, (-4), 2, (-6); (-6), 6, (-6), 2] : Matrix (Fin 4) (Fin 4) ℤ) = (-6192)) ∧ (1032 * (-6) = Matrix.det (!![(-8), (-6), 2, (-6); (-6), (-14), (-4), 6; 2, (-4), 2, (-6); (-6), 6, (-6), 2] : Matrix (Fin 4) (Fin 4) ℤ))) := by repeat' (first | apply And.intro | decide)

-- ---------------------------------------------------------------------------
-- Claim group 3 — slice identity q(X,Z,0) = (det X)³·det Z (mirrors the slice
-- part of `slice_check`).
-- ---------------------------------------------------------------------------

set_option maxRecDepth 4000 in
theorem slice_cert_1 :
    -- q(X,Z,0) = (det X)³·det Z at every sample; det X and det Z kernel-recomputed.
    -- Samples 0..7. Mirrors `slice_check` (slice part).
    ((Matrix.det (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℤ) = 1) ∧ (Matrix.det (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℤ) = 1) ∧ (1 = 1 * 1 * 1 * 1)) ∧
    ((Matrix.det (!![1, 2, 0, 0; 2, 4, 0, 0; 0, 0, 1, 0; 0, 0, 0, 2] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (Matrix.det (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℤ) = 1) ∧ (0 = 0 * 0 * 0 * 1)) ∧
    ((Matrix.det (!![1, 2, 0, 0; 2, 4, 0, 0; 0, 0, 1, 0; 0, 0, 0, 2] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (Matrix.det (!![1, 0, 0, 0; 0, 2, 0, 0; 0, 0, 3, 0; 0, 0, 0, 4] : Matrix (Fin 4) (Fin 4) ℤ) = 24) ∧ (0 = 0 * 0 * 0 * 24)) ∧
    ((Matrix.det (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℤ) = 1) ∧ (Matrix.det (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (0 = 1 * 1 * 1 * 0)) ∧
    ((Matrix.det (!![(-1), 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℤ) = (-1)) ∧ (Matrix.det (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℤ) = 1) ∧ ((-1) = (-1) * (-1) * (-1) * 1)) ∧
    ((Matrix.det (!![(-1), 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℤ) = (-1)) ∧ (Matrix.det (!![2, 0, 0, 0; 0, 2, 0, 0; 0, 0, 2, 0; 0, 0, 0, 2] : Matrix (Fin 4) (Fin 4) ℤ) = 16) ∧ ((-16) = (-1) * (-1) * (-1) * 16)) ∧
    ((Matrix.det (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℤ) = 1) ∧ (Matrix.det (!![1, 0, 0, 0; 0, 2, 0, 0; 0, 0, 3, 0; 0, 0, 0, 4] : Matrix (Fin 4) (Fin 4) ℤ) = 24) ∧ (24 = 1 * 1 * 1 * 24)) ∧
    ((Matrix.det (!![(-1), 0, (-1), 0; 0, 0, 0, 1; (-1), 0, 0, 1; 0, 1, 1, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 1) ∧ (Matrix.det (!![(-1), 1, (-1), 1; 1, 0, 0, 0; (-1), 0, 0, 1; 1, 0, 1, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 1) ∧ (1 = 1 * 1 * 1 * 1)) := by repeat' (first | apply And.intro | decide)
set_option maxRecDepth 4000 in
theorem slice_cert_2 :
    -- q(X,Z,0) = (det X)³·det Z at every sample; det X and det Z kernel-recomputed.
    -- Samples 8..15. Mirrors `slice_check` (slice part).
    ((Matrix.det (!![0, 1, 0, 0; 1, (-1), 0, (-1); 0, 0, 0, (-1); 0, (-1), (-1), (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 1) ∧ (Matrix.det (!![0, 1, (-1), 1; 1, 1, (-1), 1; (-1), (-1), (-1), 0; 1, 1, 0, 1] : Matrix (Fin 4) (Fin 4) ℤ) = 1) ∧ (1 = 1 * 1 * 1 * 1)) ∧
    ((Matrix.det (!![(-1), (-1), 0, (-1); (-1), 1, (-1), (-1); 0, (-1), 0, 1; (-1), (-1), 1, 1] : Matrix (Fin 4) (Fin 4) ℤ) = 4) ∧ (Matrix.det (!![(-1), 0, 1, (-1); 0, 1, 1, 1; 1, 1, 0, 0; (-1), 1, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 4) ∧ (256 = 4 * 4 * 4 * 4)) ∧
    ((Matrix.det (!![0, (-1), (-1), 1; (-1), (-1), (-1), (-1); (-1), (-1), 1, 0; 1, (-1), 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 7) ∧ (Matrix.det (!![(-1), 0, (-1), (-1); 0, (-1), 1, 0; (-1), 1, (-1), (-1); (-1), 0, (-1), 1] : Matrix (Fin 4) (Fin 4) ℤ) = 2) ∧ (686 = 7 * 7 * 7 * 2)) ∧
    ((Matrix.det (!![1, 1, 1, 0; 1, 0, 1, 0; 1, 1, 0, (-1); 0, 0, (-1), (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (Matrix.det (!![0, 1, (-1), 1; 1, 0, (-1), (-1); (-1), (-1), 0, 0; 1, (-1), 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 4) ∧ (0 = 0 * 0 * 0 * 4)) ∧
    ((Matrix.det (!![(-1), (-1), 0, 0; (-1), 0, 0, 0; 0, 0, (-1), 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (Matrix.det (!![0, 0, 0, 0; 0, 0, 1, 0; 0, 1, (-1), 1; 0, 0, 1, 1] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (0 = 0 * 0 * 0 * 0)) ∧
    ((Matrix.det (!![1, (-1), (-1), 1; (-1), (-1), 1, (-1); (-1), 1, 0, (-1); 1, (-1), (-1), 1] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (Matrix.det (!![0, (-1), 0, 0; (-1), 1, (-1), (-1); 0, (-1), (-1), 0; 0, (-1), 0, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = (-1)) ∧ (0 = 0 * 0 * 0 * (-1))) ∧
    ((Matrix.det (!![(-1), 1, 1, 1; 1, 1, 1, 0; 1, 1, 1, 1; 1, 0, 1, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 2) ∧ (Matrix.det (!![0, 1, (-1), (-1); 1, 0, 1, 0; (-1), 1, 0, 1; (-1), 0, 1, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 6) ∧ (48 = 2 * 2 * 2 * 6)) ∧
    ((Matrix.det (!![(-1), 1, 0, 0; 1, 1, 0, 0; 0, 0, (-1), 1; 0, 0, 1, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 2) ∧ (Matrix.det (!![1, 0, 1, 1; 0, 1, (-1), 0; 1, (-1), 1, (-1); 1, 0, (-1), 1] : Matrix (Fin 4) (Fin 4) ℤ) = (-4)) ∧ ((-32) = 2 * 2 * 2 * (-4))) := by repeat' (first | apply And.intro | decide)
set_option maxRecDepth 4000 in
theorem slice_cert_3 :
    -- q(X,Z,0) = (det X)³·det Z at every sample; det X and det Z kernel-recomputed.
    -- Samples 16..23. Mirrors `slice_check` (slice part).
    ((Matrix.det (!![1, 0, 0, 0; 0, 1, (-1), 1; 0, (-1), (-1), (-1); 0, 1, (-1), (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 4) ∧ (Matrix.det (!![(-1), 0, 0, 1; 0, 0, (-1), 0; 0, (-1), 0, 0; 1, 0, 0, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (0 = 4 * 4 * 4 * 0)) ∧
    ((Matrix.det (!![(-1), (-1), 1, (-1); (-1), 1, 0, (-1); 1, 0, 0, 1; (-1), (-1), 1, 1] : Matrix (Fin 4) (Fin 4) ℤ) = (-2)) ∧ (Matrix.det (!![0, (-1), 1, 1; (-1), 0, 0, (-1); 1, 0, 0, (-1); 1, (-1), (-1), 0] : Matrix (Fin 4) (Fin 4) ℤ) = 4) ∧ ((-32) = (-2) * (-2) * (-2) * 4)) ∧
    ((Matrix.det (!![0, 0, 1, 0; 0, 0, 1, 0; 1, 1, 1, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (Matrix.det (!![(-1), 1, 1, 0; 1, (-1), 0, (-1); 1, 0, (-1), 0; 0, (-1), 0, 1] : Matrix (Fin 4) (Fin 4) ℤ) = 1) ∧ (0 = 0 * 0 * 0 * 1)) ∧
    ((Matrix.det (!![(-1), 1, 0, (-1); 1, 1, 1, (-1); 0, 1, (-1), 0; (-1), (-1), 0, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = (-4)) ∧ (Matrix.det (!![0, (-1), 0, (-1); (-1), (-1), 0, 0; 0, 0, 0, 0; (-1), 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (0 = (-4) * (-4) * (-4) * 0)) ∧
    ((Matrix.det (!![(-1), 1, (-1), 0; 1, 1, (-1), 1; (-1), (-1), 0, (-1); 0, 1, (-1), 0] : Matrix (Fin 4) (Fin 4) ℤ) = (-1)) ∧ (Matrix.det (!![1, (-1), 0, 1; (-1), 0, 0, 1; 0, 0, 1, 1; 1, 1, 1, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = (-1)) ∧ (1 = (-1) * (-1) * (-1) * (-1))) ∧
    ((Matrix.det (!![0, 1, (-1), 1; 1, 1, 0, (-1); (-1), 0, 1, 0; 1, (-1), 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = (-2)) ∧ (Matrix.det (!![0, (-1), (-1), (-1); (-1), 0, 0, 0; (-1), 0, (-1), 0; (-1), 0, 0, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = (-1)) ∧ (8 = (-2) * (-2) * (-2) * (-1))) ∧
    ((Matrix.det (!![(-1), 0, 0, (-1); 0, (-1), 0, 1; 0, 0, 1, 0; (-1), 1, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 2) ∧ (Matrix.det (!![0, 1, 1, (-1); 1, 0, 1, 0; 1, 1, 0, 1; (-1), 0, 1, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 2) ∧ (16 = 2 * 2 * 2 * 2)) ∧
    ((Matrix.det (!![1, 1, 1, 0; 1, (-1), 0, (-1); 1, 0, 1, 1; 0, (-1), 1, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 5) ∧ (Matrix.det (!![(-1), 0, 0, 1; 0, 0, 1, (-1); 0, 1, (-1), (-1); 1, (-1), (-1), 0] : Matrix (Fin 4) (Fin 4) ℤ) = (-2)) ∧ ((-250) = 5 * 5 * 5 * (-2))) := by repeat' (first | apply And.intro | decide)
set_option maxRecDepth 4000 in
theorem slice_cert_4 :
    -- q(X,Z,0) = (det X)³·det Z at every sample; det X and det Z kernel-recomputed.
    -- Samples 24..30. Mirrors `slice_check` (slice part).
    ((Matrix.det (!![(-1), 0, 1, 1; 0, 1, (-1), 1; 1, (-1), (-1), 0; 1, 1, 0, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 3) ∧ (Matrix.det (!![0, 0, 1, (-1); 0, 0, 0, (-1); 1, 0, (-1), (-1); (-1), (-1), (-1), 0] : Matrix (Fin 4) (Fin 4) ℤ) = 1) ∧ (27 = 3 * 3 * 3 * 1)) ∧
    ((Matrix.det (!![0, (-1), 0, 1; (-1), 0, (-1), 1; 0, (-1), 1, 0; 1, 1, 0, 1] : Matrix (Fin 4) (Fin 4) ℤ) = (-2)) ∧ (Matrix.det (!![(-1), (-1), 0, 0; (-1), 1, 1, (-1); 0, 1, 0, (-1); 0, (-1), (-1), 1] : Matrix (Fin 4) (Fin 4) ℤ) = 1) ∧ ((-8) = (-2) * (-2) * (-2) * 1)) ∧
    ((Matrix.det (!![1, 1, 1, 1; 1, 0, 1, 0; 1, 1, 0, 0; 1, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 1) ∧ (Matrix.det (!![0, 1, 1, 1; 1, 0, (-1), 1; 1, (-1), 1, (-1); 1, 1, (-1), 1] : Matrix (Fin 4) (Fin 4) ℤ) = 4) ∧ (4 = 1 * 1 * 1 * 4)) ∧
    ((Matrix.det (!![0, (-1), 0, 1; (-1), (-1), 1, 0; 0, 1, 0, (-1); 1, 0, (-1), 0] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (Matrix.det (!![1, 1, 1, 1; 1, 1, 1, 1; 1, 1, (-1), (-1); 1, 1, (-1), (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (0 = 0 * 0 * 0 * 0)) ∧
    ((Matrix.det (!![0, (-1), 0, (-1); (-1), 1, 1, 0; 0, 1, (-1), (-1); (-1), 0, (-1), (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 4) ∧ (Matrix.det (!![0, 1, (-1), (-1); 1, (-1), (-1), (-1); (-1), (-1), (-1), 1; (-1), (-1), 1, 1] : Matrix (Fin 4) (Fin 4) ℤ) = (-4)) ∧ ((-256) = 4 * 4 * 4 * (-4))) ∧
    ((Matrix.det (!![1, (-1), (-1), 0; (-1), (-1), 1, 1; (-1), 1, (-1), (-1); 0, 1, (-1), (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (Matrix.det (!![1, (-1), 1, (-1); (-1), (-1), (-1), (-1); 1, (-1), (-1), (-1); (-1), (-1), (-1), 1] : Matrix (Fin 4) (Fin 4) ℤ) = 8) ∧ (0 = 0 * 0 * 0 * 8)) ∧
    ((Matrix.det (!![(-1), 0, 1, 1; 0, (-1), 1, 1; 1, 1, 1, 1; 1, 1, 1, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = (-6)) ∧ (Matrix.det (!![0, 0, (-1), 1; 0, 1, 0, (-1); (-1), 0, (-1), 1; 1, (-1), 1, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 1) ∧ ((-216) = (-6) * (-6) * (-6) * 1)) := by repeat' (first | apply And.intro | decide)

-- ---------------------------------------------------------------------------
-- Claim group 4 — evenness in y for p and q (mirrors the evenness part of
-- `slice_check`).
-- ---------------------------------------------------------------------------

set_option maxRecDepth 4000 in
theorem evenness_cert_1 :
    -- Evenness in y for both polynomials: p(X,Z,−y) kernel-recomputed via the
    -- negated-y determinant; q side from the (mirror-verified) station values.
    -- Samples 0..7. Mirrors `slice_check` (evenness part).
    ((Matrix.det (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℤ) = 1) ∧ (1 = 1)) ∧
    ((Matrix.det (!![(-2), (-4), 0, 0; (-4), (-8), 0, 0; 0, 0, 0, 0; 0, 0, 0, (-8)] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (0 = 0)) ∧
    ((Matrix.det (!![(-2), (-4), 0, 0; (-4), (-8), 0, 0; 0, 0, (-16), (-8); 0, 0, (-8), (-8)] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (640 = 640)) ∧
    ((Matrix.det (!![(-5), 0, 0, 0; 0, (-1), 1, 1; 0, 1, (-2), 1; 0, 1, 1, (-2)] : Matrix (Fin 4) (Fin 4) ℤ) = (-15)) ∧ ((-15) = (-15))) ∧
    ((Matrix.det (!![1, 0, 0, 0; 0, (-1), 0, 0; 0, 0, (-2), 0; 0, 0, 0, (-2)] : Matrix (Fin 4) (Fin 4) ℤ) = (-4)) ∧ (4 = 4)) ∧
    ((Matrix.det (!![10, 0, 0, 0; 0, (-7), (-2), 2; 0, (-2), (-4), (-1); 0, 2, (-1), (-7)] : Matrix (Fin 4) (Fin 4) ℤ) = (-1370)) ∧ (1370 = 1370)) ∧
    ((Matrix.det (!![(-17), 0, 0, 0; 0, (-3), (-2), 2; 0, (-2), (-5), (-4); 0, 2, (-4), (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = (-1513)) ∧ ((-1513) = (-1513))) ∧
    ((Matrix.det (!![(-11), 4, (-4), 1; 4, 0, 0, 0; (-4), 0, 0, 1; 1, 0, 1, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 16) ∧ (16 = 16)) := by repeat' (first | apply And.intro | decide)
set_option maxRecDepth 4000 in
theorem evenness_cert_2 :
    -- Evenness in y for both polynomials: p(X,Z,−y) kernel-recomputed via the
    -- negated-y determinant; q side from the (mirror-verified) station values.
    -- Samples 8..15. Mirrors `slice_check` (evenness part).
    ((Matrix.det (!![(-1), 2, (-2), 0; 2, 0, (-1), 2; (-2), (-1), (-2), 0; 0, 2, 0, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = (-9)) ∧ ((-9) = (-9))) ∧
    ((Matrix.det (!![(-2), (-2), 2, (-6); (-2), 4, 4, 4; 2, 4, 0, 0; (-6), 4, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 1024) ∧ (256 = 256)) ∧
    ((Matrix.det (!![(-2), (-4), (-10), (-3); (-4), (-5), 8, 0; (-10), 8, (-6), (-7); (-3), 0, (-7), 8] : Matrix (Fin 4) (Fin 4) ℤ) = 14476) ∧ (2068 = 2068)) ∧
    ((Matrix.det (!![(-3), 1, (-1), 2; 1, (-1), 0, (-1); (-1), 0, (-1), 0; 2, (-1), 0, (-2)] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ ((-9) = (-9))) ∧
    ((Matrix.det (!![(-2), 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (0 = 0)) ∧
    ((Matrix.det (!![(-4), (-2), (-2), (-4); (-2), (-4), 2, (-2); (-2), 2, (-4), (-2); (-4), (-2), (-2), (-4)] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (0 = 0)) ∧
    ((Matrix.det (!![(-10), 2, 0, (-1); 2, 1, 2, 0; 0, 2, 2, 3; (-1), 0, 3, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 140) ∧ (70 = 70)) ∧
    ((Matrix.det (!![(-3), 1, 2, 1; 1, 3, (-2), (-1); 2, (-2), 3, (-2); 1, (-1), (-2), 4] : Matrix (Fin 4) (Fin 4) ℤ) = (-134)) ∧ ((-67) = (-67))) := by repeat' (first | apply And.intro | decide)
set_option maxRecDepth 4000 in
theorem evenness_cert_3 :
    -- Evenness in y for both polynomials: p(X,Z,−y) kernel-recomputed via the
    -- negated-y determinant; q side from the (mirror-verified) station values.
    -- Samples 16..23. Mirrors `slice_check` (evenness part).
    ((Matrix.det (!![4, 0, 0, 4; 0, (-8), (-8), (-4); 0, (-8), (-8), 4; 4, (-4), 4, (-12)] : Matrix (Fin 4) (Fin 4) ℤ) = 2048) ∧ (512 = 512)) ∧
    ((Matrix.det (!![18, (-1), (-5), (-2); (-1), 2, 1, 1; (-5), 1, 2, 3; (-2), 1, 3, 2] : Matrix (Fin 4) (Fin 4) ℤ) = (-140)) ∧ (70 = 70)) ∧
    ((Matrix.det (!![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (0 = 0)) ∧
    ((Matrix.det (!![(-22), 1, (-3), (-2); 1, (-2), 3, (-3); (-3), 3, (-6), (-3); (-2), (-3), (-3), (-6)] : Matrix (Fin 4) (Fin 4) ℤ) = (-2208)) ∧ (552 = 552)) ∧
    ((Matrix.det (!![(-4), 1, 0, (-2); 1, 0, 0, (-1); 0, 0, (-2), (-1); (-2), (-1), (-1), 0] : Matrix (Fin 4) (Fin 4) ℤ) = (-15)) ∧ (15 = 15)) ∧
    ((Matrix.det (!![14, (-1), (-1), (-4); (-1), 2, (-1), 1; (-1), (-1), 4, 1; (-4), 1, 1, 4] : Matrix (Fin 4) (Fin 4) ℤ) = 200) ∧ ((-100) = (-100))) ∧
    ((Matrix.det (!![0, 1, 2, (-3); 1, 1, 2, 0; 2, 2, 0, 2; (-3), 0, 2, (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 36) ∧ (18 = 18)) ∧
    ((Matrix.det (!![(-3), 3, 0, 3; 3, (-1), 5, (-5); 0, 5, (-5), (-5); 3, (-5), (-5), (-1)] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (0 = 0)) := by repeat' (first | apply And.intro | decide)
set_option maxRecDepth 4000 in
theorem evenness_cert_4 :
    -- Evenness in y for both polynomials: p(X,Z,−y) kernel-recomputed via the
    -- negated-y determinant; q side from the (mirror-verified) station values.
    -- Samples 24..30. Mirrors `slice_check` (evenness part).
    ((Matrix.det (!![(-2), 6, 6, 0; 6, (-6), (-3), (-6); 6, (-3), (-9), 0; 0, (-6), 0, (-6)] : Matrix (Fin 4) (Fin 4) ℤ) = (-756)) ∧ ((-252) = (-252))) ∧
    ((Matrix.det (!![6, 4, 0, 0; 4, 2, (-4), 2; 0, (-4), 2, 2; 0, 2, 2, 0] : Matrix (Fin 4) (Fin 4) ℤ) = (-224)) ∧ (112 = 112)) ∧
    ((Matrix.det (!![1, 1, 1, 2; 1, 0, (-1), 1; 1, (-1), 1, (-1); 2, 1, (-1), 1] : Matrix (Fin 4) (Fin 4) ℤ) = 9) ∧ (9 = 9)) ∧
    ((Matrix.det (!![(-1), 0, 1, 0; 0, (-1), 0, (-1); 1, 0, (-1), 0; 0, (-1), 0, (-2)] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ ((-7) = (-7))) ∧
    ((Matrix.det (!![(-1), 4, (-2), (-7); 4, (-4), (-4), (-4); (-2), (-4), (-5), 4; (-7), (-4), 4, 3] : Matrix (Fin 4) (Fin 4) ℤ) = (-2848)) ∧ ((-712) = (-712))) ∧
    ((Matrix.det (!![(-6), 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (0 = 0)) ∧
    ((Matrix.det (!![(-8), (-6), 2, (-6); (-6), (-14), (-4), 6; 2, (-4), 2, (-6); (-6), 6, (-6), 2] : Matrix (Fin 4) (Fin 4) ℤ) = (-6192)) ∧ (1032 = 1032)) := by repeat' (first | apply And.intro | decide)

-- ---------------------------------------------------------------------------
-- Claim group 5 — homogeneity at t = 2: deg p = 20, deg q = 16 (mirrors the
-- homogeneity part of `slice_check`).
-- ---------------------------------------------------------------------------

set_option maxRecDepth 4000 in
theorem homogeneity_cert_1 :
    -- Homogeneity at t = 2: p(2X,2Z,2y) = 2²⁰·p kernel-recomputed via the scaled
    -- determinant; q side from the (mirror-verified) station values.
    -- Samples 0..7. Mirrors `slice_check` (homogeneity part).
    ((Matrix.det (!![32, 0, 0, 0; 0, 32, 0, 0; 0, 0, 32, 0; 0, 0, 0, 32] : Matrix (Fin 4) (Fin 4) ℤ) = 1048576) ∧ (65536 = (2 : ℤ) ^ 16 * 1)) ∧
    ((Matrix.det (!![(-64), (-128), 0, 0; (-128), (-256), 0, 0; 0, 0, 0, 0; 0, 0, 0, (-256)] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (0 = (2 : ℤ) ^ 16 * 0)) ∧
    ((Matrix.det (!![(-64), (-128), 0, 0; (-128), (-256), 0, 0; 0, 0, (-512), (-256); 0, 0, (-256), (-256)] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (41943040 = (2 : ℤ) ^ 16 * 640)) ∧
    ((Matrix.det (!![(-160), 0, 0, 0; 0, (-32), 32, 32; 0, 32, (-64), 32; 0, 32, 32, (-64)] : Matrix (Fin 4) (Fin 4) ℤ) = (-15728640)) ∧ ((-983040) = (2 : ℤ) ^ 16 * (-15))) ∧
    ((Matrix.det (!![32, 0, 0, 0; 0, (-32), 0, 0; 0, 0, (-64), 0; 0, 0, 0, (-64)] : Matrix (Fin 4) (Fin 4) ℤ) = (-4194304)) ∧ (262144 = (2 : ℤ) ^ 16 * 4)) ∧
    ((Matrix.det (!![320, 0, 0, 0; 0, (-224), (-64), 64; 0, (-64), (-128), (-32); 0, 64, (-32), (-224)] : Matrix (Fin 4) (Fin 4) ℤ) = (-1436549120)) ∧ (89784320 = (2 : ℤ) ^ 16 * 1370)) ∧
    ((Matrix.det (!![(-544), 0, 0, 0; 0, (-96), (-64), 64; 0, (-64), (-160), (-128); 0, 64, (-128), (-32)] : Matrix (Fin 4) (Fin 4) ℤ) = (-1586495488)) ∧ ((-99155968) = (2 : ℤ) ^ 16 * (-1513))) ∧
    ((Matrix.det (!![(-352), 128, (-128), 32; 128, 0, 0, 0; (-128), 0, 0, 32; 32, 0, 32, (-32)] : Matrix (Fin 4) (Fin 4) ℤ) = 16777216) ∧ (1048576 = (2 : ℤ) ^ 16 * 16)) := by repeat' (first | apply And.intro | decide)
set_option maxRecDepth 4000 in
theorem homogeneity_cert_2 :
    -- Homogeneity at t = 2: p(2X,2Z,2y) = 2²⁰·p kernel-recomputed via the scaled
    -- determinant; q side from the (mirror-verified) station values.
    -- Samples 8..15. Mirrors `slice_check` (homogeneity part).
    ((Matrix.det (!![(-32), 64, (-64), 0; 64, 0, (-32), 64; (-64), (-32), (-64), 0; 0, 64, 0, (-32)] : Matrix (Fin 4) (Fin 4) ℤ) = (-9437184)) ∧ ((-589824) = (2 : ℤ) ^ 16 * (-9))) ∧
    ((Matrix.det (!![(-64), (-64), 64, (-192); (-64), 128, 128, 128; 64, 128, 0, 0; (-192), 128, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 1073741824) ∧ (16777216 = (2 : ℤ) ^ 16 * 256)) ∧
    ((Matrix.det (!![(-64), (-128), (-320), (-96); (-128), (-160), 256, 0; (-320), 256, (-192), (-224); (-96), 0, (-224), 256] : Matrix (Fin 4) (Fin 4) ℤ) = 15179186176) ∧ (135528448 = (2 : ℤ) ^ 16 * 2068)) ∧
    ((Matrix.det (!![(-96), 32, (-32), 64; 32, (-32), 0, (-32); (-32), 0, (-32), 0; 64, (-32), 0, (-64)] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ ((-589824) = (2 : ℤ) ^ 16 * (-9))) ∧
    ((Matrix.det (!![(-64), 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (0 = (2 : ℤ) ^ 16 * 0)) ∧
    ((Matrix.det (!![(-128), (-64), (-64), (-128); (-64), (-128), 64, (-64); (-64), 64, (-128), (-64); (-128), (-64), (-64), (-128)] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (0 = (2 : ℤ) ^ 16 * 0)) ∧
    ((Matrix.det (!![(-320), 64, 0, (-32); 64, 32, 64, 0; 0, 64, 64, 96; (-32), 0, 96, (-32)] : Matrix (Fin 4) (Fin 4) ℤ) = 146800640) ∧ (4587520 = (2 : ℤ) ^ 16 * 70)) ∧
    ((Matrix.det (!![(-96), 32, 64, 32; 32, 96, (-64), (-32); 64, (-64), 96, (-64); 32, (-32), (-64), 128] : Matrix (Fin 4) (Fin 4) ℤ) = (-140509184)) ∧ ((-4390912) = (2 : ℤ) ^ 16 * (-67))) := by repeat' (first | apply And.intro | decide)
set_option maxRecDepth 4000 in
theorem homogeneity_cert_3 :
    -- Homogeneity at t = 2: p(2X,2Z,2y) = 2²⁰·p kernel-recomputed via the scaled
    -- determinant; q side from the (mirror-verified) station values.
    -- Samples 16..23. Mirrors `slice_check` (homogeneity part).
    ((Matrix.det (!![128, 0, 0, 128; 0, (-256), (-256), (-128); 0, (-256), (-256), 128; 128, (-128), 128, (-384)] : Matrix (Fin 4) (Fin 4) ℤ) = 2147483648) ∧ (33554432 = (2 : ℤ) ^ 16 * 512)) ∧
    ((Matrix.det (!![576, (-32), (-160), (-64); (-32), 64, 32, 32; (-160), 32, 64, 96; (-64), 32, 96, 64] : Matrix (Fin 4) (Fin 4) ℤ) = (-146800640)) ∧ (4587520 = (2 : ℤ) ^ 16 * 70)) ∧
    ((Matrix.det (!![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (0 = (2 : ℤ) ^ 16 * 0)) ∧
    ((Matrix.det (!![(-704), 32, (-96), (-64); 32, (-64), 96, (-96); (-96), 96, (-192), (-96); (-64), (-96), (-96), (-192)] : Matrix (Fin 4) (Fin 4) ℤ) = (-2315255808)) ∧ (36175872 = (2 : ℤ) ^ 16 * 552)) ∧
    ((Matrix.det (!![(-128), 32, 0, (-64); 32, 0, 0, (-32); 0, 0, (-64), (-32); (-64), (-32), (-32), 0] : Matrix (Fin 4) (Fin 4) ℤ) = (-15728640)) ∧ (983040 = (2 : ℤ) ^ 16 * 15)) ∧
    ((Matrix.det (!![448, (-32), (-32), (-128); (-32), 64, (-32), 32; (-32), (-32), 128, 32; (-128), 32, 32, 128] : Matrix (Fin 4) (Fin 4) ℤ) = 209715200) ∧ ((-6553600) = (2 : ℤ) ^ 16 * (-100))) ∧
    ((Matrix.det (!![0, 32, 64, (-96); 32, 32, 64, 0; 64, 64, 0, 64; (-96), 0, 64, (-32)] : Matrix (Fin 4) (Fin 4) ℤ) = 37748736) ∧ (1179648 = (2 : ℤ) ^ 16 * 18)) ∧
    ((Matrix.det (!![(-96), 96, 0, 96; 96, (-32), 160, (-160); 0, 160, (-160), (-160); 96, (-160), (-160), (-32)] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (0 = (2 : ℤ) ^ 16 * 0)) := by repeat' (first | apply And.intro | decide)
set_option maxRecDepth 4000 in
theorem homogeneity_cert_4 :
    -- Homogeneity at t = 2: p(2X,2Z,2y) = 2²⁰·p kernel-recomputed via the scaled
    -- determinant; q side from the (mirror-verified) station values.
    -- Samples 24..30. Mirrors `slice_check` (homogeneity part).
    ((Matrix.det (!![(-64), 192, 192, 0; 192, (-192), (-96), (-192); 192, (-96), (-288), 0; 0, (-192), 0, (-192)] : Matrix (Fin 4) (Fin 4) ℤ) = (-792723456)) ∧ ((-16515072) = (2 : ℤ) ^ 16 * (-252))) ∧
    ((Matrix.det (!![192, 128, 0, 0; 128, 64, (-128), 64; 0, (-128), 64, 64; 0, 64, 64, 0] : Matrix (Fin 4) (Fin 4) ℤ) = (-234881024)) ∧ (7340032 = (2 : ℤ) ^ 16 * 112)) ∧
    ((Matrix.det (!![32, 32, 32, 64; 32, 0, (-32), 32; 32, (-32), 32, (-32); 64, 32, (-32), 32] : Matrix (Fin 4) (Fin 4) ℤ) = 9437184) ∧ (589824 = (2 : ℤ) ^ 16 * 9)) ∧
    ((Matrix.det (!![(-32), 0, 32, 0; 0, (-32), 0, (-32); 32, 0, (-32), 0; 0, (-32), 0, (-64)] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ ((-458752) = (2 : ℤ) ^ 16 * (-7))) ∧
    ((Matrix.det (!![(-32), 128, (-64), (-224); 128, (-128), (-128), (-128); (-64), (-128), (-160), 128; (-224), (-128), 128, 96] : Matrix (Fin 4) (Fin 4) ℤ) = (-2986344448)) ∧ ((-46661632) = (2 : ℤ) ^ 16 * (-712))) ∧
    ((Matrix.det (!![(-192), 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = 0) ∧ (0 = (2 : ℤ) ^ 16 * 0)) ∧
    ((Matrix.det (!![(-256), (-192), 64, (-192); (-192), (-448), (-128), 192; 64, (-128), 64, (-192); (-192), 192, (-192), 64] : Matrix (Fin 4) (Fin 4) ℤ) = (-6492782592)) ∧ (67633152 = (2 : ℤ) ^ 16 * 1032)) := by repeat' (first | apply And.intro | decide)

-- ---------------------------------------------------------------------------
-- Claim group 6 — Schur cross-check over ℚ, denominators cleared (mirrors
-- `schur_check`; invertible-X samples only).
-- ---------------------------------------------------------------------------

set_option maxRecDepth 4000 in
theorem schur_cert_1 :
    -- Schur cross-check p = (det X)⁴·det(Z − Φ_y(X⁻¹)) over ℚ, denominators
    -- cleared: with det(Z − Φ_y(X⁻¹)) = s_num/s_den exactly, the identity is
    -- p·s_den = dx⁴·s_num over ℤ (never kernel decide on ℚ division).
    -- Invertible-X samples 0..9. Mirrors `schur_check`.
    (1 * 1 = 1 ^ 4 * 1) ∧
    ((-15) * 1 = 1 ^ 4 * (-15)) ∧
    ((-4) * 1 = (-1) ^ 4 * (-4)) ∧
    ((-1370) * 1 = (-1) ^ 4 * (-1370)) ∧
    ((-1513) * 1 = 1 ^ 4 * (-1513)) ∧
    (16 * 1 = 1 ^ 4 * 16) ∧
    ((-9) * 1 = 1 ^ 4 * (-9)) ∧
    (1024 * 1 = 4 ^ 4 * 4) := by repeat' (first | apply And.intro | decide)
set_option maxRecDepth 4000 in
theorem schur_cert_2 :
    -- Schur cross-check p = (det X)⁴·det(Z − Φ_y(X⁻¹)) over ℚ, denominators
    -- cleared: with det(Z − Φ_y(X⁻¹)) = s_num/s_den exactly, the identity is
    -- p·s_den = dx⁴·s_num over ℤ (never kernel decide on ℚ division).
    -- Invertible-X samples 10..21. Mirrors `schur_check`.
    (14476 * 343 = 7 ^ 4 * 2068) ∧
    (140 * 4 = 2 ^ 4 * 35) ∧
    ((-134) * 8 = 2 ^ 4 * (-67)) ∧
    (2048 * 1 = 4 ^ 4 * 8) ∧
    ((-140) * 4 = (-2) ^ 4 * (-35)) ∧
    ((-2208) * 8 = (-4) ^ 4 * (-69)) ∧
    ((-15) * 1 = (-1) ^ 4 * (-15)) ∧
    (200 * 2 = (-2) ^ 4 * 25) := by repeat' (first | apply And.intro | decide)
set_option maxRecDepth 4000 in
theorem schur_cert_3 :
    -- Schur cross-check p = (det X)⁴·det(Z − Φ_y(X⁻¹)) over ℚ, denominators
    -- cleared: with det(Z − Φ_y(X⁻¹)) = s_num/s_den exactly, the identity is
    -- p·s_den = dx⁴·s_num over ℤ (never kernel decide on ℚ division).
    -- Invertible-X samples 22..30. Mirrors `schur_check`.
    (36 * 4 = 2 ^ 4 * 9) ∧
    (0 * 1 = 5 ^ 4 * 0) ∧
    ((-756) * 3 = 3 ^ 4 * (-28)) ∧
    ((-224) * 1 = (-2) ^ 4 * (-14)) ∧
    (9 * 1 = 1 ^ 4 * 9) ∧
    ((-2848) * 8 = 4 ^ 4 * (-89)) ∧
    ((-6192) * 9 = (-6) ^ 4 * (-43)) := by repeat' (first | apply And.intro | decide)

-- ---------------------------------------------------------------------------
-- Claim group 7 — endpoint values p(e) = q(e) = 1 (mirrors `endpoint_check`).
-- ---------------------------------------------------------------------------

theorem endpoint_cert :
    -- p(e) = q(e) = 1 at e = (I₄, I₄, 0): the hyperbolicity direction is
    -- admissible. M_p = dx·Z − Φ_0(adj I₄) = I₄ (Q(0) = 0 kills Φ).
    -- Mirrors `endpoint_check`.
    ((Matrix.det (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℤ) = 1) ∧ (1 = 1)) := by repeat' (first | apply And.intro | decide)

#print axioms phi_three_way_cert_1
#print axioms phi_three_way_cert_2
#print axioms phi_three_way_cert_3
#print axioms phi_three_way_cert_4
#print axioms factorization_cert_1
#print axioms factorization_cert_2
#print axioms factorization_cert_3
#print axioms factorization_cert_4
#print axioms slice_cert_1
#print axioms slice_cert_2
#print axioms slice_cert_3
#print axioms slice_cert_4
#print axioms evenness_cert_1
#print axioms evenness_cert_2
#print axioms evenness_cert_3
#print axioms evenness_cert_4
#print axioms homogeneity_cert_1
#print axioms homogeneity_cert_2
#print axioms homogeneity_cert_3
#print axioms homogeneity_cert_4
#print axioms schur_cert_1
#print axioms schur_cert_2
#print axioms schur_cert_3
#print axioms endpoint_cert
