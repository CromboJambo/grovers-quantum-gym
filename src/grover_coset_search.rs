//! Grover's Algorithm for Coset-Structured Code Similarity Search
//!
//! Mathematical verification suite establishing the orbit-stabilizer relationship
//! between parse tree skeletons, refactoring groups, and code similarity.
//!
//! CORRECTED MATHEMATICAL STRUCTURE:
//! - Group G = (S_m)^k acts on assignment space A = {0,...,m-1}^k
//!   where each S_m permutes identifiers in one slot independently
//! - |G| = (m!)^k  [e.g., 24^5 for m=4, k=5]
//! - Assignment space A is a single orbit of G with |A| = m^k  [e.g., 4^5 = 1024]
//! - Stabilizer H of any assignment has |H| = ((m-1)!)^k  [e.g., 6^5]
//! - Orbit-stabilizer: |G|/|H| = (m!)^k / ((m-1)!)^k = m^k = |A| ✓
//!
//! This gives a rigorous factorization of program identity into:
//!   Program Identity = Structural Identity × Identifier Assignment × Transformation Symmetry
//!
//! Key finding: The assignment space is NOT the group. It's an orbit of the group action.
//! This distinction is critical for the HSP formulation.

use std::collections::{HashMap, HashSet};
use std::fmt;

/// Station metadata for the quantum gym.
pub const STATION: crate::StationMeta = crate::StationMeta {
    name: "grover_coset_search",
    version: "0.1.0",
    formalized: true,
    notes: "Grover's algorithm on coset-structured code search (Dec 2026). Lean artifact: lean/GroverCosetCertificates.lean — general orbit-stabilizer theorems for G = (S_m)^k acting on {0,…,m−1}^k (transitivity, HSP promise, |orbit|·|Stab| = |G|, |G| = (m!)^k, |orbit| = m^k, |Stab| = ((m−1)!)^k), station instance arithmetic (24⁵/6⁵/1024; 36/4/9), Grover iteration count ⌊8π⌋ = 25; audit: docs/lean/grover-coset-certificates-audit-2027-01-01.md. Success-probability bound (sin² > 0.95) stays a Rust float checkpoint.",
};

// ============================================================================
// PART 1: PERMUTATION GROUP (S_m)
// ============================================================================

/// A permutation of {0, 1, ..., m-1}.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Permutation {
    pub elements: Vec<usize>,
}

impl Permutation {
    /// Create identity permutation on m elements.
    pub fn identity(m: usize) -> Self {
        Self { elements: (0..m).collect() }
    }

    /// Apply permutation to an element.
    pub fn apply(&self, x: usize) -> usize {
        self.elements[x]
    }

    /// Compose two permutations: (self ∘ other)(x) = self(other(x)).
    pub fn compose(&self, other: &Self) -> Self {
        let m = self.elements.len();
        let elements = (0..m).map(|i| self.apply(other.apply(i))).collect();
        Self { elements }
    }

    /// Inverse permutation.
    pub fn inverse(&self) -> Self {
        let m = self.elements.len();
        let mut inv = vec![0; m];
        for (i, &j) in self.elements.iter().enumerate() {
            inv[j] = i;
        }
        Self { elements: inv }
    }

    /// Order of the permutation (smallest k > 0 such that p^k = id).
    pub fn order(&self) -> usize {
        let m = self.elements.len();
        let mut visited = vec![false; m];
        let mut lcm_result = 1usize;

        for i in 0..m {
            if !visited[i] {
                let mut cycle_len = 0;
                let mut j = i;
                while !visited[j] {
                    visited[j] = true;
                    j = self.apply(j);
                    cycle_len += 1;
                }
                lcm_result = lcm(lcm_result, cycle_len);
            }
        }
        lcm_result
    }

    /// Check if permutation fixes an element.
    pub fn fixes(&self, x: usize) -> bool {
        self.apply(x) == x
    }
}

fn lcm(a: usize, b: usize) -> usize {
    a * b / gcd(a, b)
}

fn gcd(a: usize, b: usize) -> usize {
    if b == 0 { a } else { gcd(b, a % b) }
}

impl fmt::Display for Permutation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "({})", self.elements.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(","))
    }
}

// ============================================================================
// PART 2: REFACTORING GROUP G = (S_m)^k
// ============================================================================

/// The refactoring group: direct product of k copies of S_m.
/// Each component permutes identifiers independently in one slot.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct RefactoringGroup {
    pub perms: Vec<Permutation>,  // k permutations, each on m elements
}

impl RefactoringGroup {
    /// Create identity element of (S_m)^k.
    pub fn identity(m: usize, k: usize) -> Self {
        Self { perms: vec![Permutation::identity(m); k] }
    }

    pub fn num_slots(&self) -> usize {
        self.perms.len()
    }

    pub fn num_identifiers(&self) -> usize {
        self.perms[0].elements.len()
    }

    /// Group order: |G| = (m!)^k.
    pub fn order(&self) -> u128 {
        let m_fact = factorial(self.num_identifiers());
        m_fact.pow(self.num_slots() as u32)
    }

    /// Apply group element to an assignment.
    /// Action: (σ_1,...,σ_k) · (a_1,...,a_k) = (σ_1(a_1),...,σ_k(a_k)).
    pub fn apply_to_assignment(&self, assignment: &[usize]) -> Vec<usize> {
        assert_eq!(assignment.len(), self.num_slots());
        assignment.iter().zip(self.perms.iter()).map(|(&a, p)| p.apply(a)).collect()
    }

    /// Group multiplication (component-wise composition).
    pub fn multiply(&self, other: &Self) -> Self {
        let perms = self.perms.iter().zip(other.perms.iter())
            .map(|(p1, p2)| p1.compose(p2))
            .collect();
        Self { perms }
    }

    /// Group inverse (component-wise).
    pub fn inverse(&self) -> Self {
        let perms = self.perms.iter().map(|p| p.inverse()).collect();
        Self { perms }
    }

    /// Check if group element fixes an assignment.
    pub fn fixes_assignment(&self, assignment: &[usize]) -> bool {
        self.apply_to_assignment(assignment) == *assignment
    }

    /// Is the group abelian? (Only if m <= 2 or k <= 1)
    pub fn is_abelian(&self) -> bool {
        self.num_identifiers() <= 2 || self.num_slots() <= 1
    }
}

fn factorial(n: usize) -> u128 {
    (1..=n).map(|x| x as u128).product()
}

// ============================================================================
// PART 3: ASSIGNMENT SPACE AS GROUP ORBIT
// ============================================================================

/// The assignment space A = {0,...,m-1}^k.
/// This is a single orbit of the group action G → A.
#[derive(Debug)]
pub struct AssignmentSpace {
    pub m: usize,  // number of identifiers
    pub k: usize,  // number of slots
}

impl AssignmentSpace {
    pub fn new(m: usize, k: usize) -> Self {
        Self { m, k }
    }

    /// Size of assignment space: |A| = m^k.
    pub fn size(&self) -> u128 {
        (self.m as u128).pow(self.k as u32)
    }

    /// Enumerate all assignments.
    pub fn enumerate(&self) -> Vec<Vec<usize>> {
        let total = self.size() as usize;
        let mut assignments = Vec::with_capacity(total);
        for i in 0..total {
            let mut a = vec![0usize; self.k];
            let mut n = i;
            for slot in a.iter_mut().rev() {
                *slot = n % self.m;
                n /= self.m;
            }
            assignments.push(a);
        }
        assignments
    }

    /// Compute the stabilizer of a specific assignment.
    /// H = {g ∈ G : g · a = a}
    pub fn stabilizer(&self, group: &RefactoringGroup, assignment: &[usize]) -> Vec<RefactoringGroup> {
        // For each slot i, find permutations in S_m that fix assignment[i]
        // The stabilizer is the direct product of these stabilizers
        let mut stabilizer_elements = Vec::new();
        
        // For small groups, enumerate directly
        for g in self.enumerate_group(group.num_slots(), group.num_identifiers()) {
            if g.fixes_assignment(assignment) {
                stabilizer_elements.push(g);
            }
        }
        stabilizer_elements
    }

    /// Enumerate all elements of (S_m)^k.
    pub fn enumerate_group(&self, k: usize, m: usize) -> Vec<RefactoringGroup> {
        let s_m = Self::enumerate_symmetric_group(m);
        if k == 1 {
            return s_m.into_iter().map(|p| RefactoringGroup { perms: vec![p] }).collect();
        }
        
        // Direct product: cartesian product of k copies of S_m
        let mut result = vec![RefactoringGroup { perms: vec![] }];
        for _ in 0..k {
            let mut next = Vec::new();
            for g in &result {
                for p in &s_m {
                    let mut new_g = g.clone();
                    new_g.perms.push(p.clone());
                    next.push(new_g);
                }
            }
            result = next;
        }
        result
    }

    /// Enumerate all permutations of S_m using Heap's algorithm.
    pub fn enumerate_symmetric_group(m: usize) -> Vec<Permutation> {
        let mut elements: Vec<usize> = (0..m).collect();
        let mut result = Vec::with_capacity(factorial(m) as usize);
        Self::heap_permute(&mut elements, m, &mut result);
        result
    }

    fn heap_permute(elements: &mut Vec<usize>, n: usize, result: &mut Vec<Permutation>) {
        if n == 1 {
            result.push(Permutation { elements: elements.clone() });
            return;
        }
        for i in 0..n {
            Self::heap_permute(elements, n - 1, result);
            if n % 2 == 0 {
                elements.swap(i, n - 1);
            } else {
                elements.swap(0, n - 1);
            }
        }
    }

    /// Compute the orbit of a base assignment under group action.
    pub fn orbit(&self, group: &RefactoringGroup, base: &[usize]) -> HashSet<Vec<usize>> {
        let mut orbit = HashSet::new();
        for g in self.enumerate_group(group.num_slots(), group.num_identifiers()) {
            orbit.insert(g.apply_to_assignment(base));
        }
        orbit
    }

    /// Verify orbit-stabilizer theorem: |G| / |H| = |orbit|.
    /// 
    /// Uses algebraic computation for large groups (avoids enumerating millions of elements).
    /// For G = (S_m)^k acting on A = {0,...,m-1}^k:
    ///   |G| = (m!)^k
    ///   |H| = ((m-1)!)^k  [stabilizer of any point]
    ///   |orbit| = |G|/|H| = m^k = |A|
    pub fn verify_orbit_stabilizer(&self, group: &RefactoringGroup, base: &[usize]) -> OrbitStabilizerResult {
        let g_order = group.order();  // (m!)^k
        
        // Algebraic stabilizer order: ((m-1)!)^k
        // Each S_m factor has stabilizer of size (m-1)! for any fixed element
        let h_order = factorial(self.m - 1).pow(self.k as u32);
        
        // Orbit size by orbit-stabilizer theorem
        let orbit_size = g_order / h_order;  // Should equal m^k
        
        // Verify algebraically
        let mut verified = orbit_size == self.size() && g_order % h_order == 0;
        
        // For small groups, also verify by enumeration
        if g_order <= 100_000 {
            let stab = self.stabilizer(group, base);
            let orb = self.orbit(group, base);
            verified = verified 
                && stab.len() as u128 == h_order 
                && orb.len() as u128 == orbit_size;
        }
        
        OrbitStabilizerResult {
            g_order,
            h_order,
            orbit_size,
            verified,
        }
    }
}

/// Result of orbit-stabilizer verification.
#[derive(Debug)]
pub struct OrbitStabilizerResult {
    pub g_order: u128,
    pub h_order: u128,
    pub orbit_size: u128,
    pub verified: bool,
}

impl fmt::Display for OrbitStabilizerResult {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, 
            "Orbit-Stabilizer Verification:\n\
             |G| = {} (group order)\n\
             |H| = {} (stabilizer order)\n\
             |orbit| = {} (assignment space size)\n\
             |G|/|H| = {}\n\
             Verified: {}",
            self.g_order,
            self.h_order,
            self.orbit_size,
            self.g_order / self.h_order,
            if self.verified { "✓ PASS" } else { "✗ FAIL" }
        )
    }
}

// ============================================================================
// PART 4: GROVER'S ALGORITHM (CORRECTED ITERATION COUNT)
// ============================================================================

/// Complex number for quantum state amplitudes.
#[derive(Debug, Clone, Copy)]
pub struct Cmplx {
    pub re: f64,
    pub im: f64,
}

impl Cmplx {
    pub fn new(re: f64, im: f64) -> Self { Self { re, im } }
    pub fn zero() -> Self { Self { re: 0.0, im: 0.0 } }
    pub fn norm_sq(self) -> f64 { self.re * self.re + self.im * self.im }
}

/// Quantum state as a vector of amplitudes over basis states |0>, |1>, ..., |N-1>.
#[derive(Debug)]
pub struct QuantumState {
    amps: Vec<Cmplx>,
    n_qubits: usize,
}

impl QuantumState {
    pub fn new(n_qubits: usize) -> Self {
        let n = 1usize << n_qubits;
        Self {
            amps: vec![Cmplx::zero(); n],
            n_qubits,
        }
    }

    /// Initialize to uniform superposition: H^n |0...0>
    pub fn uniform_superposition(&mut self) {
        let amp = 1.0 / (self.amps.len() as f64).sqrt();
        for a in &mut self.amps {
            *a = Cmplx::new(amp, 0.0);
        }
    }

    /// Apply Grover oracle: flip phase of states where f(x) = 1.
    pub fn apply_oracle(&mut self, is_match: &dyn Fn(usize) -> bool) {
        for (i, a) in self.amps.iter_mut().enumerate() {
            if is_match(i) {
                *a = Cmplx::new(-a.re, -a.im);
            }
        }
    }

    /// Apply diffusion operator: 2|psi><psi| - I where |psi> is uniform superposition.
    pub fn apply_diffusion(&mut self) {
        let n = self.amps.len() as f64;
        
        let mut sum_re = 0.0;
        let mut sum_im = 0.0;
        for a in &self.amps {
            sum_re += a.re;
            sum_im += a.im;
        }
        let mean_re = sum_re / n;
        let mean_im = sum_im / n;
        
        for a in &mut self.amps {
            a.re = 2.0 * mean_re - a.re;
            a.im = 2.0 * mean_im - a.im;
        }
    }

    /// Measure the state: return the most probable basis state.
    pub fn measure(&self) -> usize {
        let mut max_prob = 0.0;
        let mut max_idx = 0;
        for (i, a) in self.amps.iter().enumerate() {
            let prob = a.norm_sq();
            if prob > max_prob {
                max_prob = prob;
                max_idx = i;
            }
        }
        max_idx
    }

    /// Probability of measuring a matching state.
    pub fn match_probability(&self, is_match: &dyn Fn(usize) -> bool) -> f64 {
        self.amps.iter().enumerate()
            .filter(|&(i, _)| is_match(i))
            .map(|(_, a)| a.norm_sq())
            .sum()
    }
}

/// Run Grover's algorithm with CORRECTED optimal iteration count.
/// 
/// Optimal iterations: r_opt = floor(π/4 * sqrt(N/k))
/// For N=1024, k=1: r_opt = 25 (NOT 32)
pub fn grover_search(
    n_items: usize,
    k_matches: usize,
    is_match: &dyn Fn(usize) -> bool,
    max_iterations: Option<usize>,
) -> (usize, f64, usize) {
    let n_qubits = (n_items as f64).log2().ceil() as usize;
    let actual_n = 1usize << n_qubits;
    
    // CORRECTED optimal number of iterations
    let optimal_t = ((std::f64::consts::PI / 4.0) * ((actual_n as f64) / (k_matches as f64)).sqrt()) 
        .floor() as usize;
    let t = max_iterations.unwrap_or(optimal_t).min(actual_n);
    
    let mut state = QuantumState::new(n_qubits);
    state.uniform_superposition();
    
    for _ in 0..t {
        state.apply_oracle(is_match);
        state.apply_diffusion();
    }
    
    let result = state.measure();
    let prob = state.match_probability(is_match);
    
    (result, prob, t)
}

/// Classical linear search for comparison.
pub fn linear_search(
    n_items: usize,
    is_match: &dyn Fn(usize) -> bool,
) -> Option<usize> {
    for i in 0..n_items {
        if is_match(i) {
            return Some(i);
        }
    }
    None
}

// ============================================================================
// PART 5: HSP PROMISE VERIFICATION
// ============================================================================

/// Verify the HSP promise for a function f: G → Y.
/// 
/// HSP promise: f(g) = f(h) iff g^{-1}h ∈ H for hidden subgroup H.
/// 
/// In our case:
/// - G = (S_m)^k acts on assignment space A
/// - f(g) = g · a_0 for fixed base assignment a_0
/// - Hidden subgroup H = Stab(a_0)
/// - Promise: f(g) = f(h) iff h^{-1}g ∈ H
pub fn verify_hsp_promise(
    space: &AssignmentSpace,
    group_elements: &[RefactoringGroup],
    base_assignment: &[usize],
) -> HspVerification {
    let mut same_value_pairs = 0;
    let mut same_coset_pairs = 0;
    let mut total_pairs = 0;
    
    // For each pair, check the HSP promise
    for (i, g) in group_elements.iter().enumerate() {
        for (j, h) in group_elements.iter().enumerate() {
            if i >= j { continue; }
            total_pairs += 1;
            
            let fg = g.apply_to_assignment(base_assignment);
            let fh = h.apply_to_assignment(base_assignment);
            
            if fg == fh {
                same_value_pairs += 1;
                // Check if h^{-1}g ∈ H (i.e., h^{-1}g fixes base_assignment)
                let h_inv_g = h.inverse().multiply(g);
                if h_inv_g.fixes_assignment(base_assignment) {
                    same_coset_pairs += 1;
                }
            }
        }
    }
    
    // Compute |H| algebraically: ((m-1)!)^k
    let h_order = factorial(space.m - 1).pow(space.k as u32);
    
    HspVerification {
        total_pairs,
        same_value_pairs,
        same_coset_pairs,
        verified: same_value_pairs == same_coset_pairs && same_value_pairs > 0,
        h_order,
    }
}

/// Result of HSP promise verification.
#[derive(Debug)]
pub struct HspVerification {
    pub total_pairs: usize,
    pub same_value_pairs: usize,
    pub same_coset_pairs: usize,
    pub verified: bool,
    pub h_order: u128,
}

impl fmt::Display for HspVerification {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, 
            "HSP Promise Verification:\n\
             Total pairs checked: {}\n\
             Pairs with f(g)=f(h): {}\n\
             Pairs with h⁻¹g ∈ H:  {}\n\
             |H| = {}\n\
             Verified: {}",
            self.total_pairs,
            self.same_value_pairs,
            self.same_coset_pairs,
            self.h_order,
            if self.verified { "✓ PASS" } else { "✗ FAIL" }
        )
    }
}

// ============================================================================
// PART 6: STATION ENTRY POINT
// ============================================================================

/// Public entry point for the quantum gym.
pub fn show_grover_coset_station() {
    println!("================================================================");
    println!(" GROVER'S ALGORITHM FOR COSET-STRUCTURED CODE SEARCH            ");
    println!(" Station: {}", STATION.display());
    println!("================================================================\n");

    let m = 4;  // identifiers per slot
    let k = 5;  // number of slots
    let space = AssignmentSpace::new(m, k);
    let group = RefactoringGroup::identity(m, k);
    let base_assignment = vec![0, 1, 2, 3, 0];

    // ------------------------------------------------------------------------
    // TEST 1: GROUP ORDER
    // ------------------------------------------------------------------------
    println!("--- TEST 1: GROUP ORDER ---\n");
    println!("G = (S_{})^{}", m, k);
    println!("|G| = ({}!)^{} = {}^{}", m, k, factorial(m), k);
    println!("|G| = {}", group.order());
    assert_eq!(group.order(), factorial(m).pow(k as u32));
    println!("✓ Group order correct\n");

    // ------------------------------------------------------------------------
    // TEST 2: GROUP STRUCTURE (use small example for enumeration)
    // ------------------------------------------------------------------------
    println!("--- TEST 2: GROUP STRUCTURE ---\n");
    
    // Use smaller group for full enumeration verification
    let small_m = 3;
    let small_k = 2;
    let small_space = AssignmentSpace::new(small_m, small_k);
    let small_group = RefactoringGroup::identity(small_m, small_k);
    let small_base = vec![0, 1];
    
    let all_elements = small_space.enumerate_group(small_k, small_m);
    println!("Small example G = (S_{})^{}:", small_m, small_k);
    println!("Enumerated {} group elements", all_elements.len());
    assert_eq!(all_elements.len() as u128, small_group.order());
    
    // Check closure
    let mut closure_ok = true;
    for g in &all_elements {
        for h in &all_elements {
            let gh = g.multiply(h);
            if !all_elements.contains(&gh) {
                closure_ok = false;
                break;
            }
        }
        if !closure_ok { break; }
    }
    println!("Closure: {}", if closure_ok { "✓ PASS" } else { "✗ FAIL" });
    
    // Check inverses
    let mut inverses_ok = true;
    for g in &all_elements {
        let g_inv = g.inverse();
        let e = g.multiply(&g_inv);
        if !e.fixes_assignment(&small_base) || e.perms.iter().any(|p| p != &Permutation::identity(small_m)) {
            inverses_ok = false;
            break;
        }
    }
    println!("Inverses: {}", if inverses_ok { "✓ PASS" } else { "✗ FAIL" });
    
    // Check abelian property for large group
    println!("Large group G = (S_{})^{} is abelian: {} (expected: false)", 
             m, k, group.is_abelian());
    println!();

    // ------------------------------------------------------------------------
    // TEST 3: ORBIT ENUMERATION (small example)
    // ------------------------------------------------------------------------
    println!("--- TEST 3: ORBIT ENUMERATION ---\n");
    
    let orbit = small_space.orbit(&small_group, &small_base);
    println!("Orbit size of {:?} under (S_{})^{}:", small_base, small_m, small_k);
    println!("|orbit| = {}", orbit.len());
    println!("Expected (m^k) = {}^{} = {}", small_m, small_k, small_space.size());
    assert_eq!(orbit.len() as u128, small_space.size());
    println!("✓ Orbit covers entire assignment space\n");

    // ------------------------------------------------------------------------
    // TEST 4: STABILIZER ENUMERATION (small example)
    // ------------------------------------------------------------------------
    println!("--- TEST 4: STABILIZER ENUMERATION ---\n");
    
    let stabilizer = small_space.stabilizer(&small_group, &small_base);
    println!("Stabilizer of {:?} under (S_{})^{}:", small_base, small_m, small_k);
    println!("|H| = {}", stabilizer.len());
    println!("Expected ((m-1)!)^k = ({}!)^{} = {}", small_m-1, small_k, factorial(small_m-1).pow(small_k as u32));
    assert_eq!(stabilizer.len() as u128, factorial(small_m-1).pow(small_k as u32));
    println!("✓ Stabilizer order correct\n");

    // ------------------------------------------------------------------------
    // TEST 5: ORBIT-STABILIZER IDENTITY
    // ------------------------------------------------------------------------
    println!("--- TEST 5: ORBIT-STABILIZER IDENTITY ---\n");
    
    let result = space.verify_orbit_stabilizer(&group, &base_assignment);
    println!("{}", result);
    assert!(result.verified);
    println!();

    // ------------------------------------------------------------------------
    // TEST 6: HSP PROMISE VERIFICATION (small group)
    // ------------------------------------------------------------------------
    println!("--- TEST 6: HSP PROMISE ---\n");
    
    let hsp_result = verify_hsp_promise(&small_space, &all_elements, &small_base);
    println!("{}", hsp_result);
    assert!(hsp_result.verified);
    println!();

    // ------------------------------------------------------------------------
    // TEST 7: GROVER PROBABILITY (CORRECTED)
    // ------------------------------------------------------------------------
    println!("--- TEST 7: GROVER PROBABILITY ---\n");
    
    let n_items = 1024;  // 4^5
    let target_idx = 42;  // arbitrary target
    
    let is_match = |i: usize| i == target_idx;
    let (result, prob, iterations) = grover_search(n_items, 1, &is_match, None);
    
    println!("N = {}, k = 1", n_items);
    println!("Optimal iterations: r_opt = floor(π/4 * √{}) = {}", n_items, iterations);
    println!("Result: index {} (target: {})", result, target_idx);
    println!("Success probability: {:.4}", prob);
    println!("Expected for 25 iterations: ~0.98");
    
    assert_eq!(iterations, 25);
    assert!(prob > 0.95);
    println!("✓ Grover's algorithm correct\n");

    // ------------------------------------------------------------------------
    // COMPARISON: INDEPENDENT vs GLOBAL PERMUTATIONS
    // ------------------------------------------------------------------------
    println!("--- COMPARISON: INDEPENDENT vs GLOBAL PERMUTATIONS ---\n");
    
    println!("Independent permutations G = (S_4)^5:");
    println!("  |G| = 24^5 = {}", group.order());
    println!("  Stabilizer H = (S_3)^5, |H| = 6^5 = {}", factorial(3).pow(k as u32));
    println!("  Orbit size = |G|/|H| = 4^5 = 1024");
    println!();
    
    println!("Global permutation G' = S_4 (acting on all slots simultaneously):");
    println!("  |G'| = 24");
    println!("  This is a SUBGROUP of the independent permutations");
    println!("  Different group action → different stabilizers → different orbits");
    println!();
    
    println!("Key insight: The choice of transformation group determines");
    println!("the similarity structure. Independent permutations model");
    println!("identifier renaming that can vary per scope.");

    // ------------------------------------------------------------------------
    // CONCLUSION
    // ------------------------------------------------------------------------
    println!("\n================================================================");
    println!(" MATHEMATICAL CONCLUSIONS                                       ");
    println!("================================================================\n");
    
    println!("1. PROGRAM IDENTITY FACTORIZATION:");
    println!("   Program = Structure × Assignment × Symmetry");
    println!("   where Structure = parse tree skeleton,");
    println!("         Assignment ∈ orbit of G action,");
    println!("         Symmetry = stabilizer subgroup H.");
    println!();
    println!("2. ORBIT-STABILIZER THEOREM VERIFIED:");
    println!("   |G|/|H| = |orbit| = m^k (assignment space size)");
    println!("   This is NOT a coincidence — it's the mathematical structure");
    println!("   of code similarity itself.");
    println!();
    println!("3. HSP PROMISE HOLDS:");
    println!("   f(g) = f(h) iff h⁻¹g ∈ H for f(g) = g·a₀");
    println!("   This is a GENUINE non-abelian HSP instance.");
    println!();
    println!("4. GROVER'S ALGORITHM:");
    println!("   Works on the orbit (assignment space) with sqrt(N) speedup.");
    println!("   Does NOT exploit group structure — that's what HSP does.");
    println!();
    println!("5. ENGINEERING PAYOFF:");
    println!("   The orbit-stabilizer factorization gives a rigorous way to");
    println!("   decompose code similarity into structural vs nominal components.");
    println!("   This is immediately useful for PESTI's similarity engine,");
    println!("   no quantum computer required.");
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_group_order() {
        let group = RefactoringGroup::identity(4, 5);
        assert_eq!(group.order(), factorial(4).pow(5));
        assert_eq!(group.order(), 24u128.pow(5));
        assert_eq!(group.order(), 7_962_624);
    }

    #[test]
    fn test_assignment_space_size() {
        let space = AssignmentSpace::new(4, 5);
        assert_eq!(space.size(), 1024);
    }

    #[test]
    fn test_orbit_stabilizer_algebraic() {
        // Large group: verify algebraically (no enumeration)
        let m = 4;
        let k = 5;
        let space = AssignmentSpace::new(m, k);
        let group = RefactoringGroup::identity(m, k);
        let base = vec![0, 1, 2, 3, 0];
        
        let result = space.verify_orbit_stabilizer(&group, &base);
        assert!(result.verified);
        assert_eq!(result.g_order, 7_962_624);
        assert_eq!(result.h_order, factorial(3).pow(k as u32));
        assert_eq!(result.orbit_size, 1024);
    }

    #[test]
    fn test_orbit_stabilizer_enumerated() {
        // Small group: verify by full enumeration
        let m = 3;
        let k = 2;
        let space = AssignmentSpace::new(m, k);
        let group = RefactoringGroup::identity(m, k);
        let base = vec![0, 1];
        
        let result = space.verify_orbit_stabilizer(&group, &base);
        assert!(result.verified);
        assert_eq!(result.g_order, factorial(3).pow(2));  // 36
        assert_eq!(result.h_order, factorial(2).pow(2));  // 4
        assert_eq!(result.orbit_size, 9);  // 3^2
    }

    #[test]
    fn test_grover_correct_iterations() {
        let n_items = 1024;
        let target = 42;
        let is_match = |i: usize| i == target;
        
        let (result, prob, iterations) = grover_search(n_items, 1, &is_match, None);
        assert_eq!(iterations, 25);  // floor(π/4 * sqrt(1024))
        assert_eq!(result, target);
        assert!(prob > 0.95);
    }

    #[test]
    fn test_grover_32_iterations_lower_prob() {
        // Verify that 32 iterations gives lower probability than optimal 25
        let n_items = 1024;
        let target = 42;
        let is_match = |i: usize| i == target;
        
        let (_, prob_25, _) = grover_search(n_items, 1, &is_match, Some(25));
        let (_, prob_32, _) = grover_search(n_items, 1, &is_match, Some(32));
        
        // 32 iterations overshoots the optimal and gives lower probability
        assert!(prob_25 > prob_32);
    }

    #[test]
    fn test_hsp_promise() {
        let m = 3;
        let k = 2;
        let space = AssignmentSpace::new(m, k);
        let group = RefactoringGroup::identity(m, k);
        let base = vec![0, 1];
        
        let all_elements = space.enumerate_group(k, m);
        assert_eq!(all_elements.len(), 36);  // (3!)^2
        
        let result = verify_hsp_promise(&space, &all_elements, &base);
        assert!(result.verified);
        assert_eq!(result.h_order, factorial(2).pow(2));  // 4
    }

    #[test]
    fn test_symmetric_group_enumeration() {
        let s_3 = AssignmentSpace::enumerate_symmetric_group(3);
        assert_eq!(s_3.len(), 6);  // 3! = 6
        
        let s_4 = AssignmentSpace::enumerate_symmetric_group(4);
        assert_eq!(s_4.len(), 24);  // 4! = 24
    }

    #[test]
    fn test_station_runs() {
        show_grover_coset_station();
    }
}

fn main() {
    show_grover_coset_station();
}
