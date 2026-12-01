//! Grover's Algorithm for Coset-Structured Code Similarity Search
//!
//! Demonstrates the mathematical connection between parse tree skeletons,
//! refactoring groups, and quantum search algorithms.
//!
//! Key findings:
//! 1. Parse tree skeletons form cosets of a refactoring group
//! 2. The refactoring group is NON-ABELIAN for realistic identifier spaces
//! 3. Grover's algorithm gives sqrt(N) speedup regardless of group structure
//! 4. HSP techniques (Anthropic paper) would give exponential speedup but
//!    require non-abelian HSP machinery and efficient state preparation

use std::collections::HashMap;

/// Station metadata for the quantum gym.
pub const STATION: &str = "grover_coset_search";
pub const VERSION: &str = "0.1.0";

// ============================================================================
// FORMAL REFACTORING GROUP STRUCTURE
// ============================================================================

/// A parse tree skeleton: rule labels + hierarchy, no identifier text.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Skeleton {
    pub rules: Vec<String>,
    pub parents: Vec<i32>,
}

impl Skeleton {
    pub fn new(rules: Vec<String>, parents: Vec<i32>) -> Self {
        assert_eq!(rules.len(), parents.len());
        Self { rules, parents }
    }

    pub fn num_nodes(&self) -> usize {
        self.rules.len()
    }

    /// Count how many nodes are "identifier slots" (leaves that hold names).
    pub fn identifier_slots(&self) -> Vec<usize> {
        let n = self.num_nodes();
        let mut has_child = vec![false; n];
        for &p in &self.parents {
            if p >= 0 {
                has_child[p as usize] = true;
            }
        }
        (0..n).filter(|&i| !has_child[i]).collect()
    }

    pub fn display(&self) -> String {
        let n = self.num_nodes();
        let mut lines = Vec::new();
        
        let mut children: HashMap<i32, Vec<usize>> = HashMap::new();
        for (i, &p) in self.parents.iter().enumerate() {
            children.entry(p).or_default().push(i);
        }
        
        fn walk(node: i32, depth: usize, children: &HashMap<i32, Vec<usize>>, rules: &[String], lines: &mut Vec<String>) {
            let indent = "  ".repeat(depth);
            lines.push(format!("{}[{}] {}", indent, node, rules[node as usize]));
            if let Some(kids) = children.get(&node) {
                for &child in kids {
                    walk(child as i32, depth + 1, children, rules, lines);
                }
            }
        }
        
        // Find the root (node with parent -1) and walk from there
        for i in 0..n {
            if self.parents[i] == -1 {
                walk(i as i32, 0, &children, &self.rules, &mut lines);
            }
        }
        
        lines.join("\n")
    }
}

/// The refactoring group for a given skeleton.
/// 
/// MATHEMATICAL STRUCTURE:
/// For a skeleton S with k identifier slots, the refactoring group is the
/// direct product of symmetric groups on the available identifiers for each slot.
/// 
/// If all k slots can take any of m possible identifiers (independently), then:
///   R_S = S_m x S_m x ... x S_m  (k copies)
///   |R_S| = m^k
/// 
/// This group is ABELIAN if and only if m <= 2 (since S_m is non-abelian for m >= 3).
/// 
/// KEY INSIGHT: For realistic identifier spaces (m >> 2), the refactoring group
/// is NON-ABELIAN. This means Simon's algorithm (which requires abelian groups)
/// does NOT directly apply - we need the full non-abelian HSP machinery from
/// the Anthropic paper.
#[derive(Debug, Clone)]
pub struct RefactoringGroup {
    pub skeleton: Skeleton,
    pub num_identifiers: usize,
}

impl RefactoringGroup {
    pub fn new(skeleton: Skeleton, num_identifiers: usize) -> Self {
        Self { skeleton, num_identifiers }
    }

    pub fn order(&self) -> u128 {
        let k = self.skeleton.identifier_slots().len();
        (self.num_identifiers as u128).pow(k as u32)
    }

    pub fn is_abelian(&self) -> bool {
        self.num_identifiers <= 2 || self.skeleton.identifier_slots().len() <= 1
    }

    pub fn num_generators(&self) -> usize {
        2 * self.skeleton.identifier_slots().len()
    }

    pub fn describe(&self) -> String {
        let k = self.skeleton.identifier_slots().len();
        let m = self.num_identifiers;
        format!(
            "Refactoring Group R_S:\n\
             - Skeleton has {} identifier slots\n\
             - Each slot can take {} identifiers\n\
             - Group order |R_S| = {}^{} (huge!)\n\
             - Isomorphic to (S_{})^k, direct product of {} symmetric groups\n\
             - Abelian: {}\n\
             - Minimum generators: {}",
            k, m, m, k, m, k, self.is_abelian(), self.num_generators()
        )
    }
}

// ============================================================================
// CODE REPRESENTATION AND COSET STRUCTURE
// ============================================================================

/// A "code" is a skeleton + identifier assignment.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Code {
    pub skeleton: Skeleton,
    pub identifiers: Vec<usize>,
}

impl Code {
    pub fn new(skeleton: Skeleton, identifiers: Vec<usize>) -> Self {
        let slots = skeleton.identifier_slots();
        assert_eq!(slots.len(), identifiers.len());
        Self { skeleton, identifiers }
    }

    pub fn coset_size(&self, num_identifiers: usize) -> u128 {
        let k = self.skeleton.identifier_slots().len();
        (num_identifiers as u128).pow(k as u32)
    }
}

// ============================================================================
// GROVER'S ALGORITHM (CLASSICAL SIMULATION)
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

/// Run Grover's algorithm to find a match in the database.
pub fn grover_search(
    n_items: usize,
    k_matches: usize,
    is_match: &dyn Fn(usize) -> bool,
    max_iterations: Option<usize>,
) -> (usize, f64, usize) {
    let n_qubits = (n_items as f64).log2().ceil() as usize;
    let actual_n = 1usize << n_qubits;
    
    // Optimal number of iterations: T = (pi/4) * sqrt(N/k)
    let optimal_t = ((std::f64::consts::PI / 4.0) * ((actual_n as f64) / (k_matches as f64)).sqrt()) as usize;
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
// STATION ENTRY POINT
// ============================================================================

/// Build a skeleton representing a simple function with 5 identifier slots.
fn build_function_skeleton() -> Skeleton {
    let rules = vec![
        "FunctionDef".to_string(),   // 0: root
        "name".to_string(),          // 1: identifier slot
        "params".to_string(),        // 2
        "param1".to_string(),        // 3: identifier slot
        "param2".to_string(),        // 4: identifier slot
        "body".to_string(),          // 5
        "return_stmt".to_string(),   // 6
        "binary_op".to_string(),     // 7
        "left".to_string(),          // 8: identifier slot
        "right".to_string(),         // 9: identifier slot
    ];
    let parents = vec![
        -1,  // root
        0,   // name -> FunctionDef
        0,   // params -> FunctionDef
        2,   // param1 -> params
        2,   // param2 -> params
        0,   // body -> FunctionDef
        5,   // return_stmt -> body
        6,   // binary_op -> return_stmt
        7,   // left -> binary_op
        7,   // right -> binary_op
    ];
    Skeleton::new(rules, parents)
}

/// Public entry point for the quantum gym.
pub fn show_grover_coset_station() {
    println!("================================================================");
    println!(" GROVER'S ALGORITHM FOR COSET-STRUCTURED CODE SEARCH            ");
    println!(" Station: {} v{}", STATION, VERSION);
    println!("================================================================\n");

    // ------------------------------------------------------------------------
    // PART 1: FORMALIZE THE REFACTORING GROUP
    // ------------------------------------------------------------------------
    println!("--- PART 1: REFACTORING GROUP STRUCTURE ---\n");
    
    let skeleton = build_function_skeleton();
    println!("Parse tree skeleton ({} nodes):", skeleton.num_nodes());
    println!("{}", skeleton.display());
    
    let slots = skeleton.identifier_slots();
    println!("\nIdentifier slots: {:?}", slots);
    
    let num_identifiers = 4; // {a, b, c, d}
    let group = RefactoringGroup::new(skeleton.clone(), num_identifiers);
    
    println!("\n{}", group.describe());
    
    if !group.is_abelian() {
        println!("\nWARNING: Group is NON-ABELIAN (m={} > 2).", num_identifiers);
        println!("   Simon's algorithm does NOT directly apply.");
        println!("   Full non-abelian HSP machinery from Anthropic paper needed.");
        println!("   Grover's algorithm works regardless of group structure.");
    }

    // ------------------------------------------------------------------------
    // PART 2: BUILD DATABASE AND DEFINE COSET MEMBERSHIP
    // ------------------------------------------------------------------------
    println!("\n--- PART 2: DATABASE AND COSET STRUCTURE ---\n");
    
    let k = slots.len();
    let total_codes = num_identifiers.pow(k as u32) as usize;
    
    println!("Database size: {}^{} = {} codes", num_identifiers, k, total_codes);
    
    let mut database: Vec<Code> = Vec::with_capacity(total_codes);
    for i in 0..total_codes {
        let mut ids = vec![0usize; k];
        let mut n = i;
        for id in ids.iter_mut() {
            *id = n % num_identifiers;
            n /= num_identifiers;
        }
        database.push(Code::new(skeleton.clone(), ids));
    }
    
    let query_ids = vec![0, 1, 2, 3, 0];
    let k_matches = 1;
    
    println!("Query code identifiers: {:?}", query_ids);
    println!("Number of exact matches: {}", k_matches);

    // ------------------------------------------------------------------------
    // PART 3: RUN GROVER'S ALGORITHM
    // ------------------------------------------------------------------------
    println!("\n--- PART 3: GROVER'S ALGORITHM SIMULATION ---\n");
    
    let n_items = total_codes;
    let is_match = |i: usize| database[i].identifiers == query_ids;
    
    let linear_start = std::time::Instant::now();
    let linear_result = linear_search(n_items, &is_match);
    let linear_time = linear_start.elapsed();
    
    println!("Linear search:");
    println!("  Result: index {}", linear_result.unwrap());
    println!("  Time: {:?}", linear_time);
    println!("  Queries: up to {} (worst case)", n_items);
    
    let grover_start = std::time::Instant::now();
    let (grover_result, grover_prob, iterations) = grover_search(n_items, k_matches, &is_match, None);
    let grover_time = grover_start.elapsed();
    
    println!("\nGrover's algorithm:");
    println!("  Result: index {}", grover_result);
    println!("  Probability of correct answer: {:.4}", grover_prob);
    println!("  Iterations: {} (optimal for N={}, k={})", iterations, n_items, k_matches);
    println!("  Time: {:?}", grover_time);
    
    let sqrt_n = (n_items as f64).sqrt() as usize;
    println!("\n--- SPEEDUP ANALYSIS ---\n");
    println!("Database size N = {}", n_items);
    println!("Linear search: O(N) = {} queries", n_items);
    println!("Grover's: O(sqrt(N)) = {} queries", sqrt_n);
    println!("Theoretical speedup: sqrt({}) = {}x", n_items, (n_items as f64).sqrt());

    // ------------------------------------------------------------------------
    // PART 4: COSET NAVIGATION VIA GROVER'S
    // ------------------------------------------------------------------------
    println!("\n--- PART 4: COSET NAVIGATION ---\n");
    
    let similar_count = total_codes - 1;
    println!("Finding similar code (same skeleton, different identifiers):");
    println!("  Total similar codes: {}", similar_count);
    
    let is_similar = |i: usize| database[i].identifiers != query_ids;
    let (similar_result, similar_prob, similar_iters) = 
        grover_search(n_items, similar_count, &is_similar, None);
    
    println!("  Grover's found index {} in {} iterations", similar_result, similar_iters);
    println!("  Probability: {:.4}", similar_prob);
    println!("  Found code identifiers: {:?}", database[similar_result].identifiers);
    
    // ------------------------------------------------------------------------
    // PART 5: GROVER'S vs HSP
    // ------------------------------------------------------------------------
    println!("\n--- PART 5: GROVER'S vs HSP ---\n");
    
    println!("Grover's algorithm (what we just simulated):");
    println!("  + Works for ANY predicate f(x) - no structure needed");
    println!("  + Quadratic speedup: O(sqrt(N)) vs O(N)");
    println!("  - Finds ONE match at a time");
    println!("  - Doesn't exploit the coset/group structure");
    println!();
    println!("HSP techniques (Anthropic paper, Section 4):");
    println!("  + Exponential speedup for finding the GROUP STRUCTURE");
    println!("  + Finds ALL matches at once (the entire coset)");
    println!("  - Requires efficient state preparation of coset states");
    println!("  - For non-abelian groups: needs Gaussian sampling machinery");
    println!();
    println!("For our problem:");
    println!("  - Refactoring group is NON-ABELIAN (S_4)^5 for this example");
    println!("  - Simon's algorithm (abelian HSP) does NOT directly apply");
    println!("  - Full non-abelian HSP (Anthropic technique) would be needed");
    println!("  - Grover's is the practical choice until we have FTQC + state prep");
    
    // ------------------------------------------------------------------------
    // PART 6: REVERSIBLE CIRCUIT SKETCH FOR SKELETON COMPARISON
    // ------------------------------------------------------------------------
    println!("\n--- PART 6: REVERSIBLE CIRCUIT FOR SKELETON COMPARISON ---\n");
    
    println!("To implement the Grover oracle O_f where f(x) = [skeleton(x) == S_q]:");
    println!();
    println!("Circuit structure (reversible):");
    println!("  1. |x>|0> -> |x>|decode(x)>        [Decode bitstring to parse tree]");
    println!("  2. |x>|tree> -> |x>|tree>|sigma(tree)>  [Extract skeleton to ancilla]");
    println!("  3. |x>|tree>|s> -> |x>|tree>|s XOR S_q> [XOR with query skeleton]");
    println!("  4. Check if s XOR S_q == 0:        [All-zero test on ancilla]");
    println!("       If yes: flip phase of |x>     [This is the oracle action]");
    println!("  5. Uncompute steps 1-3             [Reverse the circuits]");
    println!();
    
    let n_nodes = skeleton.num_nodes();
    let decode_gates = n_nodes * 8;
    let extract_gates = n_nodes * 4;
    let xor_gates = n_nodes * 6;
    let test_gates = n_nodes;
    let total_oracle_gates = decode_gates + extract_gates + xor_gates + test_gates;
    
    println!("Gate counts for our {}-node skeleton:", n_nodes);
    println!("  - Decode: ~{} gates", decode_gates);
    println!("  - Skeleton extract: ~{} gates", extract_gates);
    println!("  - XOR comparison: ~{} gates", xor_gates);
    println!("  - Zero test + phase flip: ~{} gates", test_gates);
    println!("  - Total per oracle call: ~{} gates", total_oracle_gates);
    
    let sqrt_n = (n_items as f64).sqrt() as usize;
    println!("\nFor Grover's with {} iterations: ~{} total gates", 
             sqrt_n, sqrt_n * total_oracle_gates);
    
    println!("\n================================================================");
    println!(" CONCLUSION                                                       ");
    println!("================================================================");
    println!();
    println!("1. The refactoring group for our parse trees is NON-ABELIAN.");
    println!("   This rules out simple Simon's algorithm but opens the door to");
    println!("   the full HSP machinery from the Anthropic paper.");
    println!();
    println!("2. Grover's algorithm works regardless of group structure and gives");
    println!("   a provable sqrt(N) speedup for code similarity search.");
    println!();
    println!("3. The bottleneck for both approaches is STATE PREPARATION:");
    println!("   - Grover's: need to encode parse trees as quantum states");
    println!("   - HSP: need to prepare coset states (uniform superposition over");
    println!("     all codes in a coset) - requires refactoring group action");
    println!("     to be efficiently implementable as quantum gates.");
    println!();
    println!("4. For now, Grover's is the practical path. The HSP approach becomes");
    println!("   relevant when we have fault-tolerant quantum computers AND can");
    println!("   efficiently prepare the required quantum states.");
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_skeleton_structure() {
        let skeleton = build_function_skeleton();
        assert_eq!(skeleton.num_nodes(), 10);
        let slots = skeleton.identifier_slots();
        assert_eq!(slots.len(), 5);
        assert_eq!(slots, vec![1, 3, 4, 8, 9]);
    }

    #[test]
    fn test_refactoring_group_properties() {
        let skeleton = build_function_skeleton();
        let group = RefactoringGroup::new(skeleton, 4);
        assert!(!group.is_abelian());
        assert_eq!(group.order(), 4u128.pow(5));
        assert_eq!(group.num_generators(), 10);
    }

    #[test]
    fn test_grover_finds_match() {
        let n_items = 16;
        let target = 7;
        let is_match = |i: usize| i == target;
        
        let (result, prob, _) = grover_search(n_items, 1, &is_match, None);
        assert_eq!(result, target);
        assert!(prob > 0.9);
    }

    #[test]
    fn test_grover_multiple_matches() {
        let n_items = 16;
        let is_match = |i: usize| i == 3 || i == 11;
        
        let (_, prob, _) = grover_search(n_items, 2, &is_match, None);
        assert!(prob > 0.8);
    }

    #[test]
    fn test_coset_membership() {
        let skeleton = build_function_skeleton();
        let code1 = Code::new(skeleton.clone(), vec![0, 1, 2, 3, 0]);
        let code2 = Code::new(skeleton.clone(), vec![1, 2, 3, 0, 1]);
        
        assert_eq!(code1.skeleton, code2.skeleton);
        assert_ne!(code1.identifiers, code2.identifiers);
    }

    #[test]
    fn test_station_runs() {
        // Verify the station entry point doesn't panic
        show_grover_coset_station();
    }
}

fn main() {
    show_grover_coset_station();
}
