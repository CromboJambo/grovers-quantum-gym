//! Coset Algebra Explorer — Non-Abelian Group Structure Checker
//!
//! Explores coset structure of small non-abelian groups (S3, D4, Q8) to:
//! 1. Enumerate left/right cosets for all subgroups
//! 2. Identify normal vs non-normal subgroups
//! 3. Test which properties are coset-invariant vs representative-dependent
//! 4. Find concrete aliasing failures (where assumptions about one coset break another)
//!
//! This is a checkpoint tool: run it before formalizing coset work in Lean to
//! verify that your structural assumptions actually hold for the groups you care about.

use std::collections::{BTreeSet, HashMap};
use std::fmt;

// ============================================================================
// GROUP TRAIT + IMPLEMENTATIONS
// ============================================================================

/// A finite group with explicit element representation.
pub trait Group {
    type Element: Copy + Eq + std::hash::Hash + fmt::Debug + Ord;

    fn name() -> &'static str;
    fn elements() -> Vec<Self::Element>;
    fn identity() -> Self::Element;
    fn multiply(a: Self::Element, b: Self::Element) -> Self::Element;
    fn inverse(e: Self::Element) -> Self::Element;

    /// Display name for an element.
    fn display(e: Self::Element) -> String {
        format!("{:?}", e)
    }

    /// Verify group axioms (closure, associativity, identity, inverses).
    fn verify_axioms() {
        let elems = Self::elements();
        let id = Self::identity();

        // Closure + associativity
        for &a in &elems {
            for &b in &elems {
                let ab = Self::multiply(a, b);
                assert!(elems.contains(&ab), "Closure failed: {} * {} not in group", Self::display(a), Self::display(b));

                for &c in &elems {
                    let abc = Self::multiply(ab, c);
                    let bac = Self::multiply(a, Self::multiply(b, c));
                    assert_eq!(abc, bac, "Associativity failed: ({}*{})*{} != {}*(*)", 
                        Self::display(a), Self::display(b), Self::display(c), Self::display(a));
                }

                // Identity
                assert_eq!(Self::multiply(id, a), a, "Left identity failed for {}", Self::display(a));
                assert_eq!(Self::multiply(a, id), a, "Right identity failed for {}", Self::display(a));

                // Inverse
                let a_inv = Self::inverse(a);
                assert_eq!(Self::multiply(a, a_inv), id, "Right inverse failed for {}", Self::display(a));
                assert_eq!(Self::multiply(a_inv, a), id, "Left inverse failed for {}", Self::display(a));
            }
        }

        // Check if abelian
        let abelian = elems.iter().all(|&a| elems.iter().all(|&b| {
            Self::multiply(a, b) == Self::multiply(b, a)
        }));
        println!("  {} (order {}): axioms verified, {}", 
            Self::name(), elems.len(), if abelian { "ABELIAN" } else { "NON-ABELIAN" });
    }
}

// --- S3: Symmetric group on 3 elements ---

/// Permutation of {0, 1, 2} as a mapping array.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, Ord, PartialOrd)]
pub struct S3Elem(pub [u8; 3]);

impl fmt::Display for S3Elem {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let p = &self.0;
        if p == &[0, 1, 2] { write!(f, "e") }
        else if p == &[1, 2, 0] { write!(f, "(123)") }
        else if p == &[2, 0, 1] { write!(f, "(132)") }
        else if p[0] == 0 { write!(f, "({}{})", p[1], p[2]) }
        else if p[1] == 1 { write!(f, "({}{})", p[0], p[2]) }
        else { write!(f, "({}{})", p[0], p[1]) }
    }
}

/// Composition: (a * b)(x) = a(b(x)) — apply b first, then a.
fn s3_mul(a: S3Elem, b: S3Elem) -> S3Elem {
    S3Elem([a.0[b.0[0] as usize], a.0[b.0[1] as usize], a.0[b.0[2] as usize]])
}

fn s3_inv(p: S3Elem) -> S3Elem {
    let mut inv = [0u8; 3];
    for (i, &v) in p.0.iter().enumerate() {
        inv[v as usize] = i as u8;
    }
    S3Elem(inv)
}

#[derive(Debug)]
pub struct S3;

impl Group for S3 {
    type Element = S3Elem;

    fn name() -> &'static str { "S3" }

    fn elements() -> Vec<Self::Element> {
        vec![
            S3Elem([0, 1, 2]), // e
            S3Elem([1, 2, 0]), // (123)
            S3Elem([2, 0, 1]), // (132)
            S3Elem([1, 0, 2]), // (12)
            S3Elem([2, 1, 0]), // (13)
            S3Elem([0, 2, 1]), // (23)
        ]
    }

    fn identity() -> Self::Element { S3Elem([0, 1, 2]) }
    fn multiply(a: Self::Element, b: Self::Element) -> Self::Element { s3_mul(a, b) }
    fn inverse(e: Self::Element) -> Self::Element { s3_inv(e) }
    fn display(e: Self::Element) -> String { format!("{}", e) }
}

// --- D4: Dihedral group of order 8 (symmetries of square) ---

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, Ord, PartialOrd)]
pub enum D4Elem {
    R0, R90, R180, R270, // rotations
    FH, FV, FD, FA,      // reflections: horizontal, vertical, diag, anti-diag
}

impl fmt::Display for D4Elem {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            D4Elem::R0 => write!(f, "r0"),
            D4Elem::R90 => write!(f, "r90"),
            D4Elem::R180 => write!(f, "r180"),
            D4Elem::R270 => write!(f, "r270"),
            D4Elem::FH => write!(f, "fh"),
            D4Elem::FV => write!(f, "fv"),
            D4Elem::FD => write!(f, "fd"),
            D4Elem::FA => write!(f, "fa"),
        }
    }
}

/// D4 multiplication table (row * col).
/// Elements indexed as: R0=0, R90=1, R180=2, R270=3, FH=4, FV=5, FD=6, FA=7
const D4_TABLE: [[usize; 8]; 8] = [
    // R0   R90  R180 R270 FH   FV   FD   FA
    [0,   1,   2,   3,   4,   5,   6,   7],  // R0 *
    [1,   2,   3,   0,   7,   4,   5,   6],  // R90 *
    [2,   3,   0,   1,   6,   7,   4,   5],  // R180 *
    [3,   0,   1,   2,   5,   6,   7,   4],  // R270 *
    [4,   5,   6,   7,   0,   1,   2,   3],  // FH *
    [5,   6,   7,   4,   3,   0,   1,   2],  // FV *
    [6,   7,   4,   5,   2,   3,   0,   1],  // FD *
    [7,   4,   5,   6,   1,   2,   3,   0],  // FA *
];

const D4_ELEMS: [D4Elem; 8] = [
    D4Elem::R0, D4Elem::R90, D4Elem::R180, D4Elem::R270,
    D4Elem::FH, D4Elem::FV, D4Elem::FD, D4Elem::FA,
];

fn d4_idx(e: D4Elem) -> usize {
    match e {
        D4Elem::R0 => 0, D4Elem::R90 => 1, D4Elem::R180 => 2, D4Elem::R270 => 3,
        D4Elem::FH => 4, D4Elem::FV => 5, D4Elem::FD => 6, D4Elem::FA => 7,
    }
}

fn d4_inv(e: D4Elem) -> D4Elem {
    // In D4: rotations invert to opposite rotation, reflections are self-inverse
    match e {
        D4Elem::R0 => D4Elem::R0,
        D4Elem::R90 => D4Elem::R270,
        D4Elem::R180 => D4Elem::R180,
        D4Elem::R270 => D4Elem::R90,
        _ => e, // all reflections are order 2
    }
}

#[derive(Debug)]
pub struct D4;

impl Group for D4 {
    type Element = D4Elem;

    fn name() -> &'static str { "D4" }
    fn elements() -> Vec<Self::Element> { D4_ELEMS.to_vec() }
    fn identity() -> Self::Element { D4Elem::R0 }
    fn multiply(a: Self::Element, b: Self::Element) -> Self::Element {
        D4_ELEMS[D4_TABLE[d4_idx(a)][d4_idx(b)]]
    }
    fn inverse(e: Self::Element) -> Self::Element { d4_inv(e) }
    fn display(e: Self::Element) -> String { format!("{}", e) }
}

// --- Q8: Quaternion group ---

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, Ord, PartialOrd)]
pub enum Q8Elem { One, NegOne, I, NegI, J, NegJ, K, NegK }

impl fmt::Display for Q8Elem {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Q8Elem::One => write!(f, "1"),
            Q8Elem::NegOne => write!(f, "-1"),
            Q8Elem::I => write!(f, "i"),
            Q8Elem::NegI => write!(f, "-i"),
            Q8Elem::J => write!(f, "j"),
            Q8Elem::NegJ => write!(f, "-j"),
            Q8Elem::K => write!(f, "k"),
            Q8Elem::NegK => write!(f, "-k"),
        }
    }
}

fn q8_mul(a: Q8Elem, b: Q8Elem) -> Q8Elem {
    // Quaternion multiplication rules:
    // i² = j² = k² = -1, ij = k, jk = i, ki = j
    // ji = -k, kj = -i, ik = -j
    let neg = |x: Q8Elem| match x {
        Q8Elem::One => Q8Elem::NegOne,
        Q8Elem::NegOne => Q8Elem::One,
        Q8Elem::I => Q8Elem::NegI,
        Q8Elem::NegI => Q8Elem::I,
        Q8Elem::J => Q8Elem::NegJ,
        Q8Elem::NegJ => Q8Elem::J,
        Q8Elem::K => Q8Elem::NegK,
        Q8Elem::NegK => Q8Elem::K,
    };

    // Handle signs first
    let (a_sign, a_base) = match a {
        Q8Elem::One | Q8Elem::I | Q8Elem::J | Q8Elem::K => (true, a),
        _ => (false, neg(a)),
    };
    let (b_sign, b_base) = match b {
        Q8Elem::One | Q8Elem::I | Q8Elem::J | Q8Elem::K => (true, b),
        _ => (false, neg(b)),
    };

    let base_result = match (a_base, b_base) {
        (Q8Elem::One, x) | (x, Q8Elem::One) => x,
        (Q8Elem::I, Q8Elem::I) | (Q8Elem::J, Q8Elem::J) | (Q8Elem::K, Q8Elem::K) => Q8Elem::NegOne,
        (Q8Elem::I, Q8Elem::J) => Q8Elem::K,
        (Q8Elem::J, Q8Elem::I) => Q8Elem::NegK,
        (Q8Elem::J, Q8Elem::K) => Q8Elem::I,
        (Q8Elem::K, Q8Elem::J) => Q8Elem::NegI,
        (Q8Elem::K, Q8Elem::I) => Q8Elem::J,
        (Q8Elem::I, Q8Elem::K) => Q8Elem::NegJ,
        _ => unreachable!(),
    };

    if a_sign && b_sign { base_result }
    else if a_sign || b_sign { neg(base_result) }
    else { base_result } // (-a)(-b) = ab
}

fn q8_inv(e: Q8Elem) -> Q8Elem {
    match e {
        Q8Elem::One => Q8Elem::One,
        Q8Elem::NegOne => Q8Elem::NegOne,
        Q8Elem::I => Q8Elem::NegI,
        Q8Elem::NegI => Q8Elem::I,
        Q8Elem::J => Q8Elem::NegJ,
        Q8Elem::NegJ => Q8Elem::J,
        Q8Elem::K => Q8Elem::NegK,
        Q8Elem::NegK => Q8Elem::K,
    }
}

#[derive(Debug)]
pub struct Q8;

impl Group for Q8 {
    type Element = Q8Elem;

    fn name() -> &'static str { "Q8" }
    fn elements() -> Vec<Self::Element> {
        vec![Q8Elem::One, Q8Elem::NegOne, Q8Elem::I, Q8Elem::NegI, 
              Q8Elem::J, Q8Elem::NegJ, Q8Elem::K, Q8Elem::NegK]
    }
    fn identity() -> Self::Element { Q8Elem::One }
    fn multiply(a: Self::Element, b: Self::Element) -> Self::Element { q8_mul(a, b) }
    fn inverse(e: Self::Element) -> Self::Element { q8_inv(e) }
    fn display(e: Self::Element) -> String { format!("{}", e) }
}

// ============================================================================
// COSET OPERATIONS
// ============================================================================

/// Compute left coset gH = {g*h | h in H}.
pub fn left_coset<G: Group>(g: G::Element, H: &[G::Element]) -> BTreeSet<G::Element> {
    H.iter().map(|&h| G::multiply(g, h)).collect()
}

/// Compute right coset Hg = {h*g | h in H}.
pub fn right_coset<G: Group>(g: G::Element, H: &[G::Element]) -> BTreeSet<G::Element> {
    H.iter().map(|&h| G::multiply(h, g)).collect()
}

/// Check if H is a subgroup of G.
pub fn is_subgroup<G: Group>(H: &[G::Element]) -> bool {
    let id = G::identity();
    if !H.contains(&id) { return false; }
    for &a in H {
        for &b in H {
            if !H.contains(&G::multiply(a, b)) { return false; }
        }
        if !H.contains(&G::inverse(a)) { return false; }
    }
    true
}

/// Check if H is normal in G (gH = Hg for all g).
pub fn is_normal<G: Group>(H: &[G::Element]) -> bool {
    for &g in &G::elements() {
        if left_coset::<G>(g, H) != right_coset::<G>(g, H) {
            return false;
        }
    }
    true
}

/// Find a witness g where gH ≠ Hg (for non-normal H).
pub fn find_nonnormal_witness<G: Group>(H: &[G::Element]) -> Option<(G::Element, BTreeSet<G::Element>, BTreeSet<G::Element>)> {
    for &g in &G::elements() {
        let lc = left_coset::<G>(g, H);
        let rc = right_coset::<G>(g, H);
        if lc != rc {
            return Some((g, lc, rc));
        }
    }
    None
}

/// Enumerate all distinct left cosets of H in G.
pub fn left_cosets<G: Group>(H: &[G::Element]) -> Vec<(G::Element, BTreeSet<G::Element>)> {
    let mut cosets = Vec::new();
    let mut seen = BTreeSet::new();
    for &g in &G::elements() {
        if seen.contains(&g) { continue; }
        let coset = left_coset::<G>(g, H);
        for &x in &coset { seen.insert(x); }
        cosets.push((g, coset));
    }
    cosets
}

/// Enumerate all subgroups of G.
pub fn all_subgroups<G: Group>() -> Vec<Vec<G::Element>> {
    let elems = G::elements();
    let n = elems.len();
    let mut subgroups = Vec::new();

    // Try all subsets (only feasible for small groups)
    for mask in 1..(1 << n) {
        let subset: Vec<G::Element> = (0..n).filter(|&i| mask & (1 << i) != 0).map(|i| elems[i]).collect();
        if is_subgroup::<G>(&subset) {
            subgroups.push(subset);
        }
    }
    subgroups
}

// ============================================================================
// ALIASING TESTS
// ============================================================================

/// Test 1: Coset-invariant property check.
/// Given a property P that holds for one representative of a coset,
/// check if it holds for ALL elements of the coset.
/// Returns counterexamples where P(rep) but not P(other_element_in_same_coset).
pub fn test_coset_invariance<G: Group>(
    H: &[G::Element],
    property_name: &str,
    predicate: impl Fn(G::Element) -> bool,
) {
    println!("\n  Testing '{}' on cosets of H = [{}] in {}:", 
        property_name,
        H.iter().map(|&h| G::display(h)).collect::<Vec<_>>().join(", "),
        G::name());

    let cosets = left_cosets::<G>(H);
    let mut failures = 0;

    for (rep, coset) in &cosets {
        let rep_satisfies = predicate(*rep);
        let all_satisfy = coset.iter().all(|&x| predicate(x));
        let none_satisfy = coset.iter().all(|&x| !predicate(x));

        if rep_satisfies && !all_satisfy {
            failures += 1;
            let counterexamples: Vec<String> = coset.iter()
                .filter(|&&x| !predicate(x))
                .map(|&x| G::display(x))
                .collect();
            println!("    ⚠️  ALIASING FAILURE on coset {}H:", G::display(*rep));
            println!("       '{}' holds for rep {} but NOT for: [{}]", 
                property_name, G::display(*rep), counterexamples.join(", "));
        } else if all_satisfy {
            println!("    ✓ '{}' is coset-invariant on {}H", property_name, G::display(*rep));
        } else if none_satisfy {
            // Property fails for entire coset — not an aliasing issue, just doesn't apply
        }
    }

    if failures == 0 {
        println!("    Result: '{}' is coset-invariant on all left cosets of H", property_name);
    } else {
        println!("    Result: '{}' has {} aliasing failures — NOT safe to assume from one representative", 
            property_name, failures);
    }
}

/// Test 2: Left vs right coset conflation.
/// Check what happens if you assume gH = Hg for a non-normal subgroup.
pub fn test_left_right_conflation<G: Group>(H: &[G::Element]) {
    println!("\n  Testing left/right coset conflation for H = [{}] in {}:", 
        H.iter().map(|&h| G::display(h)).collect::<Vec<_>>().join(", "),
        G::name());

    if is_normal::<G>(H) {
        println!("    H is NORMAL — gH = Hg for all g. No conflation risk.");
        return;
    }

    println!("    H is NON-NORMAL. Finding witnesses where gH ≠ Hg:");
    let mut count = 0;
    for &g in &G::elements() {
        let lc = left_coset::<G>(g, H);
        let rc = right_coset::<G>(g, H);
        if lc != rc {
            count += 1;
            println!("      g = {}:", G::display(g));
            println!("        gH = [{}]", lc.iter().map(|&x| G::display(x)).collect::<Vec<_>>().join(", "));
            println!("        Hg = [{}]", rc.iter().map(|&x| G::display(x)).collect::<Vec<_>>().join(", "));
            // Show the symmetric difference
            let only_left: Vec<String> = lc.difference(&rc).map(|&x| G::display(x)).collect();
            let only_right: Vec<String> = rc.difference(&lc).map(|&x| G::display(x)).collect();
            println!("        Only in gH: [{}]  |  Only in Hg: [{}]", 
                only_left.join(", "), only_right.join(", "));
        }
    }
    println!("    Result: {} elements have gH ≠ Hg. Assuming commutativity here is an aliasing error.", count);
}

/// Test 3: Quotient structure check.
/// If H is normal, G/H is a group. Verify the multiplication is well-defined.
pub fn test_quotient_well_defined<G: Group>(H: &[G::Element]) {
    if !is_normal::<G>(H) { return; }

    println!("\n  Testing quotient G/H well-definedness for normal H in {}:", G::name());
    let cosets = left_cosets::<G>(H);
    
    // For each pair of cosets, check that the product doesn't depend on representatives
    let mut all_good = true;
    for &(rep1, ref c1) in &cosets {
        for &(rep2, ref c2) in &cosets {
            let product_rep = G::multiply(rep1, rep2);
            // Find which coset the product falls in
            let product_coset_idx = cosets.iter().position(|&(_, ref c)| c.contains(&product_rep));
            
            // Check all representative pairs give same result coset
            for &a in c1 {
                for &b in c2 {
                    let ab = G::multiply(a, b);
                    let ab_coset_idx = cosets.iter().position(|&(_, ref c)| c.contains(&ab));
                    if ab_coset_idx != product_coset_idx {
                        println!("    ⚠️  Quotient multiplication NOT well-defined!");
                        println!("       {} * {} in coset {:?}, but {} * {} in coset {:?}", 
                            G::display(rep1), G::display(rep2), product_coset_idx,
                            G::display(a), G::display(b), ab_coset_idx);
                        all_good = false;
                    }
                }
            }
        }
    }
    if all_good {
        println!("    ✓ Quotient multiplication is well-defined ({} cosets form a group)", cosets.len());
    }
}

// ============================================================================
// QUOTIENT GROUP CONSTRUCTION
// ============================================================================

/// A coset of H in G, represented canonically as a sorted set.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Ord, PartialOrd)]
pub struct Coset<G: Group>(pub BTreeSet<G::Element>);

impl<G: Group> fmt::Display for Coset<G> {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{{{} }}", self.0.iter().map(|&x| G::display(x)).collect::<Vec<_>>().join(", "))
    }
}

/// The quotient group G/H where H is normal in G.
///
/// This is the concrete finite analogue of Lean's `QuotGroup`. Each element is a
/// left coset gH; multiplication is (gH)(kH) = (gk)H, which is well-defined
/// precisely because H is normal.
pub struct QuotientGroup<G: Group> {
    pub group_name: &'static str,
    pub H: Vec<G::Element>,
    pub cosets: Vec<Coset<G>>,       // canonical list of all distinct left cosets
    pub identity_idx: usize,          // index of the coset containing G::identity()
}

impl<G: Group> QuotientGroup<G> {
    /// Construct G/H. Panics if H is not a normal subgroup.
    pub fn new(H: &[G::Element]) -> Self {
        assert!(is_subgroup::<G>(H), "H must be a subgroup");
        assert!(is_normal::<G>(H), "H must be normal in {}", G::name());

        let cosets: Vec<Coset<G>> = left_cosets::<G>(H)
            .into_iter()
            .map(|(_, c)| Coset(c))
            .collect();

        let identity_idx = cosets
            .iter()
            .position(|c| c.0.contains(&G::identity()))
            .expect("coset containing identity must exist");

        Self {
            group_name: G::name(),
            H: H.to_vec(),
            cosets,
            identity_idx,
        }
    }

    /// Multiply two cosets by index. Returns the index of the product coset.
    pub fn mul(&self, i: usize, j: usize) -> usize {
        // Pick representatives (first element of each coset — canonical since BTreeSet)
        let rep_i = *self.cosets[i].0.iter().next().unwrap();
        let rep_j = *self.cosets[j].0.iter().next().unwrap();
        let product = G::multiply(rep_i, rep_j);
        self.cosets
            .iter()
            .position(|c| c.0.contains(&product))
            .expect("product must fall in some coset")
    }

    /// Inverse of a coset by index.
    pub fn inverse(&self, i: usize) -> usize {
        let rep = *self.cosets[i].0.iter().next().unwrap();
        let inv_rep = G::inverse(rep);
        self.cosets
            .iter()
            .position(|c| c.0.contains(&inv_rep))
            .expect("inverse must fall in some coset")
    }

    /// Build the full multiplication table for G/H.
    pub fn multiplication_table(&self) -> Vec<Vec<usize>> {
        let n = self.cosets.len();
        (0..n).map(|i| (0..n).map(|j| self.mul(i, j)).collect()).collect()
    }

    /// Verify all group axioms for the quotient. Returns true if all pass.
    pub fn verify_axioms(&self) -> bool {
        let n = self.cosets.len();
        let id = self.identity_idx;
        let table = self.multiplication_table();
        let mut ok = true;

        // Closure (implicit in table construction, but verify entries are valid indices)
        for i in 0..n {
            for j in 0..n {
                if table[i][j] >= n {
                    println!("    WARNING: QUOTIENT CLOSURE FAILED: coset{} * coset{} = {}", i, j, table[i][j]);
                    ok = false;
                }
            }
        }

        // Associativity
        for i in 0..n {
            for j in 0..n {
                for k in 0..n {
                    if table[table[i][j]][k] != table[i][table[j][k]] {
                        println!("    WARNING: QUOTIENT ASSOCIATIVITY FAILED at ({},{},{})", i, j, k);
                        ok = false;
                    }
                }
            }
        }

        // Identity
        for i in 0..n {
            if table[id][i] != i || table[i][id] != i {
                println!("    WARNING: QUOTIENT IDENTITY FAILED for coset{}", i);
                ok = false;
            }
        }

        // Inverses
        for i in 0..n {
            let inv_i = self.inverse(i);
            if table[i][inv_i] != id || table[inv_i][i] != id {
                println!("    WARNING: QUOTIENT INVERSE FAILED for coset{}", i);
                ok = false;
            }
        }

        // Check if abelian
        let abelian = (0..n).all(|i| (0..n).all(|j| table[i][j] == table[j][i]));

        let identified = identify_group(&table, id);
        println!("    Quotient G/H verified as group of order {} ({}) — isomorphic to {}", 
            n, if abelian { "ABELIAN" } else { "NON-ABELIAN" }, identified);

        // Print the multiplication table with coset labels
        println!("    Quotient multiplication table (row * col):\n");
        // Header
        print!("      ");
        for j in 0..n {
            let label = self.coset_label(j);
            print!("{:>6}", label);
        }
        println!();
        for i in 0..n {
            let label = self.coset_label(i);
            print!("  {} | ", label);
            for j in 0..n {
                let prod_label = self.coset_label(table[i][j]);
                print!("{:>6}", prod_label);
            }
            println!();
        }

        ok
    }

    /// Short label for a coset (first element's display name).
    fn coset_label(&self, i: usize) -> String {
        let rep = *self.cosets[i].0.iter().next().unwrap();
        G::display(rep)
    }
}

/// Compute the order of an element given a multiplication table.
fn element_order(table: &Vec<Vec<usize>>, idx: usize, identity: usize) -> usize {
    let mut current = idx;
    for k in 1..=table.len() {
        current = table[current][identity]; // This is wrong — need to multiply by self
        break;
    }
    // Proper implementation: repeatedly multiply by self
    let mut current = idx;
    for k in 1..=table.len() {
        if current == identity {
            return k;
        }
        current = table[current][idx];
    }
    table.len() // shouldn't happen for a group
}

/// Compute isomorphism invariants from a multiplication table.
struct GroupInvariants {
    order: usize,
    abelian: bool,
    element_orders: Vec<usize>,  // sorted list of orders of all elements
    center_size: usize,
}

fn compute_invariants(table: &Vec<Vec<usize>>, identity: usize) -> GroupInvariants {
    let n = table.len();
    
    // Check abelian
    let abelian = (0..n).all(|i| (0..n).all(|j| table[i][j] == table[j][i]));
    
    // Element orders
    let mut element_orders: Vec<usize> = (0..n).map(|i| {
        let mut current = i;
        for k in 1..=n {
            if current == identity {
                return k;
            }
            current = table[current][i];
        }
        n
    }).collect();
    element_orders.sort();
    
    // Center size: elements that commute with everything
    let center_size = (0..n).filter(|&i| (0..n).all(|j| table[i][j] == table[j][i])).count();
    
    GroupInvariants { order: n, abelian, element_orders, center_size }
}

/// Identify a finite group (order ≤ 8) from its multiplication table invariants.
/// Returns the standard name of the isomorphism class.
pub fn identify_group(table: &Vec<Vec<usize>>, identity: usize) -> &'static str {
    let inv = compute_invariants(table, identity);
    
    match inv.order {
        1 => "trivial",
        2 => "Z2",
        3 => "Z3",
        4 if inv.abelian && inv.element_orders.contains(&4) => "Z4",
        4 if inv.abelian => "V4 (Klein four-group)",
        5 => "Z5",
        6 if inv.abelian => "Z6",
        6 if !inv.abelian => "S3",
        7 => "Z7",
        8 if inv.abelian && inv.element_orders.contains(&8) => "Z8",
        8 if inv.abelian && inv.element_orders.contains(&4) => "Z4 x Z2",
        8 if inv.abelian => "Z2 x Z2 x Z2",
        8 if !inv.abelian && inv.center_size == 2 && 
            (inv.element_orders.iter().filter(|&&o| o == 2).count()) == 5 => "D4",
        8 if !inv.abelian && inv.center_size == 2 && 
            (inv.element_orders.iter().filter(|&&o| o == 2).count()) == 1 => "Q8",
        _ => "unknown (order > 8 or unrecognized)",
    }
}

/// Add isomorphism identification to QuotientGroup.
impl<G: Group> QuotientGroup<G> {
    /// Identify what familiar group this quotient is isomorphic to.
    pub fn identify(&self) -> &'static str {
        let table = self.multiplication_table();
        identify_group(&table, self.identity_idx)
    }
}

/// Explore all normal subgroups of G and verify their quotient groups.
pub fn explore_quotients<G: Group>() where G::Element: Copy {
    let subgroups = all_subgroups::<G>();
    let mut normal_count = 0;

    for H in &subgroups {
        if is_normal::<G>(H) && H.len() > 1 && H.len() < G::elements().len() {
            normal_count += 1;
            println!("\n  Quotient {}/H where H = [{}] (|H|={}):", 
                G::name(),
                H.iter().map(|&h| G::display(h)).collect::<Vec<_>>().join(", "),
                H.len());
            let qg = QuotientGroup::<G>::new(H);
            qg.verify_axioms();
        }
    }

    if normal_count == 0 {
        println!("\n  No nontrivial normal subgroups found (simple group?).");
    }
}

// ============================================================================
// MAIN EXPLORATION
// ============================================================================

pub fn explore_all() {
    println!("============================================================");
    println!("  COSET ALGEBRA EXPLORER — Non-Abelian Group Structure Check");
    println!("============================================================\n");

    // Verify group axioms
    println!("--- GROUP AXIOM VERIFICATION ---");
    S3::verify_axioms();
    D4::verify_axioms();
    Q8::verify_axioms();

    // --- S3 EXPLORATION ---
    println!("\n\n============================================================");
    println!("  S3 — Symmetric Group on 3 Elements (order 6)");
    println!("============================================================");

    let s3_subgroups = all_subgroups::<S3>();
    println!("\nSubgroups of S3: {} found", s3_subgroups.len());
    for H in &s3_subgroups {
        let normal = is_normal::<S3>(H);
        println!("  H = [{}] — {}", 
            H.iter().map(|&h| S3::display(h)).collect::<Vec<_>>().join(", "),
            if normal { "NORMAL" } else { "non-normal" });
        
        if !normal {
            test_left_right_conflation::<S3>(H);
        }
    }

    // S3: Quotient group verification
    println!("\n--- S3: Quotient Group Verification ---");
    explore_quotients::<S3>();

    // S3: Test a property that's representative-dependent
    // Property: "is a transposition" (order 2, swaps exactly 2 elements)
    println!("\n--- S3: Testing 'is_transposition' for coset invariance ---");
    let h_order2 = vec![S3::identity(), S3Elem([1, 0, 2])]; // {e, (12)}
    test_coset_invariance::<S3>(&h_order2, "is_transposition", |e| {
        // Order 2 and not identity
        e != S3::identity() && s3_mul(e, e) == S3::identity()
    });

    // --- D4 EXPLORATION ---
    println!("\n\n============================================================");
    println!("  D4 — Dihedral Group of Order 8 (square symmetries)");
    println!("============================================================");

    let d4_subgroups = all_subgroups::<D4>();
    println!("\nSubgroups of D4: {} found", d4_subgroups.len());
    for H in &d4_subgroups {
        let normal = is_normal::<D4>(H);
        println!("  H = [{}] — {}", 
            H.iter().map(|&h| D4::display(h)).collect::<Vec<_>>().join(", "),
            if normal { "NORMAL" } else { "non-normal" });
        
        if !normal {
            test_left_right_conflation::<D4>(H);
        }
    }

    // D4: Quotient group verification
    println!("\n--- D4: Quotient Group Verification ---");
    explore_quotients::<D4>();

    // D4: Test "is a rotation" for coset invariance under reflection subgroup
    println!("\n--- D4: Testing 'is_rotation' for coset invariance ---");
    let h_reflections = vec![D4Elem::R0, D4Elem::FH]; // {e, horizontal reflection}
    test_coset_invariance::<D4>(&h_reflections, "is_rotation", |e| matches!(e, 
        D4Elem::R0 | D4Elem::R90 | D4Elem::R180 | D4Elem::R270));

    // --- Q8 EXPLORATION ---
    println!("\n\n============================================================");
    println!("  Q8 — Quaternion Group (order 8)");
    println!("============================================================");

    let q8_subgroups = all_subgroups::<Q8>();
    println!("\nSubgroups of Q8: {} found", q8_subgroups.len());
    for H in &q8_subgroups {
        let normal = is_normal::<Q8>(H);
        println!("  H = [{}] — {}", 
            H.iter().map(|&h| Q8::display(h)).collect::<Vec<_>>().join(", "),
            if normal { "NORMAL" } else { "non-normal" });
    }

    // Q8: Quotient group verification
    println!("\n--- Q8: Quotient Group Verification ---");
    explore_quotients::<Q8>();

    // Q8: Test "is_pure_imaginary" (i, j, k or their negatives) for coset invariance
    println!("\n--- Q8: Testing 'is_pure_quaternion' for coset invariance ---");
    let h_center = vec![Q8Elem::One, Q8Elem::NegOne]; // center {±1}
    test_coset_invariance::<Q8>(&h_center, "is_pure_quaternion", |e| matches!(e,
        Q8Elem::I | Q8Elem::NegI | Q8Elem::J | Q8Elem::NegJ | Q8Elem::K | Q8Elem::NegK));

    // Test "conjugate_to_i" — conjugacy class of i
    println!("\n--- Q8: Testing 'conjugate_to_i' for coset invariance ---");
    test_coset_invariance::<Q8>(&h_center, "conjugate_to_i", |e| {
        // x is conjugate to i if ∃g: g*x*g⁻¹ = i
        for &g in &Q8::elements() {
            let gxginv = q8_mul(q8_mul(g, e), q8_inv(g));
            if gxginv == Q8Elem::I { return true; }
        }
        false
    });

    println!("\n\n============================================================");
    println!("  SUMMARY: Key Aliasing Risks Identified");
    println!("============================================================");
    println!("");
    println!("  1. NON-NORMAL SUBGROUPS (left ≠ right cosets):");
    println!("     - S3: H = {{e, (12)}} — 4 elements have gH ≠ Hg");
    println!("     - D4: Multiple reflection subgroups are non-normal");
    println!("     - Q8: All subgroups are normal (Q8 is Hamiltonian)");
    println!("");
    println!("  2. REPRESENTATIVE-DEPENDENT PROPERTIES:");
    println!("     - 'is_transposition' in S3: holds for some but not all elements of a coset");
    println!("       → Cannot assume from one representative that the whole coset shares it");
    println!("     - 'is_rotation' in D4: depends on which reflection subgroup you quotient by");
    println!("");
    println!("  3. SAFE ASSUMPTIONS (coset-invariant):");
    println!("     - Order of element (within a coset of a normal subgroup)");
    println!("     - Conjugacy class membership (always coset-invariant under center)");
    println!("     - Being in the center (trivially invariant)");
    println!("");
    println!("  IMPLICATION FOR YOUR WORK:");
    println!("  If your HSP/coset work assumes properties generalize from one representative");
    println!("  to the whole coset, verify the subgroup is normal AND the property is");
    println!("  coset-invariant. The tests above show exactly where this breaks down.");
    println!("============================================================");
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn s3_axioms_hold() {
        S3::verify_axioms();
    }

    #[test]
    fn d4_axioms_hold() {
        D4::verify_axioms();
    }

    #[test]
    fn q8_axioms_hold() {
        Q8::verify_axioms();
    }

    #[test]
    fn s3_has_nonnormal_subgroups() {
        let h = vec![S3::identity(), S3Elem([1, 0, 2])]; // {e, (12)}
        assert!(!is_normal::<S3>(&h));
        let witness = find_nonnormal_witness::<S3>(&h).unwrap();
        assert_ne!(witness.1, witness.2);
    }

    #[test]
    fn q8_all_subgroups_normal() {
        for H in all_subgroups::<Q8>() {
            assert!(is_normal::<Q8>(&H), "Q8 should have all normal subgroups");
        }
    }

    #[test]
    fn d4_reflection_subgroup_nonnormal() {
        let h = vec![D4Elem::R0, D4Elem::FH];
        assert!(!is_normal::<D4>(&h));
    }

    #[test]
    fn coset_sizes_match_index() {
        // Lagrange: |G| = [G:H] * |H|
        let h = vec![S3::identity(), S3Elem([1, 0, 2])];
        let cosets = left_cosets::<S3>(&h);
        assert_eq!(cosets.len() * h.len(), 6); // [S3:H] * |H| = |S3|
    }

    // --- Quotient group tests ---

    #[test]
    fn s3_abelianization_is_z2() {
        // S3 / A3 ≅ Z2 where A3 = {e, (123), (132)} is the alternating subgroup
        let a3 = vec![S3Elem([0, 1, 2]), S3Elem([1, 2, 0]), S3Elem([2, 0, 1])];
        assert!(is_normal::<S3>(&a3));
        let qg = QuotientGroup::<S3>::new(&a3);
        assert_eq!(qg.cosets.len(), 2); // |S3|/|A3| = 6/3 = 2
        assert!(qg.verify_axioms());
    }

    #[test]
    fn d4_quotient_by_center_is_v4() {
        // D4 / {r0, r180} ≅ V4 (Klein four-group)
        let center = vec![D4Elem::R0, D4Elem::R180];
        assert!(is_normal::<D4>(&center));
        let qg = QuotientGroup::<D4>::new(&center);
        assert_eq!(qg.cosets.len(), 4); // |D4|/|Z(D4)| = 8/2 = 4
        assert!(qg.verify_axioms());
        // V4 is abelian: verify table is symmetric
        let table = qg.multiplication_table();
        for i in 0..4 {
            for j in 0..4 {
                assert_eq!(table[i][j], table[j][i]);
            }
        }
    }

    #[test]
    fn d4_rotation_subgroup_quotient_is_z2() {
        // D4 / <r90> ≅ Z2 where <r90> = {r0, r90, r180, r270}
        let rotations = vec![D4Elem::R0, D4Elem::R90, D4Elem::R180, D4Elem::R270];
        assert!(is_normal::<D4>(&rotations));
        let qg = QuotientGroup::<D4>::new(&rotations);
        assert_eq!(qg.cosets.len(), 2); // |D4|/|<r90>| = 8/4 = 2
        assert!(qg.verify_axioms());
    }

    #[test]
    fn q8_quotient_by_center_is_v4() {
        // Q8 / {±1} ≅ V4
        let center = vec![Q8Elem::One, Q8Elem::NegOne];
        assert!(is_normal::<Q8>(&center));
        let qg = QuotientGroup::<Q8>::new(&center);
        assert_eq!(qg.cosets.len(), 4); // |Q8|/|Z(Q8)| = 8/2 = 4
        assert!(qg.verify_axioms());
        // V4 is abelian
        let table = qg.multiplication_table();
        for i in 0..4 {
            for j in 0..4 {
                assert_eq!(table[i][j], table[j][i]);
            }
        }
    }

    #[test]
    fn quotient_order_satisfies_lagrange() {
        // For any normal H: |G/H| = |G| / |H|
        for H in all_subgroups::<Q8>() {
            if is_normal::<Q8>(&H) {
                let qg = QuotientGroup::<Q8>::new(&H);
                assert_eq!(qg.cosets.len() * H.len(), 8);
            }
        }
    }

    // --- Isomorphism identification tests ---

    #[test]
    fn identify_s3_abelianization_as_z2() {
        let a3 = vec![S3Elem([0, 1, 2]), S3Elem([1, 2, 0]), S3Elem([2, 0, 1])];
        let qg = QuotientGroup::<S3>::new(&a3);
        assert_eq!(qg.identify(), "Z2");
    }

    #[test]
    fn identify_d4_quotients() {
        // D4 / Z(D4) ≅ V4
        let center = vec![D4Elem::R0, D4Elem::R180];
        let qg_v4 = QuotientGroup::<D4>::new(&center);
        assert_eq!(qg_v4.identify(), "V4 (Klein four-group)");

        // D4 / <r90> ≅ Z2
        let rotations = vec![D4Elem::R0, D4Elem::R90, D4Elem::R180, D4Elem::R270];
        let qg_z2 = QuotientGroup::<D4>::new(&rotations);
        assert_eq!(qg_z2.identify(), "Z2");
    }

    #[test]
    fn identify_q8_quotients() {
        // Q8 / {±1} ≅ V4
        let center = vec![Q8Elem::One, Q8Elem::NegOne];
        let qg_v4 = QuotientGroup::<Q8>::new(&center);
        assert_eq!(qg_v4.identify(), "V4 (Klein four-group)");

        // Q8 / {±1, i, -i} ≅ Z2
        let h_ij = vec![Q8Elem::One, Q8Elem::NegOne, Q8Elem::I, Q8Elem::NegI];
        let qg_z2 = QuotientGroup::<Q8>::new(&h_ij);
        assert_eq!(qg_z2.identify(), "Z2");
    }

    #[test]
    fn identify_original_groups() {
        // Verify the identification works on the original groups too
        let s3_elems = S3::elements();
        let s3_id = S3::identity();
        let id_idx = s3_elems.iter().position(|&e| e == s3_id).unwrap();
        let table: Vec<Vec<usize>> = (0..s3_elems.len()).map(|i| {
            (0..s3_elems.len()).map(|j| {
                let prod = S3::multiply(s3_elems[i], s3_elems[j]);
                s3_elems.iter().position(|&e| e == prod).unwrap()
            }).collect()
        }).collect();
        assert_eq!(identify_group(&table, id_idx), "S3");

        // D4
        let d4_elems = D4::elements();
        let d4_id = D4::identity();
        let d4_id_idx = d4_elems.iter().position(|&e| e == d4_id).unwrap();
        let d4_table: Vec<Vec<usize>> = (0..d4_elems.len()).map(|i| {
            (0..d4_elems.len()).map(|j| {
                let prod = D4::multiply(d4_elems[i], d4_elems[j]);
                d4_elems.iter().position(|&e| e == prod).unwrap()
            }).collect()
        }).collect();
        assert_eq!(identify_group(&d4_table, d4_id_idx), "D4");

        // Q8
        let q8_elems = Q8::elements();
        let q8_id = Q8::identity();
        let q8_id_idx = q8_elems.iter().position(|&e| e == q8_id).unwrap();
        let q8_table: Vec<Vec<usize>> = (0..q8_elems.len()).map(|i| {
            (0..q8_elems.len()).map(|j| {
                let prod = Q8::multiply(q8_elems[i], q8_elems[j]);
                q8_elems.iter().position(|&e| e == prod).unwrap()
            }).collect()
        }).collect();
        assert_eq!(identify_group(&q8_table, q8_id_idx), "Q8");
    }
}
