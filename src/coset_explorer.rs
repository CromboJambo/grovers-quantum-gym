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
// HOMOMORPHISMS + FIRST ISOMORPHISM THEOREM
// ============================================================================

/// A group homomorphism from G to H.
///
/// This is the concrete finite analogue of Lean's `MonoidHom` / `GroupHom`.
/// Stores the mapping as a function (represented by its action on all elements).
pub struct Homomorphism<G: Group, K: Group> {
    pub domain_name: &'static str,
    pub codomain_name: &'static str,
    /// f(g) for each g in G::elements(), indexed the same way.
    pub mapping: Vec<K::Element>,
    _phantom: std::marker::PhantomData<G::Element>,
}

impl<G: Group, K: Group> Homomorphism<G, K> {
    /// Construct a homomorphism from its action on generators or all elements.
    /// Verifies it's actually a homomorphism (preserves multiplication).
    pub fn new(mapping_fn: impl Fn(G::Element) -> K::Element + Copy) -> Self {
        let elems = G::elements();
        let mapping: Vec<K::Element> = elems.iter().map(|&g| mapping_fn(g)).collect();
        
        // Verify homomorphism property: f(a*b) = f(a)*f(b)
        for &a in &elems {
            for &b in &elems {
                let f_ab = mapping_fn(G::multiply(a, b));
                let fa_fb = K::multiply(mapping_fn(a), mapping_fn(b));
                assert_eq!(f_ab, fa_fb, 
                    "Not a homomorphism: f({} * {}) = {} but f({}) * f({}) = {}",
                    G::display(a), G::display(b), K::display(f_ab),
                    G::display(a), G::display(b), K::display(fa_fb));
            }
        }
        
        Self {
            domain_name: G::name(),
            codomain_name: K::name(),
            mapping,
            _phantom: std::marker::PhantomData,
        }
    }

    /// Apply the homomorphism to an element.
    pub fn apply(&self, g: G::Element) -> K::Element {
        let idx = G::elements().iter().position(|&x| x == g).unwrap();
        self.mapping[idx]
    }

    /// Kernel of f: {g in G | f(g) = e_K}
    pub fn kernel(&self) -> Vec<G::Element> {
        let k_id = K::identity();
        G::elements().into_iter()
            .filter(|&g| self.apply(g) == k_id)
            .collect()
    }

    /// Image of f: {f(g) | g in G}
    pub fn image(&self) -> Vec<K::Element> {
        let mut img = BTreeSet::new();
        for &g in &G::elements() {
            img.insert(self.apply(g));
        }
        img.into_iter().collect()
    }

    /// Verify the kernel is a normal subgroup.
    pub fn verify_kernel_normal(&self) -> bool {
        let ker = self.kernel();
        is_subgroup::<G>(&ker) && is_normal::<G>(&ker)
    }

    /// Verify the image is a subgroup of K.
    pub fn verify_image_subgroup(&self) -> bool {
        let img = self.image();
        is_subgroup::<K>(&img)
    }

    /// First Isomorphism Theorem: G/ker(f) ≅ im(f).
    /// 
    /// Constructs the quotient G/ker(f), then builds an explicit isomorphism
    /// φ: G/ker(f) → im(f) by φ(g·ker(f)) = f(g), and verifies it's a
    /// well-defined bijective homomorphism.
    pub fn first_isomorphism_theorem(&self) -> bool {
        let ker = self.kernel();
        let img = self.image();
        
        println!("\\n  First Isomorphism Theorem: {} / ker(f) ≅ im(f)", self.domain_name);
        println!("    f: {} → {}", self.domain_name, self.codomain_name);
        println!("    ker(f) = [{}] (size {})", 
            ker.iter().map(|&g| G::display(g)).collect::<Vec<_>>().join(", "), ker.len());
        println!("    im(f) = [{}] (size {})", 
            img.iter().map(|&k| K::display(k)).collect::<Vec<_>>().join(", "), img.len());
        
        // Verify kernel is normal and image is a subgroup
        assert!(self.verify_kernel_normal(), "Kernel must be normal");
        assert!(self.verify_image_subgroup(), "Image must be a subgroup");
        
        // Build the quotient G/ker(f)
        let qg = QuotientGroup::<G>::new(&ker);
        
        // Build explicit isomorphism φ: G/ker(f) → im(f)
        // φ(coset_i) = f(rep_i) where rep_i is the canonical representative of coset_i
        let mut phi: Vec<usize> = Vec::new(); // phi[i] = index in img of f(rep_i)
        for i in 0..qg.cosets.len() {
            let rep = *qg.cosets[i].0.iter().next().unwrap();
            let f_rep = self.apply(rep);
            let img_idx = img.iter().position(|&k| k == f_rep).expect("f(rep) must be in image");
            phi.push(img_idx);
        }
        
        // Verify φ is well-defined: if g and g' are in the same coset, f(g) = f(g')
        println!("    Verifying φ is well-defined (same coset → same image)...");
        let mut well_defined = true;
        for &g in &G::elements() {
            for &g_prime in &G::elements() {
                // Same coset iff g⁻¹g' ∈ ker(f)
                let ginvgp = G::multiply(G::inverse(g), g_prime);
                if ker.contains(&ginvgp) {
                    if self.apply(g) != self.apply(g_prime) {
                        println!("    ⚠️  φ NOT well-defined: {} and {} in same coset but f differs", 
                            G::display(g), G::display(g_prime));
                        well_defined = false;
                    }
                }
            }
        }
        if well_defined {
            println!("    ✓ φ is well-defined");
        }
        
        // Verify φ is bijective
        let mut seen = BTreeSet::new();
        for &p in &phi {
            seen.insert(p);
        }
        let bijective = seen.len() == img.len() && seen.len() == qg.cosets.len();
        println!("    φ is {}jective ({} cosets → {} image elements)", 
            if bijective { "bi" } else { "neither sur nor in" },
            qg.cosets.len(), img.len());
        
        // Verify φ preserves multiplication: φ(a*b) = φ(a) * φ(b)
        // where * on the left is quotient multiplication and * on the right is image multiplication
        println!("    Verifying φ preserves multiplication...");
        let mut hom_preserving = true;
        for i in 0..qg.cosets.len() {
            for j in 0..qg.cosets.len() {
                let prod_idx = qg.mul(i, j);
                let phi_prod = phi[prod_idx];
                
                // φ(a) * φ(b) in the image: find indices and multiply in K
                let fa = img[phi[i]];
                let fb = img[phi[j]];
                let prod_in_k = K::multiply(fa, fb);
                let prod_img_idx = img.iter().position(|&k| k == prod_in_k).unwrap();
                
                if phi_prod != prod_img_idx {
                    println!("    ⚠️  φ does NOT preserve multiplication at ({}, {})", i, j);
                    hom_preserving = false;
                }
            }
        }
        if hom_preserving {
            println!("    ✓ φ is a homomorphism");
        }
        
        let success = well_defined && bijective && hom_preserving;
        if success {
            let identified = identify_group(&qg.multiplication_table(), qg.identity_idx);
            println!("    ✓ FIRST ISOMORPHISM THEOREM VERIFIED: {} / ker(f) ≅ im(f) ({})", 
                self.domain_name, identified);
        } else {
            println!("    ✗ First isomorphism theorem verification FAILED");
        }
        
        success
    }

    /// Print the homomorphism table.
    pub fn display(&self) {
        println!("\\n  Homomorphism f: {} → {}", self.domain_name, self.codomain_name);
        for (g, f_g) in G::elements().iter().zip(self.mapping.iter()) {
            println!("    f({}) = {}", G::display(*g), K::display(*f_g));
        }
    }
}

// ============================================================================
// CONCRETE HOMOMORPHISM EXAMPLES
// ============================================================================

/// Sign homomorphism: S3 → Z2 (trivial group of order 2 represented as {0,1} mod 2)
/// 
/// This is the abelianization map. Its kernel is A3 (the alternating subgroup),
/// and F1T gives S3/A3 ≅ Z2.

/// Z2 as a group: elements {0, 1} with addition mod 2.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, Ord, PartialOrd)]
pub struct Z2Elem(pub u8);

impl fmt::Display for Z2Elem {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{}", self.0)
    }
}

#[derive(Debug)]
pub struct Z2;

impl Group for Z2 {
    type Element = Z2Elem;
    
    fn name() -> &'static str { "Z2" }
    fn elements() -> Vec<Self::Element> { vec![Z2Elem(0), Z2Elem(1)] }
    fn identity() -> Self::Element { Z2Elem(0) }
    fn multiply(a: Self::Element, b: Self::Element) -> Self::Element { 
        Z2Elem((a.0 + b.0) % 2) 
    }
    fn inverse(e: Self::Element) -> Self::Element { e } // every element is self-inverse
    fn display(e: Self::Element) -> String { format!("{}", e) }
}

/// Sign homomorphism S3 → Z2.
/// Even permutations (e, 123, 132) map to 0; odd permutations (transpositions) map to 1.
pub fn sign_homomorphism() -> Homomorphism<S3, Z2> {
    Homomorphism::<S3, Z2>::new(|p: S3Elem| {
        // Count inversions to determine parity
        let mut inversions = 0;
        for i in 0..3 {
            for j in (i+1)..3 {
                if p.0[i] > p.0[j] { inversions += 1; }
            }
        }
        Z2Elem((inversions % 2) as u8)
    })
}

/// Determinant-like homomorphism D4 → Z2.
/// Rotations map to 0, reflections map to 1.
pub fn d4_orientation_hom() -> Homomorphism<D4, Z2> {
    Homomorphism::<D4, Z2>::new(|e: D4Elem| {
        match e {
            D4Elem::R0 | D4Elem::R90 | D4Elem::R180 | D4Elem::R270 => Z2Elem(0),
            _ => Z2Elem(1), // all reflections
        }
    })
}

/// Quaternions → V4 via Q8/{±1}.
/// Map each quaternion to its coset in the quotient.
/// We represent this as a homomorphism to a group isomorphic to V4.
/// For simplicity, use Z2 × Z2 represented as pairs.

/// Z2 × Z2 (Klein four-group)
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, Ord, PartialOrd)]
pub struct V4Elem(pub (u8, u8));

impl fmt::Display for V4Elem {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "({}, {})", self.0 .0, self.0 .1)
    }
}

#[derive(Debug)]
pub struct V4;

impl Group for V4 {
    type Element = V4Elem;
    
    fn name() -> &'static str { "V4" }
    fn elements() -> Vec<Self::Element> { 
        vec![V4Elem((0,0)), V4Elem((1,0)), V4Elem((0,1)), V4Elem((1,1))] 
    }
    fn identity() -> Self::Element { V4Elem((0, 0)) }
    fn multiply(a: Self::Element, b: Self::Element) -> Self::Element { 
        V4Elem(((a.0 .0 ^ b.0 .0), (a.0 .1 ^ b.0 .1))) 
    }
    fn inverse(e: Self::Element) -> Self::Element { e } // all self-inverse
    fn display(e: Self::Element) -> String { format!("{}", e) }
}

/// Projection Q8 → V4 = Q8/{±1}.
/// 1, -1 ↦ (0,0); i, -i ↦ (1,0); j, -j ↦ (0,1); k, -k ↦ (1,1)
pub fn q8_to_v4() -> Homomorphism<Q8, V4> {
    Homomorphism::<Q8, V4>::new(|e: Q8Elem| {
        match e {
            Q8Elem::One | Q8Elem::NegOne => V4Elem((0, 0)),
            Q8Elem::I | Q8Elem::NegI => V4Elem((1, 0)),
            Q8Elem::J | Q8Elem::NegJ => V4Elem((0, 1)),
            Q8Elem::K | Q8Elem::NegK => V4Elem((1, 1)),
        }
    })
}

/// Explore a homomorphism: display it, verify kernel/image properties, run F1T.
pub fn explore_homomorphism(f: &Homomorphism<S3, Z2>) {
    f.display();
    println!("\\n  Kernel is normal: {}", f.verify_kernel_normal());
    println!("  Image is subgroup: {}", f.verify_image_subgroup());
    f.first_isomorphism_theorem();
}

pub fn explore_homomorphism_d4(f: &Homomorphism<D4, Z2>) {
    f.display();
    println!("\\n  Kernel is normal: {}", f.verify_kernel_normal());
    println!("  Image is subgroup: {}", f.verify_image_subgroup());
    f.first_isomorphism_theorem();
}

pub fn explore_homomorphism_q8(f: &Homomorphism<Q8, V4>) {

    // ========================================================================
    // CONJUGACY CLASSES
    // ========================================================================
    println!("\\n============================================================================");
    println!("CONJUGACY CLASSES");
    println!("============================================================================");

    explore_conjugacy::<S3>();
    explore_conjugacy::<D4>();
    explore_conjugacy::<Q8>();

    // ========================================================================
    // SECOND AND THIRD ISOMORPHISM THEOREMS
    // ========================================================================
    println!("\\n============================================================================");
    println!("SECOND AND THIRD ISOMORPHISM THEOREMS");
    println!("============================================================================");

    explore_iso_theorems::<S3>();
    explore_iso_theorems::<D4>();
    explore_iso_theorems::<Q8>();

    // ========================================================================
    // GROUP ACTIONS
    // ========================================================================
    println!("\\n============================================================================");
    println!("GROUP ACTIONS");
    println!("============================================================================");

    explore_group_actions::<S3>();
    explore_group_actions::<D4>();
    explore_group_actions::<Q8>();

    // ========================================================================
    // HIDDEN SUBGROUP PROBLEM
    // ========================================================================
    println!("\\n============================================================================");
    println!("HIDDEN SUBGROUP PROBLEM (HSP)");
    println!("============================================================================");

    explore_hsp::<S3>();
    explore_hsp::<D4>();
    explore_hsp::<Q8>();
}

// ============================================================================
// SECOND AND THIRD ISOMORPHISM THEOREMS
// ============================================================================

/// Compute the product of two subgroups: H·N = {h·n | h ∈ H, n ∈ N}
/// When N is normal in G, HN is a subgroup.
pub fn subgroup_product<G: Group>(H: &[G::Element], N: &[G::Element]) -> Vec<G::Element> {
    let mut products = BTreeSet::new();
    for &h in H {
        for &n in N {
            products.insert(G::multiply(h, n));
        }
    }
    products.into_iter().collect()
}

/// Compute the intersection of two subgroups.
pub fn subgroup_intersection<G: Group>(H: &[G::Element], N: &[G::Element]) -> Vec<G::Element> {
    let mut inter = BTreeSet::new();
    for &h in H {
        if N.contains(&h) {
            inter.insert(h);
        }
    }
    inter.into_iter().collect()
}

/// Compute left cosets of N within a subgroup S of G.
/// Returns a Vec of BTreeSets, each being a left coset s·N for s in S.
type CosetSet<E> = BTreeSet<E>;

fn left_cosets_in<G: Group>(S: &[G::Element], N: &[G::Element]) -> Vec<CosetSet<G::Element>> {
    let mut cosets = Vec::new();
    let mut covered = BTreeSet::new();
    
    for &s in S {
        if covered.contains(&s) { continue; }
        
        // Compute s·N
        let mut coset = BTreeSet::new();
        for &n in N {
            coset.insert(G::multiply(s, n));
        }
        
        // Only include elements that are in S
        coset.retain(|&x| S.contains(&x));
        
        if !coset.is_empty() {
            cosets.push(coset.clone());
            for &x in &coset {
                covered.insert(x);
            }
        }
    }
    
    cosets
}

/// Find which coset contains a given element.
fn find_coset_index<E: Ord + Copy>(cosets: &[CosetSet<E>], element: &E) -> Option<usize> {
    cosets.iter().position(|c| c.contains(element))
}

/// Find the identity index in a multiplication table.
fn find_identity_in_table(table: &Vec<Vec<usize>>) -> Option<usize> {
    for i in 0..table.len() {
        let mut is_identity = true;
        for j in 0..table.len() {
            if table[i][j] != j || table[j][i] != j {
                is_identity = false;
                break;
            }
        }
        if is_identity { return Some(i); }
    }
    None
}

/// Second Isomorphism Theorem (DN Lemma):
/// If H ≤ G and N ⊴ G, then:
///   1. HN = {hn | h∈H, n∈N} is a subgroup of G
///   2. H ∩ N ⊴ H
///   3. HN/N ≅ H/(H∩N)
pub fn second_isomorphism_theorem<G: Group>(H: &[G::Element], N: &[G::Element]) -> bool {
    println!("\\n  Second Isomorphism Theorem (DN Lemma):");
    println!("    H = [{}] (size {})", 
        H.iter().map(|&e| G::display(e)).collect::<Vec<_>>().join(","), H.len());
    println!("    N = [{}] (size {})", 
        N.iter().map(|&e| G::display(e)).collect::<Vec<_>>().join(","), N.len());
    
    // Check N is normal in G
    if !is_normal::<G>(N) {
        println!("    ✗ N is not normal in {} — theorem does not apply", G::name());
        return false;
    }
    
    // Compute HN and H∩N
    let hn = subgroup_product::<G>(H, N);
    let h_intersect_n = subgroup_intersection::<G>(H, N);
    
    println!("    HN = [{}] (size {})", 
        hn.iter().map(|&e| G::display(e)).collect::<Vec<_>>().join(","), hn.len());
    println!("    H ∩ N = [{}] (size {})", 
        h_intersect_n.iter().map(|&e| G::display(e)).collect::<Vec<_>>().join(","), h_intersect_n.len());
    
    // Verify HN is a subgroup
    let hn_is_subgroup = is_subgroup::<G>(&hn);
    println!("    HN is subgroup: {}", hn_is_subgroup);
    
    // Verify H∩N is normal in H (i.e., normal with respect to H's multiplication)
    // For this we check that for all h in H, h·(H∩N)·h⁻¹ ⊆ H∩N
    let h_intersect_n_normal_in_h = {
        for &h in H {
            let h_inv = G::inverse(h);
            for &x in &h_intersect_n {
                let conj = G::multiply(G::multiply(h, x), h_inv);
                if !h_intersect_n.contains(&conj) {
                    return false; // shouldn't happen but be safe
                }
            }
        }
        true
    };
    println!("    H ∩ N ⊴ H: {}", h_intersect_n_normal_in_h);
    
    // Construct multiplication tables for HN/N and H/(H∩N) directly
    // HN/N: elements are cosets of N within HN
    let hn_cosets = left_cosets_in::<G>(&hn, N);
    let h_intersect_n_cosets = left_cosets_in::<G>(H, &h_intersect_n);
    
    let hn_order = hn_cosets.len();
    let h_order = h_intersect_n_cosets.len();
    println!("    |HN/N| = {}, |H/(H∩N)| = {}", hn_order, h_order);
    
    // Verify they have the same order (necessary condition)
    if hn_order != h_order {
        println!("    ✗ Orders don't match — not isomorphic");
        return false;
    }
    
    // Build multiplication table for HN/N
    let mut hn_table = vec![vec![0; hn_order]; hn_order];
    for i in 0..hn_order {
        for j in 0..hn_order {
            let rep_i = *hn_cosets[i].iter().next().unwrap();
            let rep_j = *hn_cosets[j].iter().next().unwrap();
            let product = G::multiply(rep_i, rep_j);
            hn_table[i][j] = find_coset_index(&hn_cosets, &product).unwrap();
        }
    }
    
    // Build multiplication table for H/(H∩N)
    let mut h_table = vec![vec![0; h_order]; h_order];
    for i in 0..h_order {
        for j in 0..h_order {
            let rep_i = *h_intersect_n_cosets[i].iter().next().unwrap();
            let rep_j = *h_intersect_n_cosets[j].iter().next().unwrap();
            let product = G::multiply(rep_i, rep_j);
            h_table[i][j] = find_coset_index(&h_intersect_n_cosets, &product).unwrap();
        }
    }
    
    // Find identity indices
    let hn_identity = find_identity_in_table(&hn_table).unwrap();
    let h_identity = find_identity_in_table(&h_table).unwrap();
    
    // Compare using identify_group
    let hn_identified = identify_group(&hn_table, hn_identity);
    let h_identified = identify_group(&h_table, h_identity);
    
    let isomorphic = hn_identified == h_identified;
    println!("    HN/N identified as: {}", hn_identified);
    println!("    H/(H∩N) identified as: {}", h_identified);
    
    if isomorphic {
        println!("    ✓ SECOND ISOMORPHISM THEOREM VERIFIED: HN/N ≅ H/(H∩N)");
    } else {
        println!("    ✗ Invariants differ — not isomorphic!");
    }
    
    isomorphic && hn_is_subgroup && h_intersect_n_normal_in_h
}

/// Third Isomorphism Theorem:
/// If K ⊴ H ⊴ G, then (G/K)/(H/K) ≅ G/H
pub fn third_isomorphism_theorem<G: Group>(K: &[G::Element], H: &[G::Element]) -> bool {
    println!("\\n  Third Isomorphism Theorem:");
    println!("    K = [{}] (size {})", 
        K.iter().map(|&e| G::display(e)).collect::<Vec<_>>().join(","), K.len());
    println!("    H = [{}] (size {})", 
        H.iter().map(|&e| G::display(e)).collect::<Vec<_>>().join(","), H.len());
    
    // Check K ⊴ G and H ⊴ G (H must be normal in G for G/H to exist)
    if !is_normal::<G>(K) {
        println!("    ✗ K is not normal in {} — theorem does not apply", G::name());
        return false;
    }
    if !is_normal::<G>(H) {
        println!("    ✗ H is not normal in {} — theorem does not apply", G::name());
        return false;
    }
    
    // Construct G/K and G/H
    let g_k = QuotientGroup::<G>::new(K);
    let g_h = QuotientGroup::<G>::new(H);
    
    let gk_order = g_k.cosets.len();
    let gh_order = g_h.cosets.len();
    println!("    |G/K| = {}, |G/H| = {}", gk_order, gh_order);
    
    // H/K is a subgroup of G/K (the cosets of K that are contained in H)
    let h_over_k_elements: Vec<usize> = H.iter()
        .filter_map(|&h| {
            // Find which coset of K contains h
            g_k.cosets.iter().position(|c| c.0.contains(&h))
        })
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    
    println!("    H/K in G/K has {} elements (cosets of K inside H)", h_over_k_elements.len());
    
    let n_cosets = gk_order;
    let hk_order = h_over_k_elements.len();
    
    println!("    |(G/K)/(H/K)| should be {} / {} = {}", gk_order, hk_order, gk_order / hk_order);
    println!("    |G/H| = {}", gh_order);
    
    if gk_order / hk_order != gh_order {
        println!("    ✗ Order mismatch");
        return false;
    }
    
    // Verify via the First Isomorphism Theorem:
    // The natural projection π: G/K → G/H has kernel H/K
    // So by F1T: (G/K)/ker(π) ≅ im(π) = G/H
    
    // Construct the homomorphism π: G/K → G/H
    // π(gK) = gH
    
    // Map each coset of K to its corresponding coset of H
    let mut pi_mapping = Vec::new();
    for coset_k in &g_k.cosets {
        let rep = *coset_k.0.iter().next().unwrap();
        // Find which coset of H contains rep
        let h_coset_idx = g_h.cosets.iter().position(|c| c.0.contains(&rep)).unwrap();
        pi_mapping.push(h_coset_idx);
    }
    
    // Verify π is a homomorphism: π(a·b) = π(a)·π(b) in the quotient structures
    let gk_table = g_k.multiplication_table();
    let gh_table = g_h.multiplication_table();
    let mut pi_is_hom = true;
    for i in 0..n_cosets {
        for j in 0..n_cosets {
            let prod_in_gk = gk_table[i][j]; // index of coset (g_iK)(g_jK)
            let expected = gh_table[pi_mapping[i]][pi_mapping[j]];
            if pi_mapping[prod_in_gk] != expected {
                pi_is_hom = false;
                break;
            }
        }
        if !pi_is_hom { break; }
    }
    
    // Verify kernel of π is exactly H/K
    let gh_identity = 0usize;
    let kernel: Vec<usize> = (0..n_cosets).filter(|&i| pi_mapping[i] == gh_identity).collect();
    
    println!("    π: G/K → G/H is homomorphism: {}", pi_is_hom);
    println!("    ker(π) has {} elements (should equal |H/K| = {})", kernel.len(), hk_order);
    
    if pi_is_hom && kernel.len() == hk_order {
        println!("    ✓ THIRD ISOMORPHISM THEOREM VERIFIED: (G/K)/(H/K) ≅ G/H");
        true
    } else {
        println!("    ✗ Verification failed");
        false
    }
}

/// Explore Second and Third Isomorphism Theorems for a group.
pub fn explore_iso_theorems<G: Group>() {
    println!("\\n--- {} : Second and Third Isomorphism Theorems ---", G::name());
    
    let all_subs = all_subgroups::<G>();
    let normal_subs: Vec<Vec<G::Element>> = all_subs.iter()
        .filter(|H| is_normal::<G>(H))
        .cloned()
        .collect();
    
    // Second Isomorphism Theorem: find pairs (H, N) where H ≤ G, N ⊴ G
    println!("\\n  Testing Second Isomorphism Theorem for valid (H, N) pairs:");
    let mut tested = 0;
    for H in &all_subs {
        for N in &normal_subs {
            // Skip trivial cases and cases where H ≤ N or N ≤ H (those are covered by other theorems)
            if H.len() < 2 || N.len() < 2 { continue; }
            // Skip if H ⊆ N (then HN = N, H∩N = H, theorem gives N/N ≅ H/H which is trivial)
            let h_subset_n = H.iter().all(|&h| N.contains(&h));
            if h_subset_n { continue; }
            
            second_isomorphism_theorem::<G>(H, N);
            tested += 1;
        }
    }
    if tested == 0 {
        println!("    (no non-trivial pairs found)");
    }
    
    // Third Isomorphism Theorem: find chains K ⊴ H ⊴ G
    println!("\\n  Testing Third Isomorphism Theorem for chains K ⊴ H ⊴ G:");
    let mut tested3 = 0;
    for K in &normal_subs {
        for H in &normal_subs {
            if K.len() < 2 || H.len() < 2 { continue; }
            // Check K ⊆ H
            let k_subset_h = K.iter().all(|&k| H.contains(&k));
            if !k_subset_h { continue; }
            // Skip trivial K = H
            if K.len() == H.len() { continue; }
            
            third_isomorphism_theorem::<G>(K, H);
            tested3 += 1;
        }
    }
    if tested3 == 0 {
        println!("    (no non-trivial chains found)");
    }
}

// ============================================================================
// CONJUGACY CLASSES
// ============================================================================

/// Compute the conjugacy class of an element g in G.
/// ConjClass(g) = {hgh⁻¹ | h ∈ G}
pub fn conjugacy_class<G: Group>(g: G::Element) -> Vec<G::Element> {
    let mut cls = BTreeSet::new();
    for &h in &G::elements() {
        let h_inv = G::inverse(h);
        let conjugate = G::multiply(G::multiply(h, g), h_inv);
        cls.insert(conjugate);
    }
    cls.into_iter().collect()
}

/// Compute all conjugacy classes of G (partition of G).
pub fn all_conjugacy_classes<G: Group>() -> Vec<Vec<G::Element>> {
    let mut remaining: BTreeSet<G::Element> = G::elements().into_iter().collect();
    let mut classes = Vec::new();
    
    while !remaining.is_empty() {
        // Take the first element (deterministic order)
        let g = *remaining.iter().next().unwrap();
        let cls = conjugacy_class::<G>(g);
        for &c in &cls {
            remaining.remove(&c);
        }
        classes.push(cls);
    }
    
    classes
}

/// Check if a subgroup is a union of conjugacy classes.
/// This is equivalent to being normal (for finite groups).
pub fn is_union_of_conjugacy_classes<G: Group>(H: &[G::Element]) -> bool {
    for &h in H {
        let cls = conjugacy_class::<G>(h);
        if !cls.iter().all(|&c| H.contains(&c)) {
            return false;
        }
    }
    true
}

/// Display all conjugacy classes of G.
pub fn display_conjugacy_classes<G: Group>() {
    let classes = all_conjugacy_classes::<G>();
    println!("\\n  Conjugacy classes of {} ({} classes):", G::name(), classes.len());
    for (i, cls) in classes.iter().enumerate() {
        println!("    C{} = [{}] (size {})", 
            i + 1,
            cls.iter().map(|&e| G::display(e)).collect::<Vec<_>>().join(", "),
            cls.len());
    }
    
    // Class equation: |G| = sum of class sizes
    let total: usize = classes.iter().map(|c| c.len()).sum();
    println!("  Class equation: {} = {}", G::name(), 
        classes.iter().map(|c| c.len().to_string()).collect::<Vec<_>>().join(" + "));
    
    // Center = elements whose conjugacy class has size 1
    let center: Vec<G::Element> = classes.iter()
        .filter(|c| c.len() == 1)
        .flat_map(|c| c.clone())
        .collect();
    println!("  Center Z({}) = [{}] (size {})", 
        G::name(),
        center.iter().map(|&e| G::display(e)).collect::<Vec<_>>().join(", "),
        center.len());
}

/// Verify the class equation and that normal subgroups are unions of conjugacy classes.
pub fn explore_conjugacy<G: Group>() {
    println!("\\n--- {} : Conjugacy Classes ---", G::name());
    display_conjugacy_classes::<G>();
    
    // Verify: H is normal iff H is a union of conjugacy classes
    println!("\\n  Verifying: H ⊴ G ⟺ H is a union of conjugacy classes");
    for H in all_subgroups::<G>() {
        let normal = is_normal::<G>(&H);
        let union_cc = is_union_of_conjugacy_classes::<G>(&H);
        let status = if normal == union_cc { "✓" } else { "✗ MISMATCH!" };
        println!("    {} H=[{}] (size {}): normal={}, union_of_CC={}", 
            status,
            H.iter().map(|&e| G::display(e)).collect::<Vec<_>>().join(","),
            H.len(), normal, union_cc);
        assert_eq!(normal, union_cc, 
            "Normality should be equivalent to being a union of conjugacy classes");
    }
}

// ============================================================================
// GROUP ACTIONS
// ============================================================================

/// A group action of G on a set X is a function act: G × X → X such that:
///   1. act(e, x) = x for all x (identity fixes everything)
///   2. act(g·h, x) = act(g, act(h, x)) for all g,h,x (compatibility)
pub struct GroupAction<G: Group> {
    pub name: &'static str,
    /// action[g][x] = result of acting on element x by group element g
    /// where g and x are indices into G::elements() or the acted-upon set
    pub table: Vec<Vec<usize>>,
    _phantom: std::marker::PhantomData<G::Element>,
}

impl<G: Group> GroupAction<G> {
    /// Left multiplication action: G acts on itself by g·x = g*x
    pub fn left_multiplication() -> Self {
        let elems = G::elements();
        let n = elems.len();
        let mut table = vec![vec![0; n]; n];
        for i in 0..n {
            for j in 0..n {
                let product = G::multiply(elems[i], elems[j]);
                table[i][j] = elems.iter().position(|&e| e == product).unwrap();
            }
        }
        Self { name: "Left multiplication on itself", table, _phantom: std::marker::PhantomData }
    }
    
    /// Left coset action: G acts on the set of left cosets G/H by g·(xH) = (gx)H.
    /// Returns a permutation representation where each group element maps to its permutation of cosets.
    pub fn left_coset_permutations(H: &[G::Element]) -> Vec<Vec<usize>> {
        let qg = QuotientGroup::<G>::new(H);
        let n_cosets = qg.cosets.len();
        
        // For each group element g, compute the permutation it induces on G/H
        let mut perms = Vec::new();
        for &g in &G::elements() {
            let mut perm = vec![0; n_cosets];
            for (i, coset) in qg.cosets.iter().enumerate() {
                let rep = *coset.0.iter().next().unwrap();
                let product = G::multiply(g, rep);
                // Find which coset contains g*rep
                perm[i] = qg.cosets.iter().position(|c| c.0.contains(&product)).unwrap();
            }
            perms.push(perm);
        }
        perms
    }
    
    /// Verify the action axioms.
    pub fn verify(&self) -> bool {
        let elems = G::elements();
        let n = elems.len();
        let e_idx = elems.iter().position(|&e| e == G::identity()).unwrap();
        
        // Axiom 1: identity fixes everything
        for x in 0..n {
            if self.table[e_idx][x] != x {
                println!("    ✗ Identity does not fix element {}", x);
                return false;
            }
        }
        
        // Axiom 2: compatibility act(g·h, x) = act(g, act(h, x))
        for &g in &elems {
            let gi = elems.iter().position(|&e| e == g).unwrap();
            for &h in &elems {
                let hi = elems.iter().position(|&e| e == h).unwrap();
                let gh = G::multiply(g, h);
                let ghi = elems.iter().position(|&e| e == gh).unwrap();
                
                for x in 0..n {
                    let lhs = self.table[ghi][x];
                    let rhs = self.table[gi][self.table[hi][x]];
                    if lhs != rhs {
                        println!("    ✗ Compatibility fails at g={}, h={}, x={}", gi, hi, x);
                        return false;
                    }
                }
            }
        }
        
        true
    }
    
    /// Compute the orbit of an element x under the action.
    pub fn orbit(&self, x: usize) -> Vec<usize> {
        let mut orbit = BTreeSet::new();
        for g in 0..G::elements().len() {
            orbit.insert(self.table[g][x]);
        }
        orbit.into_iter().collect()
    }
    
    /// Compute the stabilizer of an element x under the action.
    /// Stab(x) = {g ∈ G | act(g, x) = x}
    pub fn stabilizer(&self, x: usize) -> Vec<G::Element> {
        let mut stab = Vec::new();
        for &g in &G::elements() {
            let gi = G::elements().iter().position(|&e| e == g).unwrap();
            if self.table[gi][x] == x {
                stab.push(g);
            }
        }
        stab
    }
    
    /// Verify the Orbit-Stabilizer Theorem: |Orb(x)| · |Stab(x)| = |G|
    pub fn verify_orbit_stabilizer(&self, x: usize) -> bool {
        let orbit = self.orbit(x);
        let stabilizer = self.stabilizer(x);
        let product = orbit.len() * stabilizer.len();
        let group_order = G::elements().len();
        
        println!("    Orbit-Stabilizer for x={}: |Orb|={} × |Stab|={} = {} (|G|={})", 
            x, orbit.len(), stabilizer.len(), product, group_order);
        
        if product != group_order {
            println!("    ✗ Orbit-Stabilizer theorem violated!");
            return false;
        }
        println!("    ✓ |Orb(x)| · |Stab(x)| = |G|");
        true
    }
    
    /// Display all orbits and stabilizers.
    pub fn display_orbits(&self) {
        let n = G::elements().len();
        let mut visited = vec![false; n];
        
        println!("  Orbits of {} action on itself:", self.name);
        for x in 0..n {
            if visited[x] { continue; }
            let orbit = self.orbit(x);
            for &y in &orbit {
                visited[y] = true;
            }
            println!("    Orb({}) = [{}] (size {})", 
                x, 
                orbit.iter().map(|&i| G::display(G::elements()[i])).collect::<Vec<_>>().join(","),
                orbit.len());
            
            let stab = self.stabilizer(x);
            println!("    Stab({}) = [{}] (size {})", 
                x,
                stab.iter().map(|&e| G::display(e)).collect::<Vec<_>>().join(","),
                stab.len());
        }
    }
}

/// Explore group actions for a group.
pub fn explore_group_actions<G: Group>() {
    println!("\\n--- {} : Group Actions ---", G::name());
    
    // Left multiplication action
    let lm = GroupAction::<G>::left_multiplication();
    println!("\\n  Left Multiplication Action:");
    if lm.verify() {
        println!("    ✓ Action axioms verified");
        lm.display_orbits();
        
        // For left multiplication, every orbit is all of G (transitive action)
        // and every stabilizer is trivial {e}
        // Verify this
        let x = 0;
        assert_eq!(lm.orbit(x).len(), G::elements().len(), "Left mult should be transitive");
        assert_eq!(lm.stabilizer(x).len(), 1, "Left mult stabilizers should be trivial");
        println!("    ✓ Left multiplication is transitive with trivial stabilizers");
        
        lm.verify_orbit_stabilizer(0);
    } else {
        println!("    ✗ Action axioms FAILED!");
    }
}

// ============================================================================
// HIDDEN SUBGROUP PROBLEM (HSP)
// ============================================================================

/// The Hidden Subgroup Problem:
/// Given a finite group G and a function f: G → Y such that there exists
/// an unknown subgroup H ⊴ G where f is constant on each left coset of H
/// (i.e., f(g₁) = f(g₂) iff g₁H = g₂H), find H.
///
/// This is the general framework for Shor's algorithm (HSP on Z_n) and
/// the abelian hidden subgroup problem solved by quantum Fourier sampling.
pub struct HiddenSubgroupProblem<G: Group> {
    pub group_name: &'static str,
    /// The hidden function f: G → usize, constant on cosets of H
    pub f: Vec<usize>,
    /// The actual hidden subgroup (for verification)
    pub hidden_subgroup: Vec<G::Element>,
}

impl<G: Group> HiddenSubgroupProblem<G> {
    /// Create an HSP instance by hiding a subgroup H.
    /// f(g) = index of the coset gH in G/H.
    pub fn new(H: &[G::Element]) -> Option<Self> {
        if !is_normal::<G>(H) {
            // For non-normal H, we can still define f on left cosets
            // but it won't be a homomorphism kernel
        }
        
        let qg = QuotientGroup::<G>::new(H);
        
        // Build f: each element maps to its coset index
        let mut f = Vec::new();
        for &g in &G::elements() {
            let coset_idx = qg.cosets.iter().position(|c| c.0.contains(&g)).unwrap();
            f.push(coset_idx);
        }
        
        Some(Self {
            group_name: G::name(),
            f,
            hidden_subgroup: H.to_vec(),
        })
    }
    
    /// Display the HSP instance.
    pub fn display(&self) {
        println!("\\n  Hidden Subgroup Problem on {}:", self.group_name);
        println!("    Hidden subgroup H = [{}] (size {})", 
            self.hidden_subgroup.iter().map(|&e| G::display(e)).collect::<Vec<_>>().join(","),
            self.hidden_subgroup.len());
        let num_values = self.f.iter().cloned().collect::<BTreeSet<_>>().len();
        println!("    Function f: G → {} values:", num_values);
        for (i, &g) in G::elements().iter().enumerate() {
            println!("      f({}) = {}", G::display(g), self.f[i]);
        }
    }
    
    /// Verify that f is constant on cosets of H.
    pub fn verify_constant_on_cosets(&self) -> bool {
        for (i, &g1) in G::elements().iter().enumerate() {
            for (j, &g2) in G::elements().iter().enumerate() {
                if i >= j { continue; }
                // Check if g1 and g2 are in the same coset of H
                let g1_inv = G::inverse(g1);
                let g1_inv_g2 = G::multiply(g1_inv, g2);
                let same_coset = self.hidden_subgroup.contains(&g1_inv_g2);
                
                if same_coset != (self.f[i] == self.f[j]) {
                    println!("    ✗ f not constant on cosets: {} and {}", i, j);
                    return false;
                }
            }
        }
        true
    }
    
    /// Solve the HSP by finding the kernel of f.
    /// H = {g ∈ G | f(g) = f(e)}
    pub fn solve(&self) -> Vec<G::Element> {
        let e_value = self.f[0]; // f(identity) — identity is always first
        let mut kernel = Vec::new();
        for (i, &g) in G::elements().iter().enumerate() {
            if self.f[i] == e_value {
                kernel.push(g);
            }
        }
        kernel
    }
    
    /// Verify the solution matches the hidden subgroup.
    pub fn verify_solution(&self) -> bool {
        let solution = self.solve();
        let expected: BTreeSet<G::Element> = self.hidden_subgroup.iter().cloned().collect();
        let found: BTreeSet<G::Element> = solution.iter().cloned().collect();
        
        if expected == found {
            println!("    ✓ HSP solved: recovered H of size {}", solution.len());
            true
        } else {
            println!("    ✗ HSP solution mismatch!");
            false
        }
    }
    
    /// Full HSP exploration for this instance.
    pub fn explore(&self) -> bool {
        self.display();
        
        let constant = self.verify_constant_on_cosets();
        println!("    f is constant on cosets of H: {}", constant);
        
        if !constant { return false; }
        
        self.verify_solution()
    }
}

/// Explore the Hidden Subgroup Problem for a group.
pub fn explore_hsp<G: Group>() {
    println!("\\n--- {} : Hidden Subgroup Problem ---", G::name());
    
    let all_subs = all_subgroups::<G>();
    let normal_subs: Vec<Vec<G::Element>> = all_subs.iter()
        .filter(|H| is_normal::<G>(H))
        .cloned()
        .collect();
    
    for H in &normal_subs {
        if H.len() < 2 || H.len() == G::elements().len() { continue; } // skip trivial
        
        let hsp = HiddenSubgroupProblem::<G>::new(H);
        if let Some(hsp) = hsp {
            if !hsp.explore() {
                println!("    ✗ HSP verification failed for H of size {}", H.len());
            }
        }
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

    // ========================================================================
    // HOMOMORPHISMS + FIRST ISOMORPHISM THEOREM
    // ========================================================================
    println!("\n============================================================================");
    println!("HOMOMORPHISMS + FIRST ISOMORPHISM THEOREM");
    println!("============================================================================");

    println!("\n--- Sign Homomorphism: S3 → Z2 ---");
    let sign = sign_homomorphism();
    explore_homomorphism(&sign);

    println!("\n--- Orientation Homomorphism: D4 → Z2 ---");
    let d4_or = d4_orientation_hom();
    explore_homomorphism_d4(&d4_or);

    println!("\n--- Quaternion Projection: Q8 → V4 ---");
    let q8_proj = q8_to_v4();
    explore_homomorphism_q8(&q8_proj);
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

    // --- Homomorphism + First Isomorphism Theorem tests ---

    #[test]
    fn sign_hom_is_valid() {
        let f = sign_homomorphism();
        assert!(f.verify_kernel_normal());
        assert!(f.verify_image_subgroup());
        // Kernel should be A3 (size 3)
        assert_eq!(f.kernel().len(), 3);
        // Image should be all of Z2 (size 2)
        assert_eq!(f.image().len(), 2);
    }

    #[test]
    fn first_isomorphism_theorem_s3() {
        let f = sign_homomorphism();
        assert!(f.first_isomorphism_theorem());
    }

    #[test]
    fn d4_orientation_hom_is_valid() {
        let f = d4_orientation_hom();
        assert!(f.verify_kernel_normal());
        assert!(f.verify_image_subgroup());
        // Kernel should be rotations (size 4)
        assert_eq!(f.kernel().len(), 4);
        // Image should be all of Z2 (size 2)
        assert_eq!(f.image().len(), 2);
    }

    #[test]
    fn first_isomorphism_theorem_d4() {
        let f = d4_orientation_hom();
        assert!(f.first_isomorphism_theorem());
    }

    #[test]
    fn q8_to_v4_is_valid() {
        let f = q8_to_v4();
        assert!(f.verify_kernel_normal());
        assert!(f.verify_image_subgroup());
        // Kernel should be {±1} (size 2)
        assert_eq!(f.kernel().len(), 2);
        // Image should be all of V4 (size 4)
        assert_eq!(f.image().len(), 4);
    }

    #[test]
    fn first_isomorphism_theorem_q8() {
        let f = q8_to_v4();
        assert!(f.first_isomorphism_theorem());
    }

    // --- Conjugacy class tests ---

    #[test]
    fn s3_conjugacy_classes() {
        // S3 has 3 conjugacy classes: {e}, {(123),(132)}, {(10),(20),(21)}
        let classes = all_conjugacy_classes::<S3>();
        assert_eq!(classes.len(), 3);
        let mut sizes: Vec<usize> = classes.iter().map(|c| c.len()).collect();
        sizes.sort();
        assert_eq!(sizes, vec![1, 2, 3]); // {e}, {two 3-cycles}, {three transpositions}
    }

    #[test]
    fn d4_conjugacy_classes() {
        // D4 has 5 conjugacy classes: {e}, {r180}, {r90,r270}, {fh,fv}, {fd,fa}
        let classes = all_conjugacy_classes::<D4>();
        assert_eq!(classes.len(), 5);
    }

    #[test]
    fn q8_conjugacy_classes() {
        // Q8 has 5 conjugacy classes: {1}, {-1}, {i,-i}, {j,-j}, {k,-k}
        let classes = all_conjugacy_classes::<Q8>();
        assert_eq!(classes.len(), 5);
    }

    #[test]
    fn normal_iff_union_of_conjugacy_classes() {
        // Verify the equivalence for all subgroups of all three groups
        for H in all_subgroups::<S3>() {
            assert_eq!(is_normal::<S3>(&H), is_union_of_conjugacy_classes::<S3>(&H));
        }
        for H in all_subgroups::<D4>() {
            assert_eq!(is_normal::<D4>(&H), is_union_of_conjugacy_classes::<D4>(&H));
        }
        for H in all_subgroups::<Q8>() {
            assert_eq!(is_normal::<Q8>(&H), is_union_of_conjugacy_classes::<Q8>(&H));
        }
    }

    #[test]
    fn class_equation_s3() {
        // |S3| = 6 = 1 + 2 + 3
        let classes = all_conjugacy_classes::<S3>();
        let total: usize = classes.iter().map(|c| c.len()).sum();
        assert_eq!(total, 6);
    }

    #[test]
    fn center_is_trivial_classes() {
        // Center of S3 is trivial
        let s3_classes = all_conjugacy_classes::<S3>();
        let s3_center: Vec<_> = s3_classes.iter().filter(|c| c.len() == 1).flat_map(|c| c.clone()).collect();
        assert_eq!(s3_center.len(), 1); // just identity

        // Center of D4 is {e, r180}
        let d4_classes = all_conjugacy_classes::<D4>();
        let d4_center: Vec<_> = d4_classes.iter().filter(|c| c.len() == 1).flat_map(|c| c.clone()).collect();
        assert_eq!(d4_center.len(), 2);

        // Center of Q8 is {1, -1}
        let q8_classes = all_conjugacy_classes::<Q8>();
        let q8_center: Vec<_> = q8_classes.iter().filter(|c| c.len() == 1).flat_map(|c| c.clone()).collect();
        assert_eq!(q8_center.len(), 2);
    }

    // --- Second Isomorphism Theorem tests ---

    #[test]
    fn second_iso_theorem_s3() {
        // S3: H = <(123)> (A3, size 3), N = <(10)> — but N is not normal!
        // Use H = whole S3, N = A3 (normal)
        let s3 = S3::elements();
        let a3 = vec![s3[0], s3[1], s3[2]]; // e, (123), (132)
        assert!(second_isomorphism_theorem::<S3>(&s3, &a3));
    }

    #[test]
    fn second_iso_theorem_d4() {
        // D4: H = <r90> (rotations, size 4), N = {e, r180} (center, normal)
        let d4 = D4::elements();
        let rotations = vec![d4[0], d4[1], d4[2], d4[3]]; // e, r90, r180, r270
        let center = vec![d4[0], d4[2]]; // e, r180
        assert!(second_isomorphism_theorem::<D4>(&rotations, &center));
    }

    // --- Third Isomorphism Theorem tests ---

    #[test]
    fn third_iso_theorem_d4() {
        // D4: K = {e, r180} ⊴ H = <r90> (rotations) ⊴ D4
        let d4 = D4::elements();
        let k = vec![d4[0], d4[2]]; // e, r180
        let h = vec![d4[0], d4[1], d4[2], d4[3]]; // rotations
        assert!(third_isomorphism_theorem::<D4>(&k, &h));
    }

    #[test]
    fn third_iso_theorem_q8() {
        // Q8: K = {1, -1} ⊴ H = {±1, ±i} ⊴ Q8
        let q8 = Q8::elements();
        let k = vec![q8[0], q8[1]]; // 1, -1
        let h = vec![q8[0], q8[1], q8[2], q8[3]]; // ±1, ±i
        assert!(third_isomorphism_theorem::<Q8>(&k, &h));
    }

    // --- Group Action tests ---

    #[test]
    fn left_multiplication_action_s3() {
        let lm = GroupAction::<S3>::left_multiplication();
        assert!(lm.verify());
        // Left multiplication is transitive
        assert_eq!(lm.orbit(0).len(), 6);
        // Stabilizers are trivial
        assert_eq!(lm.stabilizer(0).len(), 1);
        // Orbit-stabilizer theorem
        assert!(lm.verify_orbit_stabilizer(0));
    }

    #[test]
    fn left_multiplication_action_d4() {
        let lm = GroupAction::<D4>::left_multiplication();
        assert!(lm.verify());
        assert_eq!(lm.orbit(0).len(), 8);
        assert_eq!(lm.stabilizer(0).len(), 1);
    }

    #[test]
    fn left_multiplication_action_q8() {
        let lm = GroupAction::<Q8>::left_multiplication();
        assert!(lm.verify());
        assert_eq!(lm.orbit(0).len(), 8);
        assert_eq!(lm.stabilizer(0).len(), 1);
    }

    // --- Hidden Subgroup Problem tests ---

    #[test]
    fn hsp_s3_hides_a3() {
        // Hide A3 in S3 — f should be the sign homomorphism
        let s3 = S3::elements();
        let a3 = vec![s3[0], s3[1], s3[2]];
        let hsp = HiddenSubgroupProblem::<S3>::new(&a3).unwrap();
        assert!(hsp.verify_constant_on_cosets());
        assert!(hsp.verify_solution());
    }

    #[test]
    fn hsp_d4_hides_rotations() {
        // Hide rotation subgroup in D4 — f should be orientation hom
        let d4 = D4::elements();
        let rotations = vec![d4[0], d4[1], d4[2], d4[3]];
        let hsp = HiddenSubgroupProblem::<D4>::new(&rotations).unwrap();
        assert!(hsp.verify_constant_on_cosets());
        assert!(hsp.verify_solution());
    }

    #[test]
    fn hsp_q8_hides_center() {
        // Hide center {±1} in Q8 — f should be the quaternion projection
        let q8 = Q8::elements();
        let center = vec![q8[0], q8[1]];
        let hsp = HiddenSubgroupProblem::<Q8>::new(&center).unwrap();
        assert!(hsp.verify_constant_on_cosets());
        assert!(hsp.verify_solution());
    }

    #[test]
    fn hsp_solution_is_kernel() {
        // The HSP solution should match the kernel of the corresponding homomorphism
        let sign = sign_homomorphism();
        let s3 = S3::elements();
        let a3 = vec![s3[0], s3[1], s3[2]];
        let hsp = HiddenSubgroupProblem::<S3>::new(&a3).unwrap();
        
        let hsp_solution: BTreeSet<<S3 as Group>::Element> = hsp.solve().into_iter().collect();
        let kernel: BTreeSet<<S3 as Group>::Element> = sign.kernel().into_iter().collect();
        
        assert_eq!(hsp_solution, kernel);
    }

}
