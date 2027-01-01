//! Circumcenter certificates (G1–G4) — chat-derived cluster.
//!
//! Source: private ChatGPT conversation "Product of Cubes", thread 2
//! (`docs/station-plans/observer-cubes-cluster.md`, increment B; model not
//! stated). Every number below is re-derived by exact rational arithmetic in
//! this module — none carried over from the source chat.
//!
//! Terminology (owner ruling, recorded in the plan doc): identity is the
//! fixed ORIGIN PLACE; equilibrium is the balance point of a configuration
//! (here: its circumcenter); G/A/S are PERSPECTIVES — reference positions,
//! not observing subjects. "Where, not who": appearance at a given place is
//! identical for anyone occupying it, so identity drops out of the
//! mathematics. This module uses place/perspective vocabulary throughout.
//!
//! Why this station: it owns "what finite point sets determine". The
//! circumcircle of a non-collinear triple is exactly what such a set
//! determines (unique center, unique radius); four generic points determine
//! no common circle; and homothety about the origin tracks the circumcenter
//! exactly. All three statements are decidable exact-rational checks — the
//! gym's native discipline.
//!
//! Arithmetic: this station's `exact` core is integer-only by design (the
//! papers' claims are squared-distance integers). These certificates need
//! genuine rationals (half-integer circumcenters, k = 1/3 scaling), so the
//! module carries its own normalized i128 rational — checked operations,
//! gcd-normalized, den > 0.

/// Exact rational, normalized: den > 0 and gcd(|num|, den) = 1. Equality is
/// structural, so no epsilon ever enters a certificate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Rat {
    num: i128,
    den: i128,
}

fn ck(r: Option<i128>) -> i128 {
    r.expect("exact rational overflow")
}

fn igcd(a: i128, b: i128) -> i128 {
    let (mut a, mut b) = (a.abs(), b.abs());
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

impl Rat {
    fn new(num: i128, den: i128) -> Self {
        assert!(den != 0, "Rat::new: zero denominator");
        let g = igcd(num, den);
        let mut n = num / g;
        let mut d = den / g;
        if d < 0 {
            n = -n;
            d = -d;
        }
        Rat { num: n, den: d }
    }

    fn add(self, o: Self) -> Self {
        let n1 = ck(self.num.checked_mul(o.den));
        let n2 = ck(o.num.checked_mul(self.den));
        Rat::new(ck(n1.checked_add(n2)), ck(self.den.checked_mul(o.den)))
    }

    fn sub(self, o: Self) -> Self {
        let n1 = ck(self.num.checked_mul(o.den));
        let n2 = ck(o.num.checked_mul(self.den));
        Rat::new(ck(n1.checked_sub(n2)), ck(self.den.checked_mul(o.den)))
    }

    fn mul(self, o: Self) -> Self {
        Rat::new(
            ck(self.num.checked_mul(o.num)),
            ck(self.den.checked_mul(o.den)),
        )
    }

    /// Division; a zero divisor drives the denominator to 0 and trips
    /// `Rat::new`'s assert — degenerate configurations panic loudly.
    fn div(self, o: Self) -> Self {
        Rat::new(
            ck(self.num.checked_mul(o.den)),
            ck(self.den.checked_mul(o.num)),
        )
    }

    fn is_zero(self) -> bool {
        self.num == 0
    }
}

fn fmt(r: &Rat) -> String {
    if r.den == 1 {
        format!("{}", r.num)
    } else {
        format!("{}/{}", r.num, r.den)
    }
}

/// Point with exact rational coordinates.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Pt {
    x: Rat,
    y: Rat,
}

impl Pt {
    fn i(x: i64, y: i64) -> Self {
        Pt {
            x: Rat::new(x as i128, 1),
            y: Rat::new(y as i128, 1),
        }
    }

    /// Homothety about the origin (the identity place): every coordinate
    /// scales by k; the origin itself is the fixed point.
    fn scaled(self, k: Rat) -> Self {
        Pt {
            x: self.x.mul(k),
            y: self.y.mul(k),
        }
    }
}

/// Squared distance — exact, no square roots (sqrt is injective on
/// nonnegatives, so squared comparisons settle every question here).
fn dist2(p: Pt, q: Pt) -> Rat {
    let dx = p.x.sub(q.x);
    let dy = p.y.sub(q.y);
    dx.mul(dx).add(dy.mul(dy))
}

/// Signed double area determinant d = 2[x₁(y₂−y₃) + x₂(y₃−y₁) + x₃(y₁−y₂)].
/// Nonzero ⟺ the triple is non-collinear (a circumcenter exists and is
/// unique). Quadratic in the coordinates: det2(kP) = k²·det2(P).
fn det2(a: Pt, b: Pt, c: Pt) -> Rat {
    let t1 = a.x.mul(b.y.sub(c.y));
    let t2 = b.x.mul(c.y.sub(a.y));
    let t3 = c.x.mul(a.y.sub(b.y));
    t1.add(t2).add(t3).mul(Rat::new(2, 1))
}

/// Circumcenter by Cramer's rule over exact rationals. Panics on collinear
/// input (d = 0) — degenerate configurations have no unique circumcenter and
/// must not slip through silently.
fn circumcenter(a: Pt, b: Pt, c: Pt) -> Pt {
    let d = det2(a, b, c);
    assert!(!d.is_zero(), "circumcenter: collinear points (degenerate)");
    let sa = a.x.mul(a.x).add(a.y.mul(a.y)); // x₁²+y₁²
    let sb = b.x.mul(b.x).add(b.y.mul(b.y));
    let sc = c.x.mul(c.x).add(c.y.mul(c.y));
    let ux = sa
        .mul(b.y.sub(c.y))
        .add(sb.mul(c.y.sub(a.y)))
        .add(sc.mul(a.y.sub(b.y)))
        .div(d);
    let uy = sa
        .mul(c.x.sub(b.x))
        .add(sb.mul(a.x.sub(c.x)))
        .add(sc.mul(b.x.sub(a.x)))
        .div(d);
    Pt { x: ux, y: uy }
}

// ---------------------------------------------------------------------------
// The four certificates (G1–G4) — computation + display
// ---------------------------------------------------------------------------

pub fn print_circumcenter_section() -> bool {
    println!();
    println!("── 4. CIRCUMCENTER CERTIFICATES (chat-derived cluster, increment B) ──");
    println!("   Source: private ChatGPT conversation 'Product of Cubes', thread 2");
    println!("   (observer-cubes-cluster.md; model not stated). Every value below is");
    println!("   re-derived by exact rational arithmetic in-module — no floats, no");
    println!("   carried-over numbers. Vocabulary per the owner ruling: identity =");
    println!("   the fixed origin place; equilibrium = the configuration's balance");
    println!("   point (here its circumcenter); G/A/S are perspectives, not subjects.");

    // G1 — equilibrium CAN coincide with identity.
    // (3,4), (−5,0), (0,−5) all sit at squared distance 25 from the origin:
    // equidistant by construction, non-collinear (det = 120), so the unique
    // circumcenter is exactly the origin.
    let p1 = [Pt::i(3, 4), Pt::i(-5, 0), Pt::i(0, -5)];
    let origin = Pt {
        x: Rat::new(0, 1),
        y: Rat::new(0, 1),
    };
    let d1 = det2(p1[0], p1[1], p1[2]);
    let cc1 = circumcenter(p1[0], p1[1], p1[2]);
    let prem1: Vec<Rat> = p1.iter().map(|p| dist2(*p, origin)).collect();
    let g1 = !d1.is_zero() && cc1 == origin && prem1.iter().all(|d| *d == Rat::new(25, 1));
    println!();
    println!(
        "   G1  equilibrium CAN coincide with the identity place. P = {{(3,4), (−5,0), (0,−5)}}:"
    );
    println!(
        "       squared distances to origin {}, {}, {} — equidistant by construction;",
        fmt(&prem1[0]),
        fmt(&prem1[1]),
        fmt(&prem1[2])
    );
    println!(
        "       non-collinear (det = {} ≠ 0), so the circumcenter is unique and exact:",
        fmt(&d1)
    );
    println!(
        "       cc(P) = ({}, {}) — coincides with identity: {}",
        fmt(&cc1.x),
        fmt(&cc1.y),
        mark(g1)
    );

    // G2 — generically it does NOT. Right triangle (0,0),(4,0),(0,3):
    // cc = (2, 3/2), the hypotenuse midpoint (Thales), all three squared
    // radii 25/4 — and clearly not the origin.
    let p2 = [Pt::i(0, 0), Pt::i(4, 0), Pt::i(0, 3)];
    let cc2 = circumcenter(p2[0], p2[1], p2[2]);
    let mid_hyp = Pt {
        x: p2[1].x.add(p2[2].x).div(Rat::new(2, 1)),
        y: p2[1].y.add(p2[2].y).div(Rat::new(2, 1)),
    };
    let radii2 = [dist2(cc2, p2[0]), dist2(cc2, p2[1]), dist2(cc2, p2[2])];
    let g2 = cc2 == mid_hyp && cc2 != origin && radii2.iter().all(|r| *r == Rat::new(25, 4));
    println!();
    println!("   G2  generically it does NOT coincide. Right triangle {{(0,0), (4,0), (0,3)}}:");
    println!(
        "       cc = ({}, {}) ≠ origin — the hypotenuse midpoint (Thales); all three",
        fmt(&cc2.x),
        fmt(&cc2.y)
    );
    println!(
        "       squared radii {}, {}, {}: {}",
        fmt(&radii2[0]),
        fmt(&radii2[1]),
        fmt(&radii2[2]),
        mark(g2)
    );

    // G3 — four generic points share no circumcircle. The circle through
    // (0,0),(1,0),(0,1) has cc = (1/2, 1/2), r² = 1/2; the residual of
    // (2,3) against it is exactly 8 ≠ 0 — an integer, so the failure to be
    // concyclic carries no float ambiguity.
    let p3 = [Pt::i(0, 0), Pt::i(1, 0), Pt::i(0, 1)];
    let cc3 = circumcenter(p3[0], p3[1], p3[2]);
    let r2_3 = dist2(cc3, p3[0]);
    let residual = dist2(Pt::i(2, 3), cc3).sub(r2_3);
    let g3 =
        cc3 == Pt {
            x: Rat::new(1, 2),
            y: Rat::new(1, 2),
        } && r2_3 == Rat::new(1, 2)
            && residual == Rat::new(8, 1);
    println!();
    println!("   G3  four generic points share NO circumcircle. Circle through");
    println!(
        "       {{(0,0), (1,0), (0,1)}}: cc = ({}, {}), r² = {}; residual of (2,3):",
        fmt(&cc3.x),
        fmt(&cc3.y),
        fmt(&r2_3)
    );
    println!(
        "       d²(P₄, cc) − r² = {} ≠ 0 — exact integer residual: {}",
        fmt(&residual),
        mark(g3)
    );

    // G4 — homothety tracks the circumcenter: cc({kP}) = k·cc({P}). The
    // equilibrium place scales with the configuration while the identity
    // origin stays fixed — the chat's "expands and contracts" made precise.
    // Base triangle P = {(1,2), (5,3), (2,7)}, cc(P) = (97/38, 163/38).
    let base = [Pt::i(1, 2), Pt::i(5, 3), Pt::i(2, 7)];
    let cc_base = circumcenter(base[0], base[1], base[2]);
    let det_base = det2(base[0], base[1], base[2]);
    println!();
    println!("   G4  homothety tracks the circumcenter: cc({{kP}}) = k·cc({{P}}) — equilibrium");
    println!("       scales with the configuration, identity origin stays fixed.");
    println!(
        "       P = {{(1,2), (5,3), (2,7)}}, cc(P) = ({}, {}), det(P) = {}:",
        fmt(&cc_base.x),
        fmt(&cc_base.y),
        fmt(&det_base)
    );
    let ks = [Rat::new(2, 1), Rat::new(1, 3), Rat::new(-1, 1)];
    let mut g4 = true;
    for k in ks {
        let kp = [base[0].scaled(k), base[1].scaled(k), base[2].scaled(k)];
        let cc_k = circumcenter(kp[0], kp[1], kp[2]);
        let expect = Pt {
            x: cc_base.x.mul(k),
            y: cc_base.y.mul(k),
        };
        // det scales quadratically: det(kP) = k²·det(P).
        let det_k = det2(kp[0], kp[1], kp[2]);
        let det_ok = det_k == det_base.mul(k).mul(k);
        let ok = cc_k == expect && det_ok;
        if !ok {
            g4 = false;
        }
        println!(
            "         k = {:<5}: cc(kP) = ({}, {}) = k·cc(P) {}   [det: {} = k²·{}]",
            fmt(&k),
            fmt(&cc_k.x),
            fmt(&cc_k.y),
            mark(ok),
            fmt(&det_k),
            fmt(&det_base)
        );
    }

    println!();
    println!("   The chat's closing image — the circumcenter \"would expand and contract\" —");
    println!("   is exactly G4: the equilibrium place scales with the configuration");
    println!("   while the identity origin stays fixed. G1/G2 say coincidence is");
    println!("   possible but not generic; G3 says four points generically share no");
    println!("   circle at all. All four certificates are decidable exact rationals.");

    g1 && g2 && g3 && g4
}

fn mark(ok: bool) -> &'static str {
    if ok { "✓" } else { "✗" }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rat_normalization_and_arithmetic() {
        // Normalization: gcd reduction, sign placement, zero handling.
        assert_eq!(Rat::new(4, 6), Rat::new(2, 3));
        assert_eq!(Rat::new(2, -3), Rat::new(-2, 3));
        assert_eq!(Rat::new(0, 5), Rat::new(0, 1));
        assert_eq!(Rat::new(-6, 4).den, 2);
        // Field ops.
        let a = Rat::new(1, 2);
        let b = Rat::new(1, 3);
        assert_eq!(a.add(b), Rat::new(5, 6));
        assert_eq!(a.sub(b), Rat::new(1, 6));
        assert_eq!(a.mul(b), Rat::new(1, 6));
        assert_eq!(a.div(b), Rat::new(3, 2));
        assert_eq!(a.add(Rat::new(0, 1)), a);
        assert_eq!(a.mul(Rat::new(1, 1)), a);
    }

    #[test]
    #[should_panic(expected = "zero denominator")]
    fn rat_division_by_zero_panics() {
        let _ = Rat::new(1, 2).div(Rat::new(0, 1));
    }

    #[test]
    fn g1_circumcenter_coincides_with_identity_origin() {
        let p = [Pt::i(3, 4), Pt::i(-5, 0), Pt::i(0, -5)];
        let origin = Pt {
            x: Rat::new(0, 1),
            y: Rat::new(0, 1),
        };
        // Premise: all three at squared distance 25 from the origin.
        for pt in p.iter() {
            assert_eq!(dist2(*pt, origin), Rat::new(25, 1));
        }
        // Non-collinear, so the circumcenter is unique...
        assert_ne!(det2(p[0], p[1], p[2]), Rat::new(0, 1));
        // ...and it IS the origin, exactly.
        assert_eq!(circumcenter(p[0], p[1], p[2]), origin);
    }

    #[test]
    fn g2_right_triangle_circumcenter_is_hypotenuse_midpoint() {
        let a = Pt::i(0, 0);
        let b = Pt::i(4, 0);
        let c = Pt::i(0, 3);
        let cc = circumcenter(a, b, c);
        // Thales: the circumcenter of a right triangle is the hypotenuse
        // midpoint — (2, 3/2), exactly.
        assert_eq!(cc.x, Rat::new(2, 1));
        assert_eq!(cc.y, Rat::new(3, 2));
        // And it is not the identity origin.
        assert_ne!(
            cc,
            Pt {
                x: Rat::new(0, 1),
                y: Rat::new(0, 1)
            }
        );
        // All three squared radii equal 25/4.
        let r2 = Rat::new(25, 4);
        assert_eq!(dist2(cc, a), r2);
        assert_eq!(dist2(cc, b), r2);
        assert_eq!(dist2(cc, c), r2);
    }

    #[test]
    fn g3_four_generic_points_are_not_concyclic() {
        let p = [Pt::i(0, 0), Pt::i(1, 0), Pt::i(0, 1)];
        let cc = circumcenter(p[0], p[1], p[2]);
        assert_eq!(cc.x, Rat::new(1, 2));
        assert_eq!(cc.y, Rat::new(1, 2));
        let r2 = dist2(cc, p[0]);
        assert_eq!(r2, Rat::new(1, 2));
        // Residual of the fourth point against that circle: exactly 8.
        let residual = dist2(Pt::i(2, 3), cc).sub(r2);
        assert_eq!(residual, Rat::new(8, 1));
        assert_ne!(residual, Rat::new(0, 1));
    }

    #[test]
    fn g4_homothety_tracks_circumcenter() {
        let base = [Pt::i(1, 2), Pt::i(5, 3), Pt::i(2, 7)];
        let cc_base = circumcenter(base[0], base[1], base[2]);
        assert_eq!(cc_base.x, Rat::new(97, 38));
        assert_eq!(cc_base.y, Rat::new(163, 38));
        let det_base = det2(base[0], base[1], base[2]);
        assert_eq!(det_base, Rat::new(38, 1));
        for k in [Rat::new(2, 1), Rat::new(1, 3), Rat::new(-1, 1)] {
            let kp = [base[0].scaled(k), base[1].scaled(k), base[2].scaled(k)];
            // cc({kP}) = k·cc({P}), exactly.
            assert_eq!(
                circumcenter(kp[0], kp[1], kp[2]),
                Pt {
                    x: cc_base.x.mul(k),
                    y: cc_base.y.mul(k),
                },
                "homothety tracking fails at k = {}",
                fmt(&k)
            );
            // det scales quadratically: det({kP}) = k²·det({P}).
            assert_eq!(
                det2(kp[0], kp[1], kp[2]),
                det_base.mul(k).mul(k),
                "det scaling fails at k = {}",
                fmt(&k)
            );
        }
    }

    #[test]
    fn circumcenter_is_equidistant_on_all_small_triples() {
        // Defining-property sweep: every non-degenerate integer triple in
        // [−2,2]² has its computed circumcenter equidistant from all three
        // points — exact rationals, no exceptions.
        let mut checked = 0u64;
        for x1 in -2..=2i64 {
            for y1 in -2..=2i64 {
                for x2 in -2..=2i64 {
                    for y2 in -2..=2i64 {
                        for x3 in -2..=2i64 {
                            for y3 in -2..=2i64 {
                                let (a, b, c) = (Pt::i(x1, y1), Pt::i(x2, y2), Pt::i(x3, y3));
                                let d = det2(a, b, c);
                                if d.is_zero() {
                                    continue; // collinear or degenerate: skip
                                }
                                checked += 1;
                                let cc = circumcenter(a, b, c);
                                let r2 = dist2(cc, a);
                                assert_eq!(
                                    dist2(cc, b),
                                    r2,
                                    "({},{})-({},{})-({},{})",
                                    x1,
                                    y1,
                                    x2,
                                    y2,
                                    x3,
                                    y3
                                );
                                assert_eq!(
                                    dist2(cc, c),
                                    r2,
                                    "({},{})-({},{})-({},{})",
                                    x1,
                                    y1,
                                    x2,
                                    y2,
                                    x3,
                                    y3
                                );
                            }
                        }
                    }
                }
            }
        }
        assert!(
            checked > 10_000,
            "sweep too small to be meaningful: {}",
            checked
        );
    }
}
