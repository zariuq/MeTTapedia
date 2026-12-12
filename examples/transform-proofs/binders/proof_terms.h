/* The terms of the seven proofs, nameless, written once for the two reference-kernel treatments.
 * The including file defines V (a bound index), LAM, AP, EQT, ALL and K (a constant).
 *
 * A term with a loose index is open: index 0 is the innermost variable of the context it is read in. */
#ifndef BINDERS_PROOF_TERMS_H
#define BINDERS_PROOF_TERMS_H

static tr_term AP2(tr_term f, tr_term x, tr_term y) { return AP(AP(f, x), y); }

/* 1. Beta at a compound argument: (\x. f x x) (g a) = f (g a) (g a). */
static tr_term p1_redex(void) { return AP(LAM(AP2(K("f"), V(0), V(0))), AP(K("g"), K("a"))); }
static tr_term p1_stmt(void) { return EQT(p1_redex(), AP2(K("f"), AP(K("g"), K("a")), AP(K("g"), K("a")))); }
static tr_term p1_wrong(void) { return EQT(p1_redex(), AP2(K("f"), AP(K("g"), K("a")), K("a"))); }

/* 2. A substitution that would capture: in the context y, (\x. \y'. f x y') y = \y'. f y y'. */
static tr_term p2_redex(void) { return AP(LAM(LAM(AP2(K("f"), V(1), V(0)))), V(0)); }
static tr_term p2_open(void) { return EQT(p2_redex(), LAM(AP2(K("f"), V(1), V(0)))); }
static tr_term p2_stmt(void) { return EQT(LAM(p2_redex()), LAM(LAM(AP2(K("f"), V(1), V(0))))); }
static tr_term p2_captured(void) { return EQT(LAM(p2_redex()), LAM(LAM(AP2(K("f"), V(0), V(0))))); }

/* 3. Generalization and instantiation: from ax: all x. inv (inv x) = x, all y. inv (inv (inv y)) = inv y,
 *    and its instance at a. */
static tr_term inv(tr_term t) { return AP(K("inv"), t); }
static tr_term p3_ax(void) { return ALL(LAM(EQT(inv(inv(V(0))), V(0)))); }
static tr_term p3_arg(void) { return inv(V(0)); } /* in the context y */
static tr_term p3_open(void) { return EQT(inv(inv(inv(V(0)))), inv(V(0))); }
static tr_term p3_general(void) { return ALL(LAM(p3_open())); }
static tr_term p3_stmt(void) { return EQT(inv(inv(inv(K("a")))), inv(K("a"))); }
static tr_term p3_wrong(void) { return EQT(inv(inv(inv(K("a")))), inv(K("b"))); }

/* 4. Congruence under a binder: \x. (\y. g y) (f x) = \x. g (f x). */
static tr_term p4_redex(void) { return AP(LAM(AP(K("g"), V(0))), AP(K("f"), V(0))); }
static tr_term p4_stmt(void) { return EQT(LAM(p4_redex()), LAM(AP(K("g"), AP(K("f"), V(0))))); }
static tr_term p4_wrong(void) { return EQT(LAM(p4_redex()), LAM(AP(K("g"), V(0)))); }

/* 5. Eta: \x. h a x = h a.  Not eta: \x. h x x. */
static tr_term p5_term(void) { return LAM(AP2(K("h"), K("a"), V(0))); }
static tr_term p5_stmt(void) { return EQT(p5_term(), AP(K("h"), K("a"))); }
static tr_term p5_not_eta(void) { return LAM(AP2(K("h"), V(0), V(0))); }

/* 6. Rewriting under a binder by hyp: a = b, the motive mentioning the bound variable:
 *    (\x. f a (g x a)) = (\x. f a (g x b)), by the motive  z |-> (\x. f a (g x a)) = (\x. f a (g x z)). */
static tr_term p6_hyp(void) { return EQT(K("a"), K("b")); }
static tr_term p6_side(tr_term first, tr_term second) {
  return LAM(AP2(K("f"), first, AP2(K("g"), V(0), second)));
}
static tr_term p6_left(void) { return p6_side(K("a"), K("a")); }
static tr_term p6_stmt(void) { return EQT(p6_left(), p6_side(K("a"), K("b"))); }
static tr_term p6_motive(void) { return EQT(p6_left(), p6_side(K("a"), V(1))); }       /* body, z = index 0 */
static tr_term p6_other_occurrence(void) { return EQT(p6_left(), p6_side(V(1), K("a"))); }
static tr_term p6_false_motive(void) { return EQT(p6_side(K("a"), V(1)), p6_side(K("a"), K("b"))); }

/* 7. One lemma cited twice.  Lemma, in the context t, c (c innermost): (\x. t) c = t.
 *    Cited at t := a, c := b, and, in the context y, at t := g y, c := k y; the second generalized.
 *    The captured reading of the second, (\x. g x) (k y) = g y, is false. */
static tr_term p7_redex(void) { return AP(LAM(V(2)), V(0)); }
static tr_term p7_lemma(void) { return EQT(p7_redex(), V(1)); }
static tr_term p7_first(void) { return EQT(AP(LAM(K("a")), K("b")), K("a")); }
static tr_term p7_open(void) { return EQT(AP(LAM(AP(K("g"), V(1))), AP(K("k"), V(0))), AP(K("g"), V(0))); }
static tr_term p7_second(void) { return ALL(LAM(p7_open())); }
static tr_term p7_captured(void) {
  return ALL(LAM(EQT(AP(LAM(AP(K("g"), V(0))), AP(K("k"), V(0))), AP(K("g"), V(0)))));
}

/* 10. Transport along a family with a binder inside it, whose domain and body both mention the family's
 *     variable.  Given hh : x = y and u : (v : B x) -> C x v, the term transport hh u has the type
 *     (v : B y) -> C y v.  The family is  w |-> (v : B w) -> C w v.
 *     The including file also defines PI (a dependent function type: domain, body), OF and TR. */
static tr_term p10_at(tr_term e) { return PI(AP(K("B"), e), AP2(K("C"), e, V(0))); } /* e closed */
static tr_term p10_h(void) { return OF(K("hh"), EQT(K("x"), K("y"))); }
static tr_term p10_u(void) { return OF(K("u"), p10_at(K("x"))); }
static tr_term p10_stmt(void) { return OF(TR(K("hh"), K("u")), p10_at(K("y"))); }
static tr_term p10_family(void) { return PI(AP(K("B"), V(0)), AP2(K("C"), V(1), V(0))); }   /* body, w = index 0 */
/* looks well scoped, but the family's variable is caught by the inner binder: (v : B w) -> C v v */
static tr_term p10_misbound(void) { return PI(AP(K("B"), V(0)), AP2(K("C"), V(0), V(0))); }
/* a family that leaves one occurrence of x in place: (v : B w) -> C x v */
static tr_term p10_partial(void) { return PI(AP(K("B"), V(0)), AP2(K("C"), K("x"), V(0))); }
static tr_term p10_captured_claim(void) {
  return OF(TR(K("hh"), K("u")), PI(AP(K("B"), K("y")), AP2(K("C"), V(0), V(0))));
}

#endif
