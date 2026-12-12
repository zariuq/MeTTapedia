/* Treatment (c): an object binder is the kernel's binder, and an unknown may stand for a term with a scope.
 *
 * Runs on the reference kernel (tcalc/reference/tcalc_ref.c): terms are nameless and hash-consed; an unknown
 * applied to distinct bound variables is solved by pattern unification; applying a solved unknown to arguments
 * is the kernel's one instantiation. Beta, the instance of a quantified statement, the application of a motive
 * and the instance of a cited lemma are each ONE firing whose result that instantiation computes.
 *
 * Every atom is locally closed. A statement about a generic variable is an atom under a kernel binder,
 * lam(thm(P)); a lemma general in t and c is lam(lam(thm(P))). A rule fires below a prefix of n binders in its
 * raised form: every unknown applied to the prefix variables (rules_at). The kernel has no such notion, so this
 * file builds the raised rule for each depth it needs, and the raised rules are trusted as written: the kernel
 * accepts a rule that leaves an unknown bare below a binder or raises it over the wrong variable, and such a
 * rule is unsound (control 11; refuse-open-atoms.patch refuses the first kind).
 *
 *   make build/scoped && ./build/scoped        (all treatments and the source tools: ./run.sh)
 *
 * The same file built with -DCHECKED is the checked treatment (make build/checked && ./build/checked): the
 * kernel's matcher and the raised rules of this file only PROPOSE a firing, on a copy of the state. The rules
 * that count are those of laws.h, written once in the empty context, and instance.h computes each instance from
 * the proposed values by the clause-defined lift and instantiation, and commits a ground firing only where the
 * proposal agrees. Every proof, control and attack below then runs through that check.
 */
#include "ref_world.h"

/* The rules of laws.h; each raised rule below names the one it is a copy of. 0: none. */
enum { LAW_NONE, LAW_BETA, LAW_ETA, LAW_ETA_BY_LAW, LAW_REFL, LAW_ABS, LAW_GEN, LAW_SPEC, LAW_SUBST, LAW_CITE2,
       LAW_CITE2_TAKING, LAW_WEAKEN, LAW_TERM_WEAKEN, LAW_TERM_INST, LAW_TRANSPORT, N_LAWS };

static uint32_t s_app, s_eqt, s_all, s_hole, s_pi, s_of, s_tr, s_term;

static tr_term V(unsigned i) { return tr_bvar(C, i); }
static tr_term LAM(tr_term b) { return tr_lam(C, b); }
static tr_term AP(tr_term f, tr_term x) { return tr_app(C, s_app, (tr_term[]){f, x}); }
static tr_term EQT(tr_term a, tr_term b) { return tr_app(C, s_eqt, (tr_term[]){a, b}); }
static tr_term ALL(tr_term p) { return tr_app(C, s_all, &p); }
static tr_term K(const char *n) { return tr_const(C, n); }
static tr_term PI(tr_term dom, tr_term body) { return tr_app(C, s_pi, (tr_term[]){dom, LAM(body)}); }
static tr_term OF(tr_term t, tr_term type) { return tr_app(C, s_of, (tr_term[]){t, type}); }
static tr_term TR(tr_term h, tr_term u) { return tr_app(C, s_tr, (tr_term[]){h, u}); }
static tr_term TERM(tr_term t) { return tr_app(C, s_term, &t); }
#include "proof_terms.h"

#ifdef CHECKED
#include "instance.h"
#include "laws.h"

static uint64_t proposals, disagreements;
static double check_us;
#ifdef COVERAGE /* measure.sh: count the kernel lines run outside the matcher's proposals */
void __gcov_dump(void);
void __gcov_reset(void);
#define UNTRUSTED_BEGIN() __gcov_dump()
#define UNTRUSTED_END() __gcov_reset()
#else
#define UNTRUSTED_BEGIN() ((void)0)
#define UNTRUSTED_END() ((void)0)
#endif
/* Fires r: the kernel's matcher proposes on a copy of the state; the check of instance.h decides. */
static tr_occ fire(const rule_t *r, const tr_occ *occs, const tr_term *vals) {
  tr_term values[16], proposed[2] = {TR_NONE, TR_NONE};
  tr_occ made[2] = {0, 0};
  if (r->law == LAW_NONE || r->locals > 16) {
    E.refused++;
    return 0;
  }
  UNTRUSTED_BEGIN();
  tr_state *copy = tr_state_clone(S);
  tr_occ p = kernel_fire(copy, r, occs, vals, values, made);
  for (int i = 0; p && i < r->nmake; i++) tr_present(copy, made[i], &proposed[i]);
  tr_state_free(copy);
  UNTRUSTED_END();
  if (!p) { /* the matcher has no proposal */
    if (getenv("BINDERS_TRACE")) fprintf(stderr, "  no proposal for %s below %d\n", r->what, r->prefix);
    E.refused++;
    return 0;
  }
  proposals++;
  struct timespec t0, t1;
  clock_gettime(CLOCK_MONOTONIC, &t0);
  tr_occ o = k_fire(&LAW[r->law], r->prefix, occs, vals, values, proposed);
  clock_gettime(CLOCK_MONOTONIC, &t1);
  check_us += (t1.tv_sec - t0.tv_sec) * 1e6 + (t1.tv_nsec - t0.tv_nsec) * 1e-3;
  if (o) E.fired++;
  else E.refused++, disagreements++;
  if (!o && getenv("BINDERS_TRACE")) fprintf(stderr, "  check refused %s below %d: %s\n", r->what, r->prefix, k_refusal);
  return o;
}
#endif

static tr_term under(int n, tr_term t) {
  while (n-- > 0) t = LAM(t);
  return t;
}
/* Unknown `local` in a rule raised over a prefix of n binders, written k binders below the prefix and applied to
 * the prefix variables and then to `extra`. With nothing to apply it is the bare unknown at k = 0, and below a
 * binder the unknown that may not mention that binder. */
static tr_term un(uint32_t local, int n, int k, int nextra, const tr_term *extra) {
  tr_term args[8];
  uint32_t m = 0;
  for (int j = n - 1; j >= 0; j--) args[m++] = V((unsigned)(k + j));
  for (int i = 0; i < nextra; i++) args[m++] = extra[i];
  if (m == 0) return k == 0 ? L(local) : tr_app(C, s_hole, (tr_term[]){L(local)});
  return tr_apply(C, L(local), args, m);
}

typedef struct {
  rule_t beta, eta, refl, abs, gen, spec, subst, cite2;
} rules_t;

/* The rules of the object logic, raised over a prefix of n binders.
 *
 * Every unknown written below a binder is applied to the variables it may use; none stands bare there. A bare
 * unknown below a binder takes whatever text it meets, loose indices included, and the kernel then moves that
 * text under other binders without lifting it: with the equations bare in `subst`, nine firings of these rules
 * proved a = c for two constants (found by an attack; control 11 replays it). A value the proof supplies for an
 * unknown that is applied must be an abstraction, which an equation of the rule requires (abstraction_of). */
static rules_t rules_at(int n) {
  rules_t r;
  tr_term b0 = V(0);
  /* beta: the proof supplies the redex; F and U are solved from it. F is local 0, U local 1. */
  tr_term u = un(1, n, 0, 0, NULL);
  tr_term redex = AP(LAM(un(0, n, 1, 1, &b0)), u);
  r.beta = (rule_t){.what = "beta", .locals = 2, .tell = {under(n, redex)}, .ntell = 1,
                    .make = {under(n, THM(EQT(redex, un(0, n, 0, 1, &u))))}, .nmake = 1, .law = LAW_BETA};
  /* eta: the proof supplies \x. G x; G may not mention x. */
  tr_term expansion = LAM(AP(un(0, n, 1, 0, NULL), b0));
  r.eta = (rule_t){.what = "eta", .locals = 1, .tell = {under(n, expansion)}, .ntell = 1,
                   .make = {under(n, THM(EQT(expansion, un(0, n, 0, 0, NULL))))}, .nmake = 1, .law = LAW_ETA};
  /* reflexivity of a supplied term */
  tr_term x = un(0, n, 0, 0, NULL);
  r.refl = (rule_t){.what = "refl", .locals = 1, .tell = {under(n, x)}, .ntell = 1,
                    .make = {under(n, THM(EQT(x, x)))}, .nmake = 1, .law = LAW_REFL};
  /* abstraction: the innermost prefix binder moves onto both sides */
  r.abs = (rule_t){.what = "abs", .locals = 2,
                   .read = {under(n + 1, THM(EQT(un(0, n + 1, 0, 0, NULL), un(1, n + 1, 0, 0, NULL))))}, .nread = 1,
                   .make = {under(n, THM(EQT(LAM(un(0, n, 1, 1, &b0)), LAM(un(1, n, 1, 1, &b0)))))}, .nmake = 1,
                   .law = LAW_ABS};
  /* generalization: the innermost prefix binder becomes the quantifier's */
  r.gen = (rule_t){.what = "gen", .locals = 1, .read = {under(n + 1, THM(un(0, n + 1, 0, 0, NULL)))}, .nread = 1,
                   .make = {under(n, THM(ALL(LAM(un(0, n, 1, 1, &b0)))))}, .nmake = 1, .law = LAW_GEN};
  /* instance of a quantified statement at a supplied term: P local 0, U local 1 */
  r.spec = (rule_t){.what = "spec", .locals = n > 0 ? 3 : 2, .read = {under(n, THM(ALL(LAM(un(0, n, 1, 1, &b0)))))},
                    .nread = 1, .tell = {L(1)}, .ntell = 1, .same = {{L(1), under(n, un(2, n, 0, 0, NULL))}},
                    .nsame = n > 0, .make = {under(n, THM(un(0, n, 0, 1, &u)))}, .nmake = 1, .law = LAW_SPEC};
  /* rewriting by an equation along a supplied motive: A local 0, B local 1, M local 2; the second premise,
   * local 3, is the motive at A (an equation of the rule: the motive is known only once the proof gives it) */
  tr_term a = un(0, n, 0, 0, NULL), b = un(1, n, 0, 0, NULL), at_a = un(3, n, 0, 0, NULL);
  r.subst = (rule_t){.what = "subst", .locals = 5, .read = {under(n, THM(EQT(a, b))), under(n, THM(at_a))},
                     .nread = 2, .tell = {L(2)}, .ntell = 1,
                     .same = {{L(2), under(n, LAM(un(4, n, 1, 1, &b0)))}, {under(n, at_a), under(n, un(2, n, 0, 1, &a))}},
                     .nsame = 2, .make = {under(n, THM(un(2, n, 0, 1, &b)))}, .nmake = 1, .law = LAW_SUBST};
  /* citing a lemma general in two variables at two supplied terms: P local 0, U1 local 1, U2 local 2 */
  tr_term gen2[2] = {V(1), V(0)}, at[2] = {un(1, n, 0, 0, NULL), un(2, n, 0, 0, NULL)};
  r.cite2 = (rule_t){.what = "cite", .locals = n > 0 ? 5 : 3, .read = {LAM(LAM(THM(tr_apply(C, L(0), gen2, 2))))}, .nread = 1,
                     .tell = {L(1), L(2)}, .ntell = 2,
                     .same = {{L(1), under(n, un(3, n, 0, 0, NULL))}, {L(2), under(n, un(4, n, 0, 0, NULL))}},
                     .nsame = n > 0 ? 2 : 0, .make = {under(n, THM(tr_apply(C, L(0), at, 2)))}, .nmake = 1,
                     .law = LAW_CITE2};
  r.beta.prefix = r.eta.prefix = r.refl.prefix = r.abs.prefix = r.gen.prefix = r.spec.prefix = r.subst.prefix =
      r.cite2.prefix = n;
  return r;
}

/* An atom of the empty prefix read below one binder (it is closed, so it reads the same there). */
static rule_t weaken(void) {
  return (rule_t){.what = "weaken", .locals = 1, .read = {THM(L(0))}, .nread = 1,
                  .make = {LAM(THM(un(0, 0, 1, 0, NULL)))}, .nmake = 1, .law = LAW_WEAKEN};
}

static unsigned size(tr_term t) {
  unsigned n = 1;
  tr_kind k = tr_term_kind(C, t);
  if (k == TR_APP || k == TR_LAM)
    for (uint32_t i = 0; i < tr_term_arity(C, t); i++) n += size(tr_term_arg(C, t, i));
  return n;
}

static void signature(void) {
  world_open();
  s_app = tr_symbol(C, "app", 2);
  s_eqt = tr_symbol(C, "eq", 2);
  s_all = tr_symbol(C, "all", 1);
  s_hole = tr_symbol(C, "@apply", 1);
  s_pi = tr_symbol(C, "pi", 2);
  s_of = tr_symbol(C, "of", 2);
  s_tr = tr_symbol(C, "transport", 2);
  s_term = tr_symbol(C, "term", 1);
#ifdef CHECKED
  laws();
#endif
}

/* A finder, not trusted: the family of a type over the endpoint x, every occurrence of x abstracted. The kernel
 * checks whatever is proposed, by instantiating it at both endpoints. */
static tr_term over(tr_term t, tr_term x, unsigned depth) {
  if (t == x) return V(depth);
  tr_kind k = tr_term_kind(C, t);
  if (k == TR_LAM) return LAM(over(tr_term_arg(C, t, 0), x, depth + 1));
  if (k != TR_APP || tr_term_arity(C, t) == 0) return t;
  tr_term a[8];
  uint32_t n = tr_term_arity(C, t);
  for (uint32_t i = 0; i < n; i++) a[i] = over(tr_term_arg(C, t, i), x, depth);
  return tr_app(C, tr_term_symbol(C, t), a);
}

int main(void) {
#ifdef CHECKED
  const char *T = "checked";
#else
  const char *T = "scoped";
#endif
  rules_t r0, r1, r2;
  mark_t m, e;
  tr_occ o, o1, o2;

  /* 1 */
  signature(), r0 = rules_at(0);
  tr_term redex = p1_redex(), not_redex = AP(K("f"), K("a"));
  m = mark();
  o = fire(&r0.beta, NULL, &redex);
  e = mark();
  row(T, "1 beta, compound", claimed(o, THM(p1_stmt())), m, e, 1, size(p1_stmt()));
  control(T, "1: the claim f (g a) a", !claimed(o, THM(p1_wrong())));
  control(T, "1: beta of f a, not a redex", !fire(&r0.beta, NULL, &not_redex));
  world_close();

  /* 2 */
  signature(), r0 = rules_at(0), r1 = rules_at(1);
  redex = LAM(p2_redex());
  m = mark();
  o = fire(&r1.beta, NULL, &redex);
  o = o ? fire(&r0.abs, &o, NULL) : 0;
  e = mark();
  row(T, "2 capture avoided", claimed(o, THM(p2_stmt())), m, e, 2, size(p2_stmt()));
  control(T, "2: the captured claim \\y. \\y'. f y' y'", !claimed(o, THM(p2_captured())));
  world_close();

  /* 3 */
  signature(), r0 = rules_at(0), r1 = rules_at(1);
  rule_t w = weaken();
  tr_term arg = LAM(p3_arg()), a = K("a");
  tr_occ ax = given(THM(p3_ax())), plain = given(THM(p1_stmt()));
  m = mark();
  o = fire(&w, &ax, NULL);
  o = o ? fire(&r1.spec, &o, &arg) : 0;
  o1 = o ? fire(&r0.gen, &o, NULL) : 0;
  o = o1 ? fire(&r0.spec, &o1, &a) : 0;
  e = mark();
  row(T, "3 gen, inst", claimed(o1, THM(p3_general())) && claimed(o, THM(p3_stmt())), m, e, 3,
      size(p3_general()) + size(p3_stmt()));
  control(T, "3: the claim inv (inv (inv a)) = inv b", !claimed(o, THM(p3_wrong())));
  control(T, "3: instance of a statement that is not quantified", !fire(&r0.spec, &plain, &a));
  world_close();

  /* 4 */
  signature(), r0 = rules_at(0), r1 = rules_at(1);
  redex = LAM(p4_redex());
  m = mark();
  o = fire(&r1.beta, NULL, &redex);
  o = o ? fire(&r0.abs, &o, NULL) : 0;
  e = mark();
  row(T, "4 under a binder", claimed(o, THM(p4_stmt())), m, e, 2, size(p4_stmt()));
  control(T, "4: the claim \\x. g x", !claimed(o, THM(p4_wrong())));
  world_close();

  /* 5 */
  signature(), r0 = rules_at(0);
  tr_term term = p5_term(), not_eta = p5_not_eta();
  m = mark();
  o = fire(&r0.eta, NULL, &term);
  e = mark();
  row(T, "5 eta", claimed(o, THM(p5_stmt())), m, e, 1, size(p5_stmt()));
  control(T, "5: eta of \\x. h x x (h x would leave its binder)", !fire(&r0.eta, NULL, &not_eta));
  world_close();

  /* 6 */
  signature(), r0 = rules_at(0);
  tr_term left = p6_left(), motive = LAM(p6_motive());
  tr_occ hyp = given(THM(p6_hyp()));
  m = mark();
  o1 = fire(&r0.refl, NULL, &left);
  o = o1 ? fire(&r0.subst, (tr_occ[]){hyp, o1}, &motive) : 0;
  e = mark();
  row(T, "6 rewrite, motive", claimed(o, THM(p6_stmt())), m, e, 2, size(p6_stmt()) + size(motive));
  tr_term other = LAM(p6_other_occurrence()), false_motive = LAM(p6_false_motive());
  o2 = fire(&r0.subst, (tr_occ[]){hyp, o1}, &other);
  control(T, "6: the other occurrence's motive proves the claim", !claimed(o2, THM(p6_stmt())));
  control(T, "6: a motive whose instance at a is no theorem", !fire(&r0.subst, (tr_occ[]){hyp, o1}, &false_motive));
  world_close();

  /* 7 */
  signature(), r0 = rules_at(0), r1 = rules_at(1), r2 = rules_at(2);
  redex = LAM(LAM(p7_redex()));
  tr_term first[2] = {K("a"), K("b")}, second[2] = {LAM(AP(K("g"), V(0))), LAM(AP(K("k"), V(0)))};
  m = mark();
  tr_occ lemma = fire(&r2.beta, NULL, &redex);
  o1 = lemma ? fire(&r0.cite2, &lemma, first) : 0;
  o2 = lemma ? fire(&r1.cite2, &lemma, second) : 0;
  o2 = o2 ? fire(&r0.gen, &o2, NULL) : 0;
  e = mark();
  row(T, "7 lemma cited twice",
      claimed(lemma, LAM(LAM(THM(p7_lemma())))) && claimed(o1, THM(p7_first())) && claimed(o2, THM(p7_second())), m,
      e, 4, size(p7_lemma()) + size(p7_first()) + size(p7_second()));
  control(T, "7: the captured claim all y. (\\x. g x) (k y) = g y", !claimed(o2, THM(p7_captured())));
  /* reading against consuming: a citation that takes the lemma leaves none for the next */
  rule_t taking = r0.cite2;
  taking.take[0] = taking.read[0], taking.ntake = 1, taking.nread = 0, taking.law = LAW_CITE2_TAKING;
  tr_occ once = fire(&taking, &lemma, first);
  control(T, "7: a second citation after one that consumed the lemma", once && !fire(&r0.cite2, &lemma, first));
  world_close();

  /* 8. Which behaviours are laws of a theory.  One proof: reflexivity at h a, claimed as (\x. h a x) = h a.
   *    Object application is a constructor of the theory: the two sides are different terms, and the claim
   *    holds only in a theory that has eta as a law (an atom its eta rule reads). */
  signature(), r0 = rules_at(0);
  tr_term ha = AP(K("h"), K("a"));
  term = p5_term();
  o = fire(&r0.refl, NULL, &ha);
  control(T, "8: refl of h a claimed as (\\x. h a x) = h a, no eta law", !claimed(o, THM(p5_stmt())));
  rule_t eta_law = r0.eta;
  eta_law.read[0] = tr_const(C, "law-eta"), eta_law.nread = 1, eta_law.law = LAW_ETA_BY_LAW;
  control(T, "8: the eta rule in a theory without the law", !fire(&eta_law, &o, &term));
  tr_occ law = given(tr_const(C, "law-eta"));
  m = mark();
  o = fire(&eta_law, &law, &term);
  e = mark();
  row(T, "8 eta, theory law", claimed(o, THM(p5_stmt())), m, e, 1, size(p5_stmt()));
  world_close();
  /*    Object application as the kernel's own application, with the kernel's eta switched on: the kernel
   *    identifies the two sides for every theory, and no theory can refuse. Beta likewise. Printed as
   *    observations: this placement is the one to avoid. */
  signature(), r0 = rules_at(0);
  tr_state_set_eta(S, true);
  tr_term ka = K("a"), kh = K("h"), spine[2] = {ka, V(0)};
  tr_term kha = tr_apply(C, kh, &ka, 1), expanded = LAM(tr_apply(C, kh, spine, 2));
  o = fire(&r0.refl, NULL, &kha);
  printf("%-7s   observe: kernel application + kernel eta: refl of h a claimed as (\\x. h a x) = h a   %s\n", T,
         claimed(o, THM(EQT(expanded, kha))) ? "accepted with no law" : "refused");
  tr_term kga = tr_apply(C, K("g"), &ka, 1), kf2[2] = {V(0), V(0)}, kfgg[2] = {kga, kga};
  tr_term kredex = tr_apply(C, LAM(tr_apply(C, K("f"), kf2, 2)), &kga, 1);
  o = fire(&r0.refl, NULL, &kredex);
  printf("%-7s   observe: kernel application: refl of (\\x. f x x) (g a) claimed as ... = f (g a) (g a)   %s\n", T,
         claimed(o, THM(EQT(kredex, tr_apply(C, K("f"), kfgg, 2)))) ? "accepted with no law" : "refused");
  world_close();

  /* 9. Attacks: a binder that would be dropped while still used, two dependencies exchanged at once, and a
   *    motive left for the kernel to invent. */
  signature(), r0 = rules_at(0), r1 = rules_at(1), r2 = rules_at(2);
  tr_term used = LAM(LAM(AP(V(0), V(0)))), partial = LAM(LAM(AP2(K("h"), V(1), V(0))));
  control(T, "9: eta of \\z. \\x. x x (would become \\z. z)", !fire(&r1.eta, NULL, &used));
  o = fire(&r1.eta, NULL, &partial);
  accepts(T, "9: eta of \\z. \\x. h z x is h z, below the binder z",
          claimed(o, LAM(THM(EQT(LAM(AP2(K("h"), V(1), V(0))), AP(K("h"), V(0)))))));
  redex = LAM(LAM(p7_redex()));
  lemma = fire(&r2.beta, NULL, &redex);
  tr_term exchanged[2] = {LAM(LAM(V(0))), LAM(LAM(V(1)))}; /* in the context u, v: t := v, c := u */
  o = fire(&r2.cite2, &lemma, exchanged);
  accepts(T, "9: t := v, c := u at once: (\\x. v) u = v",
          claimed(o, LAM(LAM(THM(EQT(AP(LAM(V(1)), V(1)), V(0)))))));
  control(T, "9: the one-after-the-other reading (\\x. u) u = u", !claimed(o, LAM(LAM(THM(EQT(AP(LAM(V(2)), V(1)), V(1)))))));
  hyp = given(THM(p6_hyp()));
  left = p6_left();
  o1 = fire(&r0.refl, NULL, &left);
  rule_t invent = r0.subst;
  invent.ntell = 0;
  control(T, "9: rewriting with the motive left to the kernel", !fire(&invent, (tr_occ[]){hyp, o1}, NULL));
  world_close();

  /* 10. Transport along a family with a binder inside it.  The proof is transport hh u; the family is found
   *     from u's type and the left endpoint, and the kernel instantiates it at both endpoints in one firing. */
  signature();
  /* H 0, U 1, X 2, Y 3, the family 4, U's type 5 */
  tr_term fx = tr_apply(C, L(4), (tr_term[]){L(2)}, 1), fy = tr_apply(C, L(4), (tr_term[]){L(3)}, 1);
  rule_t transport = {.what = "transport", .locals = 7, .read = {OF(L(0), EQT(L(2), L(3))), OF(L(1), L(5))},
                      .nread = 2, .tell = {L(4)}, .ntell = 1,
                      .same = {{L(4), LAM(tr_apply(C, L(6), (tr_term[]){V(0)}, 1))}, {L(5), fx}}, .nsame = 2,
                      .make = {OF(TR(L(0), L(1)), fy)}, .nmake = 1, .law = LAW_TRANSPORT};
  tr_occ gh = given(p10_h()), gu = given(p10_u());
  tr_term family = LAM(over(p10_at(K("x")), K("x"), 0));
  m = mark();
  o = fire(&transport, (tr_occ[]){gh, gu}, &family);
  e = mark();
  row(T, "10 transport, family", family == LAM(p10_family()) && claimed(o, p10_stmt()), m, e, 1,
      size(p10_stmt()) + size(family));
  control(T, "10: the claim (v : B y) -> C v v", !claimed(o, p10_captured_claim()));
  tr_term misbound = LAM(p10_misbound()), in_part = LAM(p10_partial());
  control(T, "10: the family (v : B w) -> C v v, its variable caught", !fire(&transport, (tr_occ[]){gh, gu}, &misbound));
  o1 = fire(&transport, (tr_occ[]){gh, gu}, &in_part);
  control(T, "10: the family (v : B w) -> C x v proves the claim", !claimed(o1, p10_stmt()));
  rule_t unaided = transport;
  unaided.ntell = 0;
  control(T, "10: the family left to the kernel (x is not a variable)", !fire(&unaided, (tr_occ[]){gh, gu}, NULL));
  world_close();

  /* ---- Lessons of the proof curriculum (Mettapedia/MettaKernel/Curriculum), each beside its source line ----
   *
   * Lean/16_binders_debruijn.lean defines shift and subst on nameless terms and checks five computations.
   * Here a term lives in a context, written as binders around the atom term(t), innermost variable last.
   * Shifting is reading the term below one more binder; substituting is instantiating the innermost binder.
   * Neither is a rule that walks the term: each is one firing, and the kernel's instantiation moves the indices. */
  signature();
  rule_t weaken0 = {.what = "weaken", .locals = 1, .read = {TERM(L(0))}, .nread = 1,
                    .make = {LAM(TERM(un(0, 0, 1, 0, NULL)))}, .nmake = 1, .law = LAW_TERM_WEAKEN};
  tr_term outer = V(0), outer1 = V(1), both[2] = {V(1), V(0)};
  rule_t weaken1 = {.what = "weaken", .locals = 1, .read = {LAM(TERM(tr_apply(C, L(0), &outer, 1)))}, .nread = 1,
                    .make = {LAM(LAM(TERM(tr_apply(C, L(0), &outer1, 1))))}, .nmake = 1, .law = LAW_TERM_WEAKEN,
                    .prefix = 1};
  /* instantiate the innermost of two context variables by a term over the other: T local 0, S local 1 */
  tr_term sd = tr_apply(C, L(1), &outer, 1), inst_args[2] = {V(0), sd};
  rule_t inst1 = {.what = "instantiate", .locals = 2, .read = {LAM(LAM(TERM(tr_apply(C, L(0), both, 2))))},
                  .nread = 1, .tell = {L(1)}, .ntell = 1, .make = {LAM(TERM(tr_apply(C, L(0), inst_args, 2)))},
                  .nmake = 1, .law = LAW_TERM_INST, .prefix = 1};
  tr_term d = LAM(V(0)); /* the other context variable, as a term over itself */
  /* theorem shift_keeps_bound_var_under_lam : shift 1 (lam (var 0)) = lam (var 0) */
  tr_occ t1 = given(TERM(LAM(V(0))));
  m = mark(), o = fire(&weaken0, &t1, NULL), e = mark();
  row(T, "L16 shift, bound var", claimed(o, LAM(TERM(LAM(V(0))))), m, e, 1, 8);
  /* theorem shift_moves_free_var_under_lam : shift 1 (lam (var 1)) = lam (var 2) */
  tr_occ t2 = given(LAM(TERM(LAM(V(1)))));
  m = mark(), o = fire(&weaken1, &t2, NULL), e = mark();
  row(T, "L16 shift, free var", claimed(o, LAM(LAM(TERM(LAM(V(2)))))), m, e, 1, 8);
  /* neg_binder_capture_claim.lean : shift 1 (lam (var 1)) = lam (var 1) */
  control(T, "L16: the claim shift 1 (lam (var 1)) = lam (var 1)", !claimed(o, LAM(LAM(TERM(LAM(V(1)))))));
  /* theorem subst_hits_target : subst 0 (var 42) (var 0) = var 42 */
  tr_occ t3 = given(LAM(LAM(TERM(V(0)))));
  m = mark(), o = fire(&inst1, &t3, &d), e = mark();
  row(T, "L16 subst, target", claimed(o, LAM(TERM(V(0)))), m, e, 1, 8);
  /* theorem subst_skips_bound_var_under_lam : subst 0 (var 42) (lam (var 0)) = lam (var 0) */
  tr_occ t4 = given(LAM(LAM(TERM(LAM(V(0))))));
  m = mark(), o = fire(&inst1, &t4, &d), e = mark();
  row(T, "L16 subst, bound var", claimed(o, LAM(TERM(LAM(V(0))))), m, e, 1, 10);
  /* theorem subst_traverses_application :
       subst 0 (var 7) (app (var 0) (lam (var 1))) = app (var 7) (lam (var 8)) */
  tr_occ t5 = given(LAM(LAM(TERM(AP(V(0), LAM(V(1)))))));
  m = mark(), o = fire(&inst1, &t5, &d), e = mark();
  row(T, "L16 subst, application", claimed(o, LAM(TERM(AP(V(0), LAM(V(1)))))), m, e, 1, 16);
  control(T, "L16: the substituted variable caught by the inner binder", !claimed(o, LAM(TERM(AP(V(0), LAM(V(0)))))));
  world_close();
  /* Lean/14_proof_irrelevance_eta.lean : example (f : Nat -> Nat) : f = (fun x => f x) := rfl
   * HOL/HOL06_lcf_kernelScript.sml : BETA_CONV "(\x. x) y";  Coq/ICL03 : conv_beta : (fun x => x) 7 = 7 */
  signature(), r1 = rules_at(1);
  term = LAM(LAM(AP(V(1), V(0))));
  m = mark(), o = fire(&r1.eta, NULL, &term), e = mark();
  row(T, "L14 eta of a variable", claimed(o, LAM(THM(EQT(LAM(AP(V(1), V(0))), V(0))))), m, e, 1, 5);
  redex = LAM(AP(LAM(V(0)), V(0)));
  m = mark(), o = fire(&r1.beta, NULL, &redex), e = mark();
  row(T, "HOL06 beta (\\x. x) y", claimed(o, LAM(THM(EQT(AP(LAM(V(0)), V(0)), V(0))))), m, e, 1, 5);
  world_close();

  /* 11. The attack that proved a = c when `subst` wrote its equation's sides bare below the prefix.
   *     Its third firing rewrites  \z. (\x. x) z = z  inside  \z. (\w. (\x. x) w) = (\w. w)  along the motive
   *     z, y |-> (\w. y) = (\w. w), whose instance at (\x. x) z is not the second premise. */
  signature(), r0 = rules_at(0), r1 = rules_at(1), r2 = rules_at(2);
  tr_term id_z = LAM(AP(LAM(V(0)), V(0))), id_w = LAM(LAM(AP(LAM(V(0)), V(0))));
  tr_occ h1 = fire(&r1.beta, NULL, &id_z);
  tr_occ h2 = fire(&r2.beta, NULL, &id_w);
  h2 = h2 ? fire(&r1.abs, &h2, NULL) : 0;
  tr_term wrong_motive = LAM(LAM(EQT(LAM(V(1)), LAM(V(0)))));
  accepts(T, "11: the two premises of the attack are theorems",
          claimed(h1, LAM(THM(EQT(AP(LAM(V(0)), V(0)), V(0))))) &&
              claimed(h2, LAM(THM(EQT(LAM(AP(LAM(V(0)), V(0))), LAM(V(0)))))));
  control(T, "11: rewriting along a motive whose instance is not the premise", !fire(&r1.subst, (tr_occ[]){h1, h2}, &wrong_motive));
  /* a rewrite that is valid there, and that puts the equation's left side, which mentions z, below a binder:
   * along  z, y |-> (\w. ((\x. x) z) w) = (\w. y w)  from reflexivity of  \w. ((\x. x) z) w */
  tr_term applied = LAM(LAM(AP2(LAM(V(0)), V(1), V(0))));
  o1 = fire(&r1.refl, NULL, &applied);
  tr_term lifting_motive = LAM(LAM(EQT(LAM(AP2(LAM(V(0)), V(2), V(0))), LAM(AP(V(1), V(0))))));
  o = o1 ? fire(&r1.subst, (tr_occ[]){h1, o1}, &lifting_motive) : 0;
  accepts(T, "11: rewriting that carries (\\x. x) z below the binder w",
          claimed(o, LAM(THM(EQT(LAM(AP2(LAM(V(0)), V(1), V(0))), LAM(AP(V(1), V(0))))))));
  /* a supplied value that is not an abstraction would leave a kernel application in an atom */
  tr_occ q = given(THM(ALL(LAM(EQT(V(0), V(0))))));
  rule_t w1 = weaken();
  o = fire(&w1, &q, NULL);
  tr_term bare_a = K("a"), bare_p = K("P");
  control(T, "11: instance below a binder at a value that is no abstraction", !fire(&r1.spec, &o, &bare_a));
  hyp = given(THM(p6_hyp()));
  o1 = fire(&r0.refl, NULL, &bare_a);
  control(T, "11: rewriting along a motive that is no abstraction", !fire(&r0.subst, (tr_occ[]){hyp, o1}, &bare_p));
  world_close();

  /* 12. Five matchers that are wrong, each a failure found on this file's earlier rules or on the kernel.
   *     Each is a raised rule that differs from its rule of laws.h, or a value outside the rule's meaning.
   *     Built plainly, the kernel fires them (observations). Built checked, each is only a proposal, and the
   *     check must refuse it. */
  signature(), r0 = rules_at(0), r1 = rules_at(1), r2 = rules_at(2);
#ifdef CHECKED
#define WRONG_MATCHER(what, occ) control(T, what, !(occ))
#else
#define WRONG_MATCHER(what, occ) printf("%-7s   observe: %-58s %s\n", T, what, (occ) ? "admitted" : "refused")
#endif
  /* (i) unknowns bare below the prefix in the rewriting rule: the third firing of the proof of a = c */
  tr_term left_side = L(0), right_side = L(1);
  rule_t bare_subst = {.what = "subst, bare", .locals = 4,
                       .read = {LAM(THM(EQT(left_side, right_side))), LAM(THM(L(3)))}, .nread = 2, .tell = {L(2)},
                       .ntell = 1, .same = {{LAM(L(3)), LAM(un(2, 1, 0, 1, &left_side))}}, .nsame = 1,
                       .make = {LAM(THM(un(2, 1, 0, 1, &right_side)))}, .nmake = 1, .law = LAW_SUBST, .prefix = 1};
  id_z = LAM(AP(LAM(V(0)), V(0))), id_w = LAM(LAM(AP(LAM(V(0)), V(0))));
  h1 = fire(&r1.beta, NULL, &id_z);
  h2 = fire(&r2.beta, NULL, &id_w);
  h2 = h2 ? fire(&r1.abs, &h2, NULL) : 0;
  wrong_motive = LAM(LAM(EQT(LAM(V(1)), LAM(V(0)))));
  WRONG_MATCHER("12: rewriting rule with bare unknowns: \\z. (\\w. z) = (\\w. w)", fire(&bare_subst, (tr_occ[]){h1, h2}, &wrong_motive));
  /* (ii) a statement read below one more binder, its unknown bare: the new binder catches the old variable */
  tr_occ zc = given(LAM(THM(EQT(V(0), K("c")))));
  rule_t bare_weaken = {.what = "weaken, bare", .locals = 1, .read = {LAM(THM(L(0)))}, .nread = 1,
                        .make = {LAM(LAM(THM(L(0))))}, .nmake = 1, .law = LAW_WEAKEN, .prefix = 1};
  WRONG_MATCHER("12: weakening with a bare unknown: \\z. \\w. w = c from \\z. z = c", fire(&bare_weaken, &zc, NULL));
  tr_term outer_z = V(0), outer_z1 = V(1);
  rule_t raised_weaken = {.what = "weaken", .locals = 1, .read = {LAM(THM(tr_apply(C, L(0), &outer_z, 1)))},
                          .nread = 1, .make = {LAM(LAM(THM(tr_apply(C, L(0), &outer_z1, 1))))}, .nmake = 1,
                          .law = LAW_WEAKEN, .prefix = 1};
  o = fire(&raised_weaken, &zc, NULL);
  accepts(T, "12: weakening \\z. z = c to \\z. \\w. z = c", claimed(o, LAM(LAM(THM(EQT(V(1), K("c")))))));
  /* (iii) a supplied value that is no abstraction, where the rule applies it */
  q = given(THM(ALL(LAM(EQT(V(0), V(0))))));
  w1 = weaken();
  o = fire(&w1, &q, NULL);
  rule_t loose_spec = r1.spec;
  loose_spec.nsame = 0, loose_spec.locals = 2;
  tr_term constant = K("a");
  WRONG_MATCHER("12: instance below a binder at a value that is no abstraction", o ? fire(&loose_spec, &o, &constant) : 0);
  tr_term lemma_redex = LAM(LAM(p7_redex()));
  lemma = fire(&r2.beta, NULL, &lemma_redex);
  rule_t loose_cite = r2.cite2;
  loose_cite.nsame = 0, loose_cite.locals = 3;
  tr_term constants[2] = {K("a"), K("b")};
  WRONG_MATCHER("12: citing below two binders at values that are no abstractions", lemma ? fire(&loose_cite, &lemma, constants) : 0);
  /* (iv) eta raised over the wrong variable: the function applied to the eta binder instead of the prefix's */
  tr_term wrong_k = tr_apply(C, L(0), (tr_term[]){V(0)}, 1);
  rule_t wrong_eta = {.what = "eta, raised wrongly", .locals = 1, .tell = {LAM(LAM(AP(wrong_k, V(0))))}, .ntell = 1,
                      .make = {LAM(THM(EQT(LAM(AP(wrong_k, V(0))), wrong_k)))}, .nmake = 1, .law = LAW_ETA,
                      .prefix = 1};
  tr_term self_application = LAM(LAM(AP(V(0), V(0))));
  WRONG_MATCHER("12: eta raised over the wrong variable: \\z. (\\x. x x) = z", fire(&wrong_eta, NULL, &self_application));
  /* (v) an open value: the instance of a quantified statement at a loose index */
  tr_term loose = V(0);
  WRONG_MATCHER("12: instance at a term with a loose index", fire(&r0.spec, &q, &loose));
  world_close();

#ifdef CHECKED
  /* 13. Proposals forged outright, given to the check with no matcher behind them. */
  signature();
  tr_term bredex = p1_redex(), fbody = LAM(AP2(K("f"), V(0), V(0))), garg = AP(K("g"), K("a"));
  tr_term right[2] = {fbody, garg}, wrong_body[2] = {LAM(AP2(K("f"), V(0), K("a"))), garg};
  tr_term forged_atom = THM(p1_wrong()), true_atom = THM(p1_stmt()), raised_redex = LAM(bredex);
  control(T, "13: beta with a forged value for the body", !k_fire(&LAW[LAW_BETA], 0, NULL, &bredex, wrong_body, NULL));
  control(T, "13: beta with the right values and a forged atom", !k_fire(&LAW[LAW_BETA], 0, NULL, &bredex, right, &forged_atom));
  control(T, "13: beta with values of the empty context, fired below one binder",
          !k_fire(&LAW[LAW_BETA], 1, NULL, &raised_redex, right, NULL));
  tr_term loose_function = V(0), expansion_of_it = LAM(AP(V(1), V(0)));
  control(T, "13: eta at a function that is a loose index", !k_fire(&LAW[LAW_ETA], 0, NULL, &expansion_of_it, &loose_function, NULL));
  accepts(T, "13: beta with the right values and the right atom", k_fire(&LAW[LAW_BETA], 0, NULL, &bredex, right, &true_atom) != 0);
  /* a value the instance does not show, because the binder it goes under is not used (found by an attack) */
  tr_occ vacuous = given(THM(ALL(LAM(EQT(K("a"), K("a"))))));
  tr_term far = V(99), unknown = L(0), vacuous_body = LAM(EQT(K("a"), K("a")));
  tr_term at_far[2] = {vacuous_body, far}, at_unknown[2] = {vacuous_body, unknown};
  control(T, "13: instance of an unused quantifier at a loose index", !k_fire(&LAW[LAW_SPEC], 0, &vacuous, &far, at_far, NULL));
  control(T, "13: instance of an unused quantifier at an unknown", !k_fire(&LAW[LAW_SPEC], 0, &vacuous, &unknown, at_unknown, NULL));
  control(T, "13: a rule fired below a negative number of binders", !k_fire(&LAW[LAW_REFL], -1, NULL, &garg, &garg, NULL));
  world_close();
#endif

  printf("%-7s all measured proofs: %.0f us", T, total_us);
#ifdef CHECKED
  printf("; of it %.0f us in the check; %llu proposals, %llu refused by the check", check_us,
         (unsigned long long)proposals, (unsigned long long)disagreements);
#endif
  putchar('\n');
  if (failures) printf("%s: %d FAILURES\n", T, failures);
  return failures ? 1 : 0;
}
