/* Treatment (a): nameless terms as first-order data; shifting and substitution are shared operations defined by
 * clauses, and every clause application is a firing.
 *
 * Runs on the reference kernel through its binder layer (tcalc/reference/binders/bl.c), unchanged: variables
 * are var(n) over the numerals z, s(z), ...; ev(t, s, r) says that t under the substitution s is r, and only the
 * layer's clause rules make it. A rule of the object logic that substitutes reads the ev atom of its instance.
 * The C here chooses which clause to fire next (a strategy); no result is computed outside a firing.
 *
 * A term may be open: a loose index is a generic variable, and a statement holds for all of them.
 *
 *   make build/clauses && ./build/clauses      (all treatments and the source tools: ./run.sh)
 */
#include "ref_world.h"
#include "bl.h"

static bl *BL;
static uint32_t s_app, s_lam, s_eqt, s_all, s_pi, s_of, s_tr;

static tr_term V(unsigned i) { return bl_var(BL, i); }
static tr_term LAM(tr_term b) { return tr_app(C, s_lam, &b); }
static tr_term AP(tr_term f, tr_term x) { return tr_app(C, s_app, (tr_term[]){f, x}); }
static tr_term EQT(tr_term a, tr_term b) { return tr_app(C, s_eqt, (tr_term[]){a, b}); }
static tr_term ALL(tr_term p) { return tr_app(C, s_all, &p); }
static tr_term K(const char *n) { return tr_const(C, n); }
static tr_term PI(tr_term dom, tr_term body) { return tr_app(C, s_pi, (tr_term[]){dom, LAM(body)}); }
static tr_term OF(tr_term t, tr_term type) { return tr_app(C, s_of, (tr_term[]){t, type}); }
static tr_term TR(tr_term h, tr_term u) { return tr_app(C, s_tr, (tr_term[]){h, u}); }
#include "proof_terms.h"

static tr_term at(tr_term u) { return bl_cs(BL, u, bl_id(BL)); } /* the substitution u/ */

typedef struct {
  rule_t beta, eta, refl, abs, gen, spec, subst, cite;
} rules_t;

static rules_t rules(void) {
  rules_t r;
  /* beta: body local 0, argument local 1, result local 2 */
  r.beta = (rule_t){.what = "beta", .locals = 3, .read = {bl_ev_fact(BL, L(0), at(L(1)), L(2))}, .nread = 1,
                    .make = {THM(EQT(AP(LAM(L(0)), L(1)), L(2)))}, .nmake = 1};
  /* eta: local 0 is the function below the binder, local 1 the same function outside it */
  r.eta = (rule_t){.what = "eta", .locals = 2, .read = {bl_ev_fact(BL, L(0), bl_rho(BL, 1, NULL, 0), L(1))},
                   .nread = 1, .make = {THM(EQT(LAM(AP(L(0), V(0))), L(1)))}, .nmake = 1};
  r.refl = (rule_t){.what = "refl", .locals = 1, .tell = {L(0)}, .ntell = 1, .make = {THM(EQT(L(0), L(0)))},
                    .nmake = 1};
  r.abs = (rule_t){.what = "abs", .locals = 2, .read = {THM(EQT(L(0), L(1)))}, .nread = 1,
                   .make = {THM(EQT(LAM(L(0)), LAM(L(1))))}, .nmake = 1};
  r.gen = (rule_t){.what = "gen", .locals = 1, .read = {THM(L(0))}, .nread = 1, .make = {THM(ALL(LAM(L(0))))},
                   .nmake = 1};
  /* instance of a quantified statement: body local 0, term local 1, result local 2 */
  r.spec = (rule_t){.what = "spec", .locals = 3,
                    .read = {THM(ALL(LAM(L(0)))), bl_ev_fact(BL, L(0), at(L(1)), L(2))}, .nread = 2,
                    .make = {THM(L(2))}, .nmake = 1};
  /* rewriting along a motive: A 0, B 1, motive body 2, its instance at A 3, at B 4 */
  r.subst = (rule_t){.what = "subst", .locals = 5,
                     .read = {THM(EQT(L(0), L(1))), bl_ev_fact(BL, L(2), at(L(0)), L(3)), THM(L(3)),
                              bl_ev_fact(BL, L(2), at(L(1)), L(4))},
                     .nread = 4, .make = {THM(L(4))}, .nmake = 1};
  /* citing a statement at an instance of its generic variables: statement 0, substitution 1, instance 2 */
  r.cite = (rule_t){.what = "cite", .locals = 3, .read = {THM(L(0)), bl_ev_fact(BL, L(0), L(1), L(2))}, .nread = 2,
                    .make = {THM(L(2))}, .nmake = 1};
  return r;
}

static void signature(void) {
  world_open();
  static const uint8_t none[2] = {0, 0}, one[1] = {1};
  bl_con cons[] = {{"app", 2, none}, {"lam", 1, one},  {"eq", 2, none}, {"all", 1, none}, {"f", 0, NULL},
                   {"g", 0, NULL},   {"h", 0, NULL},   {"inv", 0, NULL}, {"a", 0, NULL},  {"b", 0, NULL},
                   {"k", 0, NULL},   {"pi", 2, none},  {"transport", 2, none}, {"B", 0, NULL}, {"C", 0, NULL},
                   {"x", 0, NULL},   {"y", 0, NULL},   {"hh", 0, NULL},  {"u", 0, NULL}};
  BL = bl_new(&E, cons, sizeof cons / sizeof *cons);
  s_app = bl_symbol(BL, 0), s_lam = bl_symbol(BL, 1), s_eqt = bl_symbol(BL, 2), s_all = bl_symbol(BL, 3);
  s_pi = bl_symbol(BL, 11), s_tr = bl_symbol(BL, 12);
  s_of = tr_symbol(C, "of", 2);
  (void)bl_nat(BL, 63); /* the layer's table of numerals, made before any measurement */
}

/* A finder, not trusted: the family of a type over the endpoint x, every occurrence of x abstracted. */
static tr_term over(tr_term t, tr_term x, unsigned depth) {
  uint32_t i;
  if (t == x) return V(depth);
  if (bl_var_index(BL, t, &i) || tr_term_kind(C, t) != TR_APP || tr_term_arity(C, t) == 0) return t;
  tr_term a[8];
  uint32_t n = tr_term_arity(C, t), f = tr_term_symbol(C, t);
  for (i = 0; i < n; i++) a[i] = over(tr_term_arg(C, t, i), x, depth + (f == s_lam ? 1u : 0u));
  return tr_app(C, f, a);
}
static void done(void) {
  bl_free(BL);
  world_close();
}

/* The ev atom of t under s, made by clause firings (0 when the clauses give t no value under s). */
static tr_occ ev(tr_term t, tr_term s) { return bl_ev(BL, t, s, NULL); }

static tr_occ beta(const rules_t *r, tr_term body, tr_term arg) {
  tr_occ e = ev(body, at(arg));
  return e ? fire(&r->beta, &e, NULL) : 0;
}
static tr_occ spec(const rules_t *r, tr_occ quantified, tr_term body, tr_term arg) {
  tr_occ e = ev(body, at(arg));
  return e ? fire(&r->spec, (tr_occ[]){quantified, e}, NULL) : 0;
}

/* nodes of a term as a tree, a variable counting one */
static unsigned size(tr_term t) {
  uint32_t i;
  if (bl_var_index(BL, t, &i)) return 1;
  unsigned n = 1;
  if (tr_term_kind(C, t) == TR_APP)
    for (i = 0; i < tr_term_arity(C, t); i++) n += size(tr_term_arg(C, t, i));
  return n;
}

int main(void) {
  const char *T = "clauses";
  rules_t r;
  mark_t m, e;
  tr_occ o, o1, o2;

  /* 1 */
  signature(), r = rules();
  tr_term body = AP2(K("f"), V(0), V(0)), arg = AP(K("g"), K("a"));
  m = mark();
  o = beta(&r, body, arg);
  e = mark();
  row(T, "1 beta, compound", claimed(o, THM(p1_stmt())), m, e, 1, size(p1_stmt()));
  control(T, "1: the claim f (g a) a", !claimed(o, THM(p1_wrong())));
  control(T, "1: beta reading a theorem in place of the instance", !fire(&r.beta, &o, NULL));
  done();

  /* 2 */
  signature(), r = rules();
  body = LAM(AP2(K("f"), V(1), V(0))), arg = V(0);
  m = mark();
  o = beta(&r, body, arg);
  o = o ? fire(&r.abs, &o, NULL) : 0;
  e = mark();
  row(T, "2 capture avoided", claimed(o, THM(p2_stmt())), m, e, 2, size(p2_stmt()));
  control(T, "2: the captured claim \\y. \\y'. f y' y'", !claimed(o, THM(p2_captured())));
  done();

  /* 3 */
  signature(), r = rules();
  tr_occ ax = given(THM(p3_ax())), plain = given(THM(p1_stmt()));
  tr_term axbody = EQT(inv(inv(V(0))), V(0));
  m = mark();
  o = spec(&r, ax, axbody, p3_arg());
  o1 = o ? fire(&r.gen, &o, NULL) : 0;
  o = o1 ? spec(&r, o1, p3_open(), K("a")) : 0;
  e = mark();
  row(T, "3 gen, inst", claimed(o1, THM(p3_general())) && claimed(o, THM(p3_stmt())), m, e, 3,
      size(p3_general()) + size(p3_stmt()));
  control(T, "3: the claim inv (inv (inv a)) = inv b", !claimed(o, THM(p3_wrong())));
  control(T, "3: instance of a statement that is not quantified", !spec(&r, plain, axbody, K("a")));
  done();

  /* 4 */
  signature(), r = rules();
  body = AP(K("g"), V(0)), arg = AP(K("f"), V(0));
  m = mark();
  o = beta(&r, body, arg);
  o = o ? fire(&r.abs, &o, NULL) : 0;
  e = mark();
  row(T, "4 under a binder", claimed(o, THM(p4_stmt())), m, e, 2, size(p4_stmt()));
  control(T, "4: the claim \\x. g x", !claimed(o, THM(p4_wrong())));
  done();

  /* 5 */
  signature(), r = rules();
  tr_term lower = bl_rho(BL, 1, NULL, 0);
  m = mark();
  o1 = ev(AP(K("h"), K("a")), lower);
  o = o1 ? fire(&r.eta, &o1, NULL) : 0;
  e = mark();
  row(T, "5 eta", claimed(o, THM(p5_stmt())), m, e, 1, size(p5_stmt()));
  control(T, "5: eta of \\x. h x x (h x has no value outside its binder)", !ev(AP(K("h"), V(0)), lower));
  done();

  /* 6 */
  signature(), r = rules();
  tr_occ hyp = given(THM(p6_hyp()));
  tr_term motive = p6_motive(), left = p6_left();
  m = mark();
  o1 = fire(&r.refl, NULL, &left);
  tr_occ ea = ev(motive, at(K("a"))), eb = ev(motive, at(K("b")));
  o = fire(&r.subst, (tr_occ[]){hyp, ea, o1, eb}, NULL);
  e = mark();
  row(T, "6 rewrite, motive", claimed(o, THM(p6_stmt())), m, e, 2, size(p6_stmt()) + 1 + size(motive));
  tr_term other = p6_other_occurrence(), false_motive = p6_false_motive();
  o2 = fire(&r.subst, (tr_occ[]){hyp, ev(other, at(K("a"))), o1, ev(other, at(K("b")))}, NULL);
  control(T, "6: the other occurrence's motive proves the claim", !claimed(o2, THM(p6_stmt())));
  control(T, "6: a motive whose instance at a is no theorem",
          !fire(&r.subst, (tr_occ[]){hyp, ev(false_motive, at(K("a"))), o1, ev(false_motive, at(K("b")))}, NULL));
  done();

  /* 7 */
  signature(), r = rules();
  m = mark();
  tr_occ lemma = beta(&r, V(2), V(0));
  tr_term stmt = lemma ? tr_term_arg(C, label_of(lemma), 0) : 0;
  tr_term first = bl_cs(BL, K("b"), bl_cs(BL, K("a"), bl_id(BL)));
  tr_term second = bl_cs(BL, AP(K("k"), V(0)), bl_cs(BL, AP(K("g"), V(0)), bl_sh(BL)));
  o1 = lemma ? fire(&r.cite, (tr_occ[]){lemma, ev(stmt, first)}, NULL) : 0;
  o2 = lemma ? fire(&r.cite, (tr_occ[]){lemma, ev(stmt, second)}, NULL) : 0;
  o2 = o2 ? fire(&r.gen, &o2, NULL) : 0;
  e = mark();
  row(T, "7 lemma cited twice", lemma && stmt == p7_lemma() && claimed(o1, THM(p7_first())) && claimed(o2, THM(p7_second())),
      m, e, 4, size(p7_lemma()) + size(p7_first()) + size(p7_second()));
  control(T, "7: the captured claim all y. (\\x. g x) (k y) = g y", !claimed(o2, THM(p7_captured())));
  rule_t taking = r.cite;
  taking.take[0] = taking.read[0], taking.read[0] = taking.read[1], taking.ntake = 1, taking.nread = 1;
  tr_occ e1 = ev(stmt, first);
  tr_occ once = fire(&taking, (tr_occ[]){lemma, e1}, NULL);
  control(T, "7: a second citation after one that consumed the lemma",
          once && !fire(&r.cite, (tr_occ[]){lemma, e1}, NULL));
  done();

  /* 8. Which behaviours are laws of a theory.  One proof: reflexivity at h a, claimed as (\x. h a x) = h a.
   *    The two sides are different terms; the claim holds only in a theory whose eta rule finds its law. */
  signature(), r = rules();
  tr_term ha = AP(K("h"), K("a"));
  o = fire(&r.refl, NULL, &ha);
  control(T, "8: refl of h a claimed as (\\x. h a x) = h a, no eta law", !claimed(o, THM(p5_stmt())));
  rule_t eta_law = r.eta;
  eta_law.read[1] = tr_const(C, "law-eta"), eta_law.nread = 2;
  lower = bl_rho(BL, 1, NULL, 0);
  o1 = ev(ha, lower);
  control(T, "8: the eta rule in a theory without the law", !fire(&eta_law, (tr_occ[]){o1, o}, NULL));
  tr_occ law = given(tr_const(C, "law-eta"));
  m = mark();
  o = fire(&eta_law, (tr_occ[]){o1, law}, NULL);
  e = mark();
  row(T, "8 eta, theory law", claimed(o, THM(p5_stmt())), m, e, 1, size(p5_stmt()));
  done();

  /* 9. Attacks: a binder that would be dropped while still used, and two generic variables exchanged at once. */
  signature(), r = rules();
  lower = bl_rho(BL, 1, NULL, 0);
  control(T, "9: eta of \\z. \\x. x x (would become \\z. z)", !ev(V(0), lower));
  o1 = ev(AP(K("h"), V(1)), lower);
  o = o1 ? fire(&r.eta, &o1, NULL) : 0;
  accepts(T, "9: eta of \\z. \\x. h z x is h z, below the binder z",
          claimed(o, THM(EQT(LAM(AP2(K("h"), V(1), V(0))), AP(K("h"), V(0))))));
  lemma = beta(&r, V(2), V(0));
  stmt = tr_term_arg(C, label_of(lemma), 0);
  tr_term exchanged = bl_cs(BL, V(1), bl_cs(BL, V(0), bl_id(BL))); /* in the context u, v: c := u, t := v */
  o = fire(&r.cite, (tr_occ[]){lemma, ev(stmt, exchanged)}, NULL);
  accepts(T, "9: t := v, c := u at once: (\\x. v) u = v",
          claimed(o, THM(EQT(AP(LAM(V(1)), V(1)), V(0)))));
  control(T, "9: the one-after-the-other reading (\\x. u) u = u", !claimed(o, THM(EQT(AP(LAM(V(2)), V(1)), V(1)))));
  done();

  /* 10. Transport along a family with a binder inside it.  The family's two instances are clause firings. */
  signature();
  /* H 0, U 1, X 2, Y 3, the family's body 4, U's type 5, the result type 6 */
  rule_t transport = {.what = "transport", .locals = 7,
                      .read = {OF(L(0), EQT(L(2), L(3))), OF(L(1), L(5)), bl_ev_fact(BL, L(4), at(L(2)), L(5)),
                               bl_ev_fact(BL, L(4), at(L(3)), L(6))},
                      .nread = 4, .make = {OF(TR(L(0), L(1)), L(6))}, .nmake = 1};
  tr_occ gh = given(p10_h()), gu = given(p10_u());
  tr_term family = over(p10_at(K("x")), K("x"), 0);
  m = mark();
  o = fire(&transport, (tr_occ[]){gh, gu, ev(family, at(K("x"))), ev(family, at(K("y")))}, NULL);
  e = mark();
  row(T, "10 transport, family", family == p10_family() && claimed(o, p10_stmt()), m, e, 1,
      size(p10_stmt()) + 1 + size(family));
  control(T, "10: the claim (v : B y) -> C v v", !claimed(o, p10_captured_claim()));
  tr_term misbound = p10_misbound(), in_part = p10_partial();
  control(T, "10: the family (v : B w) -> C v v, its variable caught",
          !fire(&transport, (tr_occ[]){gh, gu, ev(misbound, at(K("x"))), ev(misbound, at(K("y")))}, NULL));
  o1 = fire(&transport, (tr_occ[]){gh, gu, ev(in_part, at(K("x"))), ev(in_part, at(K("y")))}, NULL);
  control(T, "10: the family (v : B w) -> C x v proves the claim", !claimed(o1, p10_stmt()));
  done();

  /* ---- Lessons of the proof curriculum (Mettapedia/MettaKernel/Curriculum), each beside its source line ----
   *
   * Lean/16_binders_debruijn.lean defines shift and subst on nameless terms and checks five computations.
   * This treatment is that lesson: shift 1 is the substitution sh, subst 0 s is the substitution s . sh, and each
   * computation is the ev atom the clauses derive, one firing for each clause the lesson's functions unfold. */
  signature();
#define COMPUTES(t, s, r) claimed(o, bl_ev_fact(BL, t, s, r))
  tr_term sh = bl_sh(BL);
  /* theorem shift_keeps_bound_var_under_lam : shift 1 (lam (var 0)) = lam (var 0) */
  m = mark(), o = ev(LAM(V(0)), sh), e = mark();
  row(T, "L16 shift, bound var", COMPUTES(LAM(V(0)), sh, LAM(V(0))), m, e, 1, 8);
  /* theorem shift_moves_free_var_under_lam : shift 1 (lam (var 1)) = lam (var 2) */
  m = mark(), o = ev(LAM(V(1)), sh), e = mark();
  row(T, "L16 shift, free var", COMPUTES(LAM(V(1)), sh, LAM(V(2))), m, e, 1, 8);
  /* neg_binder_capture_claim.lean : shift 1 (lam (var 1)) = lam (var 1) */
  control(T, "L16: the claim shift 1 (lam (var 1)) = lam (var 1)", !COMPUTES(LAM(V(1)), sh, LAM(V(1))));
  /* theorem subst_hits_target : subst 0 (var 42) (var 0) = var 42 */
  tr_term s42 = bl_cs(BL, V(42), sh), s7 = bl_cs(BL, V(7), sh);
  m = mark(), o = ev(V(0), s42), e = mark();
  row(T, "L16 subst, target", COMPUTES(V(0), s42, V(42)), m, e, 1, 8);
  /* theorem subst_skips_bound_var_under_lam : subst 0 (var 42) (lam (var 0)) = lam (var 0) */
  m = mark(), o = ev(LAM(V(0)), s42), e = mark();
  row(T, "L16 subst, bound var", COMPUTES(LAM(V(0)), s42, LAM(V(0))), m, e, 1, 10);
  /* theorem subst_traverses_application :
       subst 0 (var 7) (app (var 0) (lam (var 1))) = app (var 7) (lam (var 8)) */
  tr_term t5 = AP(V(0), LAM(V(1)));
  m = mark(), o = ev(t5, s7), e = mark();
  row(T, "L16 subst, application", COMPUTES(t5, s7, AP(V(7), LAM(V(8)))), m, e, 1, 16);
  control(T, "L16: the substituted variable caught by the inner binder", !COMPUTES(t5, s7, AP(V(7), LAM(V(7)))));
  done();
  /* Lean/14_proof_irrelevance_eta.lean : example (f : Nat -> Nat) : f = (fun x => f x) := rfl
   * HOL/HOL06_lcf_kernelScript.sml : BETA_CONV "(\x. x) y";  Coq/ICL03 : conv_beta : (fun x => x) 7 = 7 */
  signature(), r = rules();
  lower = bl_rho(BL, 1, NULL, 0);
  m = mark();
  o1 = ev(V(1), lower);
  o = o1 ? fire(&r.eta, &o1, NULL) : 0;
  e = mark();
  row(T, "L14 eta of a variable", claimed(o, THM(EQT(LAM(AP(V(1), V(0))), V(0)))), m, e, 1, 5);
  m = mark(), o = beta(&r, V(0), V(0)), e = mark();
  row(T, "HOL06 beta (\\x. x) y", claimed(o, THM(EQT(AP(LAM(V(0)), V(0)), V(0)))), m, e, 1, 5);
  done();

  /* 11. A hole in the layer's rule data, found by an attack: the rule var(0)[u . s] = u has no condition on u,
   *     and only the C that chooses firings keeps it away from the marker of a variable that may not occur.
   *     Printed as an observation; binder-layer-forbidden-variable.patch adds the condition to the rule. */
  signature();
  rk_rule *layer[64];
  size_t nlayer = bl_rules(BL, layer, 64);
  tr_term marker[2] = {bl_bot(BL), bl_shk(BL, 0)};
  printf("%-7s   observe: the layer's rule %s fired at the forbidden marker   %s\n", T, layer[nlayer - 8]->what,
         rk_fire(&E, layer[nlayer - 8], NULL, marker, NULL, NULL) ? "admitted" : "refused");
  done();

  printf("%-7s all measured proofs: %.0f us\n", T, total_us);
  if (failures) printf("clauses: %d FAILURES\n", failures);
  return failures ? 1 : 0;
}
