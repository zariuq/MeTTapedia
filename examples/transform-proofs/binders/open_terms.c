/* A finding about the reference kernel (tcalc/reference/tcalc_ref.c): terms with a loose index.
 *
 * Until 2026-12-05 the engine and its Lean specification were wrong in the same way (TCalcSpec.HigherOrder:
 * hoPruneRenameFuel lowered an open value when it solved for it, and hoDerefFuel and hoResolveEnv did not lift
 * it when they wrote it; in C, deref_rec and tr_resolve). OpenTerms.lean runs the same seven citations in the
 * specification. Both are repaired, and all seven lines are now as required in the engine and in the
 * specification. The next paragraph describes the engine as it was: 3 of the 7 lines were wrong.
 *
 * The kernel accepted a term whose index points outside every binder of the term (an open term). It placed the
 * value of an unknown below a binder as it stands, without lifting the value's loose indices past that binder.
 * For a value with no loose index this is exactly right. For an open value the binder captured the index, and
 * the kernel then published a false statement, or refused a true one, depending on which occurrence of the
 * unknown it met first.
 *
 * The lemma is K: (\x. T) C = T, where T may not mention x (T and C are unknowns of the stored statement).
 * Each line is one citation: the kernel reads the lemma, is told the instance, and makes it.
 *
 *   make build/open_terms && ./build/open_terms        exit 0 when every line is as required
 *
 * refuse-open-atoms.patch was my earlier change, which refused every open citation; the repair admits the true
 * ones instead and supersedes it.
 *
 * Built with -DCHECKED (make build/open_terms_checked) the kernel's matcher is not asked. The lemma is a rule of
 * the checked treatment; T and C are proposed by taking the claimed instance apart, and instance.h computes the
 * instance by the clause-defined lift. With a loose index read as a variable of an unwritten context, all seven
 * lines are then as required: the lift is what the kernel's own instantiation leaves out.
 */
#include "tcalc_ref.h"

#include <stdlib.h>
#include <string.h>

static tr_ctx *C;
static tr_state *S;
static uint32_t s_app, s_eq, s_thm, s_hole;

static tr_term K(const char *n) { return tr_const(C, n); }
static tr_term AP(tr_term f, tr_term x) { return tr_app(C, s_app, (tr_term[]){f, x}); }
static tr_term EQ(tr_term a, tr_term b) { return tr_app(C, s_eq, (tr_term[]){a, b}); }
static tr_term THM(tr_term p) { return tr_app(C, s_thm, &p); }
static tr_term L(uint32_t i) { return tr_local(C, i); }
static tr_term V(uint64_t i) { return tr_bvar(C, i); }
static tr_term LAM(tr_term b) { return tr_lam(C, b); }
static tr_term NOT_BELOW(tr_term f) { return tr_app(C, s_hole, &f); } /* an unknown that may not mention its binder */

static tr_occ stored(tr_term label, uint32_t unknowns) {
  tr_make m = {label, 0, unknowns};
  tr_occ made[1];
  tr_firing f = {.makes = &m, .nmakes = 1};
  tr_result r = {.made = made};
  if (tr_fire(S, &f, &r) != TR_ADMITTED) exit(3);
  return made[0];
}

#ifdef CHECKED
#include "instance.h"
static law_t lemma_law, turned_law;
static tr_occ turned_occ;
#endif

static int wrong;
/* Cites `lemma` at `instance`. `valid`: the instance is an instance of the lemma. A valid citation must be
 * admitted and must make the instance itself; an invalid one must be refused. */
static void cite(const char *what, tr_occ lemma, tr_term instance, bool valid) {
  tr_use rd = {L(0), lemma};
  tr_eq tell = {L(0), instance};
  tr_make m = {L(0), 0, 0};
  tr_occ made[1];
  tr_firing f = {.locals = 1, .reads = &rd, .nreads = 1, .tells = &tell, .ntells = 1, .makes = &m, .nmakes = 1};
  tr_result r = {.made = made};
#ifdef CHECKED
  /* an untrusted proposal: the claimed instance taken apart, T from the side that is not the application */
  bool is_turned = lemma == turned_occ;
  tr_term eq = tr_term_arg(C, instance, 0);
  tr_term application = tr_term_arg(C, eq, is_turned ? 1 : 0);
  tr_term proposed[2] = {tr_term_arg(C, eq, is_turned ? 0 : 1), tr_term_arg(C, application, 1)};
  (void)f, (void)r;
  made[0] = k_fire(is_turned ? &turned_law : &lemma_law, 0, NULL, NULL, proposed, &instance);
  bool admitted = made[0] != 0;
#else
  tr_verdict verdict = tr_fire(S, &f, &r);
  if (verdict != TR_ADMITTED && verdict != TR_REFUSED) {
    printf("%-52s no decision (verdict %d)\n", what, (int)verdict);
    wrong++;
    return;
  }
  bool admitted = verdict == TR_ADMITTED;
#endif
  tr_term label = TR_NONE;
  if (admitted) tr_present(S, made[0], &label);
  bool as_required = valid ? admitted && label == instance : !admitted;
  printf("%-52s %-9s", what, admitted ? "admitted" : "refused");
  if (admitted) {
    fputs(" made ", stdout);
    tr_print(stdout, C, label);
  }
  printf("%s\n", as_required ? "" : valid ? "   <-- WRONG: a true instance" : "   <-- WRONG: not an instance");
  wrong += !as_required;
}

int main(void) {
  C = tr_ctx_new();
  S = tr_state_new(C);
  s_app = tr_symbol(C, "app", 2);
  s_eq = tr_symbol(C, "eq", 2);
  s_thm = tr_symbol(C, "thm", 1);
  s_hole = tr_symbol(C, "@apply", 1);
  tr_term g = K("g"), a = K("a"), c = K("c");
  tr_occ lemma = stored(THM(EQ(AP(LAM(NOT_BELOW(L(0))), L(1)), L(0))), 2);
  tr_occ turned = stored(THM(EQ(L(0), AP(LAM(NOT_BELOW(L(0))), L(1)))), 2); /* the same, T met first */
#ifdef CHECKED
  /* the lemma as a rule: T standing alone below the binder is lifted past it by the check */
  lemma_law = (law_t){.what = "K", .unknowns = 2, .make = {THM(EQ(AP(LAM(L(0)), L(1)), L(0)))}, .nmake = 1};
  turned_law = (law_t){.what = "K", .unknowns = 2, .make = {THM(EQ(L(0), AP(LAM(L(0)), L(1))))}, .nmake = 1};
  turned_occ = turned;
  k_open_atoms = true;
#endif

  puts("closed instances");
  cite("(\\x. a) c = a", lemma, THM(EQ(AP(LAM(a), c), a)), true);
  cite("a = (\\x. a) c", turned, THM(EQ(a, AP(LAM(a), c))), true);
  cite("(\\x. g x) c = g c", lemma, THM(EQ(AP(LAM(AP(g, V(0))), c), AP(g, c))), false);
  puts("open instances: v is a loose index, a variable of the surrounding context");
  cite("(\\x. g v) c = g v", lemma, THM(EQ(AP(LAM(AP(g, V(1))), c), AP(g, V(0)))), true);
  cite("g v = (\\x. g v) c", turned, THM(EQ(AP(g, V(0)), AP(LAM(AP(g, V(1))), c))), true);
  cite("(\\x. g x) c = g v", lemma, THM(EQ(AP(LAM(AP(g, V(0))), c), AP(g, V(0)))), false);
  cite("g v = (\\x. g x) c", turned, THM(EQ(AP(g, V(0)), AP(LAM(AP(g, V(0))), c))), false);
#ifdef CHECKED
  printf("open_terms, checked: %d of 7 not as required\n", wrong);
#else
  printf("open_terms: %d of 7 not as required\n", wrong);
#endif
  tr_state_free(S);
  tr_ctx_free(C);
  return wrong ? 1 : 0;
}
