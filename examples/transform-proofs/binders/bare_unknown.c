/* Is an unknown that stands bare below a binder sound in the reference kernel (tcalc/reference/tcalc_ref.c)?
 *
 * Until 2026-12-05 it was not, and the fault was in two places that agreed with each other: the engine and
 * its Lean specification (TCalcSpec.HigherOrder, hoUnifyDepthFuel) both bound a plain unknown below a binder
 * to the text they found there. Both are repaired: a plain unknown below a binder now stands for a term from
 * outside the binder, and copying text is asked for with (@text $v). This program is the evidence for the old
 * fault and now passes: the firing below is refused. The paragraphs that follow describe the engine as it was.
 *
 * The kernel's own test "M2 Core-conservative: bare body variable (lam $0) = (lam ^0) admits natively" expected
 * the equation to be admitted, with $0 := ^0: the binder read as a constructor of data, and the unknown as the
 * text below it. The same kernel read the binder as a binder elsewhere: its application of an abstraction
 * substitutes, and an unknown written @apply($0) below a binder may not mention the binder's variable.
 *
 * One firing shows the two readings do not fit together. The rule
 *
 *     for every term T:   thm(all y. (\x. T) c = T)
 *
 * is sound when T is a term (T mentions neither x nor y, and (\x. T) c = T is beta). Add the test's equation
 * (lam T) = (lam ^0) as a premise: no term T satisfies it, so the rule with the premise proves nothing. The
 * old kernel admitted the firing with T := ^0 and published  all y. (\x. x) c = y,  which is closed and
 * false: its instance at d, with one beta, is c = d.
 *
 *   make build/bare_unknown && ./build/bare_unknown     exit 0 when the kernel refuses the firing
 *
 * So the expected value of that test had to be REFUSED, as it was for the neighbouring test that writes the same
 * unknown as @apply($0); the repair turned that test. refuse-open-atoms.patch was my earlier, narrower change
 * for the same fault and is superseded by the repair.
 */
#include "tcalc_ref.h"

#include <stdlib.h>

int main(void) {
  tr_ctx *C = tr_ctx_new();
  tr_state *S = tr_state_new(C);
  uint32_t s_app = tr_symbol(C, "app", 2), s_eq = tr_symbol(C, "eq", 2), s_all = tr_symbol(C, "all", 1),
           s_thm = tr_symbol(C, "thm", 1), s_hole = tr_symbol(C, "@apply", 1);
  tr_term T = tr_local(C, 0), x = tr_bvar(C, 0), c = tr_const(C, "c");
  int unsound = 0;
  for (int scoped = 0; scoped < 2; scoped++) {
    tr_term t = scoped ? tr_app(C, s_hole, &T) : T; /* the unknown below a binder: bare, or scoped */
    tr_term redex = tr_app(C, s_app, (tr_term[]){tr_lam(C, t), c});
    tr_term statement = tr_app(C, s_all, (tr_term[]){tr_lam(C, tr_app(C, s_eq, (tr_term[]){redex, t}))});
    tr_eq premise = {tr_lam(C, t), tr_lam(C, x)};
    tr_make make = {tr_app(C, s_thm, &statement), 0, 0};
    tr_occ made[1];
    tr_firing f = {.locals = 1, .tells = &premise, .ntells = 1, .makes = &make, .nmakes = 1};
    tr_result r = {.made = made};
    tr_verdict verdict = tr_fire(S, &f, &r);
    if (verdict != TR_ADMITTED && verdict != TR_REFUSED) {
      printf("T written %s: no decision (verdict %d)\n", scoped ? "@apply(T)" : "bare", (int)verdict);
      unsound++;
      continue;
    }
    bool admitted = verdict == TR_ADMITTED;
    printf("%-34s %s", scoped ? "T written @apply(T):" : "T written bare:", admitted ? "admitted, made " : "refused");
    if (admitted) {
      tr_term label;
      tr_present(S, made[0], &label);
      tr_print(stdout, C, label);
      fputs("   <-- false: all y. (\\x. x) c = y", stdout);
      unsound++;
    }
    putchar('\n');
  }
  tr_state_free(S);
  tr_ctx_free(C);
  return unsound ? 1 : 0;
}
