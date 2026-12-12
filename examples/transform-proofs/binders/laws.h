/* The rules of the object logic for the checked treatment, each written once, in the empty context.
 * This is trusted rule data: instance.h computes instances of exactly these patterns.
 *
 * An unknown applied to terms, F[t], is written as the kernel's application of the unknown (syntax only: nothing
 * here is ever unified or reduced by the kernel). An unknown standing alone below a binder is lifted past that
 * binder by the check, so it cannot mention the binder's variable. The leading binders of an atom's pattern are
 * variables the atom has beyond the rule's context.
 *
 * The including file defines the object signature (V, LAM, AP, EQT, ALL, THM, TERM, PI, OF, TR, K).
 */
#ifndef BINDERS_LAWS_H
#define BINDERS_LAWS_H

static law_t LAW[N_LAWS];

static tr_term at1(uint32_t unknown, tr_term a) { return tr_apply(C, L(unknown), &a, 1); }

static void laws(void) {
  tr_term x = V(0);
  /* beta: (\x. F[x]) U = F[U].  F 0, U 1 */
  tr_term redex = AP(LAM(at1(0, x)), L(1));
  LAW[LAW_BETA] = (law_t){.what = "beta", .unknowns = 2, .tell = {redex}, .ntell = 1,
                          .make = {THM(EQT(redex, at1(0, L(1))))}, .nmake = 1};
  /* eta: (\x. G x) = G.  G 0 */
  tr_term expansion = LAM(AP(L(0), x));
  LAW[LAW_ETA] = (law_t){.what = "eta", .unknowns = 1, .tell = {expansion}, .ntell = 1,
                         .make = {THM(EQT(expansion, L(0)))}, .nmake = 1};
  /* eta in a theory that has it as a law: the same, reading the law's atom */
  LAW[LAW_ETA_BY_LAW] = LAW[LAW_ETA];
  LAW[LAW_ETA_BY_LAW].read[0] = K("law-eta"), LAW[LAW_ETA_BY_LAW].nread = 1, LAW[LAW_ETA_BY_LAW].closed_uses = 1;
  /* reflexivity.  X 0 */
  LAW[LAW_REFL] = (law_t){.what = "refl", .unknowns = 1, .tell = {L(0)}, .ntell = 1,
                          .make = {THM(EQT(L(0), L(0)))}, .nmake = 1};
  /* abstraction: from S[x] = T[x] for the innermost variable x, (\x. S[x]) = (\x. T[x]).  S 0, T 1 */
  LAW[LAW_ABS] = (law_t){.what = "abs", .unknowns = 2, .read = {LAM(THM(EQT(at1(0, x), at1(1, x))))}, .nread = 1,
                         .make = {THM(EQT(LAM(at1(0, x)), LAM(at1(1, x))))}, .nmake = 1};
  /* generalization.  P 0 */
  LAW[LAW_GEN] = (law_t){.what = "gen", .unknowns = 1, .read = {LAM(THM(at1(0, x)))}, .nread = 1,
                         .make = {THM(ALL(LAM(at1(0, x))))}, .nmake = 1};
  /* instance of a quantified statement at a supplied term.  P 0, U 1 */
  LAW[LAW_SPEC] = (law_t){.what = "spec", .unknowns = 2, .read = {THM(ALL(LAM(at1(0, x))))}, .nread = 1,
                          .tell = {L(1)}, .ntell = 1, .make = {THM(at1(0, L(1)))}, .nmake = 1};
  /* rewriting by A = B along a supplied motive.  A 0, B 1, M 2 */
  LAW[LAW_SUBST] = (law_t){.what = "subst", .unknowns = 3, .read = {THM(EQT(L(0), L(1))), THM(at1(2, L(0)))},
                           .nread = 2, .tell = {LAM(at1(2, x))}, .ntell = 1, .make = {THM(at1(2, L(1)))},
                           .nmake = 1};
  /* citing a lemma of the empty context, general in two variables, at two supplied terms.  P 0, U1 1, U2 2 */
  tr_term general[2] = {V(1), V(0)}, at[2] = {L(1), L(2)};
  LAW[LAW_CITE2] = (law_t){.what = "cite", .unknowns = 3, .read = {LAM(LAM(THM(tr_apply(C, L(0), general, 2))))},
                           .nread = 1, .tell = {L(1), L(2)}, .ntell = 2,
                           .make = {THM(tr_apply(C, L(0), at, 2))}, .nmake = 1, .closed_uses = 1,
                           .closed_unknowns = 1};
  LAW[LAW_CITE2_TAKING] = LAW[LAW_CITE2];
  LAW[LAW_CITE2_TAKING].take[0] = LAW[LAW_CITE2].read[0];
  LAW[LAW_CITE2_TAKING].ntake = 1, LAW[LAW_CITE2_TAKING].nread = 0;
  /* a statement read with one more variable in its context.  P 0 */
  LAW[LAW_WEAKEN] = (law_t){.what = "weaken", .unknowns = 1, .read = {THM(L(0))}, .nread = 1,
                            .make = {LAM(THM(L(0)))}, .nmake = 1};
  /* the same for a term in a context, and the instance of the innermost variable of a term's context */
  LAW[LAW_TERM_WEAKEN] = (law_t){.what = "term below one more binder", .unknowns = 1, .read = {TERM(L(0))},
                                 .nread = 1, .make = {LAM(TERM(L(0)))}, .nmake = 1};
  LAW[LAW_TERM_INST] = (law_t){.what = "term at an instance", .unknowns = 2, .read = {LAM(TERM(at1(0, x)))},
                               .nread = 1, .tell = {L(1)}, .ntell = 1, .make = {TERM(at1(0, L(1)))}, .nmake = 1};
  /* transport along a supplied family.  H 0, U 1, X 2, Y 3, F 4 */
  LAW[LAW_TRANSPORT] = (law_t){.what = "transport", .unknowns = 5,
                               .read = {OF(L(0), EQT(L(2), L(3))), OF(L(1), at1(4, L(2)))}, .nread = 2,
                               .tell = {LAM(at1(4, x))}, .ntell = 1, .make = {OF(TR(L(0), L(1)), at1(4, L(3)))},
                               .nmake = 1};
}

#endif
