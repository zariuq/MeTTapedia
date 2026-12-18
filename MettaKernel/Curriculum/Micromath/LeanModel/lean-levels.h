/* Universe levels of the Lean model (classification: untrusted source
 * adapter; see lean-levels.c). */
#ifndef LEAN_MODEL_LEVELS_H
#define LEAN_MODEL_LEVELS_H
#include "definitions/definition.h"
/* leanImax A B: the level imax, ite(B = 0, 0, A u B). */
Symbol require_lean_imax(DefinitionState *);
/* leanSortOf N: the sort of level N, by natural recursion from Prop. */
Symbol require_lean_sort_of(DefinitionState *);
/* leanChain N: every sort below level N lies in the next sort. */
Symbol require_lean_chain(DefinitionState *);
/* imax and the natural numbers: the whole level calculus. */
void require_lean_levels(DefinitionState *);
/* The levels, the sorts at a level and the chain. */
void require_lean_sorts(DefinitionState *);
/* Parameter i of n, as a chain of projections of X. */
Symbol lean_param(DefinitionState *,unsigned i,unsigned n);
#endif
