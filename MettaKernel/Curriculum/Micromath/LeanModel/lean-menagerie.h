/* The menagerie of inductive types in the Lean model (classification:
 * untrusted source adapter; see lean-menagerie.c). */
#ifndef LEAN_MODEL_MENAGERIE_H
#define LEAN_MODEL_MENAGERIE_H
#include "definitions/definition.h"
/* leanTrunc A: the propositional truncation of A. */
Symbol require_lean_trunc(DefinitionState *);
/* leanSum A B: the disjoint sum, tagged false on the left and true on the right. */
Symbol require_lean_sum(DefinitionState *);
/* leanSigma A (x. B): the dependent pairs; the second argument binds. */
Symbol require_lean_sigma(DefinitionState *);
#endif
