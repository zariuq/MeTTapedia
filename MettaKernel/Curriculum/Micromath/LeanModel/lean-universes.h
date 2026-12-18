/* Sorts above Prop of the Lean model (classification: untrusted source
 * adapter; see lean-universes.c). */
#ifndef LEAN_MODEL_UNIVERSES_H
#define LEAN_MODEL_UNIVERSES_H
#include "definitions/definition.h"
/* leanNext S: the intersection of the raw universes that contain S. */
Symbol require_lean_next(DefinitionState *);
#endif
