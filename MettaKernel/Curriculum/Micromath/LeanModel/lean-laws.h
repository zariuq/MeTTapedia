/* Law statements of the untrusted proof producer prove-lean-laws.c
 * (classification: untrusted source adapter; see lean-laws.c). */
#ifndef LEAN_MODEL_LAWS_H
#define LEAN_MODEL_LAWS_H
#include "definitions/definition.h"
/* Every law statement, keyed lean.law.NAME.v1. */
const DefinitionChallenge *lean_law_catalog(size_t *count);
#endif
