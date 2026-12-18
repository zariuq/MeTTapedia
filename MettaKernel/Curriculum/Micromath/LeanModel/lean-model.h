#ifndef LEAN_PILOT_MODEL_H
#define LEAN_PILOT_MODEL_H
#include "definitions/definition.h"
Symbol require_lean_app(DefinitionState *);
Symbol require_lean_lam(DefinitionState *);
Symbol require_lean_pi(DefinitionState *);
const DefinitionChallenge *lean013_catalog(size_t *count);
#endif
