/* Adapt positive read/make rule data to the existing native Transform kernel.
   The kernel owns matching, protected-space publication and occurrence handles. */
#include "tcalc.h"
#include <stdbool.h>

static int atom_sort;

bool positive_init(void) {
    if (!tc_init(1u << 17, 1u << 15)) return false;
    atom_sort = tc_sort(0);
    return atom_sort > 0;
}

int positive_constructor(unsigned arity) {
    if (arity > TC_ARGS) return -1;
    Binder args[TC_ARGS] = {0};
    for (unsigned i = 0; i < arity; ++i) args[i].sort = (uint16_t)atom_sort;
    return tc_con((uint16_t)atom_sort, 0, (int)arity, args);
}

bool positive_context(unsigned n) {
    if (n > TC_VARS) return false;
    Binder args[TC_VARS] = {0};
    for (unsigned i = 0; i < n; ++i) args[i].sort = (uint16_t)atom_sort;
    return tc_ctx((int)n, args);
}

int positive_rule(unsigned n, const uint8_t *spaces, const Term *premises,
                  uint8_t dest, Term result) {
    if (n > TC_HYPS) return -1;
    Rule rule = {.fresh = -1, .nkeep = n, .make = {result,dest}};
    for (unsigned i = 0; i < n; ++i) rule.keep[i] = (Pat){premises[i],spaces[i]};
    return tc_rule(&rule);
}

Occ positive_fire(int rule, unsigned n, const Occ *premises) {
    uint8_t take, keep, holes;
    if (!tc_rule_arity(rule, &take, &keep, &holes) || take || n != keep) return 0;
    return tc_fire(rule, NULL, premises, NULL);
}
