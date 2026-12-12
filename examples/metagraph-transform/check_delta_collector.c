/* A host catches a failure after collecting a prefix for a nested probe.
 * The outer probe remains live at that point. Neither prefix is a result. */
#include "tcalc_core.h"

#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum Fault { NoFault, RefusedPrefix, BadOrdinal, AllocationRefused };
enum Order { Ascending, Descending, Mixed };

typedef struct {
    TcTerms *terms;
    TcTerm atoms[8];
    size_t held, appends, scans, offers, nested_prefix;
    enum Fault fault;
    enum Order order;
} Host;

static bool refuse_reallocation;

void *__real_realloc(void *, size_t);
void *__wrap_realloc(void *old, size_t size) {
    if (refuse_reallocation) {
        refuse_reallocation = false;
        return NULL;
    }
    return __real_realloc(old, size);
}

static void require(bool yes, int line) {
    if (!yes) {
        fprintf(stderr, "delta collector control failed at line %d\n", line);
        exit(1);
    }
}
#define check(condition) require((condition), __LINE__)

static bool append(void *ctx, const TcTerms *terms, const TcTerm *atoms, size_t count) {
    Host *host = ctx;
    check(terms == host->terms && count <= 8 - host->held);
    ++host->appends;
    if (count) memcpy(host->atoms + host->held, atoms, count * sizeof *atoms);
    host->held += count;
    return true;
}

static bool scan(void *ctx, const TcTerms *terms, TcTerm head, uint32_t arity,
                  const uint32_t *paths, const TcTerm *keys, uint32_t nkeys,
                  uint32_t lo, uint32_t hi, TcDeltaPositions *positions) {
    Host *host = ctx;
    check(terms == host->terms && lo <= hi && hi <= host->held);
    (void)head; (void)arity; (void)paths; (void)keys; (void)nkeys;
    bool nested = ++host->scans == 2;
    if (nested) {
        check(host->offers != 0 && lo < hi);
        if (host->fault == AllocationRefused) {
            refuse_reallocation = true;
            check(!tc_delta_positions_offer(positions, lo) && !refuse_reallocation);
            return false;
        }
    }
    for (uint32_t i = lo; i < hi; ++i) {
        uint32_t at = i;
        if (host->order == Descending) at = hi - 1 - (i - lo);
        if (host->order == Mixed) at = i + 1 == hi ? lo : i + 1;
        check(tc_delta_positions_offer(positions, at));
        ++host->offers;
        if (nested && host->fault != NoFault) {
            ++host->nested_prefix;
            if (host->fault == BadOrdinal) check(!tc_delta_positions_offer(positions, hi));
            return false;
        }
    }
    return true;
}

static TcTerm atom(TcTerms *terms, TcTerm name, TcTerm a, TcTerm b) {
    TcTerm args[] = {name, a, b};
    TcTerm term = tc_expression(terms, args, 3);
    check(term != 0);
    return term;
}

static void exercise(enum Fault fault, enum Order order) {
    TcTerms *terms = tc_terms_new();
    check(terms != NULL);
    TcProgram *program = tc_program_new(terms);
    check(program != NULL);
    TcTerm edge = tc_symbol(terms, "edge", 4), path = tc_symbol(terms, "path", 4);
    TcTerm a = tc_integer(terms, 1), b = tc_integer(terms, 2), c = tc_integer(terms, 3);
    TcTerm d = tc_integer(terms, 4);
    TcTerm ab = atom(terms, edge, a, b), bc = atom(terms, edge, b, c);
    check(tc_program_add_atom(program, ab) && tc_program_add_atom(program, bc));
    check(tc_program_add_atom(program, atom(terms, edge, c, d)));
    TcTerm mid = tc_local(terms, 0), made = atom(terms, path, a, c);
    TcTerm read[] = {atom(terms, edge, a, mid), atom(terms, edge, mid, c)};
    TcRule rule = {.name = "join", .read = read, .reads = 2,
                   .make = &made, .makes = 1, .locals = 1};
    check(tc_program_add_rule(program, &rule));
    TcInterpretation how = {.step = TC_STEP_EVERY, .store = TC_STORE_SET,
                             .ask = TC_ASK_AFTER_TELLS, .backend = TC_BACKEND_C, .budget = 10};
    Host inventory = {.terms = terms, .fault = fault, .order = order};
    TcDeltaHost host = {.store = &inventory, .append = append, .scan = scan};
    check(tc_explore_by_delta(program, &how));
    TcOutcomes *result = tc_explore_delta_host(program, &how, &host);
    check(result && inventory.scans >= 2 && !refuse_reallocation);
    if (fault == NoFault) {
        check(tc_outcomes_finished(result) && tc_outcomes_complete_memory(result));
        check(tc_outcomes_count(result) == 1 && inventory.appends == 2 &&
              inventory.held == 4 && inventory.atoms[3] == made);
    } else {
        check(!tc_outcomes_finished(result) && !tc_outcomes_complete_memory(result));
        check(!tc_outcomes_count(result) && inventory.scans == 2 &&
              inventory.appends == 1 && inventory.held == 3);
        check(inventory.nested_prefix == (fault != AllocationRefused));
    }
    tc_outcomes_free(result);
    tc_program_free(program);
    tc_terms_free(terms);
}

int main(void) {
    for (unsigned mode = NoFault; mode <= AllocationRefused; ++mode) {
        for (unsigned order = Ascending; order <= Mixed; ++order)
            exercise((enum Fault)mode, (enum Order)order);
    }
    puts("PASS: ordered success and nested prefix, range, and allocation failures");
    return 0;
}
