/* A real visitor may decline further offers, including at the last
 * matching occurrence. The count alone does not encode that decision. */
#include "space.h"
#include "space_match_backend.h"
#include "symbol.h"
#include <assert.h>
#include <inttypes.h>
#include <stdio.h>

typedef struct {
    unsigned stop, seen, tried, mask;
    bool stopped, planned;
} Demand;

static bool inspect(Atom *declaration, void *ctx, QueryEquationPlan *plan) {
    Demand *d = ctx;
    (void)plan;
    assert(declaration && !d->stopped);
    ++d->tried;
    return true;
}

static bool offer(Atom *body, const Bindings *bindings, void *ctx) {
    Demand *d = ctx;
    (void)bindings;
    assert(!d->stopped && body && body->kind == ATOM_GROUNDED &&
           body->ground.gkind == GV_INT && body->ground.ival >= 0 && body->ground.ival < 4);
    unsigned id = (unsigned)body->ground.ival;
    /* No order between equally matching clauses inside a member is required. */
    assert(id / 2 == d->seen / 2 && !(d->mask & (1u << id)));
    d->mask |= 1u << id;
    ++d->seen;
    assert(!d->planned || d->tried >= d->seen);
    d->stopped = d->seen == d->stop;
    return !d->stopped;
}

static void trial(bool wide, bool indexed) {
    Arena retained, syntax;
    TermUniverse u;
    Space members[3];
    arena_init(&retained); arena_init(&syntax);
    assert(term_universe_init_with_store_format(&u, wide ? TERM_UNIVERSE_STORE_FORMAT_WIDE64_V1 :
                                                      TERM_UNIVERSE_STORE_FORMAT_COMPACT32_V1));
    term_universe_set_persistent_arena(&u, &retained);
    Atom *q = atom_expr2(&syntax, atom_symbol(&syntax, "port-he-origin"), atom_symbol(&syntax, "select"));
    Atom *eq = atom_symbol_id(&syntax, g_builtin_syms.equals);
    for (unsigned j = 0; j < 3; ++j) {
        space_init_with_universe(&members[j], &u);
        assert(space_match_backend_try_set(&members[j], indexed ? SPACE_ENGINE_NATIVE_CANDIDATE_EXACT :
                                                                   SPACE_ENGINE_NATIVE));
        if (!j) continue;
        for (unsigned p = 0; p < 2; ++p) {
            Atom *args[] = {eq, q, atom_int(&syntax, 2 * (j-1) + p)};
            space_add(&members[j], atom_expr(&syntax, args, 3));
        }
        assert(space_add_dependency(&members[0], &members[j]));
    }
    for (unsigned planned = 0; planned <= 1; ++planned) {
        for (unsigned cut = 0; cut <= 5; ++cut) {
            Demand d = {.stop=cut, .planned=planned != 0};
            printf("start %u %u %u %u", (unsigned)wide, (unsigned)indexed, planned, cut);
            for (unsigned j=0; j<3; ++j)
                printf(" %" PRIu64,space_read_token(&members[j]).instance_id);
            putchar('\n'); fflush(stdout);
            CettaCount n = planned
                ? query_equations_visit_planned(&members[0], q, &syntax, inspect, &d, offer, &d)
                : query_equations_visit(&members[0], q, &syntax, offer, &d);
            assert(n == d.seen && n == (cut && cut < 4 ? cut : 4));
            assert(d.stopped == (cut >= 1 && cut <= 4));
            printf("end %u %s\n",d.seen,d.stopped ? "visitor-stop" : "exhausted");
            fflush(stdout);
        }
    }
    for (unsigned j=3; j>0; --j) space_free(&members[j-1]);
    term_universe_free(&u); arena_free(&syntax); arena_free(&retained);
}

int main(void) {
    SymbolTable symbols;
    symbol_table_init(&symbols); symbol_table_init_builtins(&symbols, &g_builtin_syms);
    g_symbols = &symbols;
    for (unsigned w=0; w<2; ++w) for (unsigned i=0; i<2; ++i) trial(w != 0,i != 0);
    symbol_table_free(&symbols);
    return 0;
}
