/* Open duplicate offers across module instances, edits and visitor stops. */
#include "space.h"
#include "space_match_backend.h"
#include "symbol.h"

#include <assert.h>
#include <inttypes.h>
#include <stdio.h>

typedef struct {
    VarId caller;
    VarId locals[8];
    unsigned limit, accepted;
    bool veto_first, vetoed, stopped;
} Demand;

static Atom *app(Arena *a, Atom *f, Atom *x, Atom *y) {
    Atom *parts[] = {f,x,y};
    return atom_expr(a,parts,3);
}

static bool inspect(Atom *decl, void *ctx, QueryEquationPlan *plan) {
    Demand *d = ctx;
    (void)plan;
    assert(decl && decl->kind == ATOM_EXPR && decl->expr.len == 3u && !d->stopped);
    Atom *lhs = decl->expr.elems[1];
    if (d->veto_first && !d->vetoed && lhs->kind == ATOM_EXPR &&
        lhs->expr.len == 3u && atom_is_symbol(lhs->expr.elems[1], "tag")) {
        /* Deliberately violate the planner's exclusion obligation. */
        d->vetoed = true;
        return false;
    }
    return true;
}

static bool receive(Atom *body, const Bindings *b, void *ctx) {
    Demand *d = ctx;
    assert(!d->stopped && d->accepted < 8u);
    assert(body && body->kind == ATOM_EXPR && body->expr.len == 3u &&
           atom_is_symbol(body->expr.elems[0], "saved"));
    Atom *x = body->expr.elems[1], *y = body->expr.elems[2];
    assert(x->kind == ATOM_VAR && y->kind == ATOM_VAR && var_id_eq(x->var_id,y->var_id));
    assert(!var_id_eq(x->var_id,d->caller));
    for (unsigned i = 0u; i < d->accepted; ++i)
        assert(!var_id_eq(x->var_id,d->locals[i]));
    d->locals[d->accepted++] = x->var_id;
    BindingsIterator iter = {.bindings = b};
    Binding entry;
    bool caller = false;
    while (bindings_iterator_next(&iter, &entry)) {
        if (var_id_eq(entry.var_id,d->caller)) {
            assert(!caller && atom_is_symbol(entry.value.skeleton,"bound"));
            caller = true;
        }
    }
    assert(caller);
    d->stopped = d->accepted == d->limit;
    return !d->stopped;
}

static void inventory(Space *s) {
    SpaceReadToken version = space_read_token(s);
    printf("view\t%" PRIu64 "\t%" PRIu64 "\n",version.instance_id,version.revision);
    for (CettaIndex i = 0u; i < space_length64(s); ++i) {
        printf("raw\t%" PRIu64 "\t%" PRIu64 "\t",version.instance_id,(uint64_t)i);
        atom_print(space_get_at64(s,i),stdout);
        putchar('\n');
    }
}

static void trial(bool wide, bool indexed) {
    Arena retained, syntax;
    TermUniverse u;
    Space member[3];
    arena_init(&retained); arena_init(&syntax);
    assert(term_universe_init_with_store_format(&u, wide ? TERM_UNIVERSE_STORE_FORMAT_WIDE64_V1 :
                                                      TERM_UNIVERSE_STORE_FORMAT_COMPACT32_V1));
    term_universe_set_persistent_arena(&u, &retained);
    Atom *head = atom_symbol(&syntax, "port-he-receipt");
    Atom *tag = atom_symbol(&syntax,"tag"), *bound = atom_symbol(&syntax,"bound");
    Atom *caller = atom_var(&syntax,"caller"), *local = atom_var(&syntax,"local");
    Atom *eq = atom_symbol_id(&syntax,g_builtin_syms.equals);
    Atom *body = app(&syntax,atom_symbol(&syntax,"saved"),local,local);
    Atom *row = app(&syntax,eq,app(&syntax,head,tag,bound),body);
    Atom *miss = app(&syntax,eq,app(&syntax,head,atom_symbol(&syntax,"other"),bound),body);
    Atom *metadata = atom_symbol(&syntax,"preceding-atom");
    Atom *query = app(&syntax,head,tag,caller);
    for (unsigned j = 0u; j < 3u; ++j) {
        space_init_with_universe(&member[j], &u);
        assert(space_match_backend_try_set(&member[j], indexed ? SPACE_ENGINE_NATIVE_CANDIDATE_EXACT :
                                                             SPACE_ENGINE_NATIVE));
        if (j) {
            space_add(&member[j],metadata);
            space_add(&member[j],row);
            for (unsigned k = 0u; k < 5u; ++k)
                space_add(&member[j],miss);
            space_add(&member[j],row);
            assert(space_add_dependency(&member[0], &member[j]));
        }
    }
    for (unsigned edited = 0u; edited < 2u; ++edited) {
        if (edited) {
            const uint8_t mask[] = {1,0,0,0,0,0,0,0};
            CettaCount erased = 0u;
            assert(space_remove_occurrence_mask_stable(&member[1],mask,sizeof(mask),&erased) && erased == 1u);
            space_add(&member[2],row);
        }
        for (unsigned m = 0u; m < 6u; ++m) {
            unsigned total = 4u + edited;
            unsigned limit = m == 2 ? 1u : m == 3 ? 3u : m == 4 ? total : 0u;
            Demand d = {.caller = caller->var_id, .limit = limit, .veto_first = m == 5};
            printf("case\t%u\t%u\t%u\t%u\t%u\n",(unsigned)wide,(unsigned)indexed,edited,m,limit);
            for (unsigned j = 0u; j < 3u; ++j) inventory(&member[j]);
            fflush(stdout);
            Arena answers;
            arena_init(&answers);
            CettaCount n;
            if (m == 0) {
                QueryResults qr;
                query_results_init(&qr);
                query_equations(&member[0],query,&answers,&qr);
                n = query_results_visit(&qr, receive, &d);
                assert(n == qr.len);
                query_results_free(&qr);
            } else if (m >= 4u) {
                n = query_equations_visit_planned(&member[0],query,&answers,inspect,&d,receive,&d);
            } else {
                n = query_equations_visit(&member[0],query,&answers,receive,&d);
            }
            assert(n == d.accepted && n == (limit ? limit : total - (m == 5)));
            assert(d.stopped == (limit != 0u) && d.vetoed == (m == 5));
            printf("end\t%u\t%d\t%d\n",d.accepted,d.stopped ? 1 : 0,d.vetoed ? 1 : 0);
            fflush(stdout);
            arena_free(&answers);
        }
    }
    for (unsigned j = 3u; j > 0u; --j) space_free(&member[j-1u]);
    term_universe_free(&u); arena_free(&syntax); arena_free(&retained);
}

int main(void) {
    SymbolTable symbols;
    symbol_table_init(&symbols); symbol_table_init_builtins(&symbols,&g_builtin_syms);
    g_symbols = &symbols;
    for (unsigned w=0u; w < 2u; ++w)
        for (unsigned i=0u; i < 2u; ++i)
            trial(w != 0u,i != 0u);
    symbol_table_free(&symbols);
    return 0;
}
