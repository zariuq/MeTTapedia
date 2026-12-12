/* Test the actual admitted-rule visitor and its original exit. */
#include "rule_binding.h"
#include "space.h"
#include "symbol.h"

#include <assert.h>
#include <stdio.h>

CettaCount he_admitted_link_fixture(Space *, Atom *, Arena *, unsigned,
                                    QueryResultVisitor, void *);

static Atom *app(Arena *a, Atom *f, Atom *x, Atom *y) {
    Atom *part[] = {f, x, y};
    return atom_expr(a, part, 3u);
}

static Atom *pair(Arena *a, Atom *f, Atom *x) {
    Atom *part[] = {f, x};
    return atom_expr(a, part, 2u);
}

typedef struct {
    Space *edited;
    Atom *erase;
    VarId caller[2], fresh[4];
    unsigned seen, distinct, stop;
} Demand;

static bool consume(Atom *body, const Bindings *b, void *raw) {
    Demand *d = raw;
    assert(d->seen < 4u && body && body->kind == ATOM_EXPR && body->expr.len == 3u);
    Atom *value = body->expr.elems[1], *local = body->expr.elems[2];
    assert(local->kind == ATOM_VAR);
    for (unsigned i = 0u; i < d->distinct; ++i)
        assert(!var_id_eq(local->var_id, d->caller[i]));
    for (unsigned i = 0u; i < d->seen; ++i)
        assert(!var_id_eq(local->var_id, d->fresh[i]));
    d->fresh[d->seen] = local->var_id;
    BindingsIterator iter = {.bindings = b};
    Binding binding;
    if (d->seen == 0u) {
        assert(atom_is_symbol(body->expr.elems[0], "ordinary-result") &&
               atom_is_symbol(value, "literal"));
        unsigned binds = 0u;
        while (bindings_iterator_next(&iter, &binding)) {
            unsigned i = 0u;
            while (i < d->distinct && !var_id_eq(binding.var_id, d->caller[i]))
                ++i;
            assert(i < d->distinct && !(binds & (1u << i)));
            assert(atom_is_symbol(binding.value.skeleton, "literal"));
            binds |= 1u << i;
        }
        assert(binds == (1u << d->distinct) - 1u);
        if (d->edited)
            assert(space_remove(d->edited, d->erase));
    } else {
        assert(atom_is_symbol(body->expr.elems[0], "rigid-result") &&
               value->kind == ATOM_VAR && var_id_eq(value->var_id, d->caller[0]));
        assert(!bindings_iterator_next(&iter, &binding));
    }
    return ++d->seen != d->stop;
}

static unsigned visit(Space *s, Atom *call, Demand d) {
    Arena result;
    arena_init(&result);
    CettaCount n = he_admitted_link_fixture(s, call, &result,
        CETTA_RULE_SYNTAX_FORMS | CETTA_RULE_SYNTAX_EQUATIONAL_ALIAS, consume, &d);
    assert(n == d.seen);
    arena_free(&result);
    return d.seen;
}

static void trial(bool wide, bool indexed) {
    Arena retained, a;
    TermUniverse terms;
    Space s[3];
    arena_init(&retained);
    arena_init(&a);
    assert(term_universe_init_with_store_format(&terms, wide
        ? TERM_UNIVERSE_STORE_FORMAT_WIDE64_V1 : TERM_UNIVERSE_STORE_FORMAT_COMPACT32_V1));
    term_universe_set_persistent_arena(&terms, &retained);
    for (unsigned i = 0u; i < 3u; ++i) {
        space_init_with_universe(&s[i], &terms);
        assert(space_match_backend_try_set(&s[i], indexed
            ? SPACE_ENGINE_NATIVE_CANDIDATE_EXACT : SPACE_ENGINE_NATIVE));
    }
    Atom *head = atom_symbol(&a, "admitted-probe"), *tag = atom_symbol(&a, "tag");
    Atom *literal = atom_symbol(&a, "literal"), *x = atom_var(&a, "same");
    Atom *out = atom_var(&a, "private"), *ordinary = atom_symbol_id(&a, g_builtin_syms.equals);
    Atom *rule = atom_symbol_id(&a, g_builtin_syms.equals_percent);
    Atom *literal_head = app(&a, head, pair(&a,tag,literal), literal);
    Atom *nested = app(&a, head, pair(&a,tag,x), x);
    Atom *equal = app(&a, ordinary, literal_head,
                    app(&a, atom_symbol(&a,"ordinary-result"), literal, out));
    Atom *rigid = app(&a, rule, nested, app(&a, atom_symbol(&a,"rigid-result"), x, out));
    space_add(&s[0],app(&a,rule,literal_head,atom_symbol(&a,"not-a-rigid-match")));
    space_add(&s[0],equal);
    for (unsigned i = 1u; i < 3u; ++i) {
        space_add(&s[i],atom_symbol(&a,"padding"));
        space_add(&s[i],rigid);
        assert(space_add_dependency(&s[0],&s[i]));
    }

    CETTA_FRAME_IDENTITY_SCOPE(old_scope);
    CETTA_FRAME_IDENTITY_SCOPE(other_scope);
    Atom *left = atom_var_like(&a,x,var_epoch_id(x->var_id,
                                cetta_frame_identity_scope_fresh(&old_scope)));
    Atom *right = atom_var_like(&a,x,var_epoch_id(x->var_id,
                                 cetta_frame_identity_scope_fresh(&other_scope)));
    assert(left->var_id.base == right->var_id.base && !var_id_eq(left->var_id,right->var_id));
    Atom *call = app(&a,head,pair(&a,tag,left),left);
    Demand all = {.caller={left->var_id,right->var_id}, .distinct=1u};
    Demand stop_first = all, stop_last = all, edit = all, split = all;
    stop_first.stop = 1u;
    stop_last.stop = 3u;
    edit.edited = &s[2];
    edit.erase = rigid;
    split.distinct = 2u;
    assert(visit(&s[0],call,all) == 3u);
    assert(visit(&s[0],call,stop_first) == 1u);
    assert(visit(&s[0],call,stop_last) == 3u);
    assert(visit(&s[0],call,edit) == 3u);
    assert(visit(&s[0],call,all) == 2u);
    space_add(&s[2],rigid);
    assert(visit(&s[0],app(&a,head,pair(&a,tag,left),right),split) == 1u);
    Atom *absent = atom_symbol(&a,"unknown-head");
    assert(visit(&s[0],pair(&a,absent,left),all) == 0u);
    assert(visit(&s[0],pair(&a,absent,atom_int(&a,17)),all) == 0u);
    printf("admitted: %u %u; complete, first stop, last stop, old edit, fresh, same spelling, empty, uncovered\n",
           (unsigned)wide,(unsigned)indexed);
    for (unsigned i = 3u; i > 0u; --i) space_free(&s[i-1u]);
    term_universe_free(&terms);
    arena_free(&a);
    arena_free(&retained);
}

int main(void) {
    SymbolTable symbols;
    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols,&g_builtin_syms);
    g_symbols = &symbols;
    for (unsigned w = 0u; w < 2u; ++w)
        for (unsigned i = 0u; i < 2u; ++i)
            trial(w != 0u,i != 0u);
    symbol_table_free(&symbols);
    return 0;
}
