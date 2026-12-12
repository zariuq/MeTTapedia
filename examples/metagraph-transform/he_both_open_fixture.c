/* A native stop is a prefix even when its last offer equals the last
 * offer of a complete two-sided read. */
#include "space.h"
#include "space_match_backend.h"
#include "symbol.h"

#include <assert.h>
#include <stdio.h>

static Atom *app(Arena *a, Atom *f, Atom *x, Atom *y) {
    Atom *part[] = {f,x,y};
    return atom_expr(a,part,3u);
}

static Atom *pair(Arena *a, Atom *f, Atom *x) {
    Atom *part[] = {f,x};
    return atom_expr(a,part,2u);
}

typedef struct {
    Arena *arena;
    Atom *left, *right;
    unsigned seen, limit;
    VarId locals[2];
} Request;

static bool consume(Atom *body, const Bindings *bindings, void *raw) {
    Request *r = raw;
    assert(body && body->kind == ATOM_EXPR && body->expr.len == 4u && r->seen < 2u);
    assert(atom_is_symbol(body->expr.elems[0], "joint-body"));
    Atom *left = bindings_apply_if_vars(bindings, r->arena, r->left);
    Atom *right = bindings_apply_if_vars(bindings, r->arena, r->right);
    Atom *image = bindings_apply_if_vars(bindings, r->arena, body->expr.elems[1]);
    assert(left && right && image && left->kind == ATOM_EXPR && left->expr.len == 2u &&
           atom_is_symbol(left->expr.elems[0], "box"));
    assert(right->kind == ATOM_VAR && image->kind == ATOM_VAR &&
           atom_eq(left->expr.elems[1], right) && var_id_eq(image->var_id,right->var_id));
    Atom *local = body->expr.elems[2], *same = body->expr.elems[3];
    assert(local->kind == ATOM_VAR && same->kind == ATOM_VAR &&
           var_id_eq(local->var_id,same->var_id) && !var_id_eq(local->var_id,right->var_id));
    if (r->seen)
        assert(!var_id_eq(r->locals[0],local->var_id));
    r->locals[r->seen++] = local->var_id;
    return r->seen != r->limit;
}

static void trial(bool wide, bool exact) {
    TermUniverse terms;
    Arena retained, a;
    Space member[3];
    arena_init(&retained);
    arena_init(&a);
    assert(term_universe_init_with_store_format(&terms, wide
        ? TERM_UNIVERSE_STORE_FORMAT_WIDE64_V1 : TERM_UNIVERSE_STORE_FORMAT_COMPACT32_V1));
    term_universe_set_persistent_arena(&terms,&retained);
    for (unsigned i = 0u; i < 3u; ++i) {
        space_init_with_universe(&member[i],&terms);
        assert(space_match_backend_try_set(&member[i],exact
            ? SPACE_ENGINE_NATIVE_CANDIDATE_EXACT : SPACE_ENGINE_NATIVE));
    }
    Atom *head = atom_symbol(&a,"checked-open-prefix"), *box = atom_symbol(&a,"box");
    Atom *x = atom_var(&a,"same-spelling"), *fresh = atom_var(&a,"private");
    CETTA_FRAME_IDENTITY_SCOPE(left_scope);
    CETTA_FRAME_IDENTITY_SCOPE(right_scope);
    Atom *left = atom_var_like(&a,x,var_epoch_id(x->var_id,
                                cetta_frame_identity_scope_fresh(&left_scope)));
    Atom *right = atom_var_like(&a,x,var_epoch_id(x->var_id,
                                 cetta_frame_identity_scope_fresh(&right_scope)));
    assert(left->var_id.base == right->var_id.base && !var_id_eq(left->var_id,right->var_id));
    Atom *body[] = {atom_symbol(&a,"joint-body"), x, fresh, fresh};
    Atom *rule = app(&a,atom_symbol_id(&a,g_builtin_syms.equals),
                     app(&a,head,pair(&a,box,x),x),atom_expr(&a,body,4u));
    for (unsigned i = 1u; i < 3u; ++i) {
        space_add(&member[i],atom_symbol(&a,"before-rule"));
        space_add(&member[i],rule);
        assert(space_add_dependency(&member[0],&member[i]));
    }
    Atom *call = app(&a,head,left,right);
    for (unsigned limit = 0u; limit < 3u; ++limit) {
        Arena result;
        arena_init(&result);
        Request req = {.arena = &result, .left = left, .right = right, .limit = limit};
        CettaCount count = query_equations_visit(&member[0],call,&result,consume,&req);
        assert(count == req.seen && count == (limit == 0u ? 2u : limit));
        arena_free(&result);
    }
    printf("both-open native: %u %u; completed two, stopped at first, stopped at last\n",
           (unsigned)wide,(unsigned)exact);
    for (unsigned i = 3u; i > 0u; --i) space_free(&member[i-1u]);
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
