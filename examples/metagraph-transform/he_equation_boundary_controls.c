/* Independent controls and a small price experiment for a checked read. */
#include "space.h"
#include "symbol.h"

#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    Space *space;
    Atom *insert;
    const char *want;
    unsigned seen;
    bool stop;
} Visit;

static bool receive(Atom *body, const Bindings *b, void *ctx) {
    Visit *v = ctx;
    assert(atom_is_symbol(body, v->want));
    BindingsIterator iter = {.bindings = b};
    Binding entry;
    assert(!bindings_iterator_next(&iter, &entry));
    ++v->seen;
    if (v->insert)
        space_add(v->space, v->insert);
    return !v->stop;
}

static Atom *app(Arena *a, Atom *f, Atom *x, Atom *y) {
    Atom *items[] = {f,x,y};
    return atom_expr(a,items,3u);
}

static CettaCount take(Space *s, Atom *query, Visit *v) {
    Arena temp;
    arena_init(&temp);
    CettaCount got = query_equations_visit(s, query, &temp, receive, v);
    assert(got == v->seen);
    arena_free(&temp);
    return got;
}

static void controls(Space *s, Arena *syntax) {
    Atom *head = atom_symbol(syntax,"boundary"), *p = atom_symbol(syntax,"pair");
    Atom *x = atom_var(syntax,"x"), *a = atom_symbol(syntax,"a"), *b = atom_symbol(syntax,"b");
    Atom *eq = atom_symbol_id(syntax,g_builtin_syms.equals);
    Atom *tag = atom_symbol(syntax,"tag"), *hit = atom_symbol(syntax,"hit");
    Atom *query = app(syntax,head,tag,app(syntax,p,a,a));
    Atom *rule = app(syntax,eq,app(syntax,head,tag,app(syntax,p,x,x)),hit);
    Visit v = {.space = s, .want = "hit"};
    assert(take(s,query,&v) == 0u);
    space_add(s,rule);
    assert(take(s,query,&v) == 1u);
    v.seen = 0u;
    assert(take(s,app(syntax,head,tag,app(syntax,p,a,b)),&v) == 0u);
    /* The original read stops on its one offer, after a real data edit.
     * The old reference must not certify that observation. */
    Atom *edit = atom_symbol(syntax,"callback-edit");
    v = (Visit){.space = s, .insert = edit, .want = "hit", .stop = true};
    assert(take(s,query,&v) == 1u);
    assert(space_length64(s) == 2u && atom_is_symbol(space_get_at64(s,1u),"callback-edit"));
    v = (Visit){.space = s, .want = "hit"};
    assert(take(s,query,&v) == 1u);
    /* A numeric leaf is outside the symbolic proof, irrespective of how
     * compelling the native miss or answer would look after evaluation. */
    v.seen = 0u;
    assert(take(s,app(syntax,head,tag,atom_int(syntax,1)),&v) == 0u);
    puts("boundary: empty; populated; unequal repeated part; edited stop; fresh; unsupported");
}

typedef struct {
    QueryEquationPlan plan;
    unsigned seen;
    bool stop, first_open, second_open;
} PlannedVisit;

static bool selected_plan(Atom *declaration, void *ctx, QueryEquationPlan *plan) {
    PlannedVisit *visit = ctx;
    assert(declaration && declaration->kind == ATOM_EXPR);
    *plan = visit->plan;
    return true;
}

static bool receive_planned(Atom *body, const Bindings *b, void *ctx) {
    PlannedVisit *v = ctx;
    assert(body && body->kind == ATOM_EXPR && body->expr.len == 3u &&
           atom_is_symbol(body->expr.elems[0],"observed"));
    Atom *x = body->expr.elems[1], *y = body->expr.elems[2];
    assert(v->first_open ? x->kind == ATOM_VAR : atom_is_symbol(x,"left"));
    assert(v->second_open ? y->kind == ATOM_VAR : atom_is_symbol(y,"left"));
    BindingsIterator iter = {.bindings = b};
    Binding entry;
    assert(!bindings_iterator_next(&iter,&entry));
    ++v->seen;
    return !v->stop;
}

static void planned_controls(Space *s, Arena *a) {
    CETTA_FRAME_IDENTITY_SCOPE(old_left);
    CETTA_FRAME_IDENTITY_SCOPE(old_right);
    Atom *head = atom_symbol(a,"planned-head"), *reply = atom_symbol(a,"observed");
    Atom *left = atom_symbol(a,"left"), *tag = atom_symbol(a,"tag");
    Atom *raw = atom_var(a,"same-spelling");
    Atom *x = atom_var_like(a,raw,var_epoch_id(raw->var_id,
                                cetta_frame_identity_scope_fresh(&old_left)));
    Atom *y = atom_var_like(a,raw,var_epoch_id(raw->var_id,
                                cetta_frame_identity_scope_fresh(&old_right)));
    assert(x->var_id.base == y->var_id.base && !var_id_eq(x->var_id,y->var_id));
    Atom *equation = app(a,atom_symbol_id(a,g_builtin_syms.equals),
                         app(a,head,x,tag),app(a,reply,x,y));
    space_add(s,equation);
    Atom *kept = space_get_at64(s,0u);
    assert(kept && kept->kind == ATOM_EXPR && kept->expr.len == 3u);
    const Atom *rhs = kept->expr.elems[2];
    assert(rhs->kind == ATOM_EXPR && rhs->expr.len == 3u &&
           rhs->expr.elems[1]->kind == ATOM_VAR && rhs->expr.elems[2]->kind == ATOM_VAR &&
           rhs->expr.elems[1]->var_id.base != rhs->expr.elems[2]->var_id.base);

    VarId slots[] = {var_id_from_base(1u),var_id_from_base(2u)};
    BindingsFrameSchema *schema = bindings_frame_schema_new(slots,2u);
    assert(schema);
    Atom *p1 = atom_var_like(a,raw,slots[0]), *p2 = atom_var_like(a,raw,slots[1]);
    Atom *lhs = app(a,head,p2,tag), *q = app(a,head,left,tag);
    for (unsigned variant = 0u; variant < 4u; ++variant) {
        /* The first two share one valid permutation. The third is alpha
         * only if the two operands are treated independently. The fourth
         * collapses two source variables to one prepared slot. */
        Atom *r = variant == 2u ? app(a,reply,p1,p2) :
                  variant == 3u ? app(a,reply,p2,p2) : app(a,reply,p2,p1);
        PlannedVisit v = {.plan = {.match_pattern=lhs,.result_template=r,.frame_schema=schema},
                          .stop=variant == 1u,.first_open=variant == 2u,
                          .second_open=variant < 2u};
        Arena answers;
        arena_init(&answers);
        CettaCount count = query_equations_visit_planned(s,q,&answers,selected_plan,&v,
                                                         receive_planned,&v);
        assert(count == 1u && v.seen == 1u);
        arena_free(&answers);
    }
    bindings_frame_schema_release(schema);
    puts("plans: common permutation; stopped; split renaming; fused slots");
}

static void measure(Space *s, Arena *syntax, unsigned pad, unsigned visits, bool edit) {
    Atom *head = atom_symbol(syntax,"boundary"), *tag = atom_symbol(syntax,"tag");
    Atom *value = atom_symbol(syntax,"symbolic"), *hit = atom_symbol(syntax,"hit");
    Atom *lhs = app(syntax,head,tag,value), *eq = atom_symbol_id(syntax,g_builtin_syms.equals);
    Atom *rule = app(syntax,eq,lhs,hit), *data = atom_symbol(syntax,"padded-atom");
    for (unsigned i = 0u; i < pad; ++i)
        space_add(s,data);
    space_add(s,rule);
    space_add(s,rule);
    for (unsigned i = 0u; i < visits; ++i) {
        if (edit && i != 0u) {
            assert(space_remove(s, data));
            space_add(s,data);
        }
        Visit v = {.space = s, .want = "hit"};
        assert(take(s,lhs,&v) == 2u);
    }
    printf("measure: %u %u %u\n",pad,visits,edit ? 1u : 0u);
}

int main(int argc, char **argv) {
    SymbolTable symbols;
    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols,&g_builtin_syms);
    g_symbols = &symbols;
    Arena syntax, retained;
    arena_init(&syntax);
    arena_init(&retained);
    TermUniverse u;
    assert(term_universe_init_with_store_format(&u,TERM_UNIVERSE_STORE_FORMAT_COMPACT32_V1));
    term_universe_set_persistent_arena(&u,&retained);
    Space s;
    space_init_with_universe(&s,&u);
    if (argc == 1)
        controls(&s,&syntax);
    else if (argc == 2 && !strcmp(argv[1],"plans"))
        planned_controls(&s,&syntax);
    else {
        assert(argc == 4);
        unsigned pad = (unsigned)strtoul(argv[1],NULL,10), visits = (unsigned)strtoul(argv[2],NULL,10);
        bool edit = strcmp(argv[3],"edit") == 0;
        assert(!edit || pad > 0u);
        measure(&s,&syntax,pad,visits,edit);
    }
    space_free(&s);
    term_universe_free(&u);
    arena_free(&retained);
    arena_free(&syntax);
    symbol_table_free(&symbols);
    return 0;
}
