/* A structural HE equation fixture. Capture actual per-candidate results at
 * their original emission. This does not install a runtime callback or run
 * an equation's body. Declaration-order traversal is explicit here. */
#include "space.h"
#include "space_match_backend.h"
#include "symbol.h"
#include <assert.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    SpaceEquationOccurrenceId origin;
    Atom *body;
    Atom *caller_image;
} Offer;

typedef struct {
    Arena *owner;
    Atom *caller;
    SpaceEquationOccurrenceId visiting;
    Offer word[4];
    size_t count;
} Capture;

static bool original(Atom *body, const Bindings *bindings, void *ctx) {
    Capture *c = ctx;
    assert(c->count < sizeof(c->word) / sizeof(*c->word));
    Atom *image = bindings_apply_if_vars(bindings, c->owner, c->caller);
    c->word[c->count++] = (Offer){c->visiting, atom_deep_copy(c->owner, body),
                                  atom_deep_copy(c->owner, image)};
    return true;
}

static Atom *app(Arena *a, Atom *f, Atom *x, Atom *y) {
    Atom *fields[] = {f,x,y};
    return atom_expr(a,fields,3u);
}

static void check_body(Offer o, Atom *tag, Atom *fixed) {
    Atom *b = o.body;
    assert(b && b->kind == ATOM_EXPR && b->expr.len == 3u);
    assert(atom_eq(b->expr.elems[0],tag) && atom_eq(o.caller_image,fixed));
    assert(b->expr.elems[1]->kind == ATOM_VAR && b->expr.elems[2]->kind == ATOM_VAR);
    assert(var_id_eq(b->expr.elems[1]->var_id,b->expr.elems[2]->var_id));
}

static void check(TermUniverseStoreFormat format, bool indexed, bool wire) {
    TermUniverse u;
    Arena storage,syntax,scratch,retained;
    arena_init(&storage); arena_init(&syntax); arena_init(&scratch); arena_init_detached(&retained);
    assert(term_universe_init_with_store_format(&u,format));
    term_universe_set_persistent_arena(&u,&storage);
    Space s;
    space_init_with_universe(&s,&u);
    assert(space_match_backend_try_set(&s,indexed ? SPACE_ENGINE_NATIVE_CANDIDATE_EXACT : SPACE_ENGINE_NATIVE));
    SymbolId head = symbol_intern_cstr(g_symbols,"retry-origin-f");
    Atom *f = atom_symbol_id(&syntax,head), *eq = atom_symbol_id(&syntax,g_builtin_syms.equals);
    Atom *local = atom_var(&syntax,"local"), *caller = atom_var(&syntax,"caller");
    Atom *fixed = atom_symbol(&syntax,"fixed"), *tag = atom_symbol(&syntax,"saved");
    Atom *want = atom_symbol(&syntax,"wanted");
    Atom *lhs = app(&syntax,f,atom_var(&syntax,"x"),fixed);
    Atom *schema = app(&syntax,eq,lhs,app(&syntax,tag,local,local));
    Atom *miss = app(&syntax,eq,app(&syntax,f,fixed,fixed),fixed);
    Atom *new_tag = atom_symbol(&syntax,"new-result");
    Atom *replacement = app(&syntax,eq,lhs,new_tag);
    Atom *query = app(&syntax,f,want,caller);
    Atom *atoms[] = {fixed,miss,schema,tag,schema};
    AtomId ids[5];
    for (size_t n=0; n<5; n++) ids[n] = term_universe_store_atom_id(&u,NULL,atoms[n]);
    assert(ids[2] == ids[4] && ids[2] != CETTA_ATOM_ID_NONE);
    assert(space_add_atom_ids_batch(&s,ids,5u));
    Capture c = {.owner=&retained,.caller=caller};
    SpaceEquationCursor equations;
    assert(space_equation_cursor_init(&s,head,&equations));
    size_t candidates = 0;
    for (;;) {
        SpaceEquationOccurrence occ;
        SpaceEquationCursorStep step = space_rule_cursor_read(&equations,&occ);
        if (step == SPACE_EQUATION_CURSOR_END) break;
        assert(step == SPACE_EQUATION_CURSOR_ITEM);
        c.visiting = occ.id;
        size_t before = c.count;
        CettaCount emitted = query_equation_visit(occ.equation,query,&scratch,original,&c);
        assert(emitted == c.count-before);
        candidates++;
    }
    assert(candidates == 3 && c.count == 2);
    assert(c.word[0].origin.logical_index == 2 && c.word[1].origin.logical_index == 4);
    check_body(c.word[0],tag,fixed); check_body(c.word[1],tag,fixed);
    VarId first_local = c.word[0].body->expr.elems[1]->var_id;
    VarId pending_local = c.word[1].body->expr.elems[1]->var_id;
    assert(!var_id_eq(first_local,pending_local));
    /* Local bag only: the API takes ownership of these validated positions.
     * The revision-qualified declaration and the retained cursor have
     * different lifetime contracts. */
    CettaIndex *selected = malloc(2*sizeof(*selected));
    assert(selected);
    selected[0]=c.word[0].origin.logical_index; selected[1]=c.word[1].origin.logical_index;
    SpaceOccurrenceCursor pin,continuation;
    assert(space_occurrence_cursor_init_positions(&s,selected,2,&pin));
    CettaIndex rank;
    AtomId term;
    assert(space_occurrence_cursor_next_id(&pin,&rank,&term) == SPACE_OCCURRENCE_CURSOR_ITEM && rank==2 && term==ids[2]);
    assert(space_occurrence_cursor_clone(&pin,&continuation));
    space_occurrence_cursor_release(&pin);
    arena_free(&scratch);
    assert(cetta_frame_identity_retain(pending_local.epoch));
    cetta_frame_identity_release(pending_local.epoch);

    const uint8_t mask[] = {0,0,0,0,1};
    CettaCount removed;
    assert(space_remove_occurrence_mask_stable(&s,mask,5,&removed) && removed==1);
    AtomId change = term_universe_store_atom_id(&u,NULL,replacement);
    space_add_atom_id(&s,change);
    assert(space_get_atom_id_at64(&s,4) == change && change != ids[4]);
    SpaceEquationOccurrence invalid;
    assert(!space_equation_occurrence_resolve(c.word[1].origin,&invalid));
    assert(space_remove_occurrence_mask_stable(&s,mask,5,&removed) && removed==1);
    space_add_atom_id(&s,ids[4]);
    assert(space_get_atom_id_at64(&s,4) == ids[4]);
    assert(!space_equation_occurrence_resolve(c.word[1].origin,&invalid));
    assert(space_occurrence_cursor_next_id(&continuation,&rank,&term) == SPACE_OCCURRENCE_CURSOR_ITEM && rank==4 && term==ids[4]);
    assert(space_occurrence_cursor_next_id(&continuation,NULL,NULL) == SPACE_OCCURRENCE_CURSOR_END);
    space_occurrence_cursor_release(&continuation);
    /* A new lookup sees the same two printed alternatives, but it opens
     * two new scopes. It is an independent control, not the original retry. */
    Arena later;
    arena_init(&later);
    QueryResults next;
    query_results_init(&next);
    query_equations(&s,query,&later,&next);
    assert(next.len==2);
    for (size_t n=0; n<next.len; n++) {
        Atom *b = next.items[n].result;
        check_body((Offer){.body=b,.caller_image=bindings_apply_if_vars(&next.items[n].bindings,&later,caller)},tag,fixed);
        assert(!var_id_eq(b->expr.elems[1]->var_id,pending_local));
    }
    query_results_free(&next);
    arena_free(&later);
    check_body(c.word[1],tag,fixed);
    assert(var_id_eq(c.word[1].body->expr.elems[1]->var_id,pending_local));
    if (wire) {
        printf("{\"wide\":%s,\"indexed\":%s,\"offers\":[",
               format == TERM_UNIVERSE_STORE_FORMAT_WIDE64_V1 ? "true" : "false",
               indexed ? "true" : "false");
        for (size_t n=0; n<c.count; n++) {
            Offer o=c.word[n];
            VarId x=o.body->expr.elems[1]->var_id, y=o.body->expr.elems[2]->var_id;
            printf("%s{\"ordinal\":%zu,\"rank\":%" PRIu64 ",\"savedHead\":%s,\"fixedCaller\":%s,"
                   "\"locals\":[\"native:%" PRIu64 ":%" PRIu64 "\",\"native:%" PRIu64 ":%" PRIu64 "\"]}",
                   n ? "," : "",n,(uint64_t)o.origin.logical_index,
                   atom_eq(o.body->expr.elems[0],tag) ? "true" : "false",
                   atom_eq(o.caller_image,fixed) ? "true" : "false",
                   x.epoch.word,x.base,y.epoch.word,y.base);
        }
        puts("]}");
    }
    space_free(&s); term_universe_free(&u);
    assert(cetta_frame_identity_retain(pending_local.epoch));
    cetta_frame_identity_release(pending_local.epoch);
    arena_free(&retained); arena_free(&syntax); arena_free(&storage);
}

int main(int argc, char **argv) {
    bool wire = argc == 2 && strcmp(argv[1],"--json")==0;
    if (argc != 1 && !wire) return 2;
    SymbolTable symbols;
    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols,&g_builtin_syms);
    g_symbols=&symbols;
    for (int wide=0; wide<2; wide++) for (int exact=0; exact<2; exact++)
        check(wide ? TERM_UNIVERSE_STORE_FORMAT_WIDE64_V1 : TERM_UNIVERSE_STORE_FORMAT_COMPACT32_V1,exact != 0,wire);
    symbol_table_free(&symbols);
    if (!wire) puts("4 configurations: original binding image and fresh body, stale revision, retained clone and new lookup passed");
    return 0;
}
