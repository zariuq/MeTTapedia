/* Exercise the native publication receipts, not an edit guessed from two
 * snapshots. One ordinary bag, one writer, no evaluator continuation is
 * redirected by this probe. */
#include "space.h"
#include "space_match_backend.h"
#include "symbol.h"
#include <assert.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

typedef enum { KEEP, RECREATE, UNKNOWN, GAP } History;

static Atom *expr(Arena *a, Atom *f, Atom *x, Atom *y) {
    Atom *fields[] = {f,x,y};
    return atom_expr(a,fields,y ? 3u : 2u);
}

static void inventory(Space *s) {
    putchar('[');
    for (CettaIndex i = 0; i < space_length64(s); ++i) {
        AtomId id = space_get_atom_id_at64(s,i);
        assert(id != CETTA_ATOM_ID_NONE);
        printf("%s%" PRIu64, i ? "," : "", (uint64_t)id);
    }
    putchar(']');
}

static void receipt(Space *s, SpaceReadToken before, const SpaceStoreReceipt *got,
                    const char *verb) {
    SpaceReadToken after = space_read_token(s);
    assert(got->len > 0 && got->space_instance == before.instance_id &&
           after.instance_id == before.instance_id &&
           got->committed_revision == after.revision && before.revision < after.revision);
    printf("{\"kind\":\"%s\",\"instance\":%" PRIu64 ",\"before\":%" PRIu64
           ",\"after\":%" PRIu64 ",\"positions\":[",
           verb, got->space_instance, before.revision, got->committed_revision);
    for (CettaIndex i = 0; i < got->len; ++i) {
        if (i) putchar(',');
        if (got->positions[i] == (CettaIndex)-1) fputs("null",stdout);
        else printf("%" PRIu64,(uint64_t)got->positions[i]);
    }
    fputs("],\"values\":[",stdout);
    for (CettaIndex i = 0; i < got->len; ++i) {
        AtomId id = term_universe_lookup_atom_id(s->native.universe,got->items[i]);
        assert(id != CETTA_ATOM_ID_NONE);
        printf("%s%" PRIu64, i ? "," : "", (uint64_t)id);
    }
    fputs("],\"inventory\":",stdout);
    inventory(s);
    putchar('}');
}

typedef struct {
    Arena *owner;
    Atom *body;
} Opening;

static VarId opened_local(const Atom *body) {
    assert(body && body->kind == ATOM_EXPR && body->expr.len == 3u &&
           body->expr.elems[1]->kind == ATOM_VAR && body->expr.elems[2]->kind == ATOM_VAR &&
           var_id_eq(body->expr.elems[1]->var_id,body->expr.elems[2]->var_id));
    return body->expr.elems[1]->var_id;
}

static bool original_body(Atom *body, const Bindings *bindings, void *ctx) {
    (void)bindings;
    Opening *out = ctx;
    assert(!out->body);
    out->body = atom_deep_copy(out->owner,body);
    (void)opened_local(out->body);
    return true;
}

static void observe(TermUniverseStoreFormat format, bool exact, History h) {
    Arena storage,syntax,scratch,retained;
    arena_init(&storage); arena_init(&syntax); arena_init(&scratch);
    arena_init_detached(&retained);
    TermUniverse u;
    assert(term_universe_init_with_store_format(&u,format));
    term_universe_set_persistent_arena(&u,&storage);
    Space s;
    space_init_with_universe(&s,&u);
    assert(space_match_backend_try_set(&s,exact ? SPACE_ENGINE_NATIVE_CANDIDATE_EXACT : SPACE_ENGINE_NATIVE));

    Atom *left = atom_symbol(&syntax,"receipt-left");
    Atom *pad = atom_symbol(&syntax,"receipt-pad");
    Atom *f = atom_symbol(&syntax,"receipt-f");
    Atom *tag = atom_symbol(&syntax,"receipt-body");
    Atom *var = atom_var(&syntax,"local");
    Atom *call = expr(&syntax,f,pad,NULL);
    Atom *equation = expr(&syntax,atom_symbol_id(&syntax,g_builtin_syms.equals),
                         call,expr(&syntax,tag,var,var));
    AtomId atom = term_universe_store_atom_id(&u,NULL,equation);
    const AtomId word[] = {term_universe_store_atom_id(&u,NULL,left),
                           term_universe_store_atom_id(&u,NULL,pad), atom, atom};
    assert(space_add_atom_ids_batch(&s,word,4u));

    SpaceEquationCursor c;
    assert(space_equation_cursor_init(&s,symbol_intern_cstr(g_symbols,"receipt-f"),&c));
    SpaceEquationOccurrence a,b;
    assert(space_rule_cursor_read(&c,&a) == SPACE_EQUATION_CURSOR_ITEM && a.id.logical_index == 2u);
    assert(space_rule_cursor_read(&c,&b) == SPACE_EQUATION_CURSOR_ITEM && b.id.logical_index == 3u);
    assert(a.id.equation_id == atom && b.id.equation_id == atom);
    Opening original = {.owner = &retained};
    assert(query_equation_visit(a.equation,call,&scratch,original_body,&original) == 1);
    VarId original_local = opened_local(original.body);
    arena_free(&scratch);
    arena_init(&scratch);
    CettaIndex *selected = malloc(sizeof(*selected));
    assert(selected);
    *selected = a.id.logical_index;
    SpaceOccurrenceCursor pin;
    assert(space_occurrence_cursor_init_positions(&s,selected,1,&pin));

    const char *label = h == KEEP ? "keep" : h == RECREATE ? "recreate" : h == UNKNOWN ? "unknown" : "gap";
    SpaceReadToken entry = space_read_token(&s);
    printf("{\"case\":\"%s\",\"wide\":%s,\"exact\":%s,\"instance\":%" PRIu64
           ",\"entryRevision\":%" PRIu64 ",\"rank\":%" PRIu64 ",\"equation\":%" PRIu64
           ",\"entry\":", label, format == TERM_UNIVERSE_STORE_FORMAT_WIDE64_V1 ? "true" : "false",
           exact ? "true" : "false", entry.instance_id, entry.revision,
           (uint64_t)a.id.logical_index, (uint64_t)a.id.equation_id);
    inventory(&s);
    fputs(",\"edits\":[",stdout);

    /* A publication prepared on this prefix must not become evidence when
     * another write consumes the prefix first. */
    SpaceStoreEffect stale,effect;
    SpaceStoreReceipt stale_receipt,r;
    space_store_effect_init(&stale); space_store_effect_init(&effect);
    space_store_receipt_init(&stale_receipt); space_store_receipt_init(&r);
    CettaIndex *stale_slots = malloc(sizeof(*stale_slots));
    assert(stale_slots);
    *stale_slots = 0u;
    assert(space_store_effect_prepare_remove_positions(&stale,&s,stale_slots,1,NULL,&stale_receipt));
    if (h == UNKNOWN) {
        assert(space_store_effect_prepare_remove_one(&effect,&s,left,word[0],&r));
    } else {
        /* The sparse marks fast path refuses declaration removals. The
         * general stable mask publishes the actual ordered selection. */
        CettaIndex erased = h == RECREATE ? a.id.logical_index : b.id.logical_index;
        SpaceStoreEffect fast;
        space_store_effect_init(&fast);
        const CettaIndex rejected[] = {0u,erased};
        assert(!space_store_effect_prepare_remove_positions(&fast,&s,rejected,2,NULL,NULL));
        assert(space_length64(&s) == 4 && space_read_token(&s).revision == entry.revision);
        space_store_effect_dispose(&fast);
        uint8_t *mask = calloc(4u,1u);
        assert(mask);
        mask[0] = 1u;
        mask[erased] = 1u;
        assert(space_store_effect_prepare_remove_mask(&effect,&s,mask,4,2,NULL,&r));
    }
    assert(r.committed_revision == 0u);
    CettaCount removed = 0;
    assert(space_store_effect_publish(&effect,&r,&removed) == SPACE_STORE_PUBLISH_PUBLISHED);
    assert(removed == (h == UNKNOWN ? 1u : 2u));
    assert(atom_eq(r.items[0],left));
    if (h != UNKNOWN) assert(atom_eq(r.items[1],equation));
    receipt(&s,entry,&r,"remove");
    space_store_effect_dispose(&effect); space_store_receipt_dispose(&r);
    SpaceReadToken cut = space_read_token(&s);
    assert(space_store_effect_publish(&stale,&stale_receipt,&removed) == SPACE_STORE_PUBLISH_STALE &&
           removed == 0u && stale_receipt.len == 0u && stale_receipt.committed_revision == 0u &&
           space_read_token(&s).revision == cut.revision);
    space_store_effect_dispose(&stale); space_store_receipt_dispose(&stale_receipt);

    if (h == GAP) {
        /* Genuine unobserved writes with no net value change. */
        space_add_atom_id(&s,word[0]);
        assert(space_remove_atom_id(&s,word[0]));
    }
    if (h != UNKNOWN) {
        SpaceReadToken before = space_read_token(&s);
        space_store_effect_init(&effect); space_store_receipt_init(&r);
        assert(space_store_effect_prepare_add(&effect,&s,&storage,&syntax,equation,&r));
        assert(space_store_effect_publish(&effect,&r,NULL) == SPACE_STORE_PUBLISH_PUBLISHED);
        assert(r.len == 1u && atom_eq(r.items[0],equation));
        putchar(',');
        receipt(&s,before,&r,"append");
        space_store_effect_dispose(&effect); space_store_receipt_dispose(&r);
    }
    fputs("],\"fresh\":[",stdout);
    SpaceEquationOccurrence now;
    assert(!space_equation_occurrence_resolve(a.id,&now));
    assert(space_equation_cursor_init(&s,symbol_intern_cstr(g_symbols,"receipt-f"),&c));
    VarId previous = original_local;
    for (unsigned i = 0; i < 2; ++i) {
        assert(space_rule_cursor_read(&c,&now) == SPACE_EQUATION_CURSOR_ITEM);
        printf("%s%" PRIu64, i ? "," : "", (uint64_t)now.id.logical_index);
        assert(now.id.equation_id == atom);
        Opening fresh = {.owner = &retained};
        assert(query_equation_visit(now.equation,call,&scratch,original_body,&fresh) == 1);
        VarId local = opened_local(fresh.body);
        assert(!var_id_eq(original_local,local) && !var_id_eq(previous,local));
        previous = local;
    }
    assert(space_rule_cursor_read(&c,&now) == SPACE_EQUATION_CURSOR_END);
    CettaIndex old_rank;
    AtomId old_atom;
    assert(space_occurrence_cursor_next_id(&pin,&old_rank,&old_atom) == SPACE_OCCURRENCE_CURSOR_ITEM &&
           old_rank == a.id.logical_index && old_atom == atom);
    assert(space_occurrence_cursor_next_id(&pin,NULL,NULL) == SPACE_OCCURRENCE_CURSOR_END);
    space_occurrence_cursor_release(&pin);
    printf("],\"pinned\":%" PRIu64 ",\"reachedRevision\":%" PRIu64 "}\n",
           (uint64_t)old_rank,space_read_token(&s).revision);
    space_free(&s); term_universe_free(&u);
    assert(var_id_eq(opened_local(original.body),original_local));
    arena_free(&retained);
    arena_free(&scratch); arena_free(&syntax); arena_free(&storage);
}

int main(void) {
    SymbolTable symbols;
    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols,&g_builtin_syms);
    g_symbols = &symbols;
    for (int wide = 0; wide < 2; ++wide)
        for (int exact = 0; exact < 2; ++exact)
            for (History h = KEEP; h <= GAP; ++h)
                observe(wide ? TERM_UNIVERSE_STORE_FORMAT_WIDE64_V1 : TERM_UNIVERSE_STORE_FORMAT_COMPACT32_V1,
                        exact != 0,h);
    symbol_table_free(&symbols);
    return 0;
}
