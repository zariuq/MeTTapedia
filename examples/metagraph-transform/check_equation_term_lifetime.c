/* Replay an observation only in its original term-universe lifetime, or
 * from owned content. This test never dereferences a pre-collection pointer
 * after the guard is left; the adversarial read uses the live store API. */
#include "atom.h"
#include "symbol.h"
#include "binding/frame_identity.h"
#include "term_universe.h"
#include <assert.h>
#include <stdio.h>
#ifdef NDEBUG
#error "Run the term-lifetime controls with assertions enabled"
#endif

static void list_root(const TermUniverse *u, TermUniverseRootVisit visit, void *target, void *ctx) {
    (void)u;
    visit(target, *(const AtomId *)ctx);
}

static void check(TermUniverseStoreFormat format) {
    Arena persistent, source;
    TermUniverse u;
    arena_init_detached(&persistent);
    arena_init_detached(&source);
    assert(term_universe_init_with_store_format(&u, format));
    term_universe_set_persistent_arena(&u, &persistent);
    term_universe_set_collection_mode(&u, TERM_UNIVERSE_COLLECTION_RECLAIM);
    assert(term_universe_collect(&u, NULL));

    Atom *before = atom_int(&source, 2000001);
    Atom *after = atom_int(&source, 2000002);
    AtomId first = term_universe_store_atom_id(&u, NULL, before);
    TermUniverseRootToken token;
    assert(first != CETTA_ATOM_ID_NONE && term_universe_root_token_capture(&u, first, &token));
    term_universe_collection_inhibit_enter(&u);
    assert(!term_universe_collect(&u, NULL));
    Atom *observed = term_universe_root_token_resolve(token, &u);
    assert(observed && atom_eq(observed, before));
    int64_t copied = observed->ground.ival;
    term_universe_collection_inhibit_leave(&u);

    TermUniverseCollectionReport report;
    assert(term_universe_collect(&u, &report) && report.reclaimed == 1u);
    AtomId second = term_universe_store_atom_id(&u, NULL, after);
    assert(first == second);
    assert(term_universe_atom_id_eq(&u, first, after));
    assert(!term_universe_root_token_resolve(token, &u));
    assert(copied == 2000001);

    /* A real root can be obtained again after a later collection. A token
     * is not that root: even a surviving term can require a fresh token. */
    assert(term_universe_add_counted_root_provider(&u, list_root, &second));
    term_universe_hold_counted(&u, second);
    TermUniverseRootToken live, refreshed;
    assert(term_universe_root_token_capture(&u, second, &live));
    assert(term_universe_store_atom_id(&u, NULL, before) != CETTA_ATOM_ID_NONE);
    assert(term_universe_collect(&u, &report) && report.reclaimed == 1u);
    assert(!term_universe_root_token_resolve(live, &u));
    assert(term_universe_root_token_capture(&u, second, &refreshed));
    assert(atom_eq(term_universe_root_token_resolve(refreshed, &u), after));
    term_universe_remove_root_provider(&u, list_root, &second);
    term_universe_release_counted(&u, second);
    assert(term_universe_collect(&u, &report) && report.reclaimed == 1u);

    term_universe_free(&u);
    arena_free(&source);
    arena_free(&persistent);
}

static void check_frame(void) {
    CettaFrameIdentity a, b;
    CettaFrameIdentityParts pa, pb;
    assert(cetta_frame_identity_acquire(&a) && cetta_frame_identity_parts(a, &pa));
    cetta_frame_identity_release(a);
    assert(cetta_frame_identity_acquire(&b) && cetta_frame_identity_parts(b, &pb));
    assert(pa.handle == pb.handle && pa.generation != pb.generation);
    assert(!cetta_frame_identity_retain(a));
    assert(cetta_frame_identity_retain(b));
    cetta_frame_identity_release(b);
    cetta_frame_identity_release(b);
}

int main(void) {
    check_frame();
    SymbolTable symbols;
    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    g_symbols = &symbols;
    check(TERM_UNIVERSE_STORE_FORMAT_COMPACT32_V1);
    check(TERM_UNIVERSE_STORE_FORMAT_WIDE64_V1);
    symbol_table_free(&symbols);
    puts("recycled frame handle has distinct generations; compact and wide: recycled term ID, stale token, copy and root passed");
    return 0;
}

