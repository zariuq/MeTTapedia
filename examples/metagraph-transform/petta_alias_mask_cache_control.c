/* A change to data can move an alias across an overlay's fixed mask. */
#include "atom.h"
#include "parser.h"
#include "petta_program.h"
#include "space.h"
#include "space_alias.h"
#include "symbol.h"

#include <assert.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static AtomId id(TermUniverse *u, const char *syntax) {
    AtomId *out = NULL;
    assert(parse_metta_text_ids(syntax, u, &out) == 1 && out);
    AtomId result = *out;
    free(out);
    return result;
}

static PettaCandidateSnapshotLease acquire(Space *s, SymbolId head) {
    PettaCandidateSnapshotLease lease = {0};
    assert(petta_rule_snapshot_lease(s, head,
        CETTA_RULE_SYNTAX_ORDINARY | CETTA_RULE_SYNTAX_EQUATIONAL_ALIAS, &lease));
    return lease;
}

static size_t offers(Space *s, SymbolId head) {
    PettaCandidateSnapshotLease lease = acquire(s, head);
    size_t count = lease.len;
    petta_program_candidate_snapshot_lease_release(&lease);
    return count;
}

static bool consume(Atom *body, const Bindings *bindings, void *count) {
    (void)bindings;
    assert(atom_is_symbol(body, "same"));
    ++*(unsigned *)count;
    return true;
}

static bool unavailable_on_retry(Space *space, Arena *arena, Atom *query,
                                 const PettaCandidateSnapshotLease *held, bool found_before) {
    assert(held->len == (size_t)found_before);
    if (!found_before)
        return true;
    unsigned answers = 0u;
    return space_alias_query_equation_visit(space, held->items[0].equation, query,
        CETTA_RULE_SYNTAX_ORDINARY | CETTA_RULE_SYNTAX_EQUATIONAL_ALIAS,
        arena, consume, &answers) == 0u && answers == 0u;
}

static Space *layered(Space *inner, Space *outer, Space *own, unsigned layers) {
    if (layers == 0u)
        return inner;
    space_init_overlay(outer, inner);
    CettaCount size = space_length64(inner);
    assert(size >= 2u);
    CettaIndex masked = size - 2u; /* An interior position, not a tail truncation. */
    AtomId removed = space_get_atom_id_at64(inner, masked);
    assert(space_remove_atom_id(outer, removed));
    assert(outer->overlay_removed_base_len == 1u &&
           outer->overlay_removed_base_indices[0] == masked);
    if (layers == 1u)
        return outer;
    assert(space_init_module_own_view(own, outer));
    return own;
}

static bool test(TermUniverse *u, Arena *arena, bool found_before, unsigned layers, unsigned form) {
    Space base, warmed, cold, warm_link, cold_link, warm_outer, cold_outer, warm_own, cold_own;
    AtomId p = id(u, "(unrelated-pad before)");
    AtomId filler = id(u, "(unrelated-pad filler)");
    AtomId q = id(u, "(unrelated-pad after)");
    const char *const forms[] = {"(=e masked-apple masked-fruit)",
        "(=e> masked-apple masked-fruit)", "(=e< masked-apple masked-fruit)"};
    AtomId alias = id(u, forms[form]);
    space_init_with_universe(&base, u);
    space_add_atom_id(&base, p);
    space_add_atom_id(&base, found_before ? filler : alias);
    space_add_atom_id(&base, found_before ? alias : filler);
    space_add_atom_id(&base, id(u, "(= (masked-fruit token) same)"));
    space_add_atom_id(&base, id(u, "(unrelated-pad interior)"));
    space_add_atom_id(&base, q);
    space_init_overlay(&warmed, &base);
    assert(space_remove_atom_id(&warmed, found_before ? filler : alias));
    assert(warmed.overlay_removed_base_len == 1 && warmed.overlay_removed_base_indices[0] == 1u);
    Space *warm_view = layered(&warmed, &warm_outer, &warm_own, layers);
    space_init_with_universe(&warm_link, u);
    assert(space_add_dependency(&warm_link, warm_view));
    Atom *a = term_universe_get_atom(u, id(u, "masked-apple"));
    Atom *b = term_universe_get_atom(u, id(u, "masked-fruit"));
    assert(space_alias_same(warm_view, arena, a, b) == found_before);
    assert(space_alias_same(&warm_link, arena, a, b) == found_before);
    PettaCandidateSnapshotLease held = acquire(warm_view, a->sym_id);
    PettaCandidateSnapshotLease held_link = acquire(&warm_link, a->sym_id);
    assert(petta_program_candidate_snapshot_lease_pin(&held) &&
           petta_program_candidate_snapshot_lease_pin(&held_link) &&
           held.len == (size_t)found_before && held_link.len == held.len);
    uint64_t eq = space_equational_revision(&base);
    uint64_t epoch = space_overlay_dependency_epoch(warm_view);
    uint64_t revision = space_revision(warm_view);
    const uint8_t remove_first[] = {1, 0, 0, 0, 0, 0};
    CettaCount removed = 0u;
    assert(space_remove_occurrence_mask_stable(&base, remove_first, 6u, &removed) && removed == 1u);
    space_add_atom_id(&base, p); /* Restore width without touching the aliases. */
    assert(space_equational_revision(&base) == eq && space_overlay_dependency_epoch(warm_view) != epoch &&
           space_revision(warm_view) == revision);
    assert(space_length64(&base) == 6u && space_length64(&warmed) == 5u);

    space_init_overlay(&cold, &base);
    assert(space_remove_atom_id(&cold, found_before ? alias : filler));
    Space *cold_view = layered(&cold, &cold_outer, &cold_own, layers);
    space_init_with_universe(&cold_link, u);
    assert(space_add_dependency(&cold_link, cold_view));
    assert(space_length64(warm_view) == space_length64(cold_view));
    for (CettaIndex i = 0u; i < space_length64(warm_view); ++i)
        assert(space_get_atom_id_at64(warm_view, i) == space_get_atom_id_at64(cold_view, i));
    bool reused = space_alias_same(warm_view, arena, a, b);
    bool rebuilt = space_alias_same(cold_view, arena, a, b);
    assert(rebuilt != found_before);
    bool linked_reuse = space_alias_same(&warm_link, arena, a, b);
    bool linked_rebuild = space_alias_same(&cold_link, arena, a, b);
    assert(linked_rebuild == rebuilt);
    size_t direct = offers(warm_view, a->sym_id), linked = offers(&warm_link, a->sym_id);
    assert(offers(cold_view, a->sym_id) == (size_t)rebuilt && offers(&cold_link, a->sym_id) == (size_t)rebuilt);
    Atom *query = term_universe_get_atom(u, id(u, "(masked-apple token)"));
    bool retired_direct = unavailable_on_retry(warm_view, arena, query, &held, found_before);
    bool retired_link = unavailable_on_retry(&warm_link, arena, query, &held_link, found_before);
    if (layers || form)
        printf("layers %u, form %u, ", layers, form);
    printf("%s: mask %d/%d (%zu candidates), linked mask %d/%d (%zu candidates)\n",
           found_before ? "newly hidden" : "newly revealed", reused, rebuilt, direct,
           linked_reuse, linked_rebuild, linked);
    petta_program_candidate_snapshot_lease_release(&held_link);
    petta_program_candidate_snapshot_lease_release(&held);
    space_free(&cold_link);
    space_free(&warm_link);
    if (layers > 1u) {
        space_free(&cold_own);
        space_free(&warm_own);
    }
    if (layers > 0u) {
        space_free(&cold_outer);
        space_free(&warm_outer);
    }
    space_free(&cold);
    space_free(&warmed);
    space_free(&base);
    return reused == rebuilt && linked_reuse == linked_rebuild &&
           direct == (size_t)rebuilt && linked == (size_t)rebuilt &&
           retired_direct && retired_link;
}

int main(int argc, char **argv) {
    assert(argc == 1 || (argc == 2 && !strcmp(argv[1], "--layers")));
    TermUniverse u;
    SymbolTable symbols;
    VarInternTable variables;
    Arena arena;
    arena_init(&arena);
    term_universe_init(&u);
    term_universe_set_persistent_arena(&u, &arena);
    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    var_intern_init(&variables);
    g_symbols = &symbols;
    g_var_intern = &variables;
    bool exact = true;
    for (unsigned form = 0u; form <= (argc == 1 ? 0u : 2u); ++form) {
        for (unsigned level = 0u; level <= (argc == 1 ? 0u : 2u); ++level) {
            bool reveal = test(&u, &arena, false, level, form);
            bool hide = test(&u, &arena, true, level, form);
            exact = exact && reveal && hide;
        }
    }
    term_universe_free(&u);
    arena_free(&arena);
    var_intern_free(&variables);
    symbol_table_free(&symbols);
    return exact ? 0 : 1;
}
