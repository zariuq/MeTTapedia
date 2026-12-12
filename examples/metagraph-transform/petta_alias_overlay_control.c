/* Keep the same alias answers while changing the backing module instance.
 * The ordinary catalogue sees an actual module-ownership overlay. */
#include "atom.h"
#include "checked.h"
#include "parser.h"
#include "petta-retained-opening-book.h"
#include "petta_program.h"
#include "space.h"
#include "symbol.h"

#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static AtomId parsed(TermUniverse *universe, const char *text) {
    AtomId *ids = NULL;
    assert(parse_metta_text_ids(text, universe, &ids) == 1 && ids);
    AtomId result = ids[0];
    free(ids);
    assert(result != CETTA_ATOM_ID_NONE);
    return result;
}

static bool consume_same(Atom *body, const Bindings *bindings, void *count) {
    (void)bindings;
    assert(atom_is_symbol(body, "same"));
    ++*(unsigned *)count;
    return true;
}

typedef struct {
    const Space *owner;
    CettaIndex local, composed;
} Expected;

static void check_origins(Space *view, PettaCandidateSnapshotLease *lease,
                          const Expected *expected, size_t count,
                          PeoBookEntryState when, bool missing) {
    assert(lease->len == count && petta_program_candidate_snapshot_lease_pin(lease));
    for (size_t i = 0u; i < count; ++i) {
        PeoAliasOrigin actual = {0};
        PeoBookVerdict grade = PEO_BOOK_MISSING;
        PeoBookEntryState state = PEO_ENTRY_UNMARKED;
        assert(peo_book_alias_check(lease->storage, false, i, &lease->items[i],
                                    space_read_token(view), &state, &actual, &grade));
        assert(state == when && grade == (missing ? PEO_BOOK_MISSING : PEO_BOOK_SAME));
        if (!missing) {
            assert(actual.member == space_instance_id(expected[i].owner) &&
                   actual.local == expected[i].local && actual.composed == expected[i].composed);
            if (when == PEO_ENTRY_CURRENT) {
                SpaceReadToken live = space_read_token(expected[i].owner);
                assert(actual.revision == live.revision && actual.prefix == live.prefix_epoch);
            }
        }
    }
}

static void require_lease(Space *view, SymbolId head, unsigned forms, size_t length,
                          PettaCandidateSnapshotLease *lease) {
    bool ok = petta_rule_snapshot_lease(view, head, forms, lease);
    if (!ok || lease->len != length) {
        fprintf(stderr, "alias lease returned %zu (success %d), expected %zu in the view\n",
                lease->len, (int)ok, length);
        for (CettaIndex i = 0u; i < space_view_length64(view); ++i) {
            Atom *atom = space_view_get_at64(view, i);
            if (atom)
                atom_print(atom, stderr);
            fputc('\n', stderr);
        }
    }
    assert(ok && lease->len == length);
}

static void nested_control(TermUniverse *universe, Arena *arena, SymbolId head,
                           unsigned forms, AtomId alias, AtomId rule, Atom *query,
                           bool check, bool fault) {
    Space base, inner, outer, view, above_view, linked, replacement;
    AtomId prefix = parsed(universe, "(= (overlay-right token) imported)");
    AtomId pad = parsed(universe, "(overlay-gap data)");
    AtomId tail = parsed(universe, "(overlay-tail data)");
    space_init_with_universe(&base, universe);
    space_init_with_universe(&replacement, universe);
    space_init_with_universe(&linked, universe);
    space_add_atom_id(&base, prefix);
    space_add_atom_id(&base, pad);
    assert(space_mark_imported_prefix(&base));
    space_add_atom_id(&base, alias);
    space_add_atom_id(&base, pad);
    for (unsigned i = 0u; i != 3u; ++i)
        space_add_atom_id(&base, rule);
    space_add_atom_id(&base, tail);
    space_init_overlay(&inner, &base);
    assert(space_remove_atom_id(&inner, pad) && space_remove_atom_id(&inner, tail));
    assert(inner.overlay_base == &base && inner.overlay_removed_base_len == 1u &&
           inner.overlay_removed_base_indices[0] == 3u && inner.overlay_base_visible_len == 7u);
    space_add_atom_id(&inner, rule);
    space_init_overlay(&outer, &inner);
    assert(space_remove_atom_id(&outer, rule));
    assert(outer.overlay_base == &inner && outer.overlay_removed_base_len == 1u &&
           outer.overlay_removed_base_indices[0] == 3u);
    space_add_atom_id(&outer, pad);
    space_add_atom_id(&outer, rule);
    space_add_atom_id(&linked, pad);
    assert(space_add_dependency(&linked, &outer));
    assert(space_init_module_own_view(&view, &outer));
    space_init_overlay(&above_view, &view);

    PettaCandidateSnapshotLease before = {0}, from_link = {0}, after = {0}, inherited_before = {0};
    cetta_shared_transition_scope_enter();
    require_lease(&view, head, forms, 4u, &before);
    require_lease(&linked, head, forms, 4u, &from_link);
    require_lease(&above_view, head, forms, 4u, &inherited_before);
    cetta_shared_transition_scope_leave();
    const Expected unwrapped[] = {{&base, 5u, 1u}, {&base, 6u, 2u},
                                  {&inner, 0u, 3u}, {&outer, 1u, 5u}};
    const Expected linked_slots[] = {{&base, 5u, 2u}, {&base, 6u, 3u},
                                     {&inner, 0u, 4u}, {&outer, 1u, 6u}};
    if (check) {
        check_origins(&view, &before, unwrapped, 4u, PEO_ENTRY_CURRENT, fault);
        check_origins(&linked, &from_link, linked_slots, 4u, PEO_ENTRY_CURRENT, fault);
        check_origins(&above_view, &inherited_before, unwrapped, 4u, PEO_ENTRY_CURRENT, fault);
    }

    /* A new backing word with identical written equations gives a new
     * selection; the prior lease must retain its old physical coordinates. */
    space_add_atom_id(&replacement, alias);
    for (unsigned i = 0u; i != 4u; ++i) {
        if (i == 3u)
            space_add_atom_id(&replacement, pad);
        space_add_atom_id(&replacement, rule);
    }
    SpaceReadToken top = space_read_token(&above_view);
    assert(space_module_own_view_select(&view, &replacement));
    assert(space_read_token(&above_view).revision == top.revision &&
           !space_read_token_matches_live_space(top, &above_view));
    require_lease(&view, head, forms, 4u, &after);
    const Expected replaced[] = {{&replacement,1u,1u}, {&replacement,2u,2u},
                                 {&replacement,3u,3u}, {&replacement,5u,5u}};
    if (check) {
        check_origins(&view, &after, replaced, 4u, PEO_ENTRY_CURRENT, fault);
        check_origins(&view, &before, unwrapped, 4u, PEO_ENTRY_PAST, fault);
        check_origins(&above_view, &inherited_before, unwrapped, 4u, PEO_ENTRY_PAST, fault);
    }
    unsigned answers = 0u;
    for (size_t i = 0; i < 4u; ++i) {
        assert(atom_eq(before.items[i].equation, after.items[i].equation));
        assert(space_alias_query_equation_visit(&view, before.items[i].equation, query,
                    forms, arena, consume_same, &answers) == 1u);
        assert(space_alias_query_equation_visit(&view, after.items[i].equation, query,
                    forms, arena, consume_same, &answers) == 1u);
    }
    assert(answers == 8u);
    petta_program_candidate_snapshot_lease_release(&after);
    petta_program_candidate_snapshot_lease_release(&from_link);
    petta_program_candidate_snapshot_lease_release(&before);
    petta_program_candidate_snapshot_lease_release(&inherited_before);
    space_free(&above_view);
    space_free(&view);
    space_free(&linked);
    space_free(&outer);
    space_free(&inner);
    space_free(&base);
    space_free(&replacement);
}

int main(void) {
    Arena persistent;
    SymbolTable symbols;
    VarInternTable variables;
    TermUniverse universe;
    Space base, replacement, view;
    arena_init(&persistent);
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &persistent);
    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    var_intern_init(&variables);
    g_symbols = &symbols;
    g_var_intern = &variables;
    bool check = CETTA_CHECK_ACTIVE(CETTA_CHECK_EVALUATOR_PETTA_ORDINARY_OPENING);
    const char *fault_name = getenv("CETTA_PETTA_ORDINARY_CHECK_FAULT");
    bool fault = fault_name && !strcmp(fault_name, "alias-equal-landing");
    space_init_with_universe(&base, &universe);
    space_init_with_universe(&replacement, &universe);
    AtomId alias = parsed(&universe, "(=e overlay-left overlay-right)");
    AtomId rule = parsed(&universe, "(= (overlay-right token) same)");
    space_add_atom_id(&base, alias);
    space_add_atom_id(&base, rule);
    space_add_atom_id(&replacement, alias);
    space_add_atom_id(&replacement, rule);
    assert(space_init_module_own_view(&view, &base) && view.overlay_base == &base);
    uint64_t original_owner = space_instance_id(view.overlay_base);

    SymbolId head = symbol_intern_cstr(&symbols, "overlay-left");
    unsigned forms = CETTA_RULE_SYNTAX_ORDINARY | CETTA_RULE_SYNTAX_EQUATIONAL_ALIAS;
    PettaCandidateSnapshotLease first = {0}, second = {0};
    assert(petta_rule_snapshot_lease(&view, head, forms, &first));
    assert(space_module_own_view_select(&view, &replacement));
    assert(view.overlay_base == &replacement && space_instance_id(view.overlay_base) != original_owner);
    assert(petta_rule_snapshot_lease(&view, head, forms, &second));
    assert(first.len == 1u && second.len == 1u &&
           first.items[0].occurrence.logical_index == 0u &&
           second.items[0].occurrence.logical_index == 0u &&
           first.items[0].occurrence.read.instance_id == second.items[0].occurrence.read.instance_id &&
           first.items[0].occurrence.read.revision < second.items[0].occurrence.read.revision &&
           atom_eq(first.items[0].equation, second.items[0].equation));
    if (check) {
        const Expected old[] = {{&base, 1u, 1u}}, next[] = {{&replacement, 1u, 1u}};
        check_origins(&view, &first, old, 1u, PEO_ENTRY_PAST, false);
        check_origins(&view, &second, next, 1u, PEO_ENTRY_CURRENT, false);
    }
    petta_program_candidate_snapshot_lease_release(&second);
    petta_program_candidate_snapshot_lease_release(&first);
    space_free(&view);
    space_free(&replacement);

    /* Mask different inherited equations whose heads have the same key.
     * The seen candidate rank and answer agree while their base positions
     * differ, even with no change to the alias declaration. */
    AtomId literal = parsed(&universe, "(= (overlay-left token) same)");
    space_add_atom_id(&base, literal);
    Space hide_right, hide_left;
    space_init_overlay(&hide_right, &base);
    space_init_overlay(&hide_left, &base);
    assert(space_remove_atom_id(&hide_right, rule));
    assert(space_remove_atom_id(&hide_left, literal));
    assert(hide_right.overlay_base == &base && hide_left.overlay_base == &base);
    assert(hide_right.overlay_removed_base_len == 1u &&
           hide_right.overlay_removed_base_indices[0] == 1u);
    assert(hide_left.overlay_removed_base_len == 0u && hide_left.overlay_base_visible_len == 2u);
    assert(space_get_atom_id_at64(&hide_right, 1u) == literal &&
           space_get_atom_id_at64(&hide_left, 1u) == rule);
    Atom *query = term_universe_get_atom(&universe, parsed(&universe, "(overlay-left token)"));
    assert(petta_rule_snapshot_lease(&hide_right, head, forms, &first));
    assert(petta_rule_snapshot_lease(&hide_left, head, forms, &second));
    assert(first.len == 1u && second.len == 1u &&
           first.items[0].occurrence.logical_index == 0u &&
           second.items[0].occurrence.logical_index == 0u &&
           !atom_eq(first.items[0].equation, second.items[0].equation));
    unsigned answers = 0u;
    assert(space_alias_query_equation_visit(&hide_right, first.items[0].equation, query,
                                             forms, &persistent, consume_same, &answers) == 1u);
    assert(space_alias_query_equation_visit(&hide_left, second.items[0].equation, query,
                                             forms, &persistent, consume_same, &answers) == 1u);
    assert(answers == 2u);
    if (check) {
        const Expected right[] = {{&base, 2u, 1u}}, left[] = {{&base, 1u, 1u}};
        check_origins(&hide_right, &first, right, 1u, PEO_ENTRY_CURRENT, false);
        check_origins(&hide_left, &second, left, 1u, PEO_ENTRY_CURRENT, false);
    }
    petta_program_candidate_snapshot_lease_release(&second);
    petta_program_candidate_snapshot_lease_release(&first);
    space_free(&hide_left);
    space_free(&hide_right);
    nested_control(&universe, &persistent, head, forms, alias, rule, query, check, fault);
    space_free(&base);
    term_universe_free(&universe);
    arena_free(&persistent);
    var_intern_free(&variables);
    symbol_table_free(&symbols);
    g_var_intern = NULL;
    g_symbols = NULL;
    puts("PASS: nested masked aliases and redirected module-own views preserve equal answers");
    return 0;
}
