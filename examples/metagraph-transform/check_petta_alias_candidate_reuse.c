/* Distinguish candidate-list reuse from equality of guest results. */
#include "atom.h"
#include "parser.h"
#include "petta_program.h"
#include "space.h"
#include "space_theory.h"
#include "symbol.h"

#include <assert.h>
#include <stdio.h>
#include <stdlib.h>

static AtomId post(Space *space, PettaProgram *program, Arena *arena, const char *syntax) {
    AtomId *ids = NULL;
    assert(parse_metta_text_ids(syntax, space->native.universe, &ids) == 1 && ids);
    AtomId id = ids[0];
    free(ids);
    Atom *atom = term_universe_get_atom(space->native.universe, id);
    assert(atom);
    const PettaPlanNode *plan = petta_program_admits_equation(program, atom)
        ? petta_program_plan_dynamic_add(program, atom) : NULL;
    space_add_atom_id(space, id);
    assert(petta_program_observe_addition(program, space, arena, atom, plan));
    return id;
}

static void check_word(const PettaCandidateSnapshotLease *lease,
                       const char *const *expected, size_t count) {
    assert(lease->len == count);
    for (size_t i = 0u; i < count; ++i) {
        Atom *eq = lease->items[i].equation;
        assert(eq && eq->kind == ATOM_EXPR && eq->expr.len == 3u);
        if (!atom_is_symbol(eq->expr.elems[2], expected[i])) {
            fprintf(stderr, "position %zu in a word of %zu: expected %s, got ", i, count, expected[i]);
            atom_print(eq->expr.elems[2], stderr);
            fputc('\n', stderr);
            abort();
        }
    }
}

static PettaCandidateSnapshotLease read_word(
        PettaProgram *program, Space *space, SymbolId head,
        const char *const *expected, size_t count, bool hit) {
    PettaCandidateSnapshotLease lease = {0};
    PettaCandidateSnapshotStats stats = {0};
    assert(petta_program_candidate_snapshot_lease_profiled(
        program, space, head, &lease, &stats));
    if (stats.cache_hits != (uint64_t)hit) {
        fprintf(stderr, "expected %s; got %llu cache hits and %zu offered occurrences\n",
                hit ? "reuse" : "a fresh selection",
                (unsigned long long)stats.cache_hits, lease.len);
        abort();
    }
    if (hit)
        assert(stats.live_occurrences_scanned == 0u);
    check_word(&lease, expected, count);
    return lease;
}

static void test_family(TermUniverse *universe, Arena *arena, SymbolId head,
                        const char *other_alias, bool precise) {
    unsigned forms = CETTA_RULE_SYNTAX_ORDINARY | CETTA_RULE_SYNTAX_DIRECTIONAL |
                     CETTA_RULE_SYNTAX_EQUATIONAL_ALIAS;
    PettaProgram *program = petta_program_new_with_rules(forms);
    assert(program);
    Space space;
    space_init_with_universe(&space, universe);
    post(&space, program, arena, "(= (apple token) old)");
    post(&space, program, arena, "(= (pear token) peer)");
    post(&space, program, arena, "(= (nectarine token) other)");

    /* Exercise the enabled head clock from the first catalogue. */
    SpaceHeadClockStamp warm = {0};
    assert(space_theory_head_clock_capture(
        &space, head, SPACE_THEORY_ROLE_RULES | SPACE_THEORY_ROLE_ALIAS, &warm));
    const char *const only[] = {"old"};
    PettaCandidateSnapshotLease before = read_word(program, &space, head, only, 1u, false);
    AtomId aliases = post(&space, program, arena, "(=e apple pear)");
    if (other_alias)
        post(&space, program, arena, other_alias);
    const char *const pair[] = {"old", "peer"};
    PettaCandidateSnapshotLease retained = read_word(program, &space, head, pair, 2u, false);
    PettaCandidateSnapshotLease repeated = read_word(program, &space, head, pair, 2u, true);
    assert(repeated.storage == retained.storage);
    petta_program_candidate_snapshot_lease_release(&repeated);

    /* Appending a clause outside the known symbol class need not scan. */
    post(&space, program, arena, "(= (nectarine token) ignored)");
    PettaCandidateSnapshotLease unrelated = read_word(
        program, &space, head, pair, 2u, precise);
    assert((unrelated.storage == retained.storage) == precise);
    petta_program_candidate_snapshot_lease_release(&unrelated);

    post(&space, program, arena, "(= (pear token) peer)");
    const char *const three[] = {"old", "peer", "peer"};
    PettaCandidateSnapshotLease widened = read_word(program, &space, head, three, 3u, false);
    assert(widened.storage != retained.storage);
    petta_program_candidate_snapshot_lease_release(&widened);

    post(&space, program, arena, "(= ($fn token) wildcard)");
    /* The current prepared catalogue visits the query head and wildcard
     * entries before appending the other heads' unprepared candidates. */
    const char *const four[] = {"old", "wildcard", "peer", "peer"};
    PettaCandidateSnapshotLease wildcard = read_word(program, &space, head, four, 4u, false);
    petta_program_candidate_snapshot_lease_release(&wildcard);
    PettaProgram *cold = petta_program_new_with_rules(forms);
    assert(cold && petta_program_synchronize_space(cold, &space));
    PettaCandidateSnapshotLease cold_word = read_word(cold, &space, head, four, 4u, false);
    petta_program_candidate_snapshot_lease_release(&cold_word);
    petta_program_free(cold);

    assert(space_remove_atom_id(&space, aliases));
    const char *const reduced[] = {"old", "wildcard"};
    PettaCandidateSnapshotLease after = read_word(program, &space, head, reduced, 2u, false);
    check_word(&before, only, 1u);
    check_word(&retained, pair, 2u);
    petta_program_candidate_snapshot_lease_release(&after);
    petta_program_candidate_snapshot_lease_release(&retained);
    petta_program_candidate_snapshot_lease_release(&before);
    petta_program_free(program);
    space_free(&space);
}

int main(void) {
    Arena arena;
    TermUniverse universe;
    SymbolTable symbols;
    VarInternTable variables;
    arena_init(&arena);
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &arena);
    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    var_intern_init(&variables);
    g_symbols = &symbols;
    g_var_intern = &variables;
    SymbolId head = symbol_intern_cstr(&symbols, "apple");
    test_family(&universe, &arena, head, NULL, true);
    test_family(&universe, &arena, head, "(=e (pair fruit token) compound)", false);
    test_family(&universe, &arena, head, "(=e extra 1)", false);
    test_family(&universe, &arena, head, "(=e empty-value ())", false);
    test_family(&universe, &arena, head, "(=e pear b c d e f g h i)", false);
    term_universe_free(&universe);
    var_intern_free(&variables);
    symbol_table_free(&symbols);
    arena_free(&arena);
    puts("PASS symbol-class reuse, peer and wildcard invalidation, broad fallback, unchanged held choices");
    return 0;
}
