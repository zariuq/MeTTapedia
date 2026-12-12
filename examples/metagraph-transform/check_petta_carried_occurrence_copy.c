#include "atom.h"
#include "space.h"
#include "symbol.h"

#include <assert.h>
#include <stdio.h>

static Atom *equation(Arena *arena, Atom *var, const char *proof) {
    Atom *tag = proof
        ? atom_petta_partial_tag_with_evidence(arena, atom_symbol(arena, proof))
        : atom_internal_tag(arena, CETTA_INTERNAL_TAG_PETTA_PARTIAL);
    Atom *items[] = {atom_symbol(arena, "input")};
    Atom *args = atom_expr(arena, items, 1u);
    Atom *partial = atom_expr3(arena, tag, atom_symbol(arena, "stage"), args);
    Atom *lhs = atom_expr2(arena, atom_symbol(arena, "offer"), var);
    return atom_expr3(arena, atom_symbol(arena, "="), lhs, partial);
}

static Atom *body_evidence(const Atom *stored) {
    assert(stored && stored->kind == ATOM_EXPR && stored->expr.len == 3u);
    return atom_petta_partial_evidence(stored->expr.elems[2]);
}

static Atom *fact(Arena *arena, Atom *var, const char *proof) {
    Atom *eq = equation(arena, var, proof);
    return atom_expr3(arena, atom_symbol(arena, "slot"), var, eq->expr.elems[2]);
}

static bool same_proof(const Space *space, AtomId key, CettaIndex at, const char *name) {
    Atom *given = space_decoration_of_term(space, key, at, NULL);
    if (!name)
        return !given;
    return given && atom_is_symbol(body_evidence(given), name);
}

int main(void) {
    Arena persistent, values;
    TermUniverse universe;
    SymbolTable symbols;
    VarInternTable variables;
    Space source, overlay, target, batched;
    arena_init(&persistent);
    arena_init(&values);
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &persistent);
    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    var_intern_init(&variables);
    g_symbols = &symbols;
    g_var_intern = &variables;
    space_init_with_universe(&source, &universe);
    space_init_with_universe(&target, &universe);
    space_init_with_universe(&batched, &universe);

    CETTA_FRAME_IDENTITY_SCOPE(scope);
    CettaFrameIdentity frame;
    assert(cetta_frame_identity_scope_try(&scope, &frame));
    Atom *variable = atom_var_with_id(&values, "held",
        var_epoch_id(var_id_from_base(1u), frame));
    const char *claims[] = {NULL, "A", "B"};
    for (size_t i = 0u; i < 3u; ++i)
        assert(space_admit_atom_from_source_arena(
            &source, &persistent, &values, equation(&values, variable, claims[i])));
    AtomId key = space_get_atom_id_at64(&source, 0u);
    assert(key != CETTA_ATOM_ID_NONE && space_length64(&source) == 3u);
    /* A fresh lookup of the still-scoped input is not the stored key. */
    assert(term_universe_lookup_atom_id(&universe, equation(&values, variable, "A")) != key);
    arena_free(&values);
    arena_init(&values);
    for (size_t i = 0u; i < 3u; ++i) {
        assert(space_get_atom_id_at64(&source, i) == key);
        assert(same_proof(&source, key, i, claims[i]));
    }

    space_init_overlay(&overlay, &source);
    for (size_t i = 0u; i < 3u; ++i)
        space_add_atom_id_copy(&target, key, &overlay, i);
    AtomId unrelated = term_universe_store_atom_id(
        &universe, &persistent, atom_symbol(&values, "unrelated"));
    assert(unrelated != CETTA_ATOM_ID_NONE && unrelated != key);
    space_add_atom_id_copy(&target, unrelated, &overlay, 1u);
    assert(!space_decoration_of_term(&target, unrelated, 0u, NULL));
    space_free(&overlay);
    space_free(&source);
    assert(space_length64(&target) == 4u);
    bool copied_exact = true;
    for (size_t i = 0u; i < 3u; ++i) {
        assert(space_get_atom_id_at64(&target, i) == key);
        copied_exact = same_proof(&target, key, i, claims[i]) && copied_exact;
    }

    variable = atom_var_with_id(&values, "held",
        var_epoch_id(var_id_from_base(1u), frame));
    assert(space_admit_atom_from_source_arena(
        &batched, &persistent, &values, fact(&values, variable, NULL)));
    Atom *next[] = {fact(&values, variable, "A"), fact(&values, variable, "B")};
    assert(space_admit_atoms_batch_from_source_arena(&batched, &persistent, &values, next, 2u));
    AtomId batch_key = space_get_atom_id_at64(&batched, 0u);
    assert(batch_key != CETTA_ATOM_ID_NONE && space_length64(&batched) == 3u);
    bool batch_exact = true;
    for (size_t i = 0u; i < 3u; ++i) {
        assert(space_get_atom_id_at64(&batched, i) == batch_key);
        batch_exact = same_proof(&batched, batch_key, i, claims[i]) && batch_exact;
    }

    space_free(&batched);
    space_free(&target);
    term_universe_free(&universe);
    var_intern_free(&variables);
    symbol_table_free(&symbols);
    arena_free(&values);
    arena_free(&persistent);
    if (!copied_exact)
        fputs("known-key copy lost or substituted a carried proof\n", stderr);
    if (!batch_exact)
        fputs("prepared batch lost or reassigned a carried proof\n", stderr);
    if (!copied_exact || !batch_exact)
        return (copied_exact ? 0 : 2) + (batch_exact ? 0 : 4);
    puts("PASS ordered undecorated / A / B copies and batched holds over a shared key, after input release");
    return 0;
}
