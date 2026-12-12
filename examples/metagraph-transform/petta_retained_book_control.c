/* Direct controls for the diagnostic book, separate from the native path
 * tests. The address markers below stand for opaque live owner identities. */
#include "petta-retained-opening-book.h"
#include <assert.h>
#include <pthread.h>
#include <stdio.h>

typedef struct {
    const PettaEquationProjection *projection;
    const PettaEquationCandidate *original;
    SpaceReadToken later;
} PeoReadTrial;

static void *read_while_reused(void *argument) {
    const PeoReadTrial *trial = argument;
    for (unsigned i = 0u; i < 512u; ++i) {
        PeoBookEntryState state;
        assert(peo_book_check_linked(trial->projection, true, 0u, trial->original,
                     trial->later, &state) == PEO_BOOK_SAME && state == PEO_ENTRY_PAST);
    }
    return NULL;
}

static PeoBookEntryState entry_state(const void *owner, bool projected, size_t index,
    const PettaEquationCandidate *c, SpaceReadToken live) {
    PeoBookEntryState state;
    (void)peo_book_check_linked(owner, projected, index, c, live, &state);
    return state;
}

int main(void) {
    char source_key = 0, projection_key = 0;
    const void *address = &source_key;
    const PettaCandidateSnapshotStorage *source = address;
    address = &projection_key;
    const PettaEquationProjection *projection = address;
    Atom eq = {.kind = ATOM_SYMBOL, .sym_id = 17u};
    Atom v = {.kind = ATOM_VAR, .var_id = {.base = 2u, .epoch = {41u}}, .sym_id = 20u};
    Atom renamed = v;
    renamed.var_id.base++;
    Atom *fields[] = {&eq, &v, &v};
    Atom *other_fields[] = {&eq, &renamed, &renamed};
    Atom term = {.kind = ATOM_EXPR, .expr = {.elems = fields, .len = 3u}};
    Atom other_term = {.kind = ATOM_EXPR, .expr = {.elems = other_fields, .len = 3u}};
    PettaEquationCandidate first = {.equation = &term, .source_root = 22u,
        .occurrence = {.read = {.instance_id = 4u, .revision = 8u, .prefix_epoch = 1u},
                       .logical_index = 2u, .has_equation_id = true, .equation_id = 93u}};
    PettaEquationCandidate equal_copy = first;
    equal_copy.occurrence.logical_index = 3u;
    SpaceReadToken entry = {.instance_id = 71u, .revision = 20u, .prefix_epoch = 33u};
    SpaceReadToken newer = entry;
    ++newer.revision;
    ++newer.prefix_epoch;
    peo_book_linked_entry(source, entry);
    peo_book_linked_entry(source, newer);
    assert(entry_state(source, false, 5u, &first, entry) == PEO_ENTRY_CURRENT);
    peo_book_attest(source, 5u, &first);
    peo_book_attest(source, 9u, &equal_copy);
    PettaEquationSelectionEntry selected[] = {{.index = 5u}, {.index = 9u}};
    peo_book_project(projection, source, selected, 0u, 2u);
    assert(entry_state(projection, true, 0u, &first, entry) == PEO_ENTRY_CURRENT);
    assert(entry_state(projection, true, 0u, &first, newer) == PEO_ENTRY_PAST);
    SpaceReadToken other_root = newer;
    ++other_root.instance_id;
    assert(entry_state(projection, true, 0u, &first, other_root) == PEO_ENTRY_WRONG);
    assert(peo_book_check(projection, true, 0u, &first) == PEO_BOOK_SAME);
    assert(peo_book_check(projection, true, 1u, &equal_copy) == PEO_BOOK_SAME);
    assert(peo_book_check(projection, true, 0u, &equal_copy) == PEO_BOOK_WRONG);

    PettaEquationCandidate renamed_source = first;
    renamed_source.equation = &other_term;
    assert(peo_book_check(projection, true, 0u, &renamed_source) == PEO_BOOK_WRONG);

    peo_book_release_source(source);
    assert(peo_book_check(source, false, 5u, &first) == PEO_BOOK_MISSING);
    assert(entry_state(source, false, 5u, &first, newer) == PEO_ENTRY_UNMARKED);
    assert(entry_state(projection, true, 0u, &first, newer) == PEO_ENTRY_PAST);
    assert(peo_book_check(projection, true, 0u, &first) == PEO_BOOK_SAME);

    /* A newly published owner at the same address sees only its own receipts. */
    PettaEquationCandidate replacement = equal_copy;
    ++replacement.occurrence.read.revision;
    PeoReadTrial trial = {projection, &first, newer};
    pthread_t readers[3];
    for (unsigned i = 0u; i < 3u; ++i)
        assert(pthread_create(&readers[i], NULL, read_while_reused, &trial) == 0);
    for (unsigned i = 0u; i < 96u; ++i) {
        peo_book_release_source(source);
        peo_book_attest(source, 5u, &replacement);
    }
    for (unsigned i = 0u; i < 3u; ++i)
        assert(pthread_join(readers[i], NULL) == 0);
    assert(peo_book_check(source, false, 5u, &first) == PEO_BOOK_WRONG);
    assert(peo_book_check(source, false, 5u, &replacement) == PEO_BOOK_SAME);
    assert(peo_book_check(projection, true, 0u, &first) == PEO_BOOK_SAME);

    peo_book_release_projection(projection);
    assert(peo_book_check(projection, true, 0u, &first) == PEO_BOOK_MISSING);
    peo_book_project(projection, source, selected, 0u, 2u);
    assert(entry_state(projection, true, 0u, &first, newer) == PEO_ENTRY_UNMARKED);
    assert(peo_book_check(projection, true, 0u, &first) == PEO_BOOK_WRONG);
    assert(peo_book_check(projection, true, 1u, &equal_copy) == PEO_BOOK_MISSING);
    assert(peo_book_check(projection, true, 0u, &replacement) == PEO_BOOK_SAME);

    peo_book_release_projection(projection);
    peo_book_release_source(source);

    /* A synthetic rank is connected to its physical source before the
     * native array becomes a lease; projection and address reuse cannot
     * substitute another member at the same local offset. */
    PettaEquationCandidate alias_items[] = {first, equal_copy};
    PettaCandidateSnapshotLease pending = {
        .items = alias_items, .len = 2u, .owned_items = alias_items,
    };
    PeoAliasOrigin from_left = {17u, 3u, 1u, 1u, 4u};
    PeoAliasOrigin from_right = {18u, 3u, 1u, 1u, 7u};
    peo_book_alias_entry(&pending, entry);
    peo_book_alias_attest(&pending, 0u, &alias_items[0], from_left);
    peo_book_alias_attest(&pending, 1u, &alias_items[1], from_right);
    peo_book_alias_pin(alias_items, (PettaCandidateSnapshotStorage *)source, 2u);
    PeoAliasOrigin observed = {0};
    PeoBookEntryState when;
    PeoBookVerdict result;
    assert(peo_book_alias_check(source, false, 1u, &alias_items[1], entry,
                                &when, &observed, &result));
    assert(when == PEO_ENTRY_CURRENT && result == PEO_BOOK_SAME &&
           observed.member == from_right.member && observed.local == from_right.local);
    PettaCandidateSnapshotLease cached = {
        .items = alias_items, .len = 2u, .storage = (PettaCandidateSnapshotStorage *)source,
    };
    peo_book_note_word(&cached, entry, 19u, 9u);
    assert(peo_book_word_checked(&cached, entry, 19u, 9u));
    assert(!peo_book_word_checked(&cached, entry, 20u, 9u));
    assert(!peo_book_word_checked(&cached, entry, 19u, 13u));
    assert(!peo_book_word_checked(&cached, newer, 19u, 9u));
    peo_book_note_word(&cached, newer, 19u, 9u);
    assert(peo_book_word_checked(&cached, newer, 19u, 9u));
    assert(peo_book_alias_check(source, false, 1u, &alias_items[1], newer,
                                &when, &observed, &result));
    assert(when == PEO_ENTRY_PAST && result == PEO_BOOK_SAME &&
           observed.member == from_right.member && observed.local == from_right.local);
    PettaEquationSelectionEntry reverse[] = {{.index = 1u}, {.index = 0u}};
    peo_book_project(projection, source, reverse, 0u, 2u);
    peo_book_release_source(source);
    peo_book_alias_entry(&pending, newer); /* reused array; no attestation */
    peo_book_alias_pin(alias_items, (PettaCandidateSnapshotStorage *)source, 2u);
    assert(!peo_book_word_checked(&cached, newer, 19u, 9u));
    assert(peo_book_alias_check(source, false, 1u, &alias_items[1], newer,
                                &when, &observed, &result) && result == PEO_BOOK_MISSING);
    assert(peo_book_alias_check(projection, true, 0u, &alias_items[1], newer,
                                &when, &observed, &result));
    assert(when == PEO_ENTRY_PAST && result == PEO_BOOK_SAME &&
           observed.member == from_right.member && observed.composed == from_right.composed);
    assert(peo_book_alias_check(projection, true, 0u, &alias_items[0], newer,
                                &when, &observed, &result) && result == PEO_BOOK_WRONG);
    peo_book_release_projection(projection);
    peo_book_release_source(source);
    puts("PASS source lifetime, projected ordinal, exact schema, and reused owner address");
    return 0;
}
