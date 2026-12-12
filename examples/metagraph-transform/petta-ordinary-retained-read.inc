/* A selected ordinal belongs to its immutable owner even when retirement
 * changes the representation of that owner from sharing to a compact copy. */
static size_t peo_original_index(const PettaChoice *choice, size_t i) {
    return choice->as.equation.candidates ? choice->as.equation.candidates[i].index
                                         : choice->as.equation.selection_first + i;
}

static __attribute__((cold, noinline)) SpaceReadToken peo_linked_begin(Space *space) {
    CETTA_SCOPED_SPACE_OBSERVE(observation, space);
    if (!space || space->overlay_base || !space_has_dependencies(space))
        return (SpaceReadToken){0};
    return space_read_token(space);
}

/* This is before a selected projection can compact, not the first retry.
 * The native lookup must still be in the exact world reached at entry.
 * Source slots are compared independently of the catalogue's ordering. */
static __attribute__((cold, noinline)) void peo_attest_linked(
    Space *space, SpaceReadToken through, const PettaCandidateSnapshotLease *lease) {
    CETTA_SCOPED_SPACE_OBSERVE(observation, space);
    if (!lease->storage || !space_read_token_matches_live_space(through, space))
        return;
    peo_book_linked_entry(lease->storage, through);
    if (lease->len > PEO_WORD_LIMIT || peo_fault("no-linked-witness"))
        return;
    for (size_t i = 0u; i < lease->len; ++i) {
        PettaEquationCandidate live = lease->items[i];
        if (peo_fault("late-linked-issue"))
            --live.occurrence.read.revision;
        if (peo_check_source(space, through, &live) != PEO_OK)
            continue;
        /* Success above establishes that the member pointer is live in
         * this scope. Matching a surviving prefix is not an old receipt. */
        if (space_read_token_matches_live_space(live.occurrence.read, live.occurrence.read.space))
            peo_book_attest(lease->storage, i, &live);
    }
}

static void peo_attest_word(Space *space, const PettaChoice *choice, PeoStatus checked) {
    if (checked != PEO_OK || choice->as.equation.projection || peo_fault("no-witness"))
        return;
    for (size_t i = 0u; i < choice->as.equation.equation_len; ++i) {
        PettaEquationCandidate live = peo_candidate(choice, i);
        if (peo_fault("unwitnessed-revision"))
            --live.occurrence.read.revision;
        /* Checking an intact prefix can authenticate a live coordinate.
         * It cannot supply an attestation of an earlier, unobserved world. */
        if (space_read_token_matches_live_space(live.occurrence.read, space))
            peo_book_attest(choice->as.equation.catalog.storage, peo_original_index(choice, i), &live);
    }
}

static void peo_check_choice_source(Space *space, const PettaChoice *choice, size_t ordinal,
                                    const PettaEquationCandidate *reached) {
    CETTA_SCOPED_SPACE_OBSERVE(observation, space);
    bool projected = choice->as.equation.projection != NULL;
    const void *owner = projected ? (const void *)choice->as.equation.projection
                                  : (const void *)choice->as.equation.catalog.storage;
    size_t index = projected ? ordinal : peo_original_index(choice, ordinal);
    PettaEquationCandidate observed = *reached;
    Atom changed = {0};
    Atom *body[3];
    if (peo_fault("wrong-revision"))
        ++observed.occurrence.read.revision;
    if (peo_fault("wrong-syntax") && observed.equation->kind == ATOM_EXPR &&
        observed.equation->expr.len == 3u) {
        changed = *observed.equation;
        memcpy(body, changed.expr.elems, sizeof(body));
        body[2] = body[0];
        changed.expr.elems = body;
        observed.equation = &changed;
    }
    if (peo_fault("different-copy")) {
        size_t other = ordinal + 1u < choice->as.equation.equation_len
            ? ordinal + 1u : ordinal ? ordinal - 1u : ordinal;
        PettaEquationCandidate alias = peo_candidate(choice, other);
        if (alias.occurrence.logical_index != reached->occurrence.logical_index &&
            atom_alpha_eq(alias.equation, reached->equation))
            observed = alias;
    }
    if (peo_fault("same-slot-other-member"))
        for (size_t i = 0u; i < choice->as.equation.equation_len; ++i) {
            PettaEquationCandidate other = peo_candidate(choice, i);
            if (other.occurrence.read.instance_id != reached->occurrence.read.instance_id &&
                other.occurrence.logical_index == reached->occurrence.logical_index &&
                atom_alpha_eq(other.equation, reached->equation)) {
                observed = other;
                break;
            }
        }
    if (peo_fault("alias-retained-rank"))
        ++observed.occurrence.logical_index;
    PeoBookEntryState entry;
    PeoAliasOrigin physical = {0};
    PeoBookVerdict alias_verdict;
    SpaceReadToken live_root = space_read_token(space);
    if (peo_book_alias_check(owner, projected, index, &observed, live_root,
                              &entry, &physical, &alias_verdict)) {
        PeoStatus status = alias_verdict == PEO_BOOK_SAME ? PEO_OK :
            alias_verdict == PEO_BOOK_WRONG ? PEO_WRONG :
            alias_verdict == PEO_BOOK_LIMIT ? PEO_CAPACITY :
            alias_verdict == PEO_BOOK_SHAPE ? PEO_SHAPE : PEO_RETIRED;
        peo_count(CETTA_CHECK_POINT_PETTA_ORDINARY_ALIAS_ORIGIN, status);
        if (getenv("CETTA_PETTA_ALIAS_CHECK_EVENTS"))
            fprintf(stderr, "[alias-evidence] %s %s %zu %d %" PRIu64 " %" PRIu64
                    " %" PRIu64 " %" PRIu64 "\n",
                    entry == PEO_ENTRY_PAST ? "past" : "current",
                    projected ? "projection" : "lease", index, (int)alias_verdict,
                    physical.member, physical.revision, (uint64_t)physical.local,
                    (uint64_t)physical.composed);
        return;
    }
    PeoBookVerdict result = peo_book_check_linked(owner, projected, index, &observed,
                                                 live_root, &entry);
    bool linked = entry == PEO_ENTRY_PAST || entry == PEO_ENTRY_WRONG;
    if (!linked) {
        PeoStatus live = peo_source_verdict(space, reached);
        if (entry == PEO_ENTRY_CURRENT || live != PEO_RETIRED)
            return;
        result = peo_book_check(owner, projected, index, &observed);
    }
    PeoStatus status = PEO_RETIRED;
    switch (result) {
    case PEO_BOOK_SAME: status = PEO_OK; break;
    case PEO_BOOK_WRONG: status = PEO_WRONG; break;
    case PEO_BOOK_LIMIT: status = PEO_CAPACITY; break;
    case PEO_BOOK_SHAPE: status = PEO_SHAPE; break;
    case PEO_BOOK_MISSING: break;
    }
    peo_count(linked ? CETTA_CHECK_POINT_PETTA_ORDINARY_LINKED_RETAINED
                     : CETTA_CHECK_POINT_PETTA_ORDINARY_RETAINED, status);
    if (getenv("CETTA_PETTA_RETAINED_CHECK_EVENTS"))
        fprintf(stderr, "[retained-evidence] %s %s %zu %d\n",
                linked ? "linked-check" : "check", projected ? "projection" : "lease",
                index, (int)result);
}
