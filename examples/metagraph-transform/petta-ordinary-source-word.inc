/* The selected projection is a subsequence, not the whole raw catalogue.
 * The prefilter can refuse candidates before the exact matcher is reached. */
enum { PEO_SOURCE_LIMIT = 1024, PEO_WORD_LIMIT = 128 };

static PeoStatus peo_check_source(Space *space, SpaceReadToken live,
                                  const PettaEquationCandidate *candidate) {
    const SpaceEquationOccurrenceId *id = &candidate->occurrence;
    if (!space || space->overlay_base || space_has_active_equations(space))
        return PEO_SHAPE;
#ifndef PEO_CHECK_DIRECTIONAL
    if (candidate->activation_layout.binding != CETTA_RULE_BIND_UNIFY)
        return PEO_SHAPE;
#endif
    if (!space_read_token_matches_live_space(live, space))
        return PEO_RETIRED;
    const Space *owner = space;
    if (id->read.space != space) {
        uint32_t count = space_dependency_count(space);
        if (count > PEO_WORD_LIMIT)
            return PEO_CAPACITY;
        owner = NULL;
        for (uint32_t i = 0u; i < count; ++i) {
            Space *member = space_dependency_at(space, i);
            if (member == id->read.space) {
                owner = member;
                break;
            }
        }
        /* A retired linked member is not a live Space pointer. */
        if (!owner)
            return PEO_RETIRED;
        if (owner->overlay_base)
            return PEO_SHAPE;
    }
    SpaceReadToken member = owner == space ? live : space_read_token(owner);
    if (!id->read.instance_id || id->read.instance_id != member.instance_id ||
        !id->read.revision || id->read.revision > member.revision ||
        id->read.base_prefix_epoch || id->read.base_dependency_epoch)
        return PEO_WRONG;
    if (id->read.prefix_epoch != member.prefix_epoch)
        return PEO_RETIRED;
    if (id->logical_index >= space_length64(owner) ||
        (owner != space && id->logical_index < space_imported_length(owner)))
        return PEO_WRONG;
    AtomId atom = space_get_atom_id_at64(owner, id->logical_index);
    if (id->has_equation_id && id->equation_id != atom)
        return PEO_WRONG;
    /* A declaration is not a decoration. If another atom has a partial
     * value's saved type evidence, that alone does not affect this read. */
    if (owner->native.decorations) {
        if (atom == CETTA_ATOM_ID_NONE)
            return PEO_SHAPE;
        bool uniform = true;
        Atom *decoration = space_decoration_of_term(owner, atom, 0u, &uniform);
        if (!uniform) {
            if (id->logical_index >= PEO_SOURCE_LIMIT)
                return PEO_CAPACITY;
            CettaIndex rank = 0u;
            for (CettaIndex i = 0u; i < id->logical_index; ++i)
                rank += space_get_atom_id_at64(owner, i) == atom;
            decoration = space_decoration_of_term(owner, atom, rank, NULL);
        }
        if (decoration)
            return PEO_SHAPE; /* this checker does not compare carried evidence */
    }
    Atom *raw = space_get_at64(owner, id->logical_index);
    if (!raw || raw->kind != ATOM_EXPR || raw->expr.len != 3u)
        return PEO_SHAPE;
    bool ordinary = atom_is_symbol_id(raw->expr.elems[0], g_builtin_syms.equals);
#ifdef PEO_CHECK_DIRECTIONAL
    bool directional = atom_is_symbol_id(raw->expr.elems[0], g_builtin_syms.equals_percent);
    if (!ordinary && !directional)
        return PEO_SHAPE;
    if (candidate->activation_layout.binding !=
            (directional ? CETTA_RULE_BIND_HEAD : CETTA_RULE_BIND_UNIFY))
        return PEO_WRONG;
#else
    if (!ordinary)
        return PEO_SHAPE;
#endif
    if (atom_holds_petta_partial_evidence(candidate->equation))
        return PEO_SHAPE;
    /* A lifetime-qualified interned identity identifies this syntax. The
     * coordinate above, and the order check below, still distinguish copies. */
    if (raw != candidate->equation) {
        unsigned fuel = PEO_SOURCE_LIMIT;
        PeoStatus syntax = peo_body_region(raw, 0u, &fuel);
        if (syntax == PEO_OK)
            syntax = peo_body_region(candidate->equation, 0u, &fuel);
        if (syntax != PEO_OK)
            return syntax;
        if (!atom_alpha_eq(raw, candidate->equation))
            return PEO_WRONG;
    }
    return space_read_token_matches_live_space(live, space) &&
        space_read_token_matches_live_space(member, owner) ? PEO_OK : PEO_RETIRED;
}

static PettaEquationCandidate peo_candidate(const PettaChoice *choice, size_t i) {
    return choice->as.equation.projection
        ? petta_program_equation_projection_get(choice->as.equation.projection, i)
        : petta_equation_selection_get(&choice->as.equation.catalog,
            choice->as.equation.candidates, choice->as.equation.selection_first, i);
}

static PeoStatus peo_projection_word(PettaMachineImpl *machine, const PettaChoice *choice) {
    size_t n = choice->as.equation.equation_len;
    if (n == 0u)
        return PEO_SHAPE; /* selection did not reach this arm, not an exhausted scan */
    Space *space = machine->space;
    CETTA_SCOPED_SPACE_OBSERVE(observation, space);
    SpaceReadToken live = space_read_token(space);
    PeoStatus status = n > PEO_WORD_LIMIT ? PEO_CAPACITY : PEO_OK;
    /* The declaration catalogue may reorder its live slots. Verify the
     * linked cursor's order before that join, not by comparing local ranks
     * in the resulting PeTTa choice. */
    if (space_dependency_count(space) || space_imported_length(space))
        status = PEO_SHAPE;
    CettaIndex prior = 0u;
    for (size_t i = 0u; status == PEO_OK && i < n; ++i) {
        PettaEquationCandidate candidate = peo_candidate(choice, i);
        CettaIndex at = candidate.occurrence.logical_index;
        if (peo_fault("equal-occurrence") && i + 1u < n) {
            PettaEquationCandidate next = peo_candidate(choice, i + 1u);
            unsigned fuel = PEO_SOURCE_LIMIT;
            if (at != next.occurrence.logical_index &&
                peo_body_region(candidate.equation, 0u, &fuel) == PEO_OK &&
                peo_body_region(next.equation, 0u, &fuel) == PEO_OK &&
                atom_alpha_eq(candidate.equation, next.equation))
                at = next.occurrence.logical_index;
        }
        status = peo_check_source(space, live, &candidate);
        if (status == PEO_OK && i && at <= prior)
            status = PEO_WRONG;
        prior = at;
    }
    peo_count(CETTA_CHECK_POINT_PETTA_ORDINARY_WORD, status);
    return status;
}

static PeoStatus peo_source_verdict(Space *space, const PettaEquationCandidate *candidate) {
    CETTA_SCOPED_SPACE_OBSERVE(observation, space);
    SpaceReadToken live = space_read_token(space);
    PettaEquationCandidate observed = *candidate;
    if (peo_fault("source-owner"))
        ++observed.occurrence.read.instance_id;
    PeoStatus status = peo_check_source(space, live, &observed);
    peo_count(CETTA_CHECK_POINT_PETTA_ORDINARY_SOURCE, status);
    return status;
}
