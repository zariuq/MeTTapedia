/* Observe the cursor's original input to the declaration-catalogue join.
 * The reference uses raw member positions, not another equation cursor. */
typedef enum {
    PE_LINK_EXACT, PE_LINK_WRONG, PE_LINK_SHAPE, PE_LINK_LIMIT, PE_LINK_CHANGED,
} PeLinkVerdict;

typedef struct {
    SpaceReadToken root;
    SymbolId head;
    unsigned forms;
    const PettaLiveEquation *read;
    size_t count, next, remaining, fault_from, fault_to;
} PeLinkInventory;

static PeLinkVerdict pe_link_slice(PeLinkInventory *inv, const Space *owner,
                                   CettaIndex begin, CettaIndex end) {
    if (!owner || owner->overlay_base || begin > end)
        return PE_LINK_SHAPE;
    if (end - begin > inv->remaining)
        return PE_LINK_LIMIT;
    inv->remaining -= (size_t)(end - begin);
    SpaceReadToken live = space_read_token(owner);
    for (CettaIndex i = begin; i < end; ++i) {
        Atom *raw = space_get_at64(owner, i);
        if (!raw)
            return PE_LINK_SHAPE;
        if (raw->kind != ATOM_EXPR || raw->expr.len != 3u)
            continue;
        Atom *op = raw->expr.elems[0];
#ifdef PEO_CHECK_DIRECTIONAL
        bool ordinary = atom_is_symbol_id(op, g_builtin_syms.equals);
        bool rigid = atom_is_symbol_id(op, g_builtin_syms.equals_percent);
        if (!(ordinary && (inv->forms & CETTA_RULE_SYNTAX_ORDINARY)) &&
            !(rigid && (inv->forms & CETTA_RULE_SYNTAX_DIRECTIONAL)))
            continue;
        if ((inv->forms & CETTA_RULE_SYNTAX_NAMED_HEAD) &&
            (!raw->expr.elems[1] || raw->expr.elems[1]->kind != ATOM_EXPR ||
             raw->expr.elems[1]->expr.len == 0u))
            continue;
#else
        if ((inv->forms & CETTA_RULE_SYNTAX_DIRECTIONAL) &&
            atom_is_symbol_id(op, g_builtin_syms.equals_percent))
            return PE_LINK_SHAPE;
        if (!atom_is_symbol_id(op, g_builtin_syms.equals))
            continue;
#endif
        Atom *lhs = raw->expr.elems[1];
        if (lhs->kind == ATOM_EXPR && lhs->expr.len)
            lhs = lhs->expr.elems[0];
        if (lhs->kind != ATOM_SYMBOL) {
#ifdef PEO_CHECK_DIRECTIONAL
            if (inv->forms & CETTA_RULE_SYNTAX_NAMED_HEAD)
                continue;
#endif
            return PE_LINK_SHAPE; /* not a literal named head */
        }
        if (lhs->sym_id != inv->head)
            continue;
        if (inv->next == inv->count)
            return PE_LINK_WRONG;
        size_t ordinal = inv->next++;
        if (ordinal == inv->fault_from)
            ordinal = inv->fault_to;
        const SpaceEquationOccurrenceId *seen = &inv->read[ordinal].occurrence;
        if (seen->read.space != owner || seen->read.instance_id != live.instance_id ||
            seen->logical_index != i ||
            (seen->has_equation_id &&
             seen->equation_id != space_get_atom_id_at64(owner, i)))
            return PE_LINK_WRONG;
        if (seen->read.revision != live.revision ||
            seen->read.prefix_epoch != live.prefix_epoch ||
            seen->read.base_prefix_epoch || seen->read.base_dependency_epoch)
            return PE_LINK_CHANGED;
    }
    return space_read_token_matches_live_space(live, owner) &&
        space_read_token_matches_live_space(inv->root, inv->root.space)
        ? PE_LINK_EXACT : PE_LINK_CHANGED;
}

static PeLinkVerdict pe_link_inventory(PeLinkInventory *inv, Space *space) {
    enum { PE_LINK_MEMBERS = 128 };
    const unsigned forms =
#ifdef PEO_CHECK_DIRECTIONAL
        CETTA_RULE_SYNTAX_FORMS;
#else
        CETTA_RULE_SYNTAX_ORDINARY;
#endif
    if (space->overlay_base ||
        !(inv->forms & forms) ||
        ((inv->forms & CETTA_RULE_SYNTAX_EQUATIONAL_ALIAS) &&
         space_alias_head_in_carrier(space, inv->head)))
        return PE_LINK_SHAPE;
    uint32_t count = space_dependency_count(space);
    if (count > PE_LINK_MEMBERS || inv->count > inv->remaining)
        return PE_LINK_LIMIT;
    if (!space_read_token_matches_live_space(inv->root, space))
        return PE_LINK_CHANGED;
    /* Root own, root imported, then each linked member's own occurrences.
     * The phases matter only to the raw cursor, not the catalogue join. */
    CettaIndex prefix = space_imported_length(space);
    PeLinkVerdict result = pe_link_slice(inv, space, prefix, space_length64(space));
    if (result == PE_LINK_EXACT && prefix)
        result = pe_link_slice(inv, space, 0u, prefix);
    for (uint32_t i = 0u; result == PE_LINK_EXACT && i < count; ++i) {
        Space *member = space_dependency_at(space, i);
        if (!member)
            return PE_LINK_CHANGED;
        result = pe_link_slice(inv, member, space_imported_length(member),
                               space_length64(member));
    }
    if (!space_read_token_matches_live_space(inv->root, space))
        return PE_LINK_CHANGED;
    return result == PE_LINK_EXACT && inv->next != inv->count ? PE_LINK_WRONG : result;
}

static __attribute__((cold, noinline)) void peo_linked_inventory(
    Space *space, SpaceReadToken source, SymbolId head, unsigned admitted_forms,
    const PettaLiveEquation *actual, size_t count) {
    CETTA_SCOPED_SPACE_OBSERVE(observation, space);
    enum { PE_LINK_OCCURRENCES = 1024 };
    PeLinkInventory inv = {
        .root = source, .head = head, .forms = admitted_forms,
        .read = actual, .count = count, .remaining = PE_LINK_OCCURRENCES,
        .fault_from = SIZE_MAX, .fault_to = SIZE_MAX,
    };
#ifdef PETTA_ORDINARY_CHECK_NEGATIVE_CONTROLS
    const char *fault = getenv("CETTA_PETTA_ORDINARY_CHECK_FAULT");
    if (fault && strcmp(fault, "equal-member-inventory") == 0 &&
        count <= PE_LINK_OCCURRENCES && space_read_token_matches_live_space(source, space))
        for (size_t i = 0u; inv.fault_from == SIZE_MAX && i < count; ++i)
            for (size_t j = i + 1u; j < count; ++j)
                if (actual[i].occurrence.read.space != actual[j].occurrence.read.space &&
                    actual[i].occurrence.logical_index == actual[j].occurrence.logical_index &&
                    atom_alpha_eq(actual[i].equation, actual[j].equation)) {
                    inv.fault_from = i;
                    inv.fault_to = j;
                    break;
                }
#endif
    PeLinkVerdict verdict = pe_link_inventory(&inv, space);
    if (verdict == PE_LINK_EXACT)
        cetta_check_agree(CETTA_CHECK_EVALUATOR_PETTA_ORDINARY_OPENING,
                          CETTA_CHECK_POINT_PETTA_ORDINARY_LINKED);
    else if (verdict == PE_LINK_WRONG)
        cetta_check_disagree(CETTA_CHECK_EVALUATOR_PETTA_ORDINARY_OPENING,
                             CETTA_CHECK_POINT_PETTA_ORDINARY_LINKED);
    else
        cetta_check_uncovered(CETTA_CHECK_EVALUATOR_PETTA_ORDINARY_OPENING,
            CETTA_CHECK_POINT_PETTA_ORDINARY_LINKED,
            verdict == PE_LINK_LIMIT ? CETTA_CHECK_CAUSE_RESOURCE :
            verdict == PE_LINK_CHANGED ? CETTA_CHECK_CAUSE_PETTA_ORIGIN_RETIRED :
            CETTA_CHECK_CAUSE_PETTA_ORDINARY_SHAPE);
}
