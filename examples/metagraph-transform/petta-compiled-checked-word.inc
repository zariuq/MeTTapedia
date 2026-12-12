/* Independent inventory: do not ask the catalogue, its equation cursor
 * or the compiled matcher for the expected occurrence order. */
static void pe_checked_word(Space *space, SymbolId head, uint32_t arity,
                            OemEquation *compiled, uint32_t count,
                            SpaceReadToken before) {
    PeCheckStatus status = pe_checked_region(space, head);
    SpaceReadToken live = space_read_token(space);
    if (status == PE_EXACT && !space_read_token_matches_live_space(before, space))
        status = PE_CHANGED;
    uint32_t seen = 0u;
    for (CettaIndex i = 0u, n = space_length64(space);
         status == PE_EXACT && i < n; ++i) {
        Atom *eq = space_get_at64(space, i);
        if (!eq || eq->kind != ATOM_EXPR || eq->expr.len != 3u)
            continue;
        if (!atom_is_symbol_id(eq->expr.elems[0], g_builtin_syms.equals))
            continue;
        Atom *lhs = eq->expr.elems[1];
        if (lhs->kind == ATOM_SYMBOL)
            continue;
        if (lhs->kind != ATOM_EXPR || !lhs->expr.len ||
            lhs->expr.elems[0]->kind != ATOM_SYMBOL) {
            status = PE_SHAPE;
            break;
        }
        if (lhs->expr.len - 1u != arity ||
            lhs->expr.elems[0]->sym_id != head)
            continue;
        if (seen == count) {
            status = PE_WRONG;
            break;
        }
        const PeCheckedSource *s = &compiled[seen++].port_source.checked;
        status = s->syntax;
        if (status == PE_EXACT && (s->index != i ||
                s->instance != live.instance_id || s->prefix != live.prefix_epoch ||
                s->revision > live.revision))
            status = PE_WRONG;
    }
    if (status == PE_EXACT && seen != count)
        status = PE_WRONG;
    if (!space_read_token_matches_live_space(before, space))
        status = PE_CHANGED;
    for (uint32_t i = 0u; i < count; ++i)
        compiled[i].port_source.checked.word = status;
    pe_checked_count(CETTA_CHECK_POINT_PETTA_COMPILED_SOURCES, status);
}
