/* The independent symbolic solver is shared with the PeTTa observer.
 * This adapter reads HE's raw inputs and validates a joint, projected
 * binding image rather than comparing the solver's representative names. */
#include "symbolic-observer-solver.inc"

static PeoTerm he_symbolic_node(PeoOpening *p, HeTerm term, bool caller, unsigned depth) {
    if (!peo_tick(p, depth))
        return 0u;
    switch (he_kind(term)) {
    case ATOM_SYMBOL: return peo_node(p, ATOM_SYMBOL, he_sym(term), 0u);
    case ATOM_VAR: return peo_variable(p, he_var(term), caller);
    case ATOM_EXPR: {
        PeoTerm node = peo_node(p, ATOM_EXPR, 0u, he_arity(term));
        if (!node)
            return 0u;
        PeoNode shape = p->nodes[node];
        for (PeoTerm i = 0u; i < shape.arity; ++i) {
            PeoTerm child = he_symbolic_node(p, he_child(term, i), caller, depth + 1u);
            if (!child)
                return 0u;
            p->children[shape.from + i] = child;
        }
        return node;
    }
    default: p->status = PEO_SHAPE; return 0u;
    }
}

/* Finish this object before the guest can edit the store. A variable
 * token's number names a solved class, not an allocator's identity. */
static bool he_open_tokens(HeReadCheck *c, PeoOpening *p, PeoTerm input, unsigned depth) {
    if (!peo_tick(p, depth) || c->nodes == HE_NODES)
        return false;
    PeoTerm node = peo_deref(p, input);
    if (!node)
        return false;
    PeoNode shape = p->nodes[node];
    c->syntax[c->nodes++] = (HeNode){.kind = shape.kind,
                                     .label = shape.kind == ATOM_EXPR ? shape.arity : shape.symbol};
    for (PeoTerm i = 0u; i < shape.arity; ++i)
        if (!he_open_tokens(c, p, p->children[shape.from + i], depth + 1u))
            return false;
    return true;
}

static bool he_open_expected(HeReadCheck *c, HeTerm goal, HeTerm lhs, HeTerm rhs,
                              CettaIndex slot, unsigned phase) {
    if (he_class(rhs) < 0) {
        he_decline(c, HE_SHAPE);
        return false;
    }
    PeoOpening p = {0};
    PeoTerm q = he_symbolic_node(&p, goal, true, 0u);
    p.input_vars = p.vars_used;
    PeoTerm left = he_symbolic_node(&p, lhs, false, 0u);
    PeoTerm body = he_symbolic_node(&p, rhs, false, 0u);
    if (!peo_unify(&p, q, left, 0u)) {
        if (p.status != PEO_OK)
            he_decline(c, p.status == PEO_CAPACITY ? HE_RESOURCE : HE_SHAPE);
        return false;
    }
    if (c->offers == HE_OFFERS || p.input_vars > HE_BINDINGS - c->bindings) {
        he_decline(c, HE_RESOURCE);
        return false;
    }
    HeExpected *want = &c->expected[c->offers++];
    *want = (HeExpected){.slot = slot, .phase = phase, .first = c->nodes,
                         .bind_first = c->bindings, .both_open = true};
    if (!he_open_tokens(c, &p, body, 0u)) {
        he_decline(c, HE_RESOURCE);
        return false;
    }
    want->last = c->nodes;
    for (unsigned i = 0u; i < p.input_vars; ++i) {
        HeBinding *entry = &c->image[c->bindings++];
        *entry = (HeBinding){.name = p.vars[i].name, .first = c->nodes};
        if (!he_open_tokens(c, &p, p.vars[i].representative, 0u)) {
            he_decline(c, HE_RESOURCE);
            return false;
        }
        entry->last = c->nodes;
    }
    want->bind_last = c->bindings;
    return true;
}

typedef struct {
    VarId representatives[PEO_VARS];
    unsigned work;
} HeOpenImages;

static bool he_open_name(HeReadCheck *c, const HeExpected *want, HeOpenImages *images,
                          unsigned class, VarId identity, CettaFrameIdentity frame) {
    if (!identity.base || class >= PEO_VARS)
        return false;
    bool caller = false;
    for (unsigned i = want->bind_first; i < want->bind_last; ++i) {
        HeBinding a = c->image[i];
        if (!var_id_eq(a.name, identity))
            continue;
        /* Leaving a caller name in the answer is allowed only as a name
         * for that caller's own class, not as an arbitrary fresh name. */
        if (a.last - a.first != 1u || c->syntax[a.first].kind != ATOM_VAR ||
            c->syntax[a.first].label != class)
            return false;
        caller = true;
        break;
    }
    if (!caller && identity.epoch.word != frame.word)
        return false;
    for (unsigned i = 0u; i < PEO_VARS; ++i)
        if (i != class && var_id_eq(images->representatives[i], identity))
            return false;
    if (images->representatives[class].base)
        return var_id_eq(images->representatives[class], identity);
    images->representatives[class] = identity;
    return true;
}

static bool he_open_compare(HeReadCheck *c, const HeExpected *want, HeOpenImages *images,
    const Bindings *bindings, unsigned *at, unsigned end, BindingValue value,
    CettaFrameIdentity frame, unsigned depth) {
    if (++images->work > PEO_WORK || depth > PEO_DEPTH) {
        he_decline(c, HE_RESOURCE);
        return false;
    }
    if (*at >= end || !value.skeleton)
        return false;
    if (!bindings_observe_value_root(bindings, value, &value) || !value.skeleton) {
        he_decline(c, HE_SHAPE);
        return false;
    }
    HeNode token = c->syntax[(*at)++];
    const Atom *atom = value.skeleton;
    if (token.kind != atom->kind)
        return false;
    if (atom->kind == ATOM_VAR)
        return he_open_name(c, want, images, (unsigned)token.label,
                            binding_value_variable_id(value), frame);
    if (atom->kind == ATOM_SYMBOL)
        return token.label == atom->sym_id;
    if (atom->kind != ATOM_EXPR || token.label != atom->expr.len)
        return false;
    for (CettaExprLen i = 0u; i < atom->expr.len; ++i)
        if (!he_open_compare(c, want, images, bindings, at, end,
                binding_value_with_skeleton(value, atom->expr.elems[i]), frame, depth + 1u))
            return false;
    return true;
}

static bool he_open_image(HeReadCheck *c, const HeExpected *want, const Atom *body,
                          const Bindings *bindings, CettaFrameIdentity frame) {
    BindingsIterator iter = {.bindings = bindings};
    Binding entry;
    uint64_t keys = 0u;
    while (bindings_iterator_next(&iter, &entry)) {
        unsigned i = want->bind_first;
        while (i < want->bind_last && !var_id_eq(c->image[i].name, entry.var_id))
            ++i;
        if (i == want->bind_last || (keys & (UINT64_C(1) << (i - want->bind_first))))
            return false;
        keys |= UINT64_C(1) << (i - want->bind_first);
    }
    HeOpenImages images = {0};
    for (unsigned i = want->bind_first; i < want->bind_last; ++i) {
        HeBinding a = c->image[i];
        Atom original = {.kind = ATOM_VAR, .flags = ATOM_FLAG_HAS_VARS, .var_id = a.name};
#ifdef HE_EQUATION_CHECK_NEGATIVE_CONTROLS
        if (c->fault && !strcmp(c->fault, "open-shift-caller") && want->bind_last - want->bind_first > 1u) {
            unsigned following = i + 1u < want->bind_last ? i + 1u : want->bind_first;
            original.var_id = c->image[following].name;
        }
#endif
        unsigned at = a.first;
        if (!he_open_compare(c, want, &images, bindings, &at, a.last,
                              binding_value_from_atom(&original), frame, 0u) || at != a.last)
            return false;
    }
    unsigned at = want->first;
    return he_open_compare(c, want, &images, bindings, &at, want->last,
                           binding_value_from_atom((Atom *)body), frame, 0u) && at == want->last;
}
