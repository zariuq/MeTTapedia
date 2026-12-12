/* Private qualification of the original HE equation visitor. This is a
 * bounded scan of symbolic syntax, independent of the equation indexes,
 * matcher, frame allocator, and guest evaluator. All reference terms become
 * value tokens before the visitor receives control. */
#ifndef CETTA_CHECKED_EXECUTION_OFF
enum {
    HE_READ_ATOMS = 4096,
    HE_TERM_SIZE = 512,
    HE_DEPTH = 64,
    HE_OFFERS = 128,
    HE_NODES = 4096,
    HE_BINDINGS = 512,
    HE_VARS = 32
};

typedef enum {
    HE_COVERED,
    HE_SHAPE,
    HE_PLAN,
    HE_CHANGED,
    HE_RESOURCE
} HeCoverage;

typedef struct {
    AtomKind kind;
    bool caller;
    uint64_t label;
    VarId name;
} HeNode;

typedef struct {
    const TermUniverse *store;
    const Atom *cell;
    AtomId id;
} HeTerm;

typedef struct {
    VarId key;
    HeTerm value;
} HeAssignment;

typedef struct {
    HeAssignment items[HE_VARS];
    unsigned len;
    bool full;
} HeSubstitution;

typedef struct {
    VarId source, slot;
} HeNamePair;

typedef struct {
    HeNamePair items[HE_VARS];
    unsigned len;
    bool full;
} HeNames;

typedef struct {
    VarId name;
    unsigned first, last;
} HeBinding;

typedef struct {
    CettaIndex slot;
    unsigned phase, first, last, bind_first, bind_last;
    bool seen;
#ifdef HE_CHECK_BOTH_OPEN
    bool both_open;
#endif
} HeExpected;

typedef struct HeReadCheck {
    SpaceReadToken root, member;
    uint32_t members, visits;
    unsigned last_phase, offered, offers, nodes, bindings, frames;
    unsigned scan;
    CettaIndex slot;
    CettaFrameIdentity frame;
    HeNames names;
    unsigned planned_offers;
#ifdef HE_CHECK_BOTH_OPEN
    unsigned open_offers;
#endif
    HeCoverage coverage;
    bool planned, mismatch;
#ifdef HE_EQUATION_CHECK_NEGATIVE_CONTROLS
    const char *fault;
#endif
    CettaFrameIdentity opened[HE_OFFERS];
    HeExpected expected[HE_OFFERS];
    HeNode syntax[HE_NODES];
    HeBinding image[HE_BINDINGS];
} HeReadCheck;

static const CettaCheckRoute he_route = CETTA_CHECK_EVALUATOR_HE_EQUATION_VISIT;

static void he_decline(HeReadCheck *c, HeCoverage reason) {
    if (c->coverage == HE_COVERED)
        c->coverage = reason;
}

/* Inspect the two existing representations without borrowing anything from
 * the persistent decoder or creating atoms in the caller's arena. */
static int he_kind(HeTerm t) {
    if (t.cell)
        return (int)t.cell->kind;
    const CettaTermHdr *hdr = tu_hdr(t.store, t.id);
    return hdr ? (int)hdr->tag : -1;
}

static CettaExprLen he_arity(HeTerm t) {
    return t.cell ? t.cell->expr.len : tu_arity(t.store, t.id);
}

static HeTerm he_child(HeTerm t, CettaExprLen i) {
    return t.cell ? (HeTerm){.cell = t.cell->expr.elems[i]}
                  : (HeTerm){.store = t.store, .id = tu_child(t.store, t.id, i)};
}

static SymbolId he_sym(HeTerm t) {
    return t.cell ? t.cell->sym_id : tu_sym(t.store, t.id);
}

static VarId he_var(HeTerm t) {
    return t.cell ? t.cell->var_id : tu_var_id(t.store, t.id);
}

static VarId he_name_image(const HeNames *names, VarId source) {
    for (unsigned i = 0u; i < names->len; ++i)
        if (var_id_eq(source, names->items[i].source))
            return names->items[i].slot;
    return VAR_ID_NONE;
}

/* The already checked source bounds this walk. Use one map for the head
 * and body; separate alpha comparisons would lose their shared variables.
 * The slot bases must stay distinct after instantiation in the new frame. */
static bool he_plan_names(HeTerm source, HeTerm lowered, HeNames *names) {
    int kind = he_kind(source);
    if (kind != he_kind(lowered))
        return false;
    switch (kind) {
    case ATOM_SYMBOL: return he_sym(source) == he_sym(lowered);
    case ATOM_VAR: {
        VarId a = he_var(source), b = he_var(lowered);
        if (!b.base || b.epoch.word != 0u)
            return false;
        VarId prior = he_name_image(names, a);
        if (prior.base)
            return var_id_eq(prior, b);
        for (unsigned i = 0u; i < names->len; ++i)
            if (names->items[i].slot.base == b.base)
                return false;
        if (names->len == HE_VARS) {
            names->full = true;
            return false;
        }
        names->items[names->len++] = (HeNamePair){a,b};
        return true;
    }
    case ATOM_EXPR: {
        CettaExprLen size = he_arity(source);
        if (size != he_arity(lowered))
            return false;
        for (CettaExprLen i = 0u; i < size; ++i)
            if (!he_plan_names(he_child(source,i),he_child(lowered,i),names))
                return false;
        return true;
    }
    default: return false;
    }
}

/* Return 0 for ground terms, 1 for open ones, and -1 outside the region. */
static int he_symbolic(HeTerm a, unsigned depth, unsigned *fuel) {
    if (depth == 0u || *fuel == 0u)
        return -1;
    --*fuel;
    switch (he_kind(a)) {
    case ATOM_SYMBOL: return 0;
    case ATOM_VAR: return he_var(a).base ? 1 : -1;
    case ATOM_EXPR: {
        int open = 0;
        CettaExprLen size = he_arity(a);
        if (size > *fuel)
            return -1;
        for (CettaExprLen i = 0u; i < size; ++i) {
            int v = he_symbolic(he_child(a, i), depth - 1u, fuel);
            if (v < 0)
                return -1;
            open |= v;
        }
        return open;
    }
    default: return -1;
    }
}

static int he_class(HeTerm a) {
    unsigned fuel = HE_TERM_SIZE;
    return he_symbolic(a, HE_DEPTH, &fuel);
}

static SymbolId he_head(HeTerm a) {
    if (he_kind(a) == ATOM_EXPR && he_arity(a) != 0u)
        a = he_child(a, 0u);
    return he_kind(a) == ATOM_SYMBOL ? he_sym(a) : SYMBOL_ID_NONE;
}

static bool he_value(const HeSubstitution *subst, VarId var, HeTerm *value) {
    for (unsigned i = 0u; i < subst->len; ++i)
        if (var_id_eq(var, subst->items[i].key)) {
            *value = subst->items[i].value;
            return true;
        }
    return false;
}

static bool he_same_term(HeTerm a, HeTerm b) {
    int kind = he_kind(a);
    if (kind != he_kind(b))
        return false;
    if (kind == ATOM_VAR)
        return var_id_eq(he_var(a), he_var(b));
    if (kind == ATOM_SYMBOL)
        return he_sym(a) == he_sym(b);
    if (kind != ATOM_EXPR || he_arity(a) != he_arity(b))
        return false;
    for (CettaExprLen i = 0u; i < he_arity(a); ++i)
        if (!he_same_term(he_child(a, i), he_child(b, i)))
            return false;
    return true;
}

/* Only pattern variables can bind. A repeated occurrence compares the
 * protected subject values, not a second pattern. No native matcher runs. */
static bool he_match(HeTerm pattern, HeTerm subject, HeSubstitution *subst) {
    int kind = he_kind(pattern);
    if (kind == ATOM_VAR) {
        VarId var = he_var(pattern);
        HeTerm old;
        if (he_value(subst, var, &old))
            return he_same_term(old, subject);
        if (subst->len == HE_VARS) {
            subst->full = true;
            return false;
        }
        subst->items[subst->len++] = (HeAssignment){var, subject};
        return true;
    }
    if (kind != he_kind(subject))
        return false;
    if (kind == ATOM_SYMBOL)
        return he_sym(pattern) == he_sym(subject);
    if (kind != ATOM_EXPR)
        return false;
    CettaExprLen size = he_arity(pattern);
    if (size != he_arity(subject))
        return false;
    for (CettaExprLen i = 0u; i < size; ++i)
        if (!he_match(he_child(pattern, i), he_child(subject, i), subst))
            return false;
    return true;
}

static bool he_encode_role(HeReadCheck *c, HeTerm a, const HeSubstitution *subst,
                           bool caller) {
    int kind = he_kind(a);
    if (kind == ATOM_VAR && subst) {
        HeTerm image;
        if (he_value(subst, he_var(a), &image))
            return he_encode_role(c, image, NULL, true);
    }
    if (c->nodes == HE_NODES)
        return false;
    HeNode *token = &c->syntax[c->nodes++];
    token->kind = (AtomKind)kind;
    token->caller = caller;
    switch (kind) {
    case ATOM_SYMBOL: token->label = he_sym(a); return true;
    case ATOM_VAR: token->name = he_var(a); return true;
    case ATOM_EXPR:
        token->label = he_arity(a);
        for (CettaExprLen i = 0u; i < token->label; ++i)
            if (!he_encode_role(c, he_child(a, i), subst, caller))
                return false;
        return true;
    default: return false;
    }
}

static bool he_encode(HeReadCheck *c, HeTerm a, const HeSubstitution *subst) {
    return he_encode_role(c, a, subst, false);
}

static bool he_compare(const HeReadCheck *c, unsigned *at, unsigned end,
                       const Atom *a, CettaFrameIdentity frame) {
    if (!a || *at >= end)
        return false;
    const HeNode *node = &c->syntax[(*at)++];
    if (node->kind != a->kind)
        return false;
    switch (node->kind) {
    case ATOM_SYMBOL: return node->label == a->sym_id;
    case ATOM_VAR: {
        if (node->caller)
            return var_id_eq(a->var_id, node->name);
        VarId slot = c->planned ? he_name_image(&c->names, node->name) : node->name;
        return slot.base && var_id_eq(a->var_id, (VarId){slot.base, frame});
    }
    case ATOM_EXPR:
        if (node->label != a->expr.len)
            return false;
        for (CettaExprLen i = 0u; i < a->expr.len; ++i)
            if (!he_compare(c, at, end, a->expr.elems[i], frame))
                return false;
        return true;
    default: return false;
    }
}

static HeReadCheck *he_read_begin(Space *s) {
    if (!CETTA_CHECK_ACTIVE(CETTA_CHECK_EVALUATOR_HE_EQUATION_VISIT) ||
        !cetta_check_sample(he_route))
        return NULL;
    HeReadCheck *c = calloc(1u, sizeof(*c));
    if (!c) {
        cetta_check_uncovered(he_route, CETTA_CHECK_POINT_HE_EQUATION_NO_OBSERVATION,
                              CETTA_CHECK_CAUSE_RESOURCE);
        return NULL;
    }
    if (CETTA_COORDINATION_ACTIVE()) {
        he_decline(c, HE_SHAPE);
    } else {
        c->root = space_read_token(s);
        c->members = space_dependency_count(s);
    }
#ifdef HE_EQUATION_CHECK_NEGATIVE_CONTROLS
    c->fault = getenv("HE_EQUATION_CHECK_FAULT");
#endif
    return c;
}

#ifdef HE_CHECK_BOTH_OPEN
#include "he-open-binding-word.inc"
#endif

/* Materialize only the expected syntax and binding image, as owned
 * tokens; neither the rule nor a caller pointer is retained. */
static bool he_note_expected(HeReadCheck *c, HeTerm goal, int q, HeTerm lhs,
                             HeTerm rhs, bool rigid, CettaIndex slot, unsigned phase) {
    int l = he_class(lhs);
    if (l < 0) {
        he_decline(c, HE_SHAPE);
        return false;
    }
    if (!rigid && q && l) {
#ifdef HE_CHECK_BOTH_OPEN
        return he_open_expected(c, goal, lhs, rhs, slot, phase);
#else
        he_decline(c, HE_SHAPE);
        return false;
#endif
    }
    bool caller_binds = !rigid && q != 0;
    HeSubstitution subst = {0};
    bool matches = caller_binds ? he_match(goal, lhs, &subst) : he_match(lhs, goal, &subst);
    if (!matches) {
        if (subst.full)
            he_decline(c, HE_RESOURCE);
        return false;
    }
    if (he_class(rhs) < 0) {
        he_decline(c, HE_SHAPE);
        return false;
    }
    if (c->offers == HE_OFFERS || (caller_binds && subst.len > HE_BINDINGS - c->bindings)) {
        he_decline(c, HE_RESOURCE);
        return false;
    }
    HeExpected *offer = &c->expected[c->offers++];
    *offer = (HeExpected){.slot = slot, .phase = phase,
                          .first = c->nodes, .bind_first = c->bindings};
    if (!he_encode(c, rhs, caller_binds ? NULL : &subst)) {
        he_decline(c, HE_RESOURCE);
        return false;
    }
    offer->last = c->nodes;
    if (caller_binds)
        for (unsigned b = 0u; b < subst.len; ++b) {
            HeBinding *entry = &c->image[c->bindings++];
            *entry = (HeBinding){.name = subst.items[b].key, .first = c->nodes};
            if (!he_encode(c, subst.items[b].value, NULL)) {
                he_decline(c, HE_RESOURCE);
                return false;
            }
            entry->last = c->nodes;
        }
    offer->bind_last = c->bindings;
    return true;
}

static void he_scan_member(HeReadCheck *c, Space *s, const Atom *query, bool own_only) {
    if (c->coverage != HE_COVERED)
        return;
    CETTA_SCOPED_SPACE_OBSERVE(checked_member, s);
    if (!space_read_token_is_current(c->root) ||
        c->visits == UINT32_MAX || c->visits > c->members ||
        (c->visits == 0u ? c->root.space != s
            : space_dependency_at(c->root.space, c->visits - 1u) != s)) {
        he_decline(c, HE_CHANGED);
        return;
    }
    ++c->visits;
    c->member = space_read_token(s);
    c->offered = c->offers = c->nodes = c->bindings = c->last_phase = 0u;
    HeTerm goal = {.cell = query};
    int q = he_class(goal);
    if (q < 0 || he_head(goal) == SYMBOL_ID_NONE || space_has_overlay_base(s) ||
        space_reads_type_evidence(s) || !s->native.universe || space_dense_facts(s) ||
        (s->match_backend.kind != SPACE_ENGINE_NATIVE &&
         s->match_backend.kind != SPACE_ENGINE_NATIVE_CANDIDATE_EXACT)) {
        he_decline(c, HE_SHAPE);
        return;
    }
    CettaIndex base = space_imported_length(s), len = space_length64(s);
    if (base > len || len - (own_only ? base : 0u) > HE_READ_ATOMS - c->scan) {
        he_decline(c, HE_RESOURCE);
        return;
    }
    SymbolId head = he_head(goal);
    for (CettaIndex i = own_only ? base : 0u; i < len; ++i) {
        ++c->scan;
        HeTerm a = {.store = s->native.universe, .id = space_get_atom_id_at64(s, i)};
        int kind = he_kind(a);
        if (kind < 0) {
            he_decline(c, HE_SHAPE);
            return;
        }
        if (kind != ATOM_EXPR || he_arity(a) != 3u)
            continue;
        HeTerm marker = he_child(a, 0u);
        if (he_kind(marker) < 0) {
            he_decline(c, HE_SHAPE);
            return;
        }
        if (he_kind(marker) != ATOM_SYMBOL || he_sym(marker) != g_builtin_syms.equals)
            continue;
        HeTerm lhs = he_child(a, 1u), rhs = he_child(a, 2u);
        SymbolId rule_head = he_head(lhs);
        if (rule_head != SYMBOL_ID_NONE && rule_head != head)
            continue;
        (void)he_note_expected(c, goal, q, lhs, rhs, false, i,
                              2u * (i < base) + (rule_head == SYMBOL_ID_NONE));
        if (c->coverage != HE_COVERED)
            return;
    }
}

static HeExpected *he_expected_at(HeReadCheck *c, CettaIndex slot) {
    for (unsigned i = 0u; i < c->offers; ++i)
        if (c->expected[i].slot == slot)
            return &c->expected[i];
    return NULL;
}

static CettaIndex he_source_slot(const Space *s, const EqBucket *b, CettaIndex at) {
    if (!b->atom_indices || at >= b->len)
        return UINT64_MAX;
    CettaIndex id = b->atom_indices[at];
    return space_has_marks(s) ? space_occurrence_logical(s, id) : id;
}

static bool he_live_member(HeReadCheck *c, const Space *s) {
    if (c->coverage != HE_COVERED)
        return false;
    if (c->member.space != s || !space_read_token_is_current(c->member) ||
        !space_read_token_is_current(c->root)) {
        he_decline(c, HE_CHANGED);
        return false;
    }
    return true;
}

static void he_read_veto(HeReadCheck *c, const Space *s, const EqBucket *b, CettaIndex at) {
    /* The pre-materialization callback may exclude only impossible matches. */
    if (he_live_member(c,s) && he_expected_at(c, he_source_slot(s, b, at)))
        c->mismatch = true;
}

static void he_read_attempt(HeReadCheck *c, const Space *s, const EqBucket *b, CettaIndex at,
                            CettaFrameIdentity frame, const QueryEquationPlan *plan) {
    if (!he_live_member(c,s))
        return;
    c->slot = he_source_slot(s, b, at);
    c->frame = frame;
    c->planned = plan->match_pattern != NULL && plan->result_template != NULL;
    c->names.len = 0u;
    c->names.full = false;
    /* A rejected shape may not create an offer. Check the original success
     * here, without re-running the planner, before trusting its slot map. */
    if (!c->planned || !he_expected_at(c,c->slot))
        return;

    HeTerm raw = {.store=s->native.universe,.id=space_get_atom_id_at64(s,c->slot)};
    if (he_kind(raw) != ATOM_EXPR || he_arity(raw) != 3u) {
        c->mismatch = true;
        return;
    }
    if (!he_plan_names(he_child(raw,1u),(HeTerm){.cell=plan->match_pattern},&c->names) ||
        !he_plan_names(he_child(raw,2u),(HeTerm){.cell=plan->result_template},&c->names)) {
        he_decline(c, c->names.full ? HE_RESOURCE : HE_PLAN);
        return;
    }
    if (plan->frame_schema)
        for (unsigned i = 0u; i < c->names.len; ++i) {
            uint32_t slot;
            if (!bindings_frame_schema_find_slot(plan->frame_schema,c->names.items[i].slot,&slot)) {
                he_decline(c, HE_PLAN);
                return;
            }
        }
}

static bool he_compare_offer(HeReadCheck *c, const HeExpected *want, const Atom *body,
                              const Bindings *bindings, CettaFrameIdentity frame) {
#ifdef HE_CHECK_BOTH_OPEN
    if (want->both_open)
        return he_open_image(c, want, body, bindings, frame);
#endif
    unsigned at = want->first;
    if (!he_compare(c, &at, want->last, body, frame) || at != want->last)
        return false;
    uint32_t used = 0u;
    BindingsIterator iter = {.bindings = bindings};
    Binding entry;
    while (bindings_iterator_next(&iter, &entry)) {
        unsigned b = want->bind_first;
        for (; b < want->bind_last; ++b)
            if (var_id_eq(c->image[b].name, entry.var_id))
                break;
        if (b == want->bind_last || (used & (UINT32_C(1) << (b - want->bind_first))))
            return false;
        at = c->image[b].first;
        if (!he_compare(c, &at, c->image[b].last, entry.value.skeleton, frame) ||
            at != c->image[b].last)
            return false;
        used |= UINT32_C(1) << (b - want->bind_first);
    }
    return (unsigned)__builtin_popcount(used) == want->bind_last - want->bind_first;
}

static void he_read_offer(HeReadCheck *c, const Atom *body, const Bindings *bindings) {
    if (c->coverage != HE_COVERED || c->mismatch)
        return;
    CettaIndex slot = c->slot;
    CettaFrameIdentity frame = c->frame;
#ifdef HE_EQUATION_CHECK_NEGATIVE_CONTROLS
    if (c->fault && !c->offered && !strcmp(c->fault, "omit-offer"))
        return;
    if (c->fault && !c->offered && !strcmp(c->fault, "wrong-slot"))
        slot = UINT64_MAX;
    if (c->fault && !c->offered && !strcmp(c->fault, "wrong-frame"))
        frame.word += 1u;
#endif
    HeExpected *want = he_expected_at(c, slot);
    if (!want || want->seen || !frame.word || want->phase < c->last_phase) {
        c->mismatch = true;
        return;
    }
    for (unsigned i = 0u; i < c->offers; ++i)
        if (c->expected[i].phase < want->phase && !c->expected[i].seen) {
            c->mismatch = true;
            return;
        }
    for (unsigned i = 0u; i < c->frames; ++i)
        if (c->opened[i].word == frame.word) {
            c->mismatch = true;
            return;
        }
    if (c->frames == HE_OFFERS) {
        he_decline(c, HE_RESOURCE);
        return;
    }
    if (!he_compare_offer(c, want, body, bindings, frame)) {
        c->mismatch = true;
        return;
    }
#ifdef HE_CHECK_BOTH_OPEN
    c->open_offers += want->both_open;
#endif
    c->opened[c->frames++] = frame;
    want->seen = true;
    c->last_phase = want->phase;
    ++c->offered;
    c->planned_offers += c->planned;
}

static void he_member_end(HeReadCheck *c, bool stop) {
    if (!c->member.space)
        return;
    if (!space_read_token_is_current(c->member))
        he_decline(c, HE_CHANGED);
    if (!stop && c->offered != c->offers)
        c->mismatch = true;
    c->member = (SpaceReadToken){0};
}

static void he_read_end(HeReadCheck *c, bool stop, CettaCount emitted) {
    if (c->root.space && !space_read_token_is_current(c->root))
        he_decline(c, HE_CHANGED);
    CettaCheckPoint point = stop ? CETTA_CHECK_POINT_HE_EQUATION_STOPPED
                                 : CETTA_CHECK_POINT_HE_EQUATION_COMPLETE;
    switch (c->coverage) {
    case HE_SHAPE: cetta_check_uncovered(he_route, point, CETTA_CHECK_CAUSE_UNSUPPORTED_SHAPE); break;
    case HE_PLAN: cetta_check_uncovered(he_route, point, CETTA_CHECK_CAUSE_PLAN_OVERRIDE); break;
    case HE_CHANGED: cetta_check_uncovered(he_route, point, CETTA_CHECK_CAUSE_CHANGED_READ); break;
    case HE_RESOURCE: cetta_check_uncovered(he_route, point, CETTA_CHECK_CAUSE_RESOURCE); break;
    case HE_COVERED:
        if (c->mismatch || emitted != c->frames ||
            (!stop && (c->visits == 0u || c->visits - 1u != c->members)))
            cetta_check_disagree(he_route, point);
        else {
            cetta_check_agree(he_route, point);
            if (c->planned_offers)
                cetta_check_count(he_route,CETTA_CHECK_POINT_HE_EQUATION_PLANNED_OFFER,
                                  CETTA_CHECK_VERDICT_AGREE,CETTA_CHECK_CAUSE_COUNT,
                                  c->planned_offers);
#ifdef HE_CHECK_BOTH_OPEN
            if (c->open_offers)
                cetta_check_count(he_route, CETTA_CHECK_POINT_HE_BOTH_OPEN_OFFER,
                                  CETTA_CHECK_VERDICT_AGREE, CETTA_CHECK_CAUSE_COUNT, c->open_offers);
#endif
        }
        break;
    }
    free(c);
}
#endif
