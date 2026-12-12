/* The admitted-rule evaluator captures a declaration-ordered lease before
 * evaluating any body. This independent scan prepares an ordered word of
 * expected successes and owns all syntax tokens across later edits. */
#ifndef CETTA_CHECKED_EXECUTION_OFF
#include "he-admitted-check.h"

typedef struct {
    SpaceReadToken read;
    CettaIndex slot;
    AtomId atom;
    bool rigid;
} HeAdmittedSource;

struct HeAdmittedCheck {
    HeReadCheck read;
    HeAdmittedSource source[HE_OFFERS];
    unsigned directional;
};

static void he_admitted_coverage(CettaCheckPoint point, HeCoverage reason) {
    cetta_check_uncovered(he_route, point, reason == HE_CHANGED
        ? CETTA_CHECK_CAUSE_PETTA_CHANGED : reason == HE_RESOURCE
        ? CETTA_CHECK_CAUSE_RESOURCE : CETTA_CHECK_CAUSE_PETTA_ORDINARY_SHAPE);
}

HeAdmittedCheck *he_admitted_begin(void) {
    if (!cetta_check_sample(he_route))
        return NULL;
    HeAdmittedCheck *check = calloc(1u, sizeof(*check));
    if (!check) {
        he_admitted_coverage(CETTA_CHECK_POINT_HE_ADMITTED_NO_OBSERVATION, HE_RESOURCE);
        return NULL;
    }
#ifdef HE_EQUATION_CHECK_NEGATIVE_CONTROLS
    check->read.fault = getenv("HE_EQUATION_CHECK_FAULT");
#endif
    return check;
}

static void he_admitted_span(HeAdmittedCheck *check, Space *space, SpaceReadToken entry,
    HeTerm goal, int q, unsigned forms, CettaIndex from, CettaIndex to) {
    HeReadCheck *read = &check->read;
    if (read->coverage != HE_COVERED)
        return;
    if (to < from || to - from > HE_READ_ATOMS - read->scan) {
        he_decline(read, HE_RESOURCE);
        return;
    }
    SymbolId query_head = he_head(goal);
    for (CettaIndex i = from; i < to; ++i) {
        ++read->scan;
        AtomId atom = space_get_atom_id_at64(space, i);
        HeTerm raw = {.store = space->native.universe, .id = atom};
        int kind = he_kind(raw);
        if (kind < 0) {
            he_decline(read, HE_SHAPE);
            return;
        }
        if (kind != ATOM_EXPR || !he_arity(raw))
            continue;
        HeTerm marker = he_child(raw, 0u);
        if (he_kind(marker) != ATOM_SYMBOL)
            continue;
        SymbolId form = he_sym(marker);
        if ((forms & CETTA_RULE_SYNTAX_EQUATIONAL_ALIAS) &&
            (form == g_builtin_syms.equals_e || form == g_builtin_syms.equals_e_left ||
             form == g_builtin_syms.equals_e_right)) {
            he_decline(read, HE_SHAPE);
            return;
        }
        bool rigid = form == g_builtin_syms.equals_percent;
        if (he_arity(raw) != 3u || (!rigid && form != g_builtin_syms.equals) ||
            !(forms & (rigid ? CETTA_RULE_SYNTAX_DIRECTIONAL : CETTA_RULE_SYNTAX_ORDINARY)))
            continue;
        HeTerm lhs = he_child(raw, 1u);
        int lhs_kind = he_kind(lhs);
        bool application = lhs_kind == ATOM_EXPR && he_arity(lhs) != 0u;
        HeTerm head = application ? he_child(lhs, 0u) : lhs;
        int kind_head = he_kind(head);
        if ((forms & CETTA_RULE_SYNTAX_NAMED_HEAD) && (!application || kind_head != ATOM_SYMBOL))
            continue;
        if (query_head != SYMBOL_ID_NONE &&
            ((kind_head == ATOM_SYMBOL && he_sym(head) != query_head) ||
             (kind_head != ATOM_SYMBOL && kind_head != ATOM_VAR)))
            continue;
        unsigned rank = read->offers;
        if (he_note_expected(read, goal, q, lhs, he_child(raw, 2u), rigid, rank, rank)) {
            check->source[rank] = (HeAdmittedSource){entry, i, atom, rigid};
        }
        if (read->coverage != HE_COVERED)
            return;
    }
}

static void he_admitted_member(HeAdmittedCheck *check, Space *space, bool own_only,
                               HeTerm goal, int q, unsigned forms) {
    if (check->read.coverage != HE_COVERED)
        return;
    CETTA_SCOPED_SPACE_OBSERVE(admitted_member, space);
    if (space_has_overlay_base(space) || space_reads_type_evidence(space) ||
        !space->native.universe || space_dense_facts(space) ||
        (space->match_backend.kind != SPACE_ENGINE_NATIVE &&
         space->match_backend.kind != SPACE_ENGINE_NATIVE_CANDIDATE_EXACT)) {
        he_decline(&check->read, HE_SHAPE);
        return;
    }
    SpaceReadToken entry = space_read_token(space);
    CettaIndex prefix = space_imported_length(space), end = space_length64(space);
    he_admitted_span(check, space, entry, goal, q, forms, prefix, end);
    if (!own_only)
        he_admitted_span(check, space, entry, goal, q, forms, 0u, prefix);
    if (!space_read_token_is_current(entry))
        he_decline(&check->read, HE_CHANGED);
}

void he_admitted_snapshot(HeAdmittedCheck *check, Space *space, const Atom *query,
                          unsigned forms, bool captured) {
    if (!captured) {
        he_decline(&check->read, HE_RESOURCE);
        return;
    }
    HeTerm goal = {.cell = query};
    int q = he_class(goal);
    if (q < 0 || CETTA_COORDINATION_ACTIVE()) {
        he_decline(&check->read, HE_SHAPE);
        return;
    }
    SpaceReadToken root = space_read_token(space);
    uint32_t deps = space_dependency_count(space);
    if (deps > HE_READ_ATOMS) {
        he_decline(&check->read, HE_RESOURCE);
        return;
    }
    he_admitted_member(check, space, false, goal, q, forms);
    for (uint32_t i = 0u; i < deps && check->read.coverage == HE_COVERED; ++i) {
        Space *member = space_dependency_at(space, i);
        if (!member) {
            he_decline(&check->read, HE_CHANGED);
            return;
        }
        he_admitted_member(check, member, true, goal, q, forms);
    }
    if (!space_read_token_is_current(root))
        he_decline(&check->read, HE_CHANGED);
}

void he_admitted_offer(HeAdmittedCheck *check, SpaceEquationOccurrenceId actual,
    bool rigid, CettaFrameIdentity frame, const Atom *body, const Bindings *bindings) {
    HeReadCheck *read = &check->read;
    if (read->coverage != HE_COVERED || read->mismatch)
        return;
    unsigned rank = read->offered;
    if (rank == read->offers) {
        read->mismatch = true;
        return;
    }
    const HeAdmittedSource *want = &check->source[rank];
#ifdef HE_EQUATION_CHECK_NEGATIVE_CONTROLS
    if (read->fault && rank == 0u && !strcmp(read->fault, "admitted-wrong-slot"))
        actual.logical_index ^= 1u;
    if (read->fault && rank == 0u && !strcmp(read->fault, "admitted-wrong-policy"))
        rigid = !rigid;
#endif
    /* A dependency with the same rank and content is still a different
     * occurrence. The entry coordinates are compared without reopening a
     * space after the guest's first body had an opportunity to edit it. */
    if (want->slot != actual.logical_index || want->rigid != rigid ||
        want->read.space != actual.read.space || want->read.instance_id != actual.read.instance_id ||
        want->read.revision != actual.read.revision || want->read.prefix_epoch != actual.read.prefix_epoch ||
        want->read.base_prefix_epoch != actual.read.base_prefix_epoch ||
        want->read.base_dependency_epoch != actual.read.base_dependency_epoch ||
        (actual.has_equation_id && want->atom != actual.equation_id)) {
        read->mismatch = true;
        return;
    }
    read->slot = rank;
    read->frame = frame;
    he_read_offer(read, body, bindings);
    check->directional += rigid && read->offered == rank + 1u;
}

void he_admitted_end(HeAdmittedCheck *check, bool stopped, CettaCount emitted,
                     CettaTermMatchStatus status) {
    HeReadCheck *read = &check->read;
    if (status != CETTA_TERM_MATCH_OK && status != CETTA_TERM_MATCH_MISMATCH)
        he_decline(read, status == CETTA_TERM_MATCH_NO_MEMORY ? HE_RESOURCE : HE_SHAPE);
    CettaCheckPoint point = stopped ? CETTA_CHECK_POINT_HE_ADMITTED_STOPPED
                                   : CETTA_CHECK_POINT_HE_ADMITTED_COMPLETE;
    if (read->coverage != HE_COVERED)
        he_admitted_coverage(point, read->coverage);
    else if (read->mismatch || emitted != read->offered ||
             (!stopped && read->offered != read->offers))
        cetta_check_disagree(he_route, point);
    else {
        cetta_check_agree(he_route, point);
        if (check->directional)
            cetta_check_count(he_route, CETTA_CHECK_POINT_HE_ADMITTED_RIGID_OFFER,
                CETTA_CHECK_VERDICT_AGREE, CETTA_CHECK_CAUSE_COUNT, check->directional);
#ifdef HE_CHECK_BOTH_OPEN
        if (read->open_offers)
            cetta_check_count(he_route, CETTA_CHECK_POINT_HE_BOTH_OPEN_OFFER,
                CETTA_CHECK_VERDICT_AGREE, CETTA_CHECK_CAUSE_COUNT, read->open_offers);
#endif
    }
    free(check);
}
#endif
