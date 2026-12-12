/* This is compiled only in the separately named diagnostic owner. Every
 * pointer in a receipt is either a live lookup key, or an integer used just
 * at the synchronous handover; no packet root is retained by the observer. */
#include "he-prepared-delivery-port.h"

#include <stdlib.h>
#include <string.h>

enum { HD_LIVE_OWNERS = 64 };

typedef struct {
    CettaCallOutcomeKind kind;
    CettaCallResultForm form;
    bool final, delayed, contextual;
} HdWord;

typedef struct {
    const CettaOwnedExecution *address;
    const CettaPreparedPureAnswerCursor *cursor;
    uint64_t lifetime, issued, sequence;
    HdWord word;
    bool pending, decided;
} HdOwner;

typedef struct HdPull {
    struct HdPull *parent;
    const void *target;
    const CettaPreparedPureAnswerCursor *cursor;
    uint64_t lifetime;
    CettaOwnedExecutionStep step;
    CettaEvalCompletion completion;
    HdWord word;
    uintptr_t term, delayed, environment;
    bool seen, repeated;
} HdPull;

static _Thread_local HdOwner *hd_owners;
static _Thread_local unsigned hd_live_owners;
static _Thread_local uint64_t hd_lifetime;
static _Thread_local HdPull *hd_pull;

static void hd_grade(CettaCheckPoint at, bool pass) {
    if (pass)
        cetta_check_agree(CETTA_CHECK_EVALUATOR_HE_PREPARED_DELIVERY, at);
    else
        cetta_check_disagree(CETTA_CHECK_EVALUATOR_HE_PREPARED_DELIVERY, at);
}

static void hd_uncovered(CettaCheckPoint at, CettaCheckCause why) {
    cetta_check_uncovered(CETTA_CHECK_EVALUATOR_HE_PREPARED_DELIVERY, at, why);
}

static HdOwner *hd_find(const CettaOwnedExecution *execution) {
    if (!hd_owners)
        return NULL;
    for (unsigned i = 0u; i < HD_LIVE_OWNERS; ++i)
        if (hd_owners[i].address == execution)
            return &hd_owners[i];
    return NULL;
}

static HdWord hd_read(const CettaOwnedReturn *item) {
    return (HdWord){.kind = item->outcome.kind,
        .form = item->outcome.kind == CETTA_CALL_VALUE
            ? item->outcome.result_form : CETTA_CALL_RESULT_EXPRESSION,
        .final = item->final, .delayed = item->outcome.delayed != NULL,
        .contextual = item->environment != NULL};
}

static bool hd_eq(HdWord a, HdWord b) {
    return a.kind == b.kind && a.form == b.form && a.final == b.final &&
        a.delayed == b.delayed && a.contextual == b.contextual;
}

static bool hd_fault(const char *at) {
#ifdef HE_PREPARED_DELIVERY_NEGATIVE_CONTROLS
    const char *selected = getenv("CETTA_PREPARED_DELIVERY_FAULT");
    return selected && !strcmp(at, selected);
#else
    (void)at;
    return false;
#endif
}

void he_prepared_delivery_bind(CettaOwnedExecution *execution,
                              CettaPreparedPureAnswerCursor *cursor) {
    if (!he_prepared_delivery_enabled() || !execution || !cursor)
        return;
    if (hd_lifetime == UINT64_MAX) {
        hd_uncovered(CETTA_CHECK_POINT_HE_DELIVERY_INSTALL, CETTA_CHECK_CAUSE_RESOURCE);
        return;
    }
    if (!hd_owners)
        hd_owners = calloc(HD_LIVE_OWNERS, sizeof(*hd_owners));
    if (!hd_owners) {
        hd_uncovered(CETTA_CHECK_POINT_HE_DELIVERY_INSTALL, CETTA_CHECK_CAUSE_RESOURCE);
        return;
    }
    HdOwner *slot = hd_find(execution);
    if (!slot)
        for (unsigned i = 0u; i < HD_LIVE_OWNERS; ++i)
            if (!hd_owners[i].address) {
                slot = &hd_owners[i];
                break;
            }
    if (!slot) {
        hd_uncovered(CETTA_CHECK_POINT_HE_DELIVERY_INSTALL, CETTA_CHECK_CAUSE_RESOURCE);
        return;
    }
    if (!slot->address)
        ++hd_live_owners;
    *slot = (HdOwner){.address = execution, .cursor = cursor, .lifetime = ++hd_lifetime};
}

/* The producer must have written the very return cell of this pull. Nested
 * cursors and native helper calls cannot fulfil the outer pull by accident. */
void he_prepared_delivery_issue(const CettaPreparedPureAnswerCursor *cursor,
        const CettaOwnedReturn *out, CettaOwnedExecutionStep step,
        CettaEvalCompletion completion) {
    HdPull *pull = hd_pull;
    if (!pull || pull->cursor != cursor || pull->target != out)
        return;
    /* A handoff can be completed inside the same pull. It is not a second
     * returned occurrence. Only a second return is inconsistent. */
    if (pull->seen && pull->step == CETTA_OWNED_EXECUTION_RETURN)
        pull->repeated = true;
    pull->seen = true;
    pull->step = step;
    pull->completion = completion;
    if (step == CETTA_OWNED_EXECUTION_RETURN) {
        pull->word = hd_read(out);
        pull->term = (uintptr_t)out->outcome.term;
        pull->delayed = (uintptr_t)out->outcome.delayed;
        pull->environment = (uintptr_t)out->environment;
    }
}

static void hd_begin(HdPull *pull, const CettaOwnedExecution *ex,
                     const CettaOwnedReturn *target) {
    const HdOwner *owner = hd_find(ex);
    *pull = (HdPull){.parent = hd_pull, .target = target,
        .cursor = owner ? owner->cursor : NULL, .lifetime = owner ? owner->lifetime : 0u};
    hd_pull = pull;
}

static void hd_end(const HdPull *pull, const CettaOwnedExecution *ex,
                   CettaOwnedExecutionStep step) {
    hd_pull = pull->parent;
    if (!pull->lifetime)
        return;
    HdOwner *owner = hd_find(ex);
    const bool present = owner && owner->lifetime == pull->lifetime;
    if (step == CETTA_OWNED_EXECUTION_RETURN) {
        if (!present)
            return;
        owner->pending = true;
        owner->decided = pull->seen && pull->step == CETTA_OWNED_EXECUTION_RETURN &&
            owner->issued != UINT64_MAX;
        if (!owner->decided) {
            hd_uncovered(CETTA_CHECK_POINT_HE_DELIVERY_INSTALL,
                         CETTA_CHECK_CAUSE_PREPARED_SOURCE_UNCOVERED);
            return;
        }
        owner->sequence = ++owner->issued;
        owner->word = pull->word;
        const CettaOwnedReturn *item = &ex->pending;
        bool same = !pull->repeated && ex->has_pending && !ex->terminal &&
            hd_eq(pull->word, hd_read(item)) &&
            pull->term == (uintptr_t)item->outcome.term &&
            pull->delayed == (uintptr_t)item->outcome.delayed &&
            pull->environment == (uintptr_t)item->environment &&
            pull->completion == ex->completion;
        hd_grade(CETTA_CHECK_POINT_HE_DELIVERY_INSTALL, same);
        return;
    }
    if (present) {
        owner->pending = false;
        owner->decided = false;
        if (!pull->seen || (pull->step == CETTA_OWNED_EXECUTION_HANDOFF &&
                            pull->completion == CETTA_EVAL_COMPLETE &&
                            step != CETTA_OWNED_EXECUTION_HANDOFF)) {
            hd_uncovered(CETTA_CHECK_POINT_HE_DELIVERY_STOP,
                         CETTA_CHECK_CAUSE_PREPARED_SOURCE_UNCOVERED);
        } else {
            hd_grade(CETTA_CHECK_POINT_HE_DELIVERY_STOP,
                !pull->repeated && pull->step == step &&
                pull->completion == ex->completion && !ex->has_pending &&
                ex->stop == step && ex->terminal == (step != CETTA_OWNED_EXECUTION_PAUSED));
        }
    }
}

static bool hd_pending(const HdOwner *owner, const CettaOwnedExecution *ex) {
    if (!owner || !owner->pending || !owner->decided ||
        !ex->has_pending || ex->terminal || ex->accepted == UINT64_MAX)
        return false;
    return owner->sequence == ex->accepted + 1u && hd_eq(owner->word, hd_read(&ex->pending));
}

static void hd_refuse(const CettaOwnedExecution *ex) {
    const HdOwner *owner = hd_find(ex);
    if (!owner)
        return;
    if (!owner->decided)
        hd_uncovered(CETTA_CHECK_POINT_HE_DELIVERY_RETAIN,
                     CETTA_CHECK_CAUSE_PREPARED_SOURCE_UNCOVERED);
    else
        hd_grade(CETTA_CHECK_POINT_HE_DELIVERY_RETAIN,
            hd_pending(owner, ex) && ex->stop == CETTA_OWNED_EXECUTION_PAUSED);
}

typedef struct {
    uint64_t lifetime, before;
    bool known, same, final;
} HdAcceptance;

static HdAcceptance hd_start_accept(const CettaOwnedExecution *ex,
                                    bool consulted, bool current) {
    const HdOwner *owner = hd_find(ex);
    if (!owner)
        return (HdAcceptance){0};
    HdWord seen = hd_read(&ex->pending);
    uint64_t ordinal = ex->accepted + 1u;
    if (hd_fault("role"))
        seen.kind = seen.kind == CETTA_CALL_RAISED ? CETTA_CALL_VALUE : CETTA_CALL_RAISED;
    if (hd_fault("occurrence"))
        ++ordinal; /* Evidence only, even when both result atoms are equal. */
    bool actual_authority = !ex->final_is_current || (consulted && current);
    return (HdAcceptance){.lifetime = owner->lifetime, .before = ex->accepted,
        .known = owner->decided,
        .same = hd_pending(owner, ex) && ordinal == owner->sequence && hd_eq(owner->word, seen),
        .final = owner->word.final && ex->completion == CETTA_EVAL_COMPLETE && actual_authority};
}

static void hd_finish_accept(const CettaOwnedExecution *ex, HdAcceptance item) {
    if (!item.lifetime)
        return;
    HdOwner *owner = hd_find(ex);
    if (!owner || owner->lifetime != item.lifetime) {
        hd_uncovered(CETTA_CHECK_POINT_HE_DELIVERY_ACCEPT,
                     CETTA_CHECK_CAUSE_PREPARED_SOURCE_UNCOVERED);
        return;
    }
    if (!item.known) {
        hd_uncovered(CETTA_CHECK_POINT_HE_DELIVERY_ACCEPT,
                     CETTA_CHECK_CAUSE_PREPARED_SOURCE_UNCOVERED);
        hd_uncovered(CETTA_CHECK_POINT_HE_DELIVERY_CLOSURE,
                     CETTA_CHECK_CAUSE_PREPARED_SOURCE_UNCOVERED);
    } else {
        const bool consumed = !ex->has_pending && ex->accepted == item.before + 1u;
        hd_grade(CETTA_CHECK_POINT_HE_DELIVERY_ACCEPT, item.same && consumed);
        bool closed = ex->terminal && ex->stop == CETTA_OWNED_EXECUTION_COMPLETE;
        if (hd_fault("closure"))
            closed = !closed;
        hd_grade(CETTA_CHECK_POINT_HE_DELIVERY_CLOSURE,
            consumed && closed == item.final && (closed || !ex->terminal));
    }
    owner->pending = false;
    owner->decided = false;
}

static void hd_cancel(const CettaOwnedExecution *ex) {
    HdOwner *owner = hd_find(ex);
    if (owner) {
        *owner = (HdOwner){0};
        if (--hd_live_owners == 0u) {
            free(hd_owners);
            hd_owners = NULL;
        }
    }
}
