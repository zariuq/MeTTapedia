/* Private observer. Keep the independent scan at the compilation boundary;
 * a later cursor legitimately uses a clause removed from the live Space. */
#include "checked.h"

#define PE_CHECK_ROUTE CETTA_CHECK_EVALUATOR_PETTA_COMPILED_ORIGIN

enum { PE_READ_LIMIT = 1024, PE_TERM_LIMIT = 256, PE_DEPTH_LIMIT = 24 };

static bool pe_checked_trace;

__attribute__((constructor))
static void pe_checked_trace_start(void) {
    const char *enabled = getenv("CETTA_PETTA_COMPILED_ORIGIN_TRACE");
    pe_checked_trace = enabled && strcmp(enabled, "1") == 0;
}

bool port_oem_trace_enabled(void) {
    return pe_checked_trace;
}

typedef enum {
    PE_ABSENT, PE_EXACT, PE_WRONG, PE_SHAPE, PE_RESOURCE, PE_CHANGED,
} PeCheckStatus;

typedef struct {
    uint64_t instance, revision, prefix;
    CettaIndex index;
    PeCheckStatus syntax, word;
} PeCheckedSource;

static void pe_checked_count(CettaCheckPoint point, PeCheckStatus status) {
    if (status == PE_EXACT)
        cetta_check_agree(PE_CHECK_ROUTE, point);
    else if (status == PE_WRONG)
        cetta_check_disagree(PE_CHECK_ROUTE, point);
    else
        cetta_check_uncovered(PE_CHECK_ROUTE, point,
            status == PE_RESOURCE ? CETTA_CHECK_CAUSE_RESOURCE :
            status == PE_CHANGED ? CETTA_CHECK_CAUSE_PETTA_CHANGED :
            CETTA_CHECK_CAUSE_PETTA_SHAPE);
}

static bool pe_checked_fault(const char *name) {
#ifdef PETTA_COMPILED_CHECK_NEGATIVE_CONTROLS
    const char *fault = getenv("CETTA_PETTA_COMPILED_CHECK_FAULT");
    return fault && strcmp(fault, name) == 0;
#else
    (void)name;
    return false;
#endif
}

/* Restrict the comparison, not the executor. In particular don't treat
 * identity-bearing grounded values as ordinary symbolic syntax. */
static PeCheckStatus pe_checked_syntax(const Atom *a, unsigned depth, unsigned *fuel) {
    if (!a)
        return PE_SHAPE;
    if (!*fuel || depth > PE_DEPTH_LIMIT)
        return PE_RESOURCE;
    --*fuel;
    if (a->kind == ATOM_SYMBOL || a->kind == ATOM_VAR)
        return PE_EXACT;
    if (a->kind != ATOM_EXPR)
        return PE_SHAPE;
    for (CettaExprLen i = 0u; i < a->expr.len; ++i) {
        PeCheckStatus result = pe_checked_syntax(a->expr.elems[i], depth + 1u, fuel);
        if (result != PE_EXACT)
            return result;
    }
    return PE_EXACT;
}

static PeCheckStatus pe_checked_region(Space *space, SymbolId head) {
    if (!space || space->overlay_base || space_dependency_count(space) ||
        space_imported_length(space) || space_reads_type_evidence(space) ||
        space_alias_head_in_carrier(space, head))
        return PE_SHAPE;
    return space_length64(space) <= PE_READ_LIMIT ? PE_EXACT : PE_RESOURCE;
}

static PeCheckedSource pe_checked_source(
    Space *space, SymbolId head, const PettaEquationCandidate *candidate) {
    SpaceEquationOccurrenceId occurrence = candidate->occurrence;
    PeCheckedSource result = {
        .instance = occurrence.read.instance_id, .revision = occurrence.read.revision,
        .prefix = occurrence.read.prefix_epoch, .index = occurrence.logical_index,
        .syntax = pe_checked_region(space, head),
    };
    if (result.syntax != PE_EXACT)
        return result;
    SpaceReadToken live = space_read_token(space);
    if (occurrence.read.space != space || !result.instance ||
        result.instance != live.instance_id || !result.revision ||
        result.revision > live.revision || result.prefix != live.prefix_epoch ||
        result.index >= space_length64(space)) {
        result.syntax = PE_WRONG;
        return result;
    }
    Atom *raw = space_get_at64(space, result.index);
    if (occurrence.has_equation_id &&
        occurrence.equation_id != space_get_atom_id_at64(space, result.index)) {
        result.syntax = PE_WRONG;
        return result;
    }
    unsigned fuel = PE_TERM_LIMIT;
    result.syntax = pe_checked_syntax(raw, 0u, &fuel);
    if (result.syntax == PE_EXACT)
        result.syntax = pe_checked_syntax(candidate->equation, 0u, &fuel);
    if (result.syntax == PE_EXACT && !atom_alpha_eq(raw, candidate->equation))
        result.syntax = PE_WRONG;
    if (!space_read_token_matches_live_space(live, space))
        result.syntax = PE_CHANGED;

    /* Switch to another physical occurrence without changing any syntax. */
    if (result.syntax == PE_EXACT && pe_checked_fault("equal-occurrence") &&
        result.index + 1u < space_length64(space)) {
        Atom *next = space_get_at64(space, result.index + 1u);
        fuel = PE_TERM_LIMIT;
        if (pe_checked_syntax(next, 0u, &fuel) == PE_EXACT && atom_alpha_eq(raw, next))
            ++result.index;
    }
    if (pe_checked_fault("owner"))
        ++result.instance;
    if (pe_checked_fault("future-read"))
        result.revision = live.revision + 1u;
    return result;
}
