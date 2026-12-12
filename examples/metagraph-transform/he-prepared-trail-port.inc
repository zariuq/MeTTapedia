/* Detached state for the optional prepared answer-cursor observer. Cursor
 * and program addresses are lookup keys only, never evidence. Release them
 * on the original lifetime boundaries; externally issued keys do not repeat.
 * Saved frame prefixes are indexed by depth, so relocation/collection of the
 * native frame or value arena does not change any key in the observer. */
#ifdef HE_PREPARED_ATTEMPTS
#include "he-prepared-attempt-reference.inc"
#endif

typedef enum {
    TRAIL_NO_SOURCE,
    TRAIL_SOURCE_AGREES,
    TRAIL_SOURCE_DIFFERS,
    TRAIL_SOURCE_CHANGED,
    TRAIL_SOURCE_RESOURCE,
} TrailGrade;

typedef struct {
    uint64_t serial, member, revision;
    CettaIndex rank, imported;
    AtomId atom;
    TrailGrade grade;
    bool printed;
#ifdef HE_PREPARED_ATTEMPTS
    PaRule *rule;
    PaStatus snapshot;
#endif
} TrailOrigin;

typedef struct TrailProgram {
    struct TrailProgram *next;
    const CettaPreparedPureProgram *owner;
    size_t count, capacity;
    TrailOrigin *origin;
} TrailProgram;

typedef struct TrailCursor {
    struct TrailCursor *next;
    const CettaPreparedPureAnswerCursor *owner;
    size_t count, capacity;
    uint64_t *prefix;
    uint64_t invocation, branch;
    bool lost;
} TrailCursor;

static pthread_mutex_t trail_lock = PTHREAD_MUTEX_INITIALIZER;
static TrailProgram *trail_programs;
static TrailCursor *trail_cursors;
static uint64_t trail_origins = 1u, trail_calls = 1u, trail_branches = 1u;
static char *trail_filter;
static size_t trail_filter_length;

static void trail_release_filter(void) {
    free(trail_filter);
}

__attribute__((constructor)) static void trail_configure(void) {
    const char *setting = getenv("CETTA_PRIVATE_PREPARED_TRAIL");
    if (!setting || !*setting)
        return;
    size_t length = strlen(setting);
    trail_filter = malloc(length + 1u);
    if (!trail_filter) {
        fputs("[pure-trail]\tuncovered\tresource\n", stderr);
        return;
    }
    memcpy(trail_filter, setting, length + 1u);
    trail_filter_length = strcmp(trail_filter, "*") == 0 ? 0u : length;
    (void)atexit(trail_release_filter);
    trail_requested = true;
#ifdef HE_PREPARED_CENSUS
    cetta_private_prepared_family_refresh();
#endif
}

static TrailProgram **trail_program_slot(const CettaPreparedPureProgram *owner) {
    TrailProgram **link = &trail_programs;
    while (*link && (*link)->owner != owner)
        link = &(*link)->next;
    return link;
}

static TrailCursor **trail_cursor_slot(const CettaPreparedPureAnswerCursor *owner) {
    TrailCursor **link = &trail_cursors;
    while (*link && (*link)->owner != owner)
        link = &(*link)->next;
    return link;
}

static void trail_uncovered(const char *cause) {
    if (trail_requested)
        fprintf(stderr, "[pure-trail]\tuncovered\t%s\n", cause);
}

static bool trail_producer(const CettaPreparedPureProgram *owner) {
    return owner->answer_producer && owner->match_decision_semantics.language_id == CETTA_LANGUAGE_HE;
}

static bool trail_prints_head(const char *head) {
    return trail_requested && head && !strncmp(head, trail_filter, trail_filter_length);
}

static bool trail_tracks(const CettaPreparedPureProgram *owner, const char *head) {
    return trail_producer(owner) && (trail_checking() || trail_prints_head(head));
}

/* A raw address in an old origin is never dereferenced. The compile call's
 * space may still publish that member, in which case read under its guard. */
static const Space *trail_live_member(const Space *root, SpaceReadToken read) {
    if (root == read.space)
        return root;
    uint32_t count = space_dependency_count(root);
    for (uint32_t i = 0u; i < count; ++i) {
        const Space *member = space_dependency_at(root, i);
        if (member == read.space)
            return member;
    }
    return NULL;
}

static void trail_remember(const CettaPreparedPureProgram *owner, size_t index,
                           const SpaceEquationOccurrence *occurrence, const char *head) {
    if (!trail_tracks(owner, head))
        return;
    CETTA_SCOPED_SPACE_OBSERVE(trail_source, owner->space);
    SpaceReadToken read = occurrence->id.read;
    const Space *member = trail_live_member(owner->space, read);
    if (!member || !space_read_token_matches_live_space(read, member)) {
        trail_uncovered("changed-source");
        return;
    }
    CettaIndex base = space_imported_length(member);
    pthread_mutex_lock(&trail_lock);
    TrailProgram **slot = trail_program_slot(owner);
    if (!*slot) {
        *slot = calloc(1u, sizeof(**slot));
        if (*slot)
            (*slot)->owner = owner;
    }
    TrailProgram *program = *slot;
    if (!program || trail_origins == UINT64_MAX ||
        !prepared_pure_reserve((void **)&program->origin, sizeof(*program->origin),
                               &program->capacity, index + 1u)) {
        trail_uncovered("resource");
    } else {
        for (size_t i = program->count; i <= index; ++i)
            program->origin[i] = (TrailOrigin){0};
        if (program->count <= index)
            program->count = index + 1u;
        TrailOrigin origin = {
            .serial = trail_origins++, .member = read.instance_id, .revision = read.revision,
            .rank = occurrence->id.logical_index, .imported = base, .atom = occurrence->id.equation_id,
            .grade = TRAIL_NO_SOURCE, .printed = trail_prints_head(head),
        };
#ifdef CETTA_PREPARED_TRAIL_NEGATIVE_CONTROL
        if (strcmp(head, "trail-leaf") == 0)
            origin.rank++;
#endif
#ifdef HE_PREPARED_ATTEMPTS
        free(program->origin[index].rule);
#endif
        program->origin[index] = origin;
        if (origin.printed) {
            fprintf(stderr, "[pure-trail]\tcompile\t%" PRIu64 "\t%" PRIu64 "\t%" PRIu64 "\t%" PRIu64 "\t%" PRIu64 "\t%s\n",
                    origin.serial, read.instance_id, read.revision,
                    (uint64_t)occurrence->id.logical_index, (uint64_t)base, head);
        }
    }
    pthread_mutex_unlock(&trail_lock);
}

static uint64_t trail_origin(const TrailProgram *program, size_t index) {
    return program && index < program->count ? program->origin[index].serial : 0u;
}

#ifdef CETTA_PREPARED_TRAIL_REGISTRY
static void trail_grade(CettaCheckPoint point, TrailGrade grade) {
    const CettaCheckRoute route = CETTA_CHECK_EVALUATOR_HE_PREPARED_SOURCE;
    switch (grade) {
    case TRAIL_SOURCE_AGREES: cetta_check_agree(route, point); break;
    case TRAIL_SOURCE_DIFFERS: cetta_check_disagree(route, point); break;
    case TRAIL_SOURCE_CHANGED: cetta_check_uncovered(route, point, CETTA_CHECK_CAUSE_PETTA_CHANGED); break;
    case TRAIL_SOURCE_RESOURCE: cetta_check_uncovered(route, point, CETTA_CHECK_CAUSE_RESOURCE); break;
    default: cetta_check_uncovered(route, point, CETTA_CHECK_CAUSE_PREPARED_SOURCE_UNCOVERED); break;
    }
}
#endif

/* Independently read the bounded ordered source word at a completed native
 * compile. In particular, two equal equation terms at different ranks are
 * separate entries. Do not recover the word from the prepared head index. */
typedef struct {
    TrailProgram *program;
    size_t index, last;
    CettaCount budget;
    SymbolId head;
    bool differs;
    const char *uncovered;
} TrailSourceCheck;

/* Classify the raw occurrence without using either equation index. */
static const char *trail_source_head(const TermUniverse *universe, AtomId atom,
                                     SymbolId *head) {
    *head = SYMBOL_ID_NONE;
    const CettaTermHdr *node = tu_hdr(universe, atom);
    if (!node)
        return "unsupported-shape";
    if (node->tag != ATOM_EXPR || tu_arity(universe, atom) != 3u)
        return NULL;
    AtomId marker = tu_child(universe, atom, 0u);
    const CettaTermHdr *marker_shape = tu_hdr(universe, marker);
    if (!marker_shape || marker_shape->tag != ATOM_SYMBOL ||
        tu_sym(universe, marker) != g_builtin_syms.equals)
        return NULL;
    AtomId lhs = tu_child(universe, atom, 1u);
    const CettaTermHdr *shape = tu_hdr(universe, lhs);
    if (!shape || shape->tag != ATOM_EXPR || tu_arity(universe, lhs) == 0u)
        return "unsupported-head";
    AtomId first = tu_child(universe, lhs, 0u);
    const CettaTermHdr *first_shape = tu_hdr(universe, first);
    if (!first_shape || first_shape->tag != ATOM_SYMBOL)
        return "unsupported-head";
    *head = tu_sym(universe, first);
    return NULL;
}

static void trail_source_compare(TrailSourceCheck *check, const TermUniverse *universe,
                                 SpaceReadToken source, CettaIndex imported,
                                 CettaIndex rank, AtomId atom) {
    if (check->index >= check->last) {
        check->differs = true;
    } else if (!check->program || check->index >= check->program->count ||
               !check->program->origin[check->index].serial) {
        check->uncovered = "missing-source";
    } else {
        TrailOrigin *origin = &check->program->origin[check->index];
        if (origin->member == source.instance_id && origin->revision != source.revision)
            check->uncovered = "changed-source";
        if (origin->member != source.instance_id ||
            origin->rank != rank || origin->imported != imported || origin->atom != atom)
            check->differs = true;
#ifdef HE_PREPARED_ATTEMPTS
        if (!check->uncovered && !check->differs && trail_attempts_checking()) {
            free(origin->rule);
            origin->rule = NULL;
            origin->snapshot = pa_capture_rule(universe, atom, &origin->rule);
        }
#else
        (void)universe;
#endif
    }
    if (check->index < check->last)
        ++check->index;
}

static void trail_source_range(TrailSourceCheck *check, const Space *space,
                               SpaceReadToken source, CettaIndex imported,
                               CettaIndex from, CettaIndex to) {
    const TermUniverse *universe = space->native.universe;
    for (CettaIndex i = from; !check->uncovered && i < to; ++i) {
        if (check->budget == 0u) {
            check->uncovered = "resource";
            return;
        }
        check->budget--;
        AtomId atom = space_get_atom_id_at64(space, i);
        SymbolId head;
        check->uncovered = trail_source_head(universe, atom, &head);
        if (!check->uncovered && head != SYMBOL_ID_NONE && head == check->head)
            trail_source_compare(check, universe, source, imported, i, atom);
    }
}

static bool trail_source_member_supported(const Space *space) {
    return space && !space->overlay_base && !space_reads_type_evidence(space) &&
        space->native.universe && !space_dense_facts(space) &&
        (space->match_backend.kind == SPACE_ENGINE_NATIVE ||
         space->match_backend.kind == SPACE_ENGINE_NATIVE_CANDIDATE_EXACT);
}

static void trail_source_member(TrailSourceCheck *check, const Space *space, bool own_only) {
    if (check->uncovered)
        return;
    if (!trail_source_member_supported(space)) {
        check->uncovered = "unsupported-space";
        return;
    }
    CettaCount length = space_length64(space);
    CettaIndex imported = space_imported_length(space);
    if (imported > length) {
        check->uncovered = "changed-source";
        return;
    }
    SpaceReadToken source = space_read_token(space);
    trail_source_range(check, space, source, imported, imported, length);
    if (!own_only)
        trail_source_range(check, space, source, imported, 0u, imported);
}

#ifdef HE_PREPARED_CENSUS
#include "he-prepared-census.inc"
#endif

static void trail_verify_head(const CettaPreparedPureProgram *owner, uint32_t head_index,
                              SpaceReadToken started) {
    const PreparedPureHead *head = &owner->heads[head_index];
    const char *name = symbol_bytes(g_symbols, head->head);
    if (!trail_tracks(owner, name))
        return;
    const Space *space = owner->space;
    CETTA_SCOPED_SPACE_OBSERVE(trail_source, space);
    pthread_mutex_lock(&trail_lock);
    TrailProgram *program = *trail_program_slot(owner);
    TrailSourceCheck check = {program, head->first_equation,
        (size_t)head->first_equation + head->equation_count, 4096u, head->head, false, NULL};
    if (!space_read_token_matches_live_space(started, space)) {
        check.uncovered = "changed-source";
    } else {
#ifdef HE_PREPARED_CENSUS
        if (!(trail_census_checking() && tc_project(&check, space)))
#endif
        {
            trail_source_member(&check, space, false);
            uint32_t dependencies = space_dependency_count(space);
            if (dependencies > 64u)
                check.uncovered = "resource";
            for (uint32_t i = 0u; i < dependencies && !check.uncovered; ++i)
                trail_source_member(&check, space_dependency_at(space, i), true);
        }
    }
    TrailGrade grade = TRAIL_SOURCE_AGREES;
    if (check.uncovered) {
        grade = strcmp(check.uncovered, "resource") == 0 ? TRAIL_SOURCE_RESOURCE :
            strcmp(check.uncovered, "changed-source") == 0 ? TRAIL_SOURCE_CHANGED : TRAIL_NO_SOURCE;
    } else if (check.differs || check.index != check.last) {
        grade = TRAIL_SOURCE_DIFFERS;
    }
    for (size_t i = head->first_equation; i < check.last && program && i < program->count; ++i)
        program->origin[i].grade = grade;
#ifdef CETTA_PREPARED_TRAIL_REGISTRY
    if (trail_source_checking())
        trail_grade(CETTA_CHECK_POINT_HE_PREPARED_SOURCE_WORD, grade);
#endif
#ifdef HE_PREPARED_CENSUS
    if (trail_census_checking())
        tc_word_grade(grade);
#endif
    if (trail_prints_head(name)) {
        if (check.uncovered)
            fprintf(stderr, "[pure-source]\t%s\tuncovered\t%s\n", name, check.uncovered);
        else
            fprintf(stderr, "[pure-source]\t%s\t%s\t%u\n", name,
                    grade == TRAIL_SOURCE_AGREES ? "agree" : "disagree", head->equation_count);
    }
    pthread_mutex_unlock(&trail_lock);
}

static void trail_forget(const CettaPreparedPureProgram *owner) {
    pthread_mutex_lock(&trail_lock);
    TrailProgram **slot = trail_program_slot(owner);
    if (*slot) {
        TrailProgram *dead = *slot;
        *slot = dead->next;
#ifdef HE_PREPARED_ATTEMPTS
        for (size_t i = 0u; i < dead->count; ++i)
            free(dead->origin[i].rule);
#endif
        free(dead->origin);
        free(dead);
    }
    pthread_mutex_unlock(&trail_lock);
}

static void trail_push(const CettaPreparedPureAnswerCursor *owner) {
    pthread_mutex_lock(&trail_lock);
    TrailCursor **slot = trail_cursor_slot(owner);
    if (!*slot && owner->frame_len == 0u && *trail_program_slot(owner->program)) {
        *slot = calloc(1u, sizeof(**slot));
        if (*slot)
            (*slot)->owner = owner;
        else
            trail_uncovered("resource");
    }
    TrailCursor *cursor = *slot;
    if (cursor && !cursor->lost) {
        size_t depth = owner->frame_len;
        if (prepared_pure_reserve((void **)&cursor->prefix, sizeof(*cursor->prefix),
                                  &cursor->capacity, depth + 1u)) {
            cursor->prefix[depth] = cursor->branch;
            cursor->count = depth + 1u;
        } else {
            cursor->lost = true;
            trail_uncovered("resource");
        }
    }
    pthread_mutex_unlock(&trail_lock);
}

static void trail_close(const CettaPreparedPureAnswerCursor *owner) {
    pthread_mutex_lock(&trail_lock);
    TrailCursor **slot = trail_cursor_slot(owner);
    if (*slot) {
        TrailCursor *dead = *slot;
        *slot = dead->next;
        free(dead->prefix);
        free(dead);
    }
    pthread_mutex_unlock(&trail_lock);
}

static void trail_reset(const CettaPreparedPureAnswerCursor *owner, size_t depth) {
    pthread_mutex_lock(&trail_lock);
    TrailCursor *cursor = *trail_cursor_slot(owner);
    if (cursor && !cursor->lost) {
        if (depth < cursor->count) {
            cursor->branch = cursor->prefix[depth];
        } else {
            cursor->lost = true;
            trail_uncovered("frontier");
        }
    }
    pthread_mutex_unlock(&trail_lock);
}

static void trail_select(const CettaPreparedPureAnswerCursor *owner, size_t index) {
    if (!trail_producer(owner->program))
        return;
    pthread_mutex_lock(&trail_lock);
    const TrailProgram *program = *trail_program_slot(owner->program);
#ifdef CETTA_PREPARED_TRAIL_REGISTRY
    if (trail_source_checking())
        trail_grade(CETTA_CHECK_POINT_HE_PREPARED_SELECTED_SOURCE,
                    program && index < program->count ? program->origin[index].grade : TRAIL_NO_SOURCE);
#endif
    TrailCursor *cursor = trail_requested ? *trail_cursor_slot(owner) : NULL;
    if (cursor && !cursor->lost) {
        uint64_t origin = program && index < program->count && program->origin[index].printed
            ? program->origin[index].serial : 0u;
        if (!origin || cursor->branch == UINT64_MAX) {
            cursor->branch = UINT64_MAX; /* An unobserved ancestor is not the empty prefix. */
        } else if (trail_calls == UINT64_MAX || trail_branches == UINT64_MAX) {
            cursor->lost = true;
            trail_uncovered("resource");
        } else {
            if (!cursor->invocation)
                cursor->invocation = trail_calls++;
            uint64_t parent = cursor->branch;
            cursor->branch = trail_branches++;
            fprintf(stderr, "[pure-trail]\tselect\t%" PRIu64 "\t%" PRIu64 "\t%" PRIu64 "\t%" PRIu64 "\n",
                    cursor->invocation, cursor->branch, parent, origin);
        }
    }
    pthread_mutex_unlock(&trail_lock);
}

#ifdef HE_PREPARED_ATTEMPTS
static bool pa_fault(const char *point) {
#ifdef HE_PREPARED_ATTEMPT_NEGATIVE_CONTROLS
    const char *selected = getenv("CETTA_PREPARED_ATTEMPT_FAULT");
    return selected && !strcmp(selected, point);
#else
    (void)point;
    return false;
#endif
}

static void pa_grade(CettaCheckPoint point, PaStatus status) {
    CettaCheckRoute entry = CETTA_CHECK_EVALUATOR_HE_PREPARED_ATTEMPTS;
    if (status == PA_READY)
        cetta_check_agree(entry, point);
    else if (status == PA_DIFFERENT)
        cetta_check_disagree(entry, point);
    else
        cetta_check_uncovered(entry, point, status == PA_RESOURCE
            ? CETTA_CHECK_CAUSE_RESOURCE : CETTA_CHECK_CAUSE_PREPARED_SOURCE_UNCOVERED);
}

/* The physical plan is a proposed name-to-slot map. A permutation of
 * locals works, but merging two names or losing a source name does not. */
static PaStatus pa_check_image(const CettaPreparedPureProgram *program,
                               const PreparedPureEquation *eq, PaImage *image) {
    if (eq->pattern_var_count != image->size || eq->first_pattern_var > program->pattern_var_len ||
        eq->pattern_var_count > program->pattern_var_len - eq->first_pattern_var)
        return PA_DIFFERENT;
    for (unsigned i = 0u; i < image->size; ++i) {
        const PreparedPureVarSlot *proposed = &program->pattern_vars[eq->first_pattern_var + i];
        uint32_t slot = proposed->slot;
        if (i == 1u && pa_fault("slot-alias"))
            slot = program->pattern_vars[eq->first_pattern_var].slot;
        PaBinding *binding = pa_binding(image, proposed->var);
        if (!binding || binding->slot != UINT32_MAX || slot >= eq->body.local_count ||
            slot >= program->match_cap)
            return PA_DIFFERENT;
        for (unsigned j = 0u; j < image->size; ++j)
            if (image->binding[j].slot == slot)
                return PA_DIFFERENT;
        binding->slot = slot;
    }
    for (unsigned i = 0u; i < image->size; ++i) {
        PaBinding *binding = &image->binding[i];
        unsigned slot = binding->slot;
        if (i == 0u && image->size > 1u && pa_fault("captured-slot"))
            slot = image->binding[1].slot;
        const Atom *observed = program->match_values[slot];
        PaStatus safe = pa_shape(observed, image, 0u);
        if (safe != PA_READY)
            return safe;
        PaStatus same = pa_same(binding->value, observed, image);
        if (same != PA_READY)
            return same;
    }
    return PA_READY;
}

static PaStatus pa_check_guard(const CettaPreparedPureProgram *program,
                              const PreparedPureEquation *eq, const PaGuard *guard,
                              PaImage *image, PreparedPureGuardState observed) {
    if (observed == PREPARED_PURE_GUARD_DECLINED || !guard->operation)
        return PA_SHAPE;
    if (eq->scalar_guard >= program->scalar_guard_len)
        return PA_DIFFERENT;
    const PreparedPureScalarGuard *lowered = &program->scalar_guards[eq->scalar_guard];
    if (!lowered->head || lowered->head->kind != ATOM_SYMBOL ||
        lowered->head->sym_id != guard->operation || lowered->expected_truth != guard->keep ||
        lowered->argument_count != 2u ||
        lowered->first_argument > program->scalar_guard_argument_len ||
        program->scalar_guard_argument_len - lowered->first_argument < 2u)
        return PA_DIFFERENT;
    int64_t operand[2];
    for (unsigned i = 0u; i < 2u; ++i) {
        const PaOperand *written = &guard->operands[i];
        const PreparedPureScalarGuardArgument *arg =
            &program->scalar_guard_arguments[lowered->first_argument + i];
        if (written->from_name != arg->from_slot)
            return PA_DIFFERENT;
        const Atom *got = arg->literal;
        if (written->from_name) {
            const PaBinding *binding = pa_binding(image, written->as.name);
            if (!binding || binding->slot != arg->slot || arg->slot >= program->match_cap)
                return PA_DIFFERENT;
            if (!pa_integer(binding->value, &operand[i]))
                return PA_SHAPE;
            got = program->match_values[arg->slot];
        } else {
            operand[i] = written->as.integer;
        }
        int64_t reported = 0;
        if (!pa_integer(got, &reported))
            return PA_SHAPE;
        if (i == 1u && reported < INT64_MAX && pa_fault("guard-operand"))
            reported++;
        if (reported != operand[i])
            return PA_DIFFERENT;
    }
    int64_t left = operand[0], right = operand[1];
    bool result = guard->operation == g_builtin_syms.op_lt ? left < right :
        guard->operation == g_builtin_syms.op_le ? left <= right :
        guard->operation == g_builtin_syms.op_gt ? left > right : left >= right;
    bool kept = observed == PREPARED_PURE_GUARD_ACCEPTED;
    if (pa_fault("guard-decision"))
        kept = !kept;
    return (result == guard->keep) == kept ? PA_READY : PA_DIFFERENT;
}

static void trail_attempt(const CettaPreparedPureProgram *program, size_t index,
                          Atom *const *arguments, uint32_t arity, PreparedPureMatchState matched,
                          PreparedPureGuardState guard, bool pruned) {
    if (!trail_producer(program))
        return;
    CettaCheckPoint point = pruned ? CETTA_CHECK_POINT_HE_PREPARED_HEAD_PRUNE :
        matched == PREPARED_PURE_MATCH_MATCHED ? CETTA_CHECK_POINT_HE_PREPARED_HEAD_IMAGE :
        matched == PREPARED_PURE_MATCH_MISMATCH ? CETTA_CHECK_POINT_HE_PREPARED_HEAD_MISS :
        CETTA_CHECK_POINT_HE_PREPARED_HEAD_DEFER;
    if (point == CETTA_CHECK_POINT_HE_PREPARED_HEAD_DEFER) {
        pa_grade(point, PA_SHAPE);
        return;
    }
    pthread_mutex_lock(&trail_lock);
    const TrailProgram *data = *trail_program_slot(program);
    const TrailOrigin *origin = data && index < data->count ? &data->origin[index] : NULL;
    PaStatus state = PA_SHAPE;
    PaImage image = {.left = PA_VISITS};
    const PreparedPureEquation *eq = &program->equations[index];
    if (origin && origin->grade == TRAIL_SOURCE_AGREES) {
        state = origin->snapshot;
        if (state == PA_READY) {
            state = pa_match_head(origin->rule, arguments, arity, &image);
            if (matched == PREPARED_PURE_MATCH_MATCHED) {
                if (state == PA_READY)
                    state = pa_check_image(program, eq, &image);
            } else if (state == PA_READY || state == PA_DIFFERENT) {
                state = state == PA_DIFFERENT ? PA_READY : PA_DIFFERENT;
            }
        }
    } else if (origin && origin->grade == TRAIL_SOURCE_RESOURCE) {
        state = PA_RESOURCE;
    }
    pa_grade(point, state);
    if (matched == PREPARED_PURE_MATCH_MATCHED && eq->scalar_guard != PREPARED_PURE_NO_SCALAR_GUARD) {
        CettaCheckPoint guard_point =
            guard == PREPARED_PURE_GUARD_ACCEPTED ? CETTA_CHECK_POINT_HE_PREPARED_GUARD_KEEP :
            guard == PREPARED_PURE_GUARD_REFUTED ? CETTA_CHECK_POINT_HE_PREPARED_GUARD_REFUSE :
            CETTA_CHECK_POINT_HE_PREPARED_GUARD_DEFER;
        pa_grade(guard_point, state == PA_READY ?
            pa_check_guard(program, eq, &origin->rule->guard, &image, guard) :
            state == PA_RESOURCE ? PA_RESOURCE : PA_SHAPE);
    }
    pthread_mutex_unlock(&trail_lock);
}
#endif

static const TrailCursor *trail_recording(const CettaPreparedPureAnswerCursor *owner) {
    const TrailCursor *cursor = *trail_cursor_slot(owner);
    return cursor && !cursor->lost && cursor->invocation ? cursor : NULL;
}

static void trail_loan(const CettaPreparedPureAnswerCursor *owner,
                       const CettaOwnedReturn *returned) {
    pthread_mutex_lock(&trail_lock);
    const TrailCursor *cursor = trail_recording(owner);
    if (cursor) {
        bool value = returned->outcome.kind == CETTA_CALL_VALUE &&
            returned->outcome.result_form == CETTA_CALL_RESULT_COMPLETED_VALUE;
        flockfile(stderr);
        fprintf(stderr, "[pure-trail]\tloan\t%" PRIu64 "\t%" PRIu64 "\t%" PRIu64 "\t%s\t",
                cursor->invocation, owner->answers, cursor->branch, value ? "value" : "other");
        if (returned->outcome.term)
            atom_print(returned->outcome.term, stderr);
        fputc('\n', stderr);
        funlockfile(stderr);
    }
    pthread_mutex_unlock(&trail_lock);
}

static void trail_end(const CettaPreparedPureAnswerCursor *owner, const char *reason) {
    pthread_mutex_lock(&trail_lock);
    const TrailCursor *cursor = owner ? trail_recording(owner) : NULL;
    if (cursor)
        fprintf(stderr, "[pure-trail]\tend\t%" PRIu64 "\t%" PRIu64 "\t%s\n",
                cursor->invocation, owner->answers, reason);
    pthread_mutex_unlock(&trail_lock);
}

static void trail_cut(const CettaPreparedPureAnswerCursor *owner,
                      CettaPreparedPureHandoffReason reason) {
    pthread_mutex_lock(&trail_lock);
    const TrailCursor *cursor = trail_recording(owner);
    if (cursor && owner->frame_len > cursor->count) {
        trail_uncovered("frontier");
        cursor = NULL;
    }
    if (cursor) {
        const char *kind = reason == CETTA_PREPARED_PURE_HANDOFF_STALE ? "stale" :
            reason == CETTA_PREPARED_PURE_HANDOFF_LIMIT ? "limit" :
            reason == CETTA_PREPARED_PURE_HANDOFF_NATIVE_RETURN ? "native" : "other";
        fprintf(stderr, "[pure-trail]\tcut\t%" PRIu64 "\t%" PRIu64 "\t%s\t%zu\n",
                cursor->invocation, owner->answers, kind, owner->frame_len);
        const TrailProgram *program = *trail_program_slot(owner->program);
        for (size_t i = 0u; i < owner->frame_len; ++i) {
            const PreparedPureAnswerFrame *frame = &owner->frames[i];
            const char *name = "-";
            uint64_t next = 0u;
            if (frame->head_index < owner->program->head_len) {
                const PreparedPureHead *head = &owner->program->heads[frame->head_index];
                name = symbol_bytes(g_symbols, head->head);
                if (frame->next_equation < head->equation_count)
                    next = trail_origin(program, head->first_equation + frame->next_equation);
            } else if (frame->head_index == PREPARED_PURE_NATIVE_FRAME &&
                       frame->native && frame->native->head && frame->native->head->kind == ATOM_SYMBOL) {
                name = symbol_bytes(g_symbols, frame->native->head->sym_id);
            }
            fprintf(stderr, "[pure-trail]\tpending\t%" PRIu64 "\t%zu\t%s\t%u\t%" PRIu64 "\t%" PRIu64 "\n",
                    cursor->invocation, i, name ? name : "-", frame->next_equation, cursor->prefix[i], next);
        }
    }
    pthread_mutex_unlock(&trail_lock);
}

static void trail_native_state(const CettaPreparedPureAnswerCursor *owner,
                               const char *event, bool entered, const CettaOwnedReturn *packet) {
    pthread_mutex_lock(&trail_lock);
    const TrailCursor *cursor = trail_recording(owner);
    if (cursor)
        fprintf(stderr, "[pure-trail]\t%s\t%" PRIu64 "\t%s\t%s\n",
                event, cursor->invocation, entered ? "entered" : "ready",
                !entered ? "none" : packet->outcome.kind == CETTA_CALL_SUSPENDED ? "suspended" : "other");
    pthread_mutex_unlock(&trail_lock);
}
