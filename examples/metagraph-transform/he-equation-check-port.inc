/* Passively expose the reached read. The fixture supplies the raw
 * inventory independently; do not perform a second lookup here. */
static _Atomic uint64_t he_check_serial = 1u;

static void he_check_begin(QueryResultSink *sink, Atom *query) {
    if (!query || query->kind != ATOM_EXPR || !query->expr.len ||
        !atom_is_symbol(query->expr.elems[0], "port-he-receipt"))
        return;
    sink->port_ticket = atomic_fetch_add_explicit(&he_check_serial, 1u, memory_order_relaxed);
    VarId caller = VAR_ID_NONE;
    if (query->expr.len == 3u && query->expr.elems[2]->kind == ATOM_VAR)
        caller = query->expr.elems[2]->var_id;
    fprintf(stderr, "[he-check]\tbegin\t%" PRIu64 "\t%" PRIu64 "\t%" PRIu64 "\t",
            sink->port_ticket, caller.base, caller.epoch.word);
    atom_print(query, stderr);
    fputc('\n', stderr);
}

static void he_check_member(QueryResultSink *sink, Space *space) {
    if (!sink->port_ticket)
        return;
    SpaceReadToken version = space_read_token(space);
    sink->port_owner = version.instance_id;
    sink->port_revision = version.revision;
    sink->port_member++;
    fprintf(stderr, "[he-check]\tmember\t%" PRIu64 "\t%" PRIu64 "\t%" PRIu64 "\t%" PRIu64 "\t%" PRIu64 "\t%d\n",
            sink->port_ticket, sink->port_member, sink->port_owner, sink->port_revision,
            (uint64_t)space_imported_length(space), space_has_overlay_base(space) ? 1 : 0);
}

static uint64_t he_check_slot(Space *s, const EqBucket *bucket, CettaIndex at) {
    if (!bucket->atom_indices || at >= bucket->len)
        return UINT64_MAX;
    CettaIndex id = bucket->atom_indices[at];
    return space_has_marks(s) ? space_occurrence_logical(s, id) : id;
}

static void he_check_attempt(
        QueryResultSink *sink, Space *s, const EqBucket *bucket,
        CettaIndex at, uint64_t frame, const char *event) {
    if (!sink->port_ticket)
        return;
    sink->port_index = he_check_slot(s, bucket, at);
    sink->port_frame = frame;
    fprintf(stderr, "[he-check]\t%s\t%" PRIu64 "\t%" PRIu64 "\t%" PRIu64 "\t%" PRIu64 "\n",
            event, sink->port_ticket, sink->port_member, sink->port_index, frame);
}

static void he_check_offer(QueryResultSink *sink, Atom *result, const Bindings *bindings) {
    if (!sink->port_ticket || !sink->port_frame)
        return;
    uint64_t at = sink->emitted;
    fprintf(stderr, "[he-check]\toffer\t%" PRIu64 "\t%" PRIu64 "\t%" PRIu64 "\t%" PRIu64 "\t%" PRIu64 "\t",
            sink->port_ticket, at, sink->port_member, sink->port_index, sink->port_frame);
    atom_print(result, stderr);
    fputc('\n', stderr);
    if (result->kind == ATOM_EXPR) {
        for (CettaExprLen i = 0; i < result->expr.len; ++i) {
            const Atom *part = result->expr.elems[i];
            if (part->kind == ATOM_VAR)
                fprintf(stderr, "[he-check]\tvar\t%" PRIu64 "\t%" PRIu64 "\t%" PRIu64 "\t%" PRIu64 "\t%" PRIu64 "\n",
                        sink->port_ticket, at, (uint64_t)i, part->var_id.base, part->var_id.epoch.word);
        }
    }
    BindingsIterator iter = {.bindings = bindings};
    Binding b;
    while (bindings_iterator_next(&iter, &b)) {
        fprintf(stderr, "[he-check]\tbind\t%" PRIu64 "\t%" PRIu64 "\t%" PRIu64 "\t%" PRIu64 "\t",
                sink->port_ticket, at, b.var_id.base, b.var_id.epoch.word);
        atom_print(b.value.skeleton, stderr);
        fputc('\n', stderr);
    }
}

static void he_check_end(QueryResultSink *sink) {
    if (sink->port_ticket)
        fprintf(stderr, "[he-check]\tend\t%" PRIu64 "\t%" PRIu64 "\t%s\n",
                sink->port_ticket, (uint64_t)sink->emitted,
                sink->stop ? "visitor-stop" : "producer-return");
}
