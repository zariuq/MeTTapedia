static void oem_port_activate(CettaOpenEquationCursor *cursor, const OemPortSource *source,
                              OemPortCell cell, Space *space) {
    if (!source->id)
        return;
    OemPortState *s = oem_port_state(cursor, false);
    if (!s || s->uncovered)
        return;
    /* A restore from a trial is not a restore from the choice stack.
     * The observed activation point must be past the speculative head. */
    if (cursor->trial_active) {
        s->uncovered = true;
        return;
    }
    SpaceReadToken live = space_read_token(space);
    if (source->checked.word != PE_ABSENT) {
        PeCheckStatus verdict = source->checked.word;
        if (verdict == PE_EXACT && (live.instance_id != source->checked.instance ||
                                   live.revision < source->checked.revision))
            verdict = PE_WRONG;
        pe_checked_count(CETTA_CHECK_POINT_PETTA_COMPILED_ACTIVATION, verdict);
    }
    uint64_t parent = s->branch;
    s->branch = oem_port_ticket();
    if (pe_checked_trace)
        fprintf(stderr, "[compiled-origin]\tactivate\t%" PRIu64 "\t%" PRIu64 "\t%"
                PRIu64 "\t%" PRIu64 "\t%" PRIu64 "\t%" PRIu64 "\t%"
                PRIu64 "\t%" PRIu64 "\t%" PRIu32 "\n", s->id, s->branch, parent,
                source->id, live.instance_id, live.revision, cell.base, cell.epoch, cell.generation);
}

static void oem_port_item(const CettaOpenEquationCursor *cursor, Atom *item) {
    if (!pe_checked_trace)
        return;
    OemPortState *s = oem_port_state(cursor, false);
    if (s && !s->uncovered && s->branch) {
        fprintf(stderr, "[compiled-origin]\titem\t%" PRIu64 "\t%" PRIu64 "\t", s->id, s->branch);
        atom_print(item, stderr);
        fputc('\n', stderr);
    }
}

static void oem_port_note_stop(const CettaOpenEquationCursor *cursor,
                                uint64_t id, uint64_t branch, uint32_t height) {
    if (!branch)
        return;
    uint64_t remaining = 0u;
    for (uint32_t i = height; i < cursor->frame_len; ++i) {
        const OemFrame *f = &cursor->frames[i];
        if (f->relation < OEM_FIRST_MARKER_FRAME && f->program &&
            f->relation < f->program->relation_len) {
            uint32_t count = f->program->relations[f->relation].equation_count;
            if (f->next < count)
                remaining += count - f->next;
        }
    }
    fprintf(stderr, "[compiled-origin]\tstop\t%" PRIu64 "\t%" PRIu64 "\t%" PRIu64 "\n",
            id, branch, remaining);
}

static void oem_port_stop(const CettaOpenEquationCursor *cursor, uint32_t height) {
    if (!pe_checked_trace)
        return;
    OemPortState *s = oem_port_state(cursor, false);
    if (s && !s->uncovered)
        oem_port_note_stop(cursor, s->id, s->branch, height);
}

void port_oem_host_stop(const CettaOpenEquationCursor *cursor, uint32_t height) {
    if (!pe_checked_trace)
        return;
    OemPortState *s = oem_port_state(cursor, false);
    if (s && !s->uncovered && s->loan)
        oem_port_note_stop(cursor, s->id, s->loan_branch, height);
}

static void oem_port_outcome(CettaOpenEquationCursor *cursor, CettaOpenEquationStep step, Atom *value) {
    if (step != CETTA_OPEN_EQUATION_ANSWER && step != CETTA_OPEN_EQUATION_HOST)
        return;
    OemPortState *s = oem_port_state(cursor, false);
    if (!s || s->uncovered) {
        if (cetta_check_sample(PE_CHECK_ROUTE))
            pe_checked_count(CETTA_CHECK_POINT_PETTA_COMPILED_LOAN, PE_RESOURCE);
        return;
    }
    uint64_t branch = step == CETTA_OPEN_EQUATION_ANSWER ? s->answer : s->branch;
    if (!branch) {
        if (cetta_check_sample(PE_CHECK_ROUTE))
            pe_checked_count(CETTA_CHECK_POINT_PETTA_COMPILED_LOAN, PE_SHAPE);
        return;
    }
    s->loan_branch = branch;
    s->loan = oem_port_ticket();
    s->audit = pe_checked_loan_issue(cursor, s, step, value);
    if (!pe_checked_trace)
        return;
    fprintf(stderr, "[compiled-origin]\tloan\t%" PRIu64 "\t%" PRIu64 "\t%" PRIu64 "\t%s\t",
            s->id, branch, s->loan, step == CETTA_OPEN_EQUATION_ANSWER ? "answer" : "host");
    if (value) atom_print(value, stderr);
    else if (cursor->host_goal) atom_print(cursor->host_goal, stderr);
    else fputs("<none>", stderr);
    fputc('\n', stderr);
}

bool port_oem_read(const CettaOpenEquationCursor *cursor, uint64_t ids[4]) {
    const OemPortState *s = oem_port_state(cursor, false);
    if (!s || s->uncovered || !s->loan)
        return false;
    ids[0] = s->id;
    ids[1] = s->loan_branch;
    ids[2] = s->loan;
    ids[3] = s->audit;
    return true;
}

void port_oem_accept(const uint64_t ids[4], const char *mode, bool owned_top) {
    pe_checked_delivered(ids, mode, owned_top);
    if (pe_checked_trace)
        fprintf(stderr, "[compiled-origin]\taccept\t%" PRIu64 "\t%" PRIu64 "\t%" PRIu64 "\t%s\n",
                ids[0], ids[1], ids[2], mode);
}

void port_oem_accepted(const CettaOpenEquationCursor *cursor, const char *mode) {
    uint64_t ids[4];
    if (port_oem_read(cursor, ids))
        port_oem_accept(ids, mode, false);
}
