/* Record an unbound argument's actual cell before the head program
 * runs. Cell coordinates are only compared within a cursor generation. */
typedef struct {
    uint64_t base, epoch;
    uint32_t generation;
} OemPortCell;

static OemPortCell oem_port_cell(const CettaOpenEquationCursor *cursor,
                                const OemPortSource *source, Atom **args, uint32_t arity) {
    if (!source->id || !arity)
        return (OemPortCell){0};
    const char *name = symbol_bytes(g_symbols, source->head);
    uint32_t payload = strcmp(name, "open-resume") == 0 ? 1u : 0u;
    if (arity <= payload)
        return (OemPortCell){0};
    Atom *box = oem_deref(cursor, args[payload]);
    if (!box || box->kind != ATOM_EXPR || box->expr.len != 2u ||
        !atom_is_symbol(box->expr.elems[0], "box"))
        return (OemPortCell){0};
    Atom *cell = oem_deref(cursor, box->expr.elems[1]);
    uint32_t index;
    if (!cell || !oem_is_cell(cursor, cell, &index))
        return (OemPortCell){0};
    return (OemPortCell){cell->var_id.base, cell->var_id.epoch.word, cursor->collect_epoch};
}

static void oem_port_activate(CettaOpenEquationCursor *cursor, const OemPortSource *s,
                              OemPortCell cell, Space *space) {
    if (!s->id)
        return;
    if (!cursor->port_id)
        cursor->port_id = oem_port_ticket();
    uint64_t parent = cursor->port_branch;
    cursor->port_branch = oem_port_ticket();
    SpaceReadToken live = space_read_token(space);
    fprintf(stderr, "[compiled-origin]\tactivate\t%" PRIu64 "\t%" PRIu64 "\t%"
            PRIu64 "\t%" PRIu64 "\t%" PRIu64 "\t%" PRIu64 "\t%"
            PRIu64 "\t%" PRIu64 "\t%" PRIu32 "\n", cursor->port_id,
            cursor->port_branch, parent, s->id, live.instance_id, live.revision,
            cell.base, cell.epoch, cell.generation);
}

static void oem_port_item(const CettaOpenEquationCursor *cursor, Atom *item) {
    if (!cursor->port_branch)
        return;
    fprintf(stderr, "[compiled-origin]\titem\t%" PRIu64 "\t%" PRIu64 "\t",
            cursor->port_id, cursor->port_branch);
    atom_print(item, stderr);
    fputc('\n', stderr);
}

static void oem_port_note_stop(const CettaOpenEquationCursor *cursor, uint32_t height, uint64_t branch) {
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
            cursor->port_id, branch, remaining);
}

static void oem_port_stop(const CettaOpenEquationCursor *cursor, uint32_t height) {
    oem_port_note_stop(cursor, height, cursor->port_branch);
}

void port_oem_host_stop(const CettaOpenEquationCursor *cursor, uint32_t height) {
    if (cursor && cursor->port_loan)
        oem_port_note_stop(cursor, height, cursor->port_loan_branch);
}

static void oem_port_outcome(CettaOpenEquationCursor *cursor, CettaOpenEquationStep step, Atom *value) {
    uint64_t branch = step == CETTA_OPEN_EQUATION_ANSWER ? cursor->port_answer
                    : step == CETTA_OPEN_EQUATION_HOST ? cursor->port_branch : 0u;
    if (!branch)
        return;
    cursor->port_loan_branch = branch;
    cursor->port_loan = oem_port_ticket();
    fprintf(stderr, "[compiled-origin]\tloan\t%" PRIu64 "\t%" PRIu64 "\t%" PRIu64 "\t%s\t",
            cursor->port_id, branch, cursor->port_loan,
            step == CETTA_OPEN_EQUATION_ANSWER ? "answer" : "host");
    if (value) atom_print(value, stderr);
    else if (cursor->host_goal) atom_print(cursor->host_goal, stderr);
    else fputs("<none>", stderr);
    fputc('\n', stderr);
}

bool port_oem_read(const CettaOpenEquationCursor *cursor, uint64_t ids[3]) {
    if (!cursor || !cursor->port_loan)
        return false;
    ids[0] = cursor->port_id;
    ids[1] = cursor->port_loan_branch;
    ids[2] = cursor->port_loan;
    return true;
}

void port_oem_accept(const uint64_t ids[3], const char *mode) {
    fprintf(stderr, "[compiled-origin]\taccept\t%" PRIu64 "\t%" PRIu64 "\t%" PRIu64 "\t%s\n",
            ids[0], ids[1], ids[2], mode);
}

void port_oem_accepted(const CettaOpenEquationCursor *cursor, const char *mode) {
    uint64_t ids[3];
    if (port_oem_read(cursor, ids))
        port_oem_accept(ids, mode);
}
