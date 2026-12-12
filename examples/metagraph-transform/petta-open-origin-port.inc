/* Private observer. Copy only scalar identities; print borrowed terms
 * while the ordinary choice still owns them. */
static _Atomic uint64_t port_open_serial = 1u;

static uint64_t port_open_begin(const Atom *head, size_t count, Space *space) {
    if (!head || head->kind != ATOM_SYMBOL)
        return 0u;
    const char *name = symbol_bytes(g_symbols, head->sym_id);
    if (!name || (strcmp(name, "open-resume") && strcmp(name, "late-bound")))
        return 0u;
    uint64_t ticket = atomic_fetch_add_explicit(&port_open_serial, 1u, memory_order_relaxed);
    SpaceReadToken live = space_read_token(space);
    fprintf(stderr, "[open-origin]\tbegin\t%" PRIu64 "\t%s\t%zu\t%" PRIu64 "\t%" PRIu64 "\n",
            ticket, name, count, live.instance_id, live.revision);
    return ticket;
}

static void port_open_inspect(
        uint64_t t, size_t i, const PettaEquationCandidate *c, Space *live_space) {
    if (!t) return;
    SpaceReadToken live = space_read_token(live_space);
    const SpaceEquationOccurrenceId *id = &c->occurrence;
    fprintf(stderr, "[open-origin]\tinspect\t%" PRIu64 "\t%zu\t%" PRIu64
            "\t%" PRIu64 "\t%" PRIu64 "\t%" PRIu64 "\t%d\t",
            t, i, id->read.instance_id, id->read.revision,
            live.revision, (uint64_t)id->logical_index,
            id->has_equation_id ? 1 : 0);
    atom_print(c->equation, stderr);
    fputc('\n', stderr);
}

static void port_open_match(
        uint64_t t, size_t i, CettaFrameIdentity frame, bool activation,
        Atom *body, const Bindings *environment) {
    if (!t) return;
    fprintf(stderr, "[open-origin]\tmatch\t%" PRIu64 "\t%zu\t%" PRIu64 "\t%d\t",
            t, i, frame.word, activation ? 1 : 0);
    atom_print(body, stderr);
    fputc('\n', stderr);
    BindingsIterator iter = {.bindings = environment};
    Binding b;
    while (bindings_iterator_next(&iter, &b)) {
        const char *spelling = b.spelling == SYMBOL_ID_NONE
            ? "-" : symbol_bytes(g_symbols,b.spelling);
        Atom *value = b.value.skeleton;
        /* The fixture passes a single variable inside a box. Keep
         * its exact identity, not just the spelling the printer chose. */
        const Atom *reference = value;
        if (value && value->kind == ATOM_EXPR && value->expr.len == 2u &&
            atom_is_symbol(value->expr.elems[0], "box"))
            reference = value->expr.elems[1];
        fprintf(stderr, "[open-origin]\tbinding\t%" PRIu64 "\t%zu\t%" PRIu64
                "\t%" PRIu64 "\t%s\t%" PRIu64 "\t%" PRIu64 "\t%" PRIu64 "\t",
                t, i, b.var_id.base, b.var_id.epoch.word, spelling,
                binding_value_epoch(b.value).word,
                reference && reference->kind == ATOM_VAR ? reference->var_id.base : (uint64_t)0,
                reference && reference->kind == ATOM_VAR ? reference->var_id.epoch.word : (uint64_t)0);
        if (value) atom_print(value,stderr); else fputs("<none>",stderr);
        fputc('\n', stderr);
    }
}

static void port_open_boundary(const char *event, const PettaChoice *choice) {
    if (choice->kind == PETTA_CHOICE_EQUATION && choice->as.equation.port_ticket)
        fprintf(stderr, "[open-origin]\t%s\t%" PRIu64 "\t%zu\t%zu\n",
                event, choice->as.equation.port_ticket,
                choice->as.equation.next_equation, choice->as.equation.equation_len);
}

static void port_open_prune(const PettaChoice *choices, size_t lo, size_t hi) {
    for (size_t i = lo; i < hi; ++i)
        port_open_boundary("stop", &choices[i]);
}
