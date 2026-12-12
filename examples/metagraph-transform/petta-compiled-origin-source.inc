/* Metadata from the catalogue while its declaration lease is live. */
typedef struct {
    uint64_t id;
    SymbolId head;
} OemPortSource;

static _Atomic uint64_t oem_port_serial = 1u;

static uint64_t oem_port_ticket(void) {
    return atomic_fetch_add_explicit(&oem_port_serial, 1u, memory_order_relaxed);
}

static OemPortSource oem_port_source(SymbolId head, const PettaEquationCandidate *c) {
    const char *name = symbol_bytes(g_symbols, head);
    if (!name || (strcmp(name, "open-resume") && strcmp(name, "late-bound")))
        return (OemPortSource){0};
    uint64_t id = oem_port_ticket();
    const SpaceEquationOccurrenceId *r = &c->occurrence;
    fprintf(stderr, "[compiled-origin]\tsource\t%" PRIu64 "\t%s\t%" PRIu64
            "\t%" PRIu64 "\t%" PRIu64 "\t%d\t",
            id, name, r->read.instance_id, r->read.revision,
            (uint64_t)r->logical_index, r->has_equation_id ? 1 : 0);
    atom_print(c->equation, stderr);
    fputc('\n', stderr);
    return (OemPortSource){id, head};
}
