/* The compiled slot belongs to an immutable program generation.
 * The reference table is not stored in OemEquation. */
typedef struct {
    uint64_t id;
    SymbolId head;
    PeCheckedSource checked;
} OemPortSource;

typedef struct OemPortProgram {
    const CettaOpenEquationProgram *owner;
    OemPortSource *sources;
    uint32_t len, cap;
    struct OemPortProgram *next;
} OemPortProgram;

static pthread_mutex_t oem_port_program_lock = PTHREAD_MUTEX_INITIALIZER;
static OemPortProgram *oem_port_programs;
static _Atomic uint64_t oem_port_serial = 1u;

static uint64_t oem_port_ticket(void) {
    return atomic_fetch_add_explicit(&oem_port_serial, 1u, memory_order_relaxed);
}

static OemPortProgram *oem_port_program(const CettaOpenEquationProgram *program, bool create) {
    for (OemPortProgram *p = oem_port_programs; p; p = p->next)
        if (p->owner == program)
            return p;
    if (!create)
        return NULL;
    OemPortProgram *p = calloc(1u, sizeof(*p));
    if (p) {
        p->owner = program;
        p->next = oem_port_programs;
        oem_port_programs = p;
    }
    return p;
}

static OemPortSource oem_port_original(const CettaOpenEquationProgram *program, uint32_t slot) {
    pthread_mutex_lock(&oem_port_program_lock);
    const OemPortProgram *p = oem_port_program(program, false);
    OemPortSource evidence = p && slot < p->len ? p->sources[slot] : (OemPortSource){0};
    pthread_mutex_unlock(&oem_port_program_lock);
    return evidence;
}

static void oem_port_put(const CettaOpenEquationProgram *program, uint32_t slot, OemPortSource source) {
    enum { OEM_PORT_MAX_SOURCES = 4096u };
    if (slot >= OEM_PORT_MAX_SOURCES)
        return;
    pthread_mutex_lock(&oem_port_program_lock);
    OemPortProgram *p = oem_port_program(program, true);
    if (p && slot >= p->cap) {
        uint32_t cap = p->cap ? p->cap : 16u;
        while (cap <= slot)
            cap *= 2u;
        OemPortSource *grown = realloc(p->sources, (size_t)cap * sizeof(*grown));
        if (grown) {
            p->sources = grown;
            p->cap = cap;
        }
    }
    if (p && slot < p->cap) {
        while (p->len <= slot)
            p->sources[p->len++] = (OemPortSource){0};
        p->sources[slot] = source;
    }
    pthread_mutex_unlock(&oem_port_program_lock);
}

static void oem_port_change_word(const CettaOpenEquationProgram *program, uint32_t slot,
                                 PeCheckStatus status) {
    pthread_mutex_lock(&oem_port_program_lock);
    OemPortProgram *p = oem_port_program(program, false);
    if (p && slot < p->len && p->sources[slot].id)
        p->sources[slot].checked.word = status;
    pthread_mutex_unlock(&oem_port_program_lock);
}

static void oem_port_program_trim(const CettaOpenEquationProgram *program, uint32_t first) {
    pthread_mutex_lock(&oem_port_program_lock);
    OemPortProgram *p = oem_port_program(program, false);
    if (p && p->len > first)
        p->len = first;
    pthread_mutex_unlock(&oem_port_program_lock);
}

static void oem_port_program_forget(const CettaOpenEquationProgram *program) {
    pthread_mutex_lock(&oem_port_program_lock);
    OemPortProgram **next = &oem_port_programs;
    while (*next && (*next)->owner != program)
        next = &(*next)->next;
    if (*next) {
        OemPortProgram *dead = *next;
        *next = dead->next;
        free(dead->sources);
        free(dead);
    }
    pthread_mutex_unlock(&oem_port_program_lock);
}

static void oem_port_record_source(const CettaOpenEquationProgram *program, uint32_t slot,
                                   Space *space, SymbolId head, const PettaEquationCandidate *c,
                                   bool sampled) {
    if (!cetta_check_period(PE_CHECK_ROUTE))
        return;
    const char *name = symbol_bytes(g_symbols, head);
    if (!name)
        return;
    PeCheckedSource checked = sampled ? pe_checked_source(space, head, c)
                                     : (PeCheckedSource){0};
    if (checked.syntax == PE_EXACT && !pe_checked_fault("future-read") &&
        !space_read_token_matches_live_space(c->occurrence.read, space))
        checked.syntax = PE_CHANGED;
    uint64_t id = oem_port_ticket();
    oem_port_put(program, slot, (OemPortSource){id, head, checked});
    if (pe_checked_trace) {
        const SpaceEquationOccurrenceId *r = &c->occurrence;
        fprintf(stderr, "[compiled-origin]\tsource\t%" PRIu64 "\t%s\t%" PRIu64
                "\t%" PRIu64 "\t%" PRIu64 "\t%d\t",
                id, name, r->read.instance_id, r->read.revision,
                (uint64_t)r->logical_index, r->has_equation_id ? 1 : 0);
        atom_print(c->equation, stderr);
        fputc('\n', stderr);
    }
}
