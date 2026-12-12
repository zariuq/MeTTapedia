/* Shadow marks index the native stack by depth, not addresses of frames.
 * The collector and suspension code may move the native frame vector. */
typedef struct OemPortState {
    const CettaOpenEquationCursor *owner;
    uint64_t id, branch, answer, loan, loan_branch, audit;
    uint64_t *marks;
    uint32_t length, capacity;
    bool uncovered;
    struct OemPortState *next;
} OemPortState;

static pthread_mutex_t oem_port_cursor_lock = PTHREAD_MUTEX_INITIALIZER;
static OemPortState *oem_port_cursors;

/* Access is serialized by the native cursor owner. The list lock only
 * protects ownership lookup when distinct cursors run on distinct threads. */
static OemPortState *oem_port_state(const CettaOpenEquationCursor *cursor, bool create) {
    if (!cursor)
        return NULL;
    pthread_mutex_lock(&oem_port_cursor_lock);
    OemPortState *s = oem_port_cursors;
    while (s && s->owner != cursor)
        s = s->next;
    if (!s && create) {
        s = calloc(1u, sizeof(*s));
        if (s) {
            s->owner = cursor;
            s->id = oem_port_ticket();
            s->next = oem_port_cursors;
            oem_port_cursors = s;
        }
    }
    pthread_mutex_unlock(&oem_port_cursor_lock);
    return s;
}

static void oem_port_cursor_forget(const CettaOpenEquationCursor *cursor) {
    pthread_mutex_lock(&oem_port_cursor_lock);
    OemPortState **next = &oem_port_cursors;
    while (*next && (*next)->owner != cursor)
        next = &(*next)->next;
    if (*next) {
        OemPortState *dead = *next;
        *next = dead->next;
        free(dead->marks);
        free(dead);
    }
    pthread_mutex_unlock(&oem_port_cursor_lock);
}

static void oem_port_push(CettaOpenEquationCursor *cursor) {
    enum { OEM_PORT_MAX_FRAMES = 8192u };
    /* A later return to depth one is not cursor creation. A missed initial
     * allocation cannot recover branch ancestry from a subsequent push. */
    OemPortState *s = oem_port_state(cursor, false);
    if (!s || s->uncovered)
        return;
    if (s->length + 1u != cursor->frame_len || cursor->frame_len > OEM_PORT_MAX_FRAMES) {
        s->uncovered = true;
        return;
    }
    if (s->length == s->capacity) {
        uint32_t cap = s->capacity ? 2u * s->capacity : 16u;
        uint64_t *grown = realloc(s->marks, (size_t)cap * sizeof(*grown));
        if (!grown) {
            s->uncovered = true;
            return;
        }
        s->marks = grown;
        s->capacity = cap;
    }
    s->marks[s->length++] = s->branch;
}

static void oem_port_restore(CettaOpenEquationCursor *cursor, uint32_t index) {
    OemPortState *s = oem_port_state(cursor, false);
    if (!s || s->uncovered)
        return;
    if (index >= s->length || s->length != cursor->frame_len)
        s->uncovered = true;
    else
        s->branch = s->marks[index];
}

static void oem_port_cut_marks(CettaOpenEquationCursor *cursor, uint32_t length) {
    OemPortState *s = oem_port_state(cursor, false);
    if (!s || s->uncovered)
        return;
    if (length > s->length)
        s->uncovered = true;
    else
        s->length = length;
}

static uint64_t oem_port_branch(const CettaOpenEquationCursor *cursor) {
    OemPortState *s = oem_port_state(cursor, false);
    return s && !s->uncovered ? s->branch : 0u;
}

static void oem_port_reset_return(const CettaOpenEquationCursor *cursor) {
    OemPortState *s = oem_port_state(cursor, false);
    if (s)
        s->answer = s->loan = s->audit = 0u;
}

static void oem_port_returned(const CettaOpenEquationCursor *cursor, uint64_t branch) {
    OemPortState *s = oem_port_state(cursor, false);
    if (s)
        s->answer = branch;
}
