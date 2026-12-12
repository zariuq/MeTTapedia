/* Include in the private reader. This is a finite congruence on the
 * subterms of the visible, non-reflexive ground declarations. It never
 * calls the native alias index, normalizer, or term interner. */
enum {
    PEA_NODES = 256, PEA_SLOTS = PEA_NODES * 2, PEA_CHILDREN = 4096,
    PEA_ARITY = 128, PEA_TERM_READS = 8192, PEA_MAX_DEPTH = 64,
    PEA_NODE_NONE = UINT16_MAX,
};

typedef struct {
    const Atom *key;
    uint16_t arity, children, color, next, tail, size;
    bool in_carrier;
} PeaNode;

typedef struct {
    uint16_t size, used_children;
    size_t work;
    bool petta_leaves;
    PeaNode nodes[PEA_NODES];
    uint16_t children[PEA_CHILDREN];
    uint16_t symbols[PEA_SLOTS]; /* index + 1; zero is empty */
    struct { const Atom *key; uint16_t index; } memo[PEA_SLOTS];
} PeaGraph;

typedef enum { PEA_TERM_VALID, PEA_TERM_OPEN, PEA_TERM_SHAPE, PEA_TERM_LIMIT } PeaTermStatus;

static unsigned pea_slot(uint64_t hash) {
    hash ^= hash >> 33;
    return (unsigned)((hash * UINT64_C(0xff51afd7ed558ccd)) >> 55);
}

static unsigned pea_symbol_slot(const PeaGraph *g, SymbolId id) {
    unsigned slot = pea_slot(id);
    while (g->symbols[slot] && g->nodes[g->symbols[slot] - 1u].key->sym_id != id)
        slot = (slot + 1u) % PEA_SLOTS;
    return slot;
}

static uint16_t pea_symbol(const PeaGraph *g, SymbolId id) {
    if (!id)
        return PEA_NODE_NONE;
    uint16_t slot = g->symbols[pea_symbol_slot(g, id)];
    return slot ? (uint16_t)(slot - 1u) : PEA_NODE_NONE;
}

static bool pea_scalar_equal(const Atom *a, const Atom *b) {
    if (a->ground.gkind != b->ground.gkind)
        return false;
    switch (a->ground.gkind) {
    case GV_INT: return a->ground.ival == b->ground.ival;
    case GV_BOOL: return a->ground.bval == b->ground.bval;
    case GV_STRING:
        return a->ground.slen == b->ground.slen &&
            !memcmp(a->ground.sval, b->ground.sval, a->ground.slen);
    /* A PeTTa float is a Prolog-style scalar key, including signed zeros. */
    case GV_FLOAT: return !memcmp(&a->ground.fval, &b->ground.fval, sizeof(double));
    default: return false;
    }
}

static PeaTermStatus pea_record(PeaGraph *g, const Atom *a, uint16_t *out, unsigned depth) {
    if (!a)
        return PEA_TERM_SHAPE;
    if (depth > PEA_MAX_DEPTH || !g->work)
        return PEA_TERM_LIMIT;
    --g->work;
    if (a->kind == ATOM_VAR)
        return PEA_TERM_OPEN;
    if (a->kind == ATOM_SYMBOL) {
        if (!a->sym_id)
            return PEA_TERM_SHAPE;
        unsigned slot = pea_symbol_slot(g, a->sym_id);
        if (g->symbols[slot]) {
            *out = (uint16_t)(g->symbols[slot] - 1u);
            return PEA_TERM_VALID;
        }
        if (g->size == PEA_NODES)
            return PEA_TERM_LIMIT;
        uint16_t id = g->size++;
        g->symbols[slot] = (uint16_t)(id + 1u);
        g->nodes[id] = (PeaNode){.key = a, .color = id, .next = PEA_NODE_NONE, .tail = id, .size = 1u};
        *out = id;
        return PEA_TERM_VALID;
    }
    unsigned slot = pea_slot((uintptr_t)a >> 3u);
    if (g->memo[slot].key == a) {
        *out = g->memo[slot].index;
        return PEA_TERM_VALID;
    }
    uint16_t children[PEA_ARITY], arity = 0u;
    if (a->kind == ATOM_EXPR) {
        if (a->expr.len > PEA_ARITY)
            return PEA_TERM_LIMIT;
        arity = (uint16_t)a->expr.len;
        for (uint16_t j = 0u; j < arity; ++j) {
            PeaTermStatus child = pea_record(g, a->expr.elems[j], &children[j], depth + 1u);
            if (child != PEA_TERM_VALID)
                return child;
        }
    } else if (a->kind != ATOM_GROUNDED ||
               !(a->ground.gkind == GV_INT || a->ground.gkind == GV_BOOL ||
                 a->ground.gkind == GV_STRING || (g->petta_leaves && a->ground.gkind == GV_FLOAT))) {
        return PEA_TERM_SHAPE;
    }
    for (uint16_t k = 0u; k < g->size; ++k) {
        const PeaNode *n = &g->nodes[k];
        if (n->key->kind != a->kind)
            continue;
        bool equal = a->kind == ATOM_EXPR
            ? n->arity == arity && !memcmp(g->children + n->children, children, arity * sizeof(*children))
            : pea_scalar_equal(n->key, a);
        if (equal) {
            g->memo[slot].key = a;
            *out = g->memo[slot].index = k;
            return PEA_TERM_VALID;
        }
    }
    if (g->size == PEA_NODES || arity > PEA_CHILDREN - g->used_children)
        return PEA_TERM_LIMIT;
    uint16_t id = g->size++, start = g->used_children;
    memcpy(g->children + start, children, arity * sizeof(*children));
    g->used_children = (uint16_t)(start + arity);
    g->nodes[id] = (PeaNode){a, arity, start, id, PEA_NODE_NONE, id, 1u, false};
    g->memo[slot].key = a;
    *out = g->memo[slot].index = id;
    return PEA_TERM_VALID;
}

static void pea_mark(PeaGraph *g, uint16_t id) {
    PeaNode *n = &g->nodes[id];
    if (n->in_carrier)
        return;
    n->in_carrier = true;
    for (uint16_t k = 0u; k < n->arity; ++k)
        pea_mark(g, g->children[n->children + k]);
}

/* A color is a class label, not a representative term. Recolor only
 * the smaller class on a strict join, and preserve O(1) equivalence reads. */
static bool pea_join(PeaGraph *g, uint16_t a, uint16_t b) {
    uint16_t x = g->nodes[a].color, y = g->nodes[b].color;
    if (x == y)
        return false;
    if (g->nodes[x].size < g->nodes[y].size) {
        uint16_t swap = x;
        x = y;
        y = swap;
    }
    PeaNode *large = &g->nodes[x], *small = &g->nodes[y];
    for (uint16_t k = y; k != PEA_NODE_NONE; k = g->nodes[k].next)
        g->nodes[k].color = x;
    g->nodes[large->tail].next = y;
    large->tail = small->tail;
    large->size = (uint16_t)(large->size + small->size);
    return true;
}

static bool pea_same_signature(const PeaGraph *g, const uint16_t *before, uint16_t i, uint16_t j) {
    const PeaNode *a = &g->nodes[i], *b = &g->nodes[j];
    if (a->arity != b->arity)
        return false;
    for (uint16_t k = 0u; k < a->arity; ++k)
        if (before[g->children[a->children + k]] != before[g->children[b->children + k]])
            return false;
    return true;
}

/* The input to each pass is its entry partition. Applications with the
 * same vector of child classes fire together. Hashes only choose a
 * bucket; exact vectors decide membership. Each changing pass joins
 * classes, so a finite inventory reaches a fixed point. */
static void pea_close(PeaGraph *g) {
    bool changed;
    do {
        uint16_t before[PEA_NODES], buckets[PEA_SLOTS] = {0};
        for (uint16_t v = 0u; v < g->size; ++v)
            before[v] = g->nodes[v].color;
        changed = false;
        for (uint16_t v = 0u; v < g->size; ++v) {
            const PeaNode *n = &g->nodes[v];
            if (!n->in_carrier || !n->arity)
                continue;
            uint64_t hash = n->arity;
            for (uint16_t k = 0u; k < n->arity; ++k)
                hash = (hash ^ before[g->children[n->children + k]]) * UINT64_C(1099511628211);
            unsigned slot = pea_slot(hash);
            while (buckets[slot] && !pea_same_signature(g, before, v, (uint16_t)(buckets[slot] - 1u)))
                slot = (slot + 1u) % PEA_SLOTS;
            if (!buckets[slot])
                buckets[slot] = (uint16_t)(v + 1u);
            else
                changed |= pea_join(g, v, (uint16_t)(buckets[slot] - 1u));
        }
    } while (changed);
}

static PeaVerdict pea_declaration(PeaGraph *g, const PeoAliasHostApi *host, const Atom *term) {
    if (term->kind != ATOM_EXPR || term->expr.len < 3u)
        return PEA_EXACT;
    const Atom *op = term->expr.elems[0];
    SymbolId form = op->kind == ATOM_SYMBOL ? op->sym_id : SYMBOL_ID_NONE;
    if (form != host->alias && form != host->prefer_left && form != host->prefer_right)
        return PEA_EXACT;
    if (term->expr.len > g->work)
        return PEA_CAPACITY;
    for (CettaExprLen i = 1u; i + 1u < term->expr.len; ++i) {
        if (!g->work)
            return PEA_CAPACITY;
        --g->work;
        const Atom *a = term->expr.elems[i], *b = term->expr.elems[i + 1u];
        if (!a || !b)
            return PEA_SHAPE;
        /* An open pair contributes no edge, even if some of its leaves
         * have no independently checkable grounded equality. */
        if (atom_has_vars(a) || atom_has_vars(b))
            continue;
        uint16_t left = 0u, right = 0u;
        PeaTermStatus x = pea_record(g, a, &left, 0u), y = pea_record(g, b, &right, 0u);
        if (x == PEA_TERM_OPEN || y == PEA_TERM_OPEN)
            continue;
        if (x == PEA_TERM_LIMIT || y == PEA_TERM_LIMIT)
            return PEA_CAPACITY;
        if (x != PEA_TERM_VALID || y != PEA_TERM_VALID)
            return PEA_SHAPE;
        if (left == right)
            continue;
        pea_mark(g, left);
        pea_mark(g, right);
        pea_join(g, left, right);
    }
    return PEA_EXACT;
}
