/* Reference projection of one stored, named ordinary equation. The source
 * tokens keep full variable identities, not mutable term pointers, native
 * match opcodes or native local numbers. Only the diagnostic unit uses them. */
enum { PA_NODES = 192u, PA_NAMES = 64u, PA_DEPTH = 48u, PA_VISITS = 4096u };

typedef enum { PA_SHAPE = 0, PA_READY, PA_RESOURCE, PA_DIFFERENT } PaStatus;
typedef enum { PA_VAR, PA_INT, PA_SYMBOL, PA_EXPR } PaKind;

typedef struct {
    uint16_t end, arity;
    PaKind kind;
    union { VarId name; int64_t integer; SymbolId symbol; } as;
} PaNode;

typedef struct {
    bool from_name;
    union { VarId name; int64_t integer; } as;
} PaOperand;

typedef struct {
    SymbolId operation;
    bool keep;
    PaOperand operands[2];
} PaGuard;

typedef struct {
    unsigned arity, size;
    PaGuard guard;
    PaNode nodes[];
} PaRule;

static bool pa_symbol(const TermUniverse *source, AtomId atom, SymbolId *name) {
    const CettaTermHdr *hdr = tu_hdr(source, atom);
    if (!hdr || hdr->tag != ATOM_SYMBOL)
        return false;
    *name = tu_sym(source, atom);
    return *name != SYMBOL_ID_NONE;
}

static PaStatus pa_capture(const TermUniverse *source, AtomId atom, PaNode *nodes,
                           unsigned *size, unsigned depth) {
    if (*size == PA_NODES || depth == PA_DEPTH)
        return PA_RESOURCE;
    const CettaTermHdr *hdr = tu_hdr(source, atom);
    if (!hdr)
        return PA_SHAPE;
    PaNode *node = &nodes[(*size)++];
    if (hdr->tag == ATOM_VAR) {
        node->kind = PA_VAR;
        node->as.name = tu_var_id(source, atom);
        if (var_id_is_none(node->as.name))
            return PA_SHAPE;
    } else if (hdr->tag == ATOM_SYMBOL) {
        node->kind = PA_SYMBOL;
        node->as.symbol = tu_sym(source, atom);
    } else if (hdr->tag == ATOM_GROUNDED && hdr->subtag == GV_INT) {
        node->kind = PA_INT;
        node->as.integer = tu_int(source, atom);
    } else if (hdr->tag == ATOM_EXPR && tu_plain_expr(source, atom, hdr)) {
        SymbolId head;
        unsigned arity = tu_arity(source, atom);
        if (arity == 0u || !pa_symbol(source, tu_child(source, atom, 0u), &head))
            return PA_SHAPE;
        if (arity >= PA_NODES)
            return PA_RESOURCE;
        node->kind = PA_EXPR;
        node->arity = (uint16_t)arity;
        for (unsigned i = 0u; i < arity; ++i) {
            PaStatus found = pa_capture(source, tu_child(source, atom, i), nodes, size, depth + 1u);
            if (found != PA_READY)
                return found;
        }
    } else {
        return PA_SHAPE;
    }
    node->end = (uint16_t)*size;
    return PA_READY;
}

static bool pa_zero(const TermUniverse *source, AtomId term) {
    SymbolId head;
    return tu_arity(source, term) == 1u &&
        pa_symbol(source, tu_child(source, term, 0u), &head) &&
        head == g_builtin_syms.empty_form;
}

static bool pa_operand(const TermUniverse *source, AtomId atom, PaOperand *out) {
    const CettaTermHdr *hdr = tu_hdr(source, atom);
    if (!hdr)
        return false;
    if (hdr->tag == ATOM_VAR) {
        *out = (PaOperand){.from_name = true, .as.name = tu_var_id(source, atom)};
        return !var_id_is_none(out->as.name);
    }
    if (hdr->tag == ATOM_GROUNDED && hdr->subtag == GV_INT) {
        *out = (PaOperand){.as.integer = tu_int(source, atom)};
        return true;
    }
    return false;
}

static PaGuard pa_guard(const TermUniverse *source, AtomId right) {
    SymbolId head;
    if (tu_arity(source, right) != 4u ||
        !pa_symbol(source, tu_child(source, right, 0u), &head) ||
        head != g_builtin_syms.if_text)
        return (PaGuard){0};
    bool zero_then = pa_zero(source, tu_child(source, right, 2u));
    bool zero_else = pa_zero(source, tu_child(source, right, 3u));
    AtomId cond = tu_child(source, right, 1u);
    if (zero_then == zero_else || tu_arity(source, cond) != 3u ||
        !pa_symbol(source, tu_child(source, cond, 0u), &head) ||
        (head != g_builtin_syms.op_lt && head != g_builtin_syms.op_le &&
         head != g_builtin_syms.op_gt && head != g_builtin_syms.op_ge))
        return (PaGuard){0};
    PaGuard guard = {.operation = head, .keep = zero_else};
    for (unsigned i = 0u; i < 2u; ++i)
        if (!pa_operand(source, tu_child(source, cond, i + 1u), &guard.operands[i]))
            return (PaGuard){0};
    return guard;
}

static PaStatus pa_capture_rule(const TermUniverse *source, AtomId atom, PaRule **out) {
    AtomId lhs = tu_child(source, atom, 1u), rhs = tu_child(source, atom, 2u);
    unsigned arity = tu_arity(source, lhs);
    if (arity == 0u)
        return PA_SHAPE;
    if (arity > 65u)
        return PA_RESOURCE;
    PaNode nodes[PA_NODES] = {0};
    unsigned size = 0u;
    for (unsigned i = 1u; i < arity; ++i) {
        PaStatus status = pa_capture(source, tu_child(source, lhs, i), nodes, &size, 0u);
        if (status != PA_READY)
            return status;
    }
    PaRule *rule = malloc(sizeof(*rule) + size * sizeof(*rule->nodes));
    if (!rule)
        return PA_RESOURCE;
    rule->arity = arity - 1u;
    rule->size = size;
    rule->guard = pa_guard(source, rhs);
    memcpy(rule->nodes, nodes, size * sizeof(*nodes));
    *out = rule;
    return PA_READY;
}

typedef struct {
    VarId name;
    const Atom *value; /* borrowed only for this native attempt */
    uint32_t slot;
} PaBinding;

typedef struct {
    unsigned left, size;
    PaBinding binding[PA_NAMES];
} PaImage;

static bool pa_integer(const Atom *value, int64_t *number) {
    if (!value || value->kind != ATOM_GROUNDED || value->ground.gkind != GV_INT)
        return false;
    *number = value->ground.ival;
    return true;
}

static PaStatus pa_shape(const Atom *value, PaImage *image, unsigned depth) {
    if (!image->left || depth == PA_DEPTH)
        return PA_RESOURCE;
    --image->left;
    int64_t unused;
    if (value && (value->kind == ATOM_SYMBOL || pa_integer(value, &unused)))
        return PA_READY;
    if (!value || value->kind != ATOM_EXPR || !value->expr.len ||
        !value->expr.elems[0] || value->expr.elems[0]->kind != ATOM_SYMBOL ||
        atom_petta_value_representation(value) != PETTA_VALUE_ORDINARY)
        return PA_SHAPE;
    for (CettaExprIndex i = 0u; i < value->expr.len; ++i) {
        PaStatus found = pa_shape(value->expr.elems[i], image, depth + 1u);
        if (found != PA_READY)
            return found;
    }
    return PA_READY;
}

/* Both inputs have passed pa_shape. No dialect evaluator or matcher is called. */
static PaStatus pa_same(const Atom *left, const Atom *right, PaImage *image) {
    if (!image->left)
        return PA_RESOURCE;
    --image->left;
    if (left->kind != right->kind)
        return PA_DIFFERENT;
    if (left->kind == ATOM_SYMBOL)
        return left->sym_id == right->sym_id ? PA_READY : PA_DIFFERENT;
    if (left->kind == ATOM_GROUNDED)
        return left->ground.ival == right->ground.ival ? PA_READY : PA_DIFFERENT;
    if (left->expr.len != right->expr.len)
        return PA_DIFFERENT;
    for (CettaExprIndex i = 0u; i < left->expr.len; ++i) {
        PaStatus same = pa_same(left->expr.elems[i], right->expr.elems[i], image);
        if (same != PA_READY)
            return same;
    }
    return PA_READY;
}

static PaBinding *pa_binding(PaImage *image, VarId name) {
    for (unsigned i = 0u; i < image->size; ++i)
        if (var_id_eq(image->binding[i].name, name))
            return &image->binding[i];
    return NULL;
}

static PaStatus pa_match(const PaNode *pattern, unsigned at,
                         const Atom *value, PaImage *image) {
    if (!image->left)
        return PA_RESOURCE;
    --image->left;
    const PaNode *node = &pattern[at];
    switch (node->kind) {
        case PA_VAR: {
            PaBinding *saved = pa_binding(image, node->as.name);
            if (saved)
                return pa_same(saved->value, value, image);
            if (image->size == PA_NAMES)
                return PA_RESOURCE;
            image->binding[image->size++] = (PaBinding){node->as.name, value, UINT32_MAX};
            return PA_READY;
        }
        case PA_INT: {
            int64_t found;
            return pa_integer(value, &found) && found == node->as.integer ? PA_READY : PA_DIFFERENT;
        }
        case PA_SYMBOL:
            return value->kind == ATOM_SYMBOL && value->sym_id == node->as.symbol ?
                PA_READY : PA_DIFFERENT;
        case PA_EXPR:
            if (value->kind != ATOM_EXPR || value->expr.len != node->arity)
                return PA_DIFFERENT;
            for (unsigned i = 0u, child = at + 1u; i < node->arity; ++i) {
                PaStatus hit = pa_match(pattern, child, value->expr.elems[i], image);
                if (hit != PA_READY)
                    return hit;
                child = pattern[child].end;
            }
            return PA_READY;
    }
    return PA_SHAPE;
}

static PaStatus pa_match_head(const PaRule *rule, Atom *const *actual,
                              unsigned arity, PaImage *image) {
    if (arity != rule->arity)
        return PA_DIFFERENT;
    if (arity && !actual)
        return PA_SHAPE;
    for (unsigned i = 0u; i < arity; ++i) {
        PaStatus found = pa_shape(actual[i], image, 0u);
        if (found != PA_READY)
            return found;
    }
    for (unsigned i = 0u, at = 0u; i < arity; ++i) {
        PaStatus hit = pa_match(rule->nodes, at, actual[i], image);
        if (hit != PA_READY)
            return hit;
        at = rule->nodes[at].end;
    }
    return PA_READY;
}
