/* Reference unification for the private ordinary PeTTa observer.
 * The two variable namespaces are encoded independently, even when the
 * source spelling or its native coordinate happens to coincide. */
#include "checked.h"

#define PEO_ROUTE CETTA_CHECK_EVALUATOR_PETTA_ORDINARY_OPENING

enum { PEO_NODES = 384, PEO_VARS = 48, PEO_DEPTH = 36, PEO_WORK = 4096 };
typedef uint16_t PeoTerm;

typedef enum { PEO_OK, PEO_WRONG, PEO_SHAPE, PEO_CAPACITY, PEO_RETIRED } PeoStatus;

typedef struct {
    AtomKind kind;
    SymbolId symbol;
    PeoTerm from, arity;
} PeoNode;

typedef struct {
    VarId name, image;
    PeoTerm representative, binding;
    bool caller;
} PeoVar;

typedef struct {
    PeoNode nodes[PEO_NODES + 1u];
    PeoTerm children[PEO_NODES];
    PeoVar vars[PEO_VARS];
    PeoTerm len, edge, body;
    unsigned work, vars_used, input_vars;
    PeoStatus status;
    bool matches;
#ifdef PEO_CHECK_DIRECTIONAL
    bool rigid;
    CettaFrameIdentity frame;
#endif
} PeoOpening;

static bool peo_fault(const char *which) {
#ifdef PETTA_ORDINARY_CHECK_NEGATIVE_CONTROLS
    const char *selected = getenv("CETTA_PETTA_ORDINARY_CHECK_FAULT");
    return selected && strcmp(selected, which) == 0;
#else
    (void)which;
    return false;
#endif
}

static void peo_count(CettaCheckPoint point, PeoStatus verdict) {
    if (verdict == PEO_OK)
        cetta_check_agree(PEO_ROUTE, point);
    else if (verdict == PEO_WRONG)
        cetta_check_disagree(PEO_ROUTE, point);
    else
        cetta_check_uncovered(PEO_ROUTE, point,
            verdict == PEO_CAPACITY ? CETTA_CHECK_CAUSE_RESOURCE :
            verdict == PEO_RETIRED ? CETTA_CHECK_CAUSE_PETTA_ORIGIN_RETIRED :
            CETTA_CHECK_CAUSE_PETTA_ORDINARY_SHAPE);
}

static bool peo_tick(PeoOpening *c, unsigned depth) {
    if (c->status != PEO_OK)
        return false;
    if (c->work == PEO_WORK || depth > PEO_DEPTH) {
        c->status = PEO_CAPACITY;
        return false;
    }
    ++c->work;
    return true;
}

static PeoTerm peo_node(PeoOpening *c, AtomKind kind, SymbolId symbol,
                         CettaExprLen arity) {
    if (c->len == PEO_NODES || arity > PEO_NODES - (unsigned)c->edge) {
        c->status = PEO_CAPACITY;
        return 0u;
    }
    PeoTerm at = ++c->len;
    c->nodes[at] = (PeoNode){kind, symbol, c->edge, (PeoTerm)arity};
    c->edge += (PeoTerm)arity;
    return at;
}

static PeoTerm peo_variable(PeoOpening *c, VarId name, bool caller) {
    if (!name.base) {
        c->status = PEO_SHAPE;
        return 0u;
    }
    unsigned i = 0u;
    for (; i < c->vars_used; ++i)
        if (c->vars[i].caller == caller && var_id_eq(c->vars[i].name, name))
            return c->vars[i].representative;
    if (i == PEO_VARS) {
        c->status = PEO_CAPACITY;
        return 0u;
    }
    PeoTerm term = peo_node(c, ATOM_VAR, (SymbolId)i, 0u);
    if (term)
        c->vars[c->vars_used++] = (PeoVar){.name = name, .caller = caller, .representative = term};
    return term;
}

/* These are reads of the actual binding world, not a second application.
 * No borrowed atom or binding is stored in the reference graph. */
static PeoTerm peo_encode(PeoOpening *c, const Bindings *b, BindingValue value,
                           bool caller, unsigned depth) {
    if (!peo_tick(c, depth))
        return 0u;
    if (!value.skeleton || (caller && !bindings_observe_value_root(b, value, &value))) {
        c->status = PEO_SHAPE;
        return 0u;
    }
    Atom *a = value.skeleton;
    if (a->kind == ATOM_SYMBOL)
        return peo_node(c, ATOM_SYMBOL, a->sym_id, 0u);
    if (a->kind == ATOM_VAR)
        return peo_variable(c, binding_value_variable_id(value), caller);
    if (a->kind != ATOM_EXPR) {
        c->status = PEO_SHAPE;
        return 0u;
    }
    PeoTerm term = peo_node(c, ATOM_EXPR, 0u, a->expr.len);
    if (term)
        for (PeoTerm i = 0u; i < c->nodes[term].arity; ++i) {
            PeoTerm part = peo_encode(c, b, binding_value_with_skeleton(value, a->expr.elems[i]),
                                        caller, depth + 1u);
            if (!part)
                return 0u;
            c->children[c->nodes[term].from + i] = part;
        }
    return term;
}

static PeoTerm peo_deref(PeoOpening *c, PeoTerm at) {
    while (at && c->nodes[at].kind == ATOM_VAR) {
        PeoTerm next = c->vars[c->nodes[at].symbol].binding;
        if (!next)
            break;
        if (!peo_tick(c, 0u))
            return 0u;
        at = next;
    }
    return at;
}

static bool peo_occurs(PeoOpening *c, PeoTerm var, PeoTerm in, unsigned depth) {
    if (!peo_tick(c, depth))
        return false;
    in = peo_deref(c, in);
    if (!in || var == in)
        return var == in;
    PeoNode shape = c->nodes[in];
    for (PeoTerm i = 0u; i < shape.arity; ++i)
        if (peo_occurs(c, var, c->children[shape.from + i], depth + 1u))
            return true;
    return false;
}

static bool peo_unify(PeoOpening *c, PeoTerm left, PeoTerm right, unsigned depth) {
    if (!peo_tick(c, depth))
        return false;
    left = peo_deref(c, left);
    right = peo_deref(c, right);
    if (!left || !right)
        return false;
    if (left == right)
        return true;
    PeoNode l = c->nodes[left], r = c->nodes[right];
    if (l.kind == ATOM_VAR || r.kind == ATOM_VAR) {
        if (l.kind != ATOM_VAR)
            return peo_unify(c, right, left, depth);
        /* Don't mistake a possible rational-tree match for a clash. */
        if (peo_occurs(c, left, right, depth)) {
            c->status = PEO_SHAPE;
            return false;
        }
        if (c->status != PEO_OK)
            return false;
        c->vars[l.symbol].binding = right;
        return true;
    }
    if (l.kind != r.kind || l.symbol != r.symbol || l.arity != r.arity)
        return false;
    for (PeoTerm i = 0u; i < l.arity; ++i)
        if (!peo_unify(c, c->children[l.from + i], c->children[r.from + i], depth + 1u))
            return false;
    return true;
}

#ifdef PEO_CHECK_DIRECTIONAL
/* Caller terms are already in their own namespace. A repeated schema
 * occurrence compares those terms without substituting in either one. */
static bool peo_rigid_equal(PeoOpening *c, PeoTerm left, PeoTerm right, unsigned depth) {
    if (!peo_tick(c, depth))
        return false;
    if (left == right)
        return true;
    PeoNode l = c->nodes[left], r = c->nodes[right];
    if (l.kind != r.kind || l.symbol != r.symbol || l.arity != r.arity)
        return false;
    for (PeoTerm i = 0u; i < l.arity; ++i)
        if (!peo_rigid_equal(c, c->children[l.from + i], c->children[r.from + i], depth + 1u))
            return false;
    return true;
}

static bool peo_match_rigid(PeoOpening *c, PeoTerm pattern, PeoTerm subject, unsigned depth) {
    if (!pattern || !subject || !peo_tick(c, depth))
        return false;
    PeoNode p = c->nodes[pattern], s = c->nodes[subject];
    if (p.kind == ATOM_VAR) {
        PeoVar *variable = &c->vars[p.symbol];
        if (variable->caller) {
            c->status = PEO_SHAPE;
            return false;
        }
        if (variable->binding)
            return peo_rigid_equal(c, variable->binding, subject, depth);
        variable->binding = subject;
        return true;
    }
    if (p.kind != s.kind || p.symbol != s.symbol || p.arity != s.arity)
        return false;
    for (PeoTerm i = 0u; i < p.arity; ++i)
        if (!peo_match_rigid(c, c->children[p.from + i], c->children[s.from + i], depth + 1u))
            return false;
    return true;
}

static void peo_check_visited_policy(PeoOpening *c, bool rigid, const PettaEquationMatch *match) {
    if (c->status != PEO_OK)
        return;
    if (c->rigid != rigid) {
        c->status = PEO_WRONG;
        return;
    }
    if (rigid && match->present) {
        BindingsIterator iter = {.bindings = &match->environment};
        Binding entry;
        if (cetta_frame_identity_is_none(c->frame) || bindings_iterator_next(&iter, &entry))
            c->status = PEO_WRONG;
    }
}
#endif

static PeoStatus peo_body_region(Atom *a, unsigned depth, unsigned *fuel) {
    if (!a)
        return PEO_SHAPE;
    if (!*fuel || depth > PEO_DEPTH)
        return PEO_CAPACITY;
    --*fuel;
    if (a->kind == ATOM_VAR || a->kind == ATOM_SYMBOL)
        return PEO_OK;
    if (a->kind != ATOM_EXPR)
        return PEO_SHAPE;
    /* Binder-sensitive and host-specific forms are not a first-order open
     * body. This probe neither interprets such forms nor declares them absent. */
    if (a->expr.len) {
        Atom *head = a->expr.elems[0];
        if (atom_is_symbol(head, "lambda") || atom_is_symbol(head, "partial") ||
            atom_is_symbol(head, "|->") || atom_is_symbol(head, "=>") ||
            atom_is_symbol(head, "let") || atom_is_symbol(head, "let*") ||
            atom_is_symbol(head, "case") || atom_is_symbol(head, "match") ||
            atom_is_symbol(head, "function"))
            return PEO_SHAPE;
    }
    for (CettaExprLen i = 0u; i < a->expr.len; ++i) {
        PeoStatus status = peo_body_region(a->expr.elems[i], depth + 1u, fuel);
        if (status != PEO_OK)
            return status;
    }
    return PEO_OK;
}

static PeoTerm peo_query(PeoOpening *c, const Bindings *b, Atom *whole,
                         Atom *source, CettaFrameIdentity frame,
                         const PettaSpaceQueryView *fields) {
    if (whole || source)
        return peo_encode(c, b, whole ? binding_value_from_atom(whole)
                   : binding_value_from_context(source, frame), true, 0u);
    if (!fields || !fields->head || fields->operands.count >= PEO_NODES) {
        c->status = PEO_SHAPE;
        return 0u;
    }
    PeoTerm q = peo_node(c, ATOM_EXPR, 0u, fields->operands.count + 1u);
    if (!q)
        return 0u;
    PeoTerm base = c->nodes[q].from;
    c->children[base] = peo_encode(c, b, binding_value_from_atom(fields->head), true, 1u);
    for (PeoTerm i = 1u; i < c->nodes[q].arity; ++i) {
        BindingValue value;
        if (!petta_space_query_argument_value(fields, i - 1u, &value)) {
            c->status = PEO_SHAPE;
            return 0u;
        }
        c->children[base + i] = peo_encode(c, b, value, true, 1u);
    }
    return c->status == PEO_OK ? q : 0u;
}

static void peo_prepare(PeoOpening *c, const Bindings *bindings, Atom *equation,
                         Atom *query, Atom *source, CettaFrameIdentity epoch,
                         const PettaSpaceQueryView *fields, bool structural) {
    if (!structural || !equation || equation->kind != ATOM_EXPR || equation->expr.len != 3u) {
        c->status = PEO_SHAPE;
        return;
    }
    SymbolId marker = g_builtin_syms.equals;
#ifdef PEO_CHECK_DIRECTIONAL
    c->rigid = atom_is_symbol_id(equation->expr.elems[0], g_builtin_syms.equals_percent);
    if (c->rigid)
        marker = g_builtin_syms.equals_percent;
#endif
    if (!atom_is_symbol_id(equation->expr.elems[0], marker)) {
        c->status = PEO_SHAPE;
        return;
    }
    unsigned fuel = PEO_NODES;
    c->status = peo_body_region(equation, 0u, &fuel);
    if (c->status != PEO_OK)
        return;
    PeoTerm q = peo_query(c, bindings, query, source, epoch, fields);
    c->input_vars = c->vars_used;
    PeoTerm lhs = peo_encode(c, NULL, binding_value_from_atom(equation->expr.elems[1]), false, 0u);
    c->body = peo_encode(c, NULL, binding_value_from_atom(equation->expr.elems[2]), false, 0u);
#ifdef PEO_CHECK_DIRECTIONAL
    if (c->rigid) {
        c->matches = peo_match_rigid(c, lhs, q, 0u);
        return;
    }
#endif
    c->matches = peo_unify(c, q, lhs, 0u);
}

/* One injective map for every caller image and the body. Public keys that
 * remain in the output must denote their original unification class. */
static bool peo_image_var(PeoOpening *c, PeoTerm expected, VarId actual) {
    unsigned slot = c->nodes[expected].symbol;
    if (!actual.base)
        return false;
#ifdef PEO_CHECK_DIRECTIONAL
    if (c->rigid) {
        /* Unlike ordinary unification, no caller representative may be
         * replaced. Unbound locals must belong to this actual activation. */
        VarId name = c->vars[slot].caller ? c->vars[slot].name
            : var_epoch_id(c->vars[slot].name, c->frame);
        if (peo_fault(c->vars[slot].caller ? "rigid-move-caller" : "rigid-wrong-frame"))
            actual.base ^= UINT64_C(0x4000000000000000);
        return var_id_eq(name, actual);
    }
#endif
    for (unsigned i = 0u; i < c->input_vars; ++i)
        if (var_id_eq(c->vars[i].name, actual) &&
            peo_deref(c, c->vars[i].representative) != expected)
            return false;
    for (unsigned i = 0u; i < c->vars_used; ++i)
        if (i != slot && c->vars[i].image.base &&
            var_id_eq(c->vars[i].image, actual))
            return false;
    if (c->vars[slot].image.base)
        return var_id_eq(c->vars[slot].image, actual);
    c->vars[slot].image = actual;
    return true;
}

static bool peo_compare(PeoOpening *c, const Bindings *env, PeoTerm want,
                         BindingValue got, unsigned depth, bool break_body_alias) {
    if (!peo_tick(c, depth))
        return false;
    if (!bindings_observe_value_root(env, got, &got)) {
        c->status = PEO_SHAPE;
        return false;
    }
    want = peo_deref(c, want);
    if (!want)
        return false;
    PeoNode shape = c->nodes[want];
    Atom *actual = got.skeleton;
    if (shape.kind != actual->kind)
        return false;
    if (shape.kind == ATOM_VAR) {
        VarId name = binding_value_variable_id(got);
        if (break_body_alias && c->vars[shape.symbol].image.base)
            name.base ^= UINT64_C(0x4000000000000000);
        return peo_image_var(c, want, name);
    }
    if (shape.kind == ATOM_SYMBOL)
        return shape.symbol == actual->sym_id;
    if (shape.arity != actual->expr.len)
        return false;
    for (PeoTerm i = 0u; i < shape.arity; ++i)
        if (!peo_compare(c, env, c->children[shape.from + i],
                         binding_value_with_skeleton(got, actual->expr.elems[i]),
                         depth + 1u, break_body_alias))
            return false;
    return true;
}

static void peo_head_verdict(PeoOpening *c, bool native, bool capacity) {
    PeoStatus verdict = c->status;
    if (verdict == PEO_OK) {
        if (capacity)
            verdict = PEO_CAPACITY;
        else if (c->matches != (native ^ peo_fault("head-result")))
            verdict = PEO_WRONG;
    }
    CettaCheckPoint point = CETTA_CHECK_POINT_PETTA_ORDINARY_HEAD;
#ifdef PEO_CHECK_DIRECTIONAL
    if (c->rigid)
        point = CETTA_CHECK_POINT_PETTA_RIGID_HEAD;
#endif
    peo_count(point, verdict);
}

static void peo_opening_verdict(PeoOpening *c, const Bindings *env,
                                 const PettaEquationMatch *match, bool slot_matched) {
    CettaCheckPoint point = CETTA_CHECK_POINT_PETTA_ORDINARY_IMAGE;
#ifdef PEO_CHECK_DIRECTIONAL
    if (c->rigid)
        point = CETTA_CHECK_POINT_PETTA_RIGID_IMAGE;
#endif
    if (c->status != PEO_OK || !c->matches) {
        peo_count(point,
                  c->status == PEO_OK ? PEO_WRONG : c->status);
        return;
    }
    bool same = true;
    for (unsigned i = 0u; same && i < c->input_vars; ++i) {
        unsigned input = i;
        if (peo_fault("caller-map") && c->input_vars > 1u)
            input = (i + 1u) % c->input_vars;
        Atom variable = {.kind = ATOM_VAR, .flags = ATOM_FLAG_HAS_VARS,
                         .var_id = c->vars[input].name};
        same = peo_compare(c, env, c->vars[i].representative,
                           binding_value_from_atom(&variable), 0u, false);
    }
    if (same) {
        BindingValue result = match->result_is_activation
            ? binding_value_from_context(match->result, match->activation_epoch)
            : binding_value_from_atom(match->result);
        same = peo_compare(c, env, c->body, result, 0u, peo_fault("split-body"));
    }
    peo_count(point,
              c->status != PEO_OK ? c->status : same ? PEO_OK : PEO_WRONG);
    if (getenv("CETTA_PETTA_ORDINARY_CHECK_EVENTS"))
        fprintf(stderr, "[opening-check] %s %s\n", slot_matched ? "slot" : "isolated",
                c->status != PEO_OK ? "uncovered" : same ? "agree" : "disagree");
}
