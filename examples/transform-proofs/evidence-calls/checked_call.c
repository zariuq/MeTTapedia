/* Calibration fixture. All result authority comes from Transform firings.
   The reusable block is transitivity followed by congruence in an iterated
   context. Its two derivation ports remain ordered at every expansion. */
#define _POSIX_C_SOURCE 200809L
#include "tcalc.h"
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

#define REQUIRE(test) do { if (!(test)) { \
    fprintf(stderr, "%s:%d: %s\n", __FILE__, __LINE__, #test); exit(1); } } while (0)

enum Space { INPUT = 1, PORT, THEOREM, WAITING, GRANT, CONTROL, RETURNED };
enum Symbol { SEED, EQ, PAIR, ID, WRAP, TICKET, ACTIVE, REVISE, ANSWER, SYMBOL_COUNT };
enum Route { INLINE, LINEAR, COMPOSED, PACKED, ROUTE_COUNT };
#define MAX_EXPONENT 8
static const char *names[] = {
    "seed", "eq", "pair", "id", "wrap", "ticket", "active", "revise", "answer"
};
static int symbols[SYMBOL_COUNT];
static uint16_t term_sort, number_sort, support_sort, judgment_sort;
static int first, second, trans, lift, publish, revise;
static int powers[MAX_EXPONENT + 1];
static unsigned packed_exponent;

typedef struct {
    char request, authority;
} Custody;

typedef struct {
    uint64_t install_checks;
    uint64_t call_firings;
    double setup_ms;
    double install_ms;
    double milliseconds;
} Timing;

static double now(void) {
    struct timespec time;
    REQUIRE(clock_gettime(CLOCK_MONOTONIC, &time) == 0);
    return 1000.0 * (double)time.tv_sec + (double)time.tv_nsec / 1000000.0;
}

static void constructor(enum Symbol symbol, uint16_t result, size_t count, const uint16_t *sorts) {
    Binder arguments[TC_ARGS];
    for (size_t i = 0; i < count; ++i) arguments[i] = (Binder){sorts[i], 0, 0};
    symbols[symbol] = tc_con(result, 0, (int)count, arguments);
    REQUIRE(symbols[symbol] >= 0);
}
#define CON(symbol, result, ...) constructor(symbol, result, \
    sizeof((uint16_t[]){__VA_ARGS__}) / sizeof(uint16_t), (uint16_t[]){__VA_ARGS__})

static Term app(enum Symbol id, const Term *arguments) {
    Term result = tc_app(symbols[id], arguments);
    REQUIRE(result);
    return result;
}
#define A(symbol, ...) app(symbol, (Term[]){__VA_ARGS__})

static Term number(uint64_t n) {
    Term result = tc_name(number_sort, n);
    REQUIRE(result);
    return result;
}

static void context(size_t count, const uint16_t *sorts) {
    Binder variables[TC_VARS];
    for (size_t i = 0; i < count; ++i) variables[i] = (Binder){sorts[i], 0, 0};
    REQUIRE(tc_ctx((int)count, variables));
}
#define CTX(...) context(sizeof((uint16_t[]){__VA_ARGS__}) / sizeof(uint16_t), \
    (uint16_t[]){__VA_ARGS__})

static Term wrap(Term term, unsigned count) {
    for (unsigned i = 0; i < count; ++i) term = A(WRAP, term);
    return term;
}

static Term unary(int con, Term argument) {
    Term result = tc_app(con, &argument);
    REQUIRE(result);
    return result;
}

static Term in_context(Term term, unsigned depth) {
    return packed_exponent ? unary(powers[packed_exponent], term) : wrap(term, depth);
}

static int rule(Rule specification) {
    int id = tc_rule(&specification);
    REQUIRE(id >= 0);
    return id;
}

static void install(unsigned depth, unsigned exponent, enum Route route, const Custody *owner) {
    REQUIRE(tc_init(1u << 19, 1u << 16));
    term_sort = tc_sort(0);
    number_sort = tc_sort(SORT_WORD);
    support_sort = tc_sort(0);
    judgment_sort = tc_sort(SORT_PROVABLE);
    REQUIRE(term_sort && number_sort && support_sort && judgment_sort);

    CON(SEED, judgment_sort, number_sort, term_sort);
    CON(EQ, judgment_sort, number_sort, term_sort, term_sort, support_sort);
    CON(PAIR, support_sort, support_sort, support_sort);
    CON(ID, term_sort, term_sort);
    CON(WRAP, term_sort, term_sort);
    CON(TICKET, judgment_sort, number_sort, number_sort, number_sort,
        term_sort, term_sort, term_sort, support_sort, support_sort);
    CON(ACTIVE, judgment_sort, number_sort, number_sort);
    CON(REVISE, judgment_sort, number_sort, number_sort, number_sort);
    CON(ANSWER, judgment_sort, number_sort, number_sort, number_sort,
        term_sort, term_sort, support_sort);

    /* A powered context may be represented as a definition of a unary
       constructor. D_i t unfolds to D_(i-1) (D_(i-1) t), sharing the body. */
    powers[0] = symbols[WRAP];
    packed_exponent = route == PACKED ? exponent : 0;
    for (unsigned i = 1; i <= packed_exponent; ++i) {
        CTX(term_sort);
        int f = powers[i - 1];
        powers[i] = tc_def(term_sort, 0, 1, 0, unary(f, unary(f, tc_v(0))));
        REQUIRE(powers[i] >= 0);
    }

    CTX(number_sort, term_sort, support_sort);
    Term scope = tc_v(0), x = tc_v(1), stamp = tc_v(2);
    Pat datum = {A(SEED, scope, x), INPUT};
    Term left_port = A(EQ, scope, A(ID, x), x, stamp);
    Term right_port = A(EQ, scope, x, A(ID, A(ID, x)), stamp);
    /* A producer mints the stamp and writes both the protected reference and
       its logical fact in one firing. Only the reference licenses publication. */
    first = rule((Rule){.nkeep = 1, .keep = {datum}, .fresh = 2,
        .make = {left_port, PORT}, .nmake_extra = 1, .make_extra = {{left_port, THEOREM}}});
    second = rule((Rule){.nkeep = 1, .keep = {datum}, .fresh = 2,
        .make = {right_port, PORT}, .nmake_extra = 1, .make_extra = {{right_port, THEOREM}}});

    CTX(number_sort, term_sort, term_sort, term_sort, support_sort, support_sort);
    scope = tc_v(0); x = tc_v(1);
    Term y = tc_v(2), z = tc_v(3);
    Term p = tc_v(4), q = tc_v(5);
    trans = rule((Rule){.nkeep = 2, .fresh = -1,
        .keep = {{A(EQ, scope, x, y, p), THEOREM}, {A(EQ, scope, y, z, q), THEOREM}},
        .make = {A(EQ, scope, x, z, A(PAIR, p, q)), THEOREM}});

    CTX(number_sort, term_sort, term_sort, support_sort);
    scope = tc_v(0); x = tc_v(1); y = tc_v(2); p = tc_v(3);
    lift = rule((Rule){.nkeep = 1, .keep = {{A(EQ, scope, x, y, p), THEOREM}}, .fresh = -1,
        .make = {A(EQ, scope, A(WRAP, x), A(WRAP, y), p), THEOREM}});

    CTX(number_sort, number_sort, number_sort, term_sort, term_sort, term_sort,
        support_sort, support_sort);
    scope = tc_v(0);
    Term grant = tc_v(1), nonce = tc_v(2);
    x = tc_v(3); y = tc_v(4); z = tc_v(5); p = tc_v(6); q = tc_v(7);
    Term left = in_context(x, depth), right = in_context(z, depth), support = A(PAIR, p, q);
    publish = rule((Rule){.ntake = 1,
        .take = {{A(TICKET, scope, grant, nonce, x, y, z, p, q), WAITING}},
        .nkeep = 4,
        .keep = {{A(ACTIVE, scope, grant), GRANT},
             {A(EQ, scope, x, y, p), PORT}, {A(EQ, scope, y, z, q), PORT},
             {A(EQ, scope, left, right, support), THEOREM}},
        .make = {A(ANSWER, scope, grant, nonce, left, right, support), RETURNED}, .fresh = -1});
    CTX(number_sort, number_sort, number_sort);
    scope = tc_v(0); grant = tc_v(1);
    Term revision = tc_v(2);
    revise = rule((Rule){.ntake = 1, .take = {{A(ACTIVE, scope, grant), GRANT}},
        .nkeep = 1, .keep = {{A(REVISE, scope, grant, revision), CONTROL}},
        .make = {A(ACTIVE, scope, revision), GRANT}, .fresh = -1});

    tc_protect(PORT);
    tc_protect(THEOREM);
    tc_protect(WAITING);
    tc_protect(GRANT);
    tc_protect(CONTROL);
    tc_protect(RETURNED);
    const int issuers[] = {first, second};
    REQUIRE(tc_publishers(PORT, issuers, 2));
    REQUIRE(tc_publishers(RETURNED, &publish, 1));
    REQUIRE(tc_import_channel(WAITING, &owner->request, &symbols[TICKET], 1));
    REQUIRE(tc_import_channel(CONTROL, &owner->authority, &symbols[REVISE], 1));
}

/* Proof installation uses Transform's open lemma checker. The power block
   is composition through an intermediate judgment, with no machine oracle. */
static int power_lift(unsigned exponent) {
    int inner = lift;
    for (unsigned i = 0; i < exponent; ++i) {
        CTX(number_sort, term_sort, term_sort, support_sort);
        Term scope = tc_v(0), x = tc_v(1), y = tc_v(2), tag = tc_v(3);
        Term hyp = A(EQ, scope, x, y, tag);
        REQUIRE(tc_lemma(4, THEOREM) && tc_lemma_hyp(hyp));
        Step a = {.kind = ST_RULE, .rule = inner, .prem = {-1}};
        Step b = {.kind = ST_RULE, .rule = inner, .prem = {0}};
        REQUIRE(tc_lemma_step(&a) == 0 && tc_lemma_step(&b) == 1);
        int root = 1;
        if (packed_exponent) {
            int smaller = powers[i], larger = powers[i + 1];
            Term target = A(EQ, scope, unary(larger, x), unary(larger, y), tag);
            Conv same_left = {.kind = CV_REFL, .t = unary(smaller, unary(smaller, x))};
            Conv same_right = {.kind = CV_REFL, .t = unary(smaller, unary(smaller, y))};
            Conv arguments[] = {
                {.kind = CV_REFL, .t = scope},
                {.kind = CV_UNFOLD, .con = larger, .args = &x, .kid = &same_left},
                {.kind = CV_UNFOLD, .con = larger, .args = &y, .kid = &same_right},
                {.kind = CV_REFL, .t = tag}
            };
            Conv equality = {.kind = CV_CONG, .con = symbols[EQ], .n = 4, .kid = arguments};
            Step fold = {.kind = ST_CONV, .prem = {root}, .target = target, .conv = &equality};
            root = tc_lemma_step(&fold);
            REQUIRE(root == 2);
        }
        inner = tc_lemma_end(root);
        REQUIRE(inner >= 0);
    }
    return inner;
}

static int prepare(unsigned depth, unsigned exponent, enum Route route) {
    if (route == INLINE) return trans;
    int context_lift = route == LINEAR ? lift : power_lift(exponent);
    unsigned steps = route == LINEAR ? depth : 1;
    CTX(number_sort, term_sort, term_sort, term_sort, support_sort, support_sort);
    REQUIRE(tc_lemma(6, THEOREM));
    REQUIRE(tc_lemma_hyp(A(EQ, tc_v(0), tc_v(1), tc_v(2), tc_v(4))));
    REQUIRE(tc_lemma_hyp(A(EQ, tc_v(0), tc_v(2), tc_v(3), tc_v(5))));
    Step join = {.kind = ST_RULE, .rule = trans, .prem = {-1,-2}};
    REQUIRE(tc_lemma_step(&join) == 0);
    for (unsigned i = 0; i < steps; ++i) {
        Step next = {.kind = ST_RULE, .rule = context_lift, .prem = {(int)i}};
        REQUIRE(tc_lemma_step(&next) == (int)(i + 1));
    }
    int program = tc_lemma_end((int)steps);
    REQUIRE(program >= 0);
    return program;
}

static Term input_constant(void) {
    /* A fresh inert constant is an input value, interpreted independently
       at readback. IDs in the certificate are instance identifiers. */
    int c = tc_con(term_sort, 0, 0, NULL);
    REQUIRE(c >= 0);
    Term value = tc_app(c, NULL);
    REQUIRE(value);
    return value;
}

typedef struct {
    Occ wait, seed;
    Occ ports[2];
    Occ proof;
    Term scope, grant, sequence, x, left, right, support;
} Invocation;

static Term port_stamp(Occ occurrence) {
    uint8_t kind;
    uint32_t head;
    int arity;
    const Term *arguments;
    tc_node(tc_term(occurrence), &kind, &head, &arity, &arguments);
    REQUIRE(kind == K_APP && head == (uint32_t)symbols[EQ] && arity == 4);
    return arguments[3];
}

static Invocation invoke(int program, enum Route route, const Custody *owner,
                         Term scope, Term grant, uint64_t seq, unsigned depth, Term input) {
    Term a = A(ID, input), b = input, z = A(ID, A(ID, input));
    Term key = number(seq);
    Occ seed = tc_post(INPUT, A(SEED, scope, input));
    REQUIRE(seed);
    Occ left_port = tc_fire(first, NULL, &seed, NULL);
    Occ left_proof = tc_last_extra(0);
    Occ right_port = tc_fire(second, NULL, &seed, NULL);
    Occ right_proof = tc_last_extra(0);
    REQUIRE(left_port && left_proof && right_port && right_proof);
    Term p = port_stamp(left_port), q = port_stamp(right_port);
    REQUIRE(p != q);
    Term support = A(PAIR, p, q);
    Invocation call = {
        .scope = scope, .grant = grant, .sequence = key, .x = input,
        .seed = seed,
        .left = in_context(a, depth), .right = in_context(z, depth), .support = support,
        .ports = {left_port, right_port},
        .wait = tc_import_fact(WAITING, &owner->request,
            A(TICKET, scope, grant, key, a, b, z, p, q))
    };
    REQUIRE(call.wait);
    const Occ premises[] = {left_proof, right_proof};
    call.proof = tc_fire(program, NULL, premises, NULL);
    REQUIRE(call.proof);
    if (route == INLINE)
        for (unsigned i = 0; i < depth; ++i) {
            call.proof = tc_fire(lift, NULL, &call.proof, NULL);
            REQUIRE(call.proof);
        }
    REQUIRE(tc_term(call.proof) == A(EQ, scope, call.left, call.right, support));
    return call;
}

static Occ complete(Occ grant, const Invocation *call) {
    Occ reads[] = {grant, call->ports[0], call->ports[1], call->proof};
    return tc_fire(publish, &call->wait, reads, NULL);
}

static Term answer(const Invocation *call) {
    return A(ANSWER, call->scope, call->grant, call->sequence, call->left, call->right,
        call->support);
}

/* The certificate carries syntax, stamps and ordered ports. The receiving
   checkers compare the actual published endpoint and never import a C claim. */
static void emit_term(FILE *out, Term t, Term input) {
    if (t == input) { fputs("\"x\"", out); return; }
    uint8_t kind;
    uint32_t head;
    int count;
    const Term *args;
    tc_node(t, &kind, &head, &count, &args);
    if (kind == K_NAME) { fprintf(out, "%llu", (unsigned long long)tc_name_id(t)); return; }
    REQUIRE(kind == K_APP);
    for (unsigned i = 1; i <= packed_exponent; ++i)
        if (head == (uint32_t)powers[i]) {
            REQUIRE(count == 1);
            fprintf(out, "[\"pow\",%u,", i);
            emit_term(out, args[0], input);
            fputc(']', out);
            return;
        }
    for (int i = 0; i < SYMBOL_COUNT; ++i)
        if (head == (uint32_t)symbols[i]) {
            fprintf(out, "[\"%s\"", names[i]);
            for (int j = 0; j < count; ++j) {
                fputc(',', out);
                emit_term(out, args[j], input);
            }
            fputc(']', out);
            return;
        }
    REQUIRE(!"unknown certificate term");
}

static void emit_ports(FILE *out, const Invocation *call) {
    fputc('[', out);
    for (unsigned i = 0; i < 2; ++i) {
        if (i) fputc(',', out);
        fprintf(out, "[%u,", call->ports[i]);
        emit_term(out, tc_term(call->ports[i]), call->x);
        fputc(']', out);
    }
    fputc(']', out);
}

static void receipt(FILE *out, unsigned exponent, const Invocation *call, Occ done) {
    fprintf(out, "{\"exponent\":%u,\"ports\":", exponent);
    emit_ports(out, call);
    fputs(",\"answer\":", out);
    emit_term(out, tc_term(done), call->x);
    fputs("}\n", out);
}

static Timing run(enum Route route, unsigned exponent, unsigned count, FILE *out, FILE *view) {
    double world_start = now();
    unsigned depth = 1u << exponent;
    TcWorld *world = tc_world_new();
    REQUIRE(world);
    TcWorld *previous = tc_world_enter(world);
    Custody owner = {0};
    install(depth, exponent, route, &owner);
    Term scope = number(18), grant = number(51);
    Occ permit = tc_post(GRANT, A(ACTIVE, scope, grant));
    REQUIRE(permit);
    tc_seal();

    const uint64_t start = tc_steps();
    double began = now();
    int program = prepare(depth, exponent, route);
    double installation = now() - began;
    uint64_t installed = tc_steps() - start;
    for (unsigned i = 0; i < count; ++i) {
        Invocation call = invoke(program, route, &owner, scope, grant, i + 1, depth,
            input_constant());
        if (view && i + 1 == count) {
            emit_ports(view, &call);
            fputc('\n', view);
        }
        Occ done = complete(permit, &call);
        REQUIRE(done && tc_term(done) == answer(&call));
        if (out && i + 1 == count) receipt(out, exponent, &call, done);
    }
    Timing timing = {installed, tc_steps() - start - installed,
                     began - world_start, installation, now() - began};

    if (route == PACKED) {
        Invocation a = invoke(program, route, &owner, scope, grant, count + 1, depth,
            input_constant());
        Invocation b = invoke(program, route, &owner, scope, grant, count + 2, depth, a.x);
        REQUIRE(a.left == b.left && a.right == b.right && a.support != b.support);
        REQUIRE(!tc_post(RETURNED, answer(&a)));
        REQUIRE(!tc_post(WAITING, tc_term(a.wait)));
        REQUIRE(!tc_import_fact(WAITING, &owner.authority, tc_term(a.wait)));
        Term first_fact = tc_term(a.ports[0]);
        Conv unchanged = {.kind = CV_REFL, .t = first_fact};
        REQUIRE(!tc_post(PORT, first_fact) && !tc_convert(a.ports[0], &unchanged, first_fact));
        const Term forced[TC_VARS] = {0, 0, port_stamp(a.ports[0])};
        REQUIRE(!tc_fire(first, NULL, &a.seed, forced));
        Occ repeated = tc_fire(first, NULL, &a.seed, NULL);
        REQUIRE(repeated && port_stamp(repeated) != port_stamp(a.ports[0]));
        Invocation changed = a;
        changed.ports[0] = repeated;
        REQUIRE(!complete(permit, &changed));
        changed = a;
        changed.proof = b.proof;
        REQUIRE(!complete(permit, &changed));
        changed = a;
        changed.ports[0] = a.ports[1]; changed.ports[1] = a.ports[0];
        REQUIRE(!complete(permit, &changed));
        REQUIRE(tc_post(INPUT, number(101)));                /* unrelated edit */
        REQUIRE(complete(permit, &a));
        REQUIRE(!complete(permit, &a));                      /* already delivered */
        Term next = number(52);
        Occ edit = tc_import_fact(CONTROL, &owner.authority, A(REVISE, scope, grant, next));
        REQUIRE(edit);
        Occ current = tc_fire(revise, &permit, &edit, NULL);
        REQUIRE(current);
        REQUIRE(!complete(permit, &b) && !complete(current, &b)); /* stale and wrong grant */
        Invocation fresh = invoke(program, route, &owner, scope, next, count + 3, depth, b.x);
        REQUIRE(complete(current, &fresh));
    }
    tc_world_leave(previous);
    tc_world_free(world);
    return timing;
}

int main(int argc, char **argv) {
    if (argc != 6 && argc != 7) {
        fprintf(stderr, "usage: %s EXPONENT CALLS RECEIPT.json VIEW.json FIRST-ROUTE [EXPORT-ROUTE]\n", argv[0]);
        return 2;
    }
    char *end;
    unsigned long exponent = strtoul(argv[1], &end, 10);
    REQUIRE(end != argv[1] && !*end && exponent <= MAX_EXPONENT);
    unsigned long count = strtoul(argv[2], &end, 10);
    REQUIRE(end != argv[2] && !*end && count > 0 && count <= 1024);
    unsigned long first_route = strtoul(argv[5], &end, 10);
    REQUIRE(end != argv[5] && !*end && first_route < ROUTE_COUNT);
    unsigned long export_route = argc == 6 ? PACKED : strtoul(argv[6], &end, 10);
    REQUIRE((argc == 6 || (end != argv[6] && !*end)) && export_route < ROUTE_COUNT);
    Timing lines[ROUTE_COUNT];
    for (unsigned i = 0; i < ROUTE_COUNT; ++i) {
        unsigned route = ((unsigned)first_route + i) % ROUTE_COUNT;
        lines[route] = run((enum Route)route, (unsigned)exponent, (unsigned)count, NULL, NULL);
    }
    /* Export once in a separate qualified run. File I/O is outside the four
       measured paths, which all perform the same publication checks. */
    FILE *out = fopen(argv[3], "w");
    FILE *view = fopen(argv[4], "w");
    REQUIRE(out && view);
    (void)run((enum Route)export_route, (unsigned)exponent, 1, out, view);
    REQUIRE(!fclose(out));
    REQUIRE(!fclose(view));
    static const char *labels[] = {"inline", "linear-promotion", "composed-promotion", "defined-context"};
    puts("route\tinstall_checks\tcall_firings\tsetup_ms\tinstall_ms\ttotal_ms");
    for (int route = INLINE; route < ROUTE_COUNT; ++route)
        printf("%s\t%llu\t%llu\t%.3f\t%.3f\t%.3f\n", labels[route],
            (unsigned long long)lines[route].install_checks,
            (unsigned long long)lines[route].call_firings,
            lines[route].setup_ms, lines[route].install_ms, lines[route].milliseconds);
    return 0;
}
