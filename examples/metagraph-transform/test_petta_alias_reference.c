/* Compare the indexed finite closure with a pairwise implementation on
 * the same unquotiented subterm inventory. No native alias table is used. */
#include "petta-alias-origin.h"

#include <assert.h>
#include <stdio.h>
#include <string.h>

#include "petta-alias-reference.inc"

static void pairwise_close(PeaGraph *g) {
    bool changed;
    do {
        uint16_t at_entry[PEA_NODES];
        for (uint16_t i = 0u; i < g->size; ++i)
            at_entry[i] = g->nodes[i].color;
        changed = false;
        for (uint16_t i = 0u; i < g->size; ++i) {
            if (!g->nodes[i].in_carrier || !g->nodes[i].arity)
                continue;
            for (uint16_t j = (uint16_t)(i + 1u); j < g->size; ++j)
                if (g->nodes[j].in_carrier && g->nodes[j].arity &&
                    at_entry[i] != at_entry[j] && pea_same_signature(g, at_entry, i, j))
                    changed |= pea_join(g, i, j);
        }
    } while (changed);
}

static void verify_partition(const PeaGraph *a, const PeaGraph *b) {
    assert(a->size == b->size);
    for (uint16_t i = 0; i < a->size; ++i)
        for (uint16_t j = 0; j < a->size; ++j)
            assert((a->nodes[i].color == a->nodes[j].color) ==
                   (b->nodes[i].color == b->nodes[j].color));
}

enum { RAW = 256, WIDTH = 4 };
typedef struct {
    size_t count;
    Atom terms[RAW];
    Atom *slots[RAW][WIDTH];
} Raw;

static Atom *symbol(Raw *r, SymbolId id) {
    assert(r->count < RAW);
    Atom *a = &r->terms[r->count++];
    *a = (Atom){.kind = ATOM_SYMBOL, .sym_id = id};
    return a;
}

static Atom *app(Raw *r, size_t width, Atom *const *children) {
    assert(r->count < RAW && width <= WIDTH);
    size_t k = r->count++;
    memcpy(r->slots[k], children, width * sizeof(*children));
    r->terms[k] = (Atom){.kind = ATOM_EXPR, .expr = {.elems = r->slots[k], .len = (CettaExprLen)width}};
    return &r->terms[k];
}

static uint16_t take(PeaGraph *g, const Atom *term) {
    uint16_t n = 0u;
    assert(pea_record(g, term, &n, 0u) == PEA_TERM_VALID);
    pea_mark(g, n);
    return n;
}

static uint32_t next(uint32_t *s) {
    *s = *s * UINT32_C(1664525) + UINT32_C(1013904223);
    return *s >> 8;
}

static void random_control(uint32_t *state) {
    Raw raw = {0};
    PeaGraph seed = {.work = PEA_TERM_READS};
    for (unsigned i = 0; i < 8; ++i)
        (void)take(&seed, symbol(&raw, i + 1u));
    for (unsigned i = 0; i < 22; ++i) {
        Atom *children[WIDTH];
        size_t width = next(state) % (WIDTH + 1u);
        for (size_t j = 0; j < width; ++j)
            children[j] = &raw.terms[next(state) % raw.count];
        (void)take(&seed, app(&raw, width, children));
    }
    unsigned merges = 1u + next(state) % 8u;
    for (unsigned i = 0; i < merges; ++i) {
        uint16_t a = (uint16_t)(next(state) % seed.size);
        uint16_t b = (uint16_t)(next(state) % seed.size);
        (void)pea_join(&seed, a, b);
    }
    PeaGraph reference = seed;
    pea_close(&seed);
    pairwise_close(&reference);
    verify_partition(&seed, &reference);
}

static void many_signatures(unsigned families, const char *mode) {
    Raw raw = {0};
    PeaGraph seed = {.work = PEA_TERM_READS};
    Atom *op = symbol(&raw, 1u), *l = symbol(&raw, 2u), *r = symbol(&raw, 3u);
    Atom *decl = symbol(&raw, 4u);
    const PeoAliasHostApi host = {.alias = 4u, .prefer_left = 500u, .prefer_right = 501u};
    Atom *eq_children[] = {decl, l, r};
    assert(pea_declaration(&seed, &host, app(&raw, 3u, eq_children)) == PEA_EXACT);
    assert(pea_symbol(&seed, l->sym_id) != PEA_NODE_NONE);
    uint16_t left[80], right[80];
    for (unsigned j = 0u; j < families; ++j) {
        Atom *name = symbol(&raw, 10u + j);
        Atom *a[] = {op, name, l}, *b[] = {op, name, r};
        left[j] = take(&seed, app(&raw, 3u, a));
        right[j] = take(&seed, app(&raw, 3u, b));
    }
    PeaGraph a = seed, b = seed;
    pea_close(&a);
    pairwise_close(&b);
    verify_partition(&a, &b);
    for (unsigned i = 0; i < families; ++i)
        for (unsigned j = 0; j < families; ++j)
            assert((a.nodes[left[i]].color == a.nodes[right[j]].color) == (i == j));
    if (!mode)
        return;
    void (*close)(PeaGraph *) = !strcmp(mode, "keys") ? pea_close : pairwise_close;
    volatile unsigned observed = 0u;
    for (unsigned i = 0u; i < 2400u; ++i) {
        PeaGraph trial = seed;
        close(&trial);
        observed += trial.nodes[right[i % families]].color;
    }
    printf("%u application pairs, %u observed\n", families, observed);
}

int main(int argc, char **argv) {
    assert(argc <= 2);
    if (argc == 2) {
        assert(!strcmp(argv[1], "keys") || !strcmp(argv[1], "pairs"));
        many_signatures(80u, argv[1]);
        return 0;
    }
    uint32_t state = UINT32_C(103495720);
    for (unsigned i = 0u; i < 512u; ++i)
        random_control(&state);
    for (unsigned n = 20u; n <= 80u; n *= 2u)
        many_signatures(n, NULL);
    puts("PASS 512 finite ground graphs and 3 wide signature inventories");
    return 0;
}
