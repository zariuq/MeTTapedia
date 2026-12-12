#include "tools/rulec/private_call_observer.c"

#include <assert.h>

static unsigned allocations, fail_at;

static void *checked_resize(void *memory, size_t bytes) {
    if (++allocations == fail_at) return NULL;
    return realloc(memory, bytes);
}

static uint32_t constructor(const char *source_name) {
    for (uint32_t i = 0; i < constructor_count; ++i)
        if (!strcmp(constructors[i].source_name, source_name)) return i;
    assert(false);
    return 0;
}

static char *run_loop(uint64_t allowance, unsigned failure) {
    char lam[12], app[12];
    snprintf(lam, sizeof lam, "%" PRIu32, constructor("Lam"));
    snprintf(app, sizeof app, "%" PRIu32, constructor("App"));
    /* A loop under a binder with no references to that binder. Closing
     * the graph requires dropping the vacuous scope from the loop key. */
    const char *input[] = {lam, "binder", app, lam, "binder", app, "bound:0", "bound:0",
                          lam, "binder", app, "bound:0", "bound:0"};
    size_t lengths[sizeof input / sizeof *input];
    for (size_t i = 0; i < sizeof input / sizeof *input; ++i) lengths[i] = strlen(input[i]);

    pc_Ctx ctx;
    pc_init(&ctx, 64);
    Observation observation = {.ctx = &ctx};
    ctx.host_ud = &observation;
    ctx.rel_closed_miss = closed_miss;
    uint32_t sort = constructors[constructor("Lam")].sort;
    TbTerm subject = read_subject(&ctx.S, sort, input, lengths, sizeof input / sizeof *input, NULL);
    assert(subject != TB_NONE);
    char selected[32];
    snprintf(selected, sizeof selected, "PcSort%" PRIu32, sort);
    TbTerm at_sort = tb_sym_intern(&ctx.S, selected);
    ctx.S.work_limit = allowance;
    allocations = 0;
    fail_at = failure;
    char *response = NULL;
    size_t size = 0;
    assert(observe_call_graph(&ctx, at_sort, subject, checked_resize, &response, &size));
    assert(size == strlen(response));
    observation_free(&observation);
    return response;
}

/* A failed append can be retried without having falsely marked its key.
 * Check the representation invariant on both kinds of native handles. */
static void check_discovery(void) {
    pc_Ctx ctx;
    pc_init(&ctx, 64);
    (void)tb_sym_intern(&ctx.S, "symbol-zero");
    TbTerm first = tb_sym_intern(&ctx.S, "control");
    TbTerm second = TB_SYM_VAL(first);
    assert(second);
    for (uint32_t candidate = 0; ctx.S.nnodes <= second; ++candidate)
        tb_mk_lam(&ctx.S, TB_INT(candidate));
    GraphBuilder builder = {.resize = checked_resize};

    allocations = 0;
    fail_at = 2;
    assert(graph_discover(&builder, &ctx.S, first) == GRAPH_UNAVAILABLE);
    assert(!builder.vertices.len && !builder.symbols.bits[TB_SYM_VAL(first)]);
    fail_at = 0;
    assert(graph_discover(&builder, &ctx.S, first) == GRAPH_READY);
    assert(graph_discover(&builder, &ctx.S, second) == GRAPH_READY);
    assert(graph_discover(&builder, &ctx.S, first) == GRAPH_READY);
    assert(graph_discover(&builder, &ctx.S, second) == GRAPH_READY);
    assert(graph_discover(&builder, &ctx.S, TB_NONE) == GRAPH_INVALID);
    assert(builder.vertices.len == 2 && builder.vertices.items[0] == first && builder.vertices.items[1] == second);

    free(builder.nodes.bits);
    free(builder.symbols.bits);
    tb_list_free(&builder.vertices);
    pc_free(&ctx);
}

int main(void) {
    check_discovery();
    const uint64_t allowance = 4096;
    char *expected = run_loop(allowance, 0);
    assert(!strncmp(expected, "[\"closed\",", 10));
    unsigned sites = allocations;
    assert(sites >= 3); /* Node index, queue, and relative-name analysis. */

    char *cut = run_loop(0, 1);
    assert(!strcmp(cut, "[\"pending\",0]") && !allocations);
    free(cut);
    cut = run_loop(1, 0);
    assert(!strcmp(cut, "[\"pending\",1]"));
    free(cut);
    char *failed_seed = run_loop(1, 1);
    assert(!strcmp(failed_seed, "[\"unavailable\",1,\"call graph storage\"]") && allocations == 1);
    free(failed_seed);

    puts("[");
    for (unsigned failure = 1; failure <= sites; ++failure) {
        char *response = run_loop(allowance, failure);
        uint64_t work;
        int consumed = 0;
        assert(sscanf(response, "[\"unavailable\",%" SCNu64 ",\"call graph storage\"]%n", &work, &consumed) == 1);
        assert(work < allowance && consumed > 0 && !response[consumed] && allocations == failure);
        printf("%s%s\n", failure > 1 ? "," : "", response);
        free(response);
        char *retried = run_loop(allowance, 0);
        assert(!strcmp(retried, expected));
        free(retried);
    }
    puts("]");
    free(expected);
    return 0;
}
