#include "tools/rulec/private_call_observer.c"

#include <assert.h>

typedef struct {
    pc_Ctx ctx;
    Observation observation;
    TbTerm sort, subject;
} Query;

static uint64_t revision;
static bool available = true;

static bool version(void *data, uint64_t *stamp) {
    assert(data);
    *stamp = revision;
    return available;
}

static void query_init(Query *query, const char *const *source, size_t count) {
    const char *tokens[16];
    size_t lengths[16];
    char numbers[16][12];
    assert(count <= sizeof tokens / sizeof *tokens);
    uint32_t sort = UINT32_MAX;
    for (size_t i = 0; i < count; ++i) {
        tokens[i] = source[i];
        for (uint32_t j = 0; j < constructor_count; ++j) {
            if (strcmp(source[i], constructors[j].source_name)) continue;
            snprintf(numbers[i], sizeof numbers[i], "%" PRIu32, j);
            tokens[i] = numbers[i];
            if (!i) sort = constructors[j].sort;
            break;
        }
        lengths[i] = strlen(tokens[i]);
    }
    assert(sort < sort_count);
    pc_init(&query->ctx, 64u);
    query->observation = (Observation){.ctx = &query->ctx};
    query->ctx.host_ud = &query->observation;
    query->ctx.rel_closed_miss = closed_miss;
    pc_bind_read_closed_miss(&query->ctx, version);
    query->subject = read_subject(&query->ctx.S, sort, tokens, lengths, count, NULL);
    assert(query->subject != TB_NONE);
    char sort_name[24];
    snprintf(sort_name, sizeof sort_name, "PcSort%" PRIu32, sort);
    query->sort = tb_sym_intern(&query->ctx.S, sort_name);
}

static void compare(const char *label, const char *const *input, size_t count, bool probe_cut) {
    Query baseline;
    query_init(&baseline, input, count);
    baseline.ctx.S.work_limit = 4096;
    char *expected = NULL;
    size_t length = 0;
    assert(observe_call_graph(&baseline.ctx, baseline.sort, baseline.subject, realloc, &expected, &length));
    assert(!strncmp(expected, "[\"closed\",", 10));
    uint64_t work = baseline.ctx.S.work_used;
    observation_free(&baseline.observation);

    const uint64_t quanta[] = {1u, 2u, 7u, 4096u};
    bool inside_probe = false;
    for (size_t i = 0; i < sizeof quanta / sizeof *quanta; ++i) {
        Query query;
        query_init(&query, input, count);
        RetainedGraph run;
        retained_graph_init(&run, &query.observation, query.sort, query.subject, realloc);
        GraphStatus status;
        do {
            uint64_t before = run.calls.paid;
            assert(retained_graph_advance(&run, 0) == GRAPH_PENDING && run.calls.paid == before && !run.result);
            status = retained_graph_advance(&run, quanta[i]);
            assert(run.calls.paid <= work && run.calls.paid >= before && run.calls.paid - before <= quanta[i]);
            if (status == GRAPH_PENDING) {
                assert(run.calls.paid - before == quanta[i] && !run.result);
                inside_probe |= run.calls.probe.run.root != NULL;
            }
        } while (status == GRAPH_PENDING);
        assert(status == GRAPH_READY && run.calls.paid == work && run.result_size == length);
        assert(!memcmp(expected, run.result, length));
        assert(retained_graph_advance(&run, 1) == GRAPH_READY && run.calls.paid == work);
        retained_graph_free(&run);
        observation_free(&query.observation);
    }
    assert(!probe_cut || inside_probe);
    printf("[\"%s/must-graph\",%s]", label, expected);
    free(expected);
}

#if !PC_SCOPED_INPUT
static bool changed_after_seed;

static void *revise_after_seed(void *memory, size_t size) {
    if (!changed_after_seed) {
        /* The seed table has returned. This is the first graph allocation. */
        changed_after_seed = true;
        ++revision;
    }
    return realloc(memory, size);
}

static void check_seed_cut(const char *const *input, size_t count) {
    Query query;
    query_init(&query, input, count);
    RetainedGraph run;
    retained_graph_init(&run, &query.observation, query.sort, query.subject, revise_after_seed);
    assert(retained_graph_advance(&run, 4096) == GRAPH_STALE);
    assert(changed_after_seed && run.calls.paid && !run.result && !run.writer.written);
    char *report = NULL;
    size_t size = 0;
    assert(graph_terminal_report(run.status, run.calls.paid, true, &report, &size));
    printf("[\"changed-after-seed\",%s],", report);
    free(report);
    retained_graph_free(&run);
    observation_free(&query.observation);
}

static bool two_sources(const void *readings, uint32_t source, uint64_t stamp[2]) {
    assert(source < 2u);
    stamp[0] = 0u;
    stamp[1] = ((const uint64_t *)readings)[source];
    return true;
}

static void check_borrowed_sources(void) {
    uint64_t readings[2] = {1u, 1u};
    const TbStore owner = {0};
    TbCallRun parent = {0}, child = {0};
    assert(tb_call_run_start(&parent, &owner, 0u, 0u, NULL, TB_NONE,
                            (TbCallSources){readings, two_sources, 2u}));
    assert(tb_call_run_use_read(&parent, 0u) && !parent.reads[1].used);
    assert(tb_call_run_borrow_reads(&child, &parent) == TB_CALL_RUN_DONE);
    assert(tb_call_run_use_read(&child, 1u));
    tb_call_run_free(&child);
    ++readings[1];
    assert(!tb_call_run_current(&parent) && parent.failure == TB_CALL_RUN_STALE);
    tb_call_run_free(&parent);
}

static void check_source_cut(const char *const *input, size_t count, bool staleness) {
    Query query;
    query_init(&query, input, count);
    RetainedGraph run;
    retained_graph_init(&run, &query.observation, query.sort, query.subject, realloc);
    do {
        assert(retained_graph_advance(&run, 1) == GRAPH_PENDING && run.calls.paid <= 4096u);
    } while (!run.calls.probe.run.root);

    uint64_t before = run.calls.paid;
    if (staleness) ++revision;
    else available = false;
    GraphStatus expected = staleness ? GRAPH_STALE : GRAPH_UNAVAILABLE;
    assert(retained_graph_advance(&run, 1) == expected && run.calls.paid == before && !run.result);
    available = true;
    assert(retained_graph_advance(&run, 128) == expected && run.calls.paid == before && !run.result);
    char *report = NULL;
    size_t size = 0;
    assert(graph_terminal_report(expected, run.calls.paid, true, &report, &size));
    printf("[\"%s\",%s],", staleness ? "changed-source" : "missing-source", report);
    free(report);
    retained_graph_free(&run);
    observation_free(&query.observation);
}
#endif

int main(void) {
#if PC_SCOPED_INPUT
    const char *under_binder[] = {"Lam", "binder", "App", "Lam", "binder", "bound:0", "bound:0"};
    const char *loop[] = {"Lam", "binder", "App", "Lam", "binder", "App", "bound:0", "bound:0",
                          "Lam", "binder", "App", "bound:0", "bound:0"};
    fputc('[', stdout);
    compare("under-lambda", under_binder, sizeof under_binder / sizeof *under_binder, false);
    fputc(',', stdout);
    compare("loop-under-lambda", loop, sizeof loop / sizeof *loop, false);
#else
    const char *miss[] = {"Wrap", "Wrap", "Ok"};
    const char *found[] = {"Wrap", "Wrap", "Leaf"};
    fputc('[', stdout);
    check_borrowed_sources();
    check_seed_cut(miss, sizeof miss / sizeof *miss);
    check_source_cut(miss, sizeof miss / sizeof *miss, true);
    check_source_cut(miss, sizeof miss / sizeof *miss, false);
    compare("recursive-miss", miss, sizeof miss / sizeof *miss, true);
    fputc(',', stdout);
    compare("recursive-step", found, sizeof found / sizeof *found, true);
#endif
    puts("]");
    return 0;
}
