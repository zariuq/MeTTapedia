#include "tools/rulec/private_call_observer.c"

#include <assert.h>

#if defined(pc_TAG_PcProof1_2)
#define TEST_RULE_TAG pc_TAG_PcProof1_2
#else
#define TEST_RULE_TAG pc_TAG_PcProof1_1
#endif

static void check_order(TbStore *store) {
    assert(proof_shape_order("PcBeta", 2u, "PcProof0", 0u) < 0);
    assert(proof_shape_order("PcProof0", 0u, "PcBeta", 2u) > 0);
    assert(proof_shape_order("PcProof0", 0u, "PcProof0", 1u) < 0);
    assert(proof_shape_order("PcProof0", 1u, "PcProof0", 0u) > 0);

    /* A different handle with the same first premise rank must leave the
     * comparison of the second premise in place. */
    TbTerm zero = tb_sym_intern(store, "PcProof0");
    TbTerm another_zero = tb_sym_intern(store, "PcProof00");
    TbTerm one = tb_sym_intern(store, "PcProof1");
    TbTerm two = tb_sym_intern(store, "PcProof2");
    TbTerm left = tb_mk2(store, TEST_RULE_TAG, zero, two);
    TbTerm right = tb_mk2(store, TEST_RULE_TAG, another_zero, one);
    ProofComparison frames[2];
    ReplyOrder order = {store, frames};
    assert(compare_proofs(&order, zero, another_zero) == 0);
    assert(compare_proofs(&order, left, right) > 0);
    assert(compare_proofs(&order, right, left) < 0);

    TbTerm invalid = tb_mk1(store, TEST_RULE_TAG, tb_sym_intern(store, "NotAProof"));
    TbTerm history = tb_mk2(store, pc_TAG_PcRoot_2, invalid, tb_sym_intern(store, "PcEnd"));
    TbTerm reply = tb_pack_results(store, 4u, (TbTerm[]){two, history, TB_INT(0), tb_sym_intern(store, "PcDone")});
    TbList wave = {0};
    tb_list_append(&wave, reply);
    bool more;
    assert(order_wave(store, &wave, 1u, UINT64_MAX, NULL, &more) == WAVE_INVALID);
    tb_list_free(&wave);
}

static void check_depth_ceiling(pc_Ctx *ctx) {
    Observation observation = {.ctx = ctx};
    ctx->host_ud = &observation;
    ctx->rel_closed_miss = closed_miss;
    pc_bind_read_closed_miss(ctx, tb_pinned_read_stamp);
    RetainedOrder run;
    retained_order_init(&run, &observation, tb_sym_intern(&ctx->S, "PcSort0"), TB_NONE, UINT64_MAX);
    run.depth = TB_IMM_PAY + 1u;
    uint64_t used = 42u;
    char *result = NULL;
    size_t size = 0;
    assert(retained_order_step(&run, 7u, &used, &result, &size) == CETTA_SOURCE_DONE_V1);
    assert(!used && !strcmp(result, "[\"unavailable\",0,\"guest depth representation\"]"));
    assert(size == strlen(result));
    free(result);
    retained_order_free(&run);
}

#if PC_SCOPED_INPUT
static uint64_t revision = 1u;

static bool source_stamp(void *data, uint64_t *stamp) {
    assert(data);
    *stamp = revision;
    return true;
}

static void check_published_cut(pc_Ctx *ctx) {
    Observation observation = {.ctx = ctx};
    ctx->host_ud = &observation;
    ctx->rel_closed_miss = closed_miss;
    pc_bind_read_closed_miss(ctx, source_stamp);

    const Constructor *fork = NULL;
    for (uint32_t i = 0; i < constructor_count; ++i)
        if (!strcmp(constructors[i].source_name, "Fork")) fork = &constructors[i];
    assert(fork);
    TbTerm subject = tb_sym_intern(&ctx->S, fork->name);
    RetainedOrder run;
    retained_order_init(&run, &observation, tb_sym_intern(&ctx->S, "PcSort0"), subject, UINT64_MAX);
    while (!run.sent) {
        uint64_t used;
        char *response = NULL;
        size_t size = 0;
        assert(retained_order_step(&run, 1u, &used, &response, &size) == CETTA_SOURCE_PAUSED_V1);
        assert(used == 1u && run.calls.paid <= 4096u);
        if (response) assert(!strncmp(response, "[\"ordered-prefix\",0,", 20u));
        free(response);
    }
    assert(run.sent == 1u && run.calls.table.sources.count == 1u && run.calls.table.reads[0].used);
    ++revision;
    uint64_t used;
    char *response = NULL;
    size_t size = 0;
    assert(retained_order_step(&run, 1u, &used, &response, &size) == CETTA_SOURCE_DONE_V1);
    assert(!used && run.sent == 1u && !strncmp(response, "[\"stale\",", 9u));
    free(response);
    retained_order_free(&run);
}

static void check_recursive_value(pc_Ctx *ctx) {
    Observation observation = {.ctx = ctx};
    ctx->host_ud = &observation;
    ctx->rel_closed_miss = closed_miss;
    pc_bind_read_closed_miss(ctx, tb_pinned_read_stamp);

    const Constructor *pair = NULL, *ok = NULL;
    for (uint32_t i = 0; i < constructor_count; ++i) {
        if (!strcmp(constructors[i].source_name, "Pair")) pair = &constructors[i];
        if (!strcmp(constructors[i].source_name, "Ok")) ok = &constructors[i];
    }
    assert(pair && ok);
    TbTerm leaf = tb_sym_intern(&ctx->S, ok->name), subject = leaf;
    for (unsigned i = 0; i < 12u; ++i) subject = tb_mk2(&ctx->S, pair->tag, leaf, subject);
    TbTerm sort = tb_sym_intern(&ctx->S, "PcSort0");
    const char *status;
    TbList expected = {0};
    ctx->S.work_limit = 4096u;
    assert(query_ordered(ctx, sort, subject, 4096u, UINT64_MAX, &expected, &status, NULL));
    uint64_t expected_work = ctx->S.work_used;
    assert(!strcmp(status, "exhausted") && expected.len == 1u);

    RetainedOrder run;
    retained_order_init(&run, &observation, sort, subject, UINT64_MAX);
    size_t height = 0;
    OrderStatus state;
    do {
        uint64_t before = run.calls.paid;
        state = retained_order_advance(&run, 1u);
        size_t active = run.calls.table.call_depth;
        if (height < active) height = active;
        assert(active <= run.calls.paid + 1u && run.calls.paid <= expected_work);
        assert(state != ORDER_WORK || run.calls.paid == before + 1u);
    } while (state == ORDER_WORK);
    assert(height >= 8u);
    assert(state == ORDER_EXHAUSTED && run.calls.paid == expected_work);
    assert(run.published.len == 1u && run.published.items[0] == expected.items[0]);
    printf("Recursive value check reached %zu retained frames in %" PRIu64 " paid ticks\n", height, expected_work);
    retained_order_free(&run);
    tb_list_free(&expected);
}
#endif

int main(void) {
    pc_Ctx ctx;
    pc_init(&ctx, 64u);
    check_order(&ctx.S);
    check_depth_ceiling(&ctx);
#if PC_SCOPED_INPUT
    check_recursive_value(&ctx);
    check_published_cut(&ctx);
    puts("A stale source cannot extend a previously published interval");
#endif
    pc_free(&ctx);
    puts("Proof ordering, malformed premise and depth ceiling controls passed");
    return 0;
}
