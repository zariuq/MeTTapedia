#include "host_call_closure_journal.h"

typedef struct {
    bool present, omit, observed;
} Input;

static bool source_version(void *opaque, uint64_t *version) {
    (void)opaque;
    *version = 17u;
    return true;
}

static TbTerm read_seen(void *opaque, TbTerm key) {
    Input *input = opaque;
    TbTerm reply = input->present && !input->omit ? TB_INT(11u) : TB_NONE;
    if (!input->observed) {
        demand(2u, key);
        report_read(key, reply);
        input->observed = true;
    }
    return reply;
}

static void run(const char *label, bool present, bool omit, bool stop, uint64_t quantum) {
    closed_host_Ctx ctx;
    closed_host_init(&ctx, 64u);
    Input input = {.present = present, .omit = omit};
    ctx.host_ud = &input;
    ctx.rel_seen = read_seen;
    closed_host_bind_read_seen(&ctx, source_version);

    TbCallRun call = {0};
    const TbTerm key = TB_INT(7u);
    assert(closed_host_start_ask_answer(&ctx, &call, key));
    printf("(trial %s\n", label);
    uint64_t revision;
    assert(source_version(&input, &revision));
    fputs("(capture ", stdout);
    stamp(1u, revision);
    puts(present ? " (at 0 (seen 7 11)))" : ")");
    demand(call.root->mode, key);

    TbCallRunStatus status;
    size_t slices = 0;
    do {
        ctx.S.work_limit = quantum;
        ctx.S.work_used = 0u;
        ctx.S.exhausted = false;
        status = closed_host_advance(&ctx, &call);
        assert(++slices < 128u);
    } while (!stop && status == TB_CALL_RUN_PENDING);

    TbList results;
    assert(tb_call_run_readback(&call, &results) == status);
    assert(source_version(&input, &revision));
    if (stop) {
        assert(status == TB_CALL_RUN_PENDING && results.len == 0u);
        fputs("(pending ", stdout);
    } else {
        assert(status == TB_CALL_RUN_DONE && input.observed);
        assert(results.len == (present && !omit ? 1u : 0u));
        fputs("(complete ", stdout);
    }
    stamp(1u, revision);
    puts("))");
    tb_list_free(&results);
    tb_call_run_free(&call);
    closed_host_free(&ctx);
}

int main(void) {
    run("present", true, false, false, UINT64_MAX);
    run("sliced", true, false, false, 1u);
    run("empty", false, false, false, 1u);
    run("omitted", true, true, false, 1u);
    run("pending", true, false, true, 1u);
}
