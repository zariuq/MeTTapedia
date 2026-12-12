/* Observe the compiled nested-palette and nested-batches fixture.
 * The generated implementation below runs the normal retained driver. */
#include "retained.h"

#include <assert.h>
#include <inttypes.h>

static relational_Ctx *observed;
static TbCallRun *invocation;
static uint64_t activation_work, total_work;
static bool entering;
static const TbCallEntry *citing;

static void term(TbTerm word);

static void arguments(size_t count, const TbTerm *words) {
    fputs("(arguments", stdout);
    for (size_t i = 0; i < count; ++i) {
        fputc(' ', stdout);
        term(words[i]);
    }
    fputc(')', stdout);
}

static void term(TbTerm word) {
    TbStore *store = &observed->S;
    if (TB_IS_SYM(word)) {
        fputs(store->syms.names[TB_SYM_VAL(word)], stdout);
    } else if (TB_IS_INT(word)) {
        printf("%" PRIu32, TB_INT_VAL(word));
    } else {
        assert(TB_IS_NODE(word) && word < store->nnodes);
        const TbNode *node = &store->nodes[word];
        size_t count;
        const TbConstructor *constructors = relational_constructors(&count);
        size_t tag = 0;
        while (tag < count && constructors[tag].tag != node->tag) ++tag;
        assert(tag < count && constructors[tag].arity == node->arity);
        printf("(%s", constructors[tag].name);
        for (size_t i = 0; i < node->arity; ++i) {
            fputc(' ', stdout);
            term(tb_kid(store, word, i));
        }
        fputc(')', stdout);
    }
}

static void reply(TbTerm word) {
    const TbStore *store = &observed->S;
    if (word == TB_NONE) fputs("refused", stdout);
    else if (word == TB_MEMO_OK) arguments(0, NULL);
    else if (TB_IS_NODE(word) && (store->nodes[word].flags & TB_NF_RESULTS)) {
        const TbNode *node = &store->nodes[word];
        arguments(node->arity, tb_kids(store, node));
    } else arguments(1, &word);
}

static void request_fields(size_t count, const TbTerm *words, TbTerm context) {
    const TbStore *store = &observed->S;
    arguments(count, words);
    fputs(" (scope", stdout);
    for (TbTerm at = context; at != TB_NONE; at = tb_kid(store, at, 1)) {
        assert(tb_has_tag_arity(store, at, TB_SCOPE_CELL, 2));
        TbTerm fact = tb_kid(store, at, 0);
        assert(tb_has_tag_arity(store, fact, TB_SCOPE_ATOM, 4));
        printf(" (fact %" PRIu32 " %" PRIu32 " (arguments",
               TB_INT_VAL(tb_kid(store, fact, 0)), TB_INT_VAL(tb_kid(store, fact, 1)));
        for (TbTerm key = tb_kid(store, fact, 2); key != TB_NONE; key = tb_kid(store, key, 1)) {
            assert(tb_has_tag_arity(store, key, TB_SCOPE_INPUT, 2));
            fputc(' ', stdout);
            term(tb_kid(store, key, 0));
        }
        fputs(") ", stdout);
        reply(tb_kid(store, fact, 3));
        fputc(')', stdout);
    }
    fputs("))", stdout);
}

static void request(uint32_t mode, size_t count, const TbTerm *words, TbTerm context) {
    printf("(request %" PRIu32 " ", mode);
    request_fields(count, words, context);
}

static bool trace_tick(TbStore *store) {
    if (!tb_work_tick(store)) return false;
    ++activation_work;
    ++total_work;
    puts("(work)");
    if (entering) {
        entering = false;
        puts("(entry)");
    } else if (citing) {
        fputs("(assumption ", stdout);
        request(citing->mode, citing->arity, citing->inputs, citing->context);
        fputc(' ', stdout);
        reply(citing->answers.items[0]);
        puts(")");
        citing = NULL;
    }
    return true;
}

static TbCallEntry *trace_poll(TbCallTable *table) {
    TbCallEntry *entry = tb_call_poll(table);
    if (entry) {
        activation_work = 1;
        fputs("(activation ", stdout);
        request(entry->mode, entry->arity, entry->inputs, entry->context);
        puts(")");
    }
    return entry;
}

static void trace_push(TbCallRun *run, uint32_t mode, size_t count, const TbTerm *words, TbTerm context) {
    assert(!entering && !citing);
    fputs("(call ", stdout);
    request(mode, count, words, context);
    puts(")");
    tb_call_run_push(run, mode, count, words, context);
    entering = true;
}

static void trace_return(TbCallRun *run, TbTerm value) {
    assert(!entering && !citing);
    fputs("(return ", stdout);
    reply(value);
    puts(")");
    tb_call_run_return(run, value);
}

static TbCallEntry *trace_request(TbCallTable *table, uint32_t mode, uint32_t arity,
                                  const TbTerm *words, TbTerm context) {
    TbCallEntry *entry = tb_call_request(table, mode, arity, words, context);
    assert(entry->answers.len <= 1u);
    assert(!citing);
    if (entry->answers.len) citing = entry;
    return entry;
}

static bool trace_empty(const TbStore *store, TbTerm context, const uint32_t *families, size_t count) {
    bool empty = tb_context_empty(store, context, families, count);
    if (empty) puts("(empty)");
    return empty;
}

static void trace_yield(TbCallTable *table, TbCallEntry *entry, TbTerm value) {
    tb_call_yield(table, entry, value);
    if (entry != invocation->root) return;
    fputs("(publish ", stdout);
    reply(value);
    printf(" %" PRIu64 ")\n", activation_work);
}

static void trace_clause(const relational_Ctx *ctx, const char *label) {
    assert(ctx == observed);
    printf("(clause %s)\n", label);
}

static void trace_premise(const relational_Ctx *ctx, unsigned written, unsigned prepared) {
    assert(ctx == observed);
    printf("(premise %u %u)\n", written, prepared);
}

#define tb_work_tick trace_tick
#define tb_call_poll trace_poll
#define tb_call_run_push trace_push
#define tb_call_run_return trace_return
#define tb_call_request trace_request
#define tb_context_empty trace_empty
#define tb_call_yield trace_yield
#define TB_CALL_CLAUSE(ctx, label) trace_clause(ctx, label)
#define TB_CALL_PREMISE(ctx, written, prepared) trace_premise(ctx, written, prepared)
#include "retained.c"
#undef tb_work_tick
#undef tb_call_poll
#undef tb_call_run_push
#undef tb_call_run_return
#undef tb_call_request
#undef tb_context_empty
#undef tb_call_yield
#undef TB_CALL_CLAUSE
#undef TB_CALL_PREMISE

static TbTerm paint(void *opaque, TbTerm key) {
    relational_Ctx *ctx = opaque;
    if (!trace_tick(&ctx->S)) return TB_NONE;
    TbTerm first = tb_sym_intern(&ctx->S, "First");
    TbTerm index = tb_sym_intern(&ctx->S, "Key1");
    TbTerm value = TB_NONE;
    if (key == first) value = index;
    if (key == index) value = tb_sym_intern(&ctx->S, "Blue");
    if (value != TB_NONE) {
        fputs("(host (request read-nested-colour ", stdout);
        request_fields(1u, &key, tb_call_run_frame(invocation)->context);
        fputc(' ', stdout);
        reply(value);
        puts(")");
    }
    return value;
}

static void run(uint64_t allowance, TbTerm input, bool batches) {
    relational_Ctx *ctx = observed;
    TbCallRun call = {0};
    invocation = &call;
    ctx->context = TB_NONE;
    assert(batches ? relational_start_ask_nested_batches(ctx, &call, input) :
                       relational_start_ask_nested_palette(ctx, &call, input));
    ctx->context = TB_INT(7u);
    total_work = 0;
    uint64_t paid = 0;
    printf("(trial %" PRIu64 "\n", allowance);
    TbCallRunStatus status;
    size_t slices = 0, depth = 0;
    do {
        ctx->S.work_limit = allowance;
        ctx->S.work_used = 0;
        ctx->S.exhausted = false;
        puts("(offer)");
        status = relational_advance(ctx, &call);
        uint64_t used = ctx->S.work_used < allowance ? ctx->S.work_used : allowance;
        printf("(slice %" PRIu64 " %zu %s)\n", used, call.call_depth,
               status == TB_CALL_RUN_PENDING ? "pending" : "done");
        paid += used;
        if (depth < call.call_depth) depth = call.call_depth;
        assert(ctx->context == TB_INT(7u) && ++slices < 1000u);
    } while (status == TB_CALL_RUN_PENDING);
    TbList answers;
    assert(tb_call_run_readback(&call, &answers) == TB_CALL_RUN_DONE && answers.len == 1u);
    assert(!entering && !citing && total_work == paid && slices > 1u);
    if (allowance == 1 && batches) assert(depth >= 5u);
    fputs("(delivery ", stdout);
    reply(answers.items[0]);
    printf(" %" PRIu64 "))\n", paid);
    tb_list_free(&answers);
    tb_call_run_free(&call);
    invocation = NULL;
}

int main(void) {
    relational_Ctx ctx;
    relational_init(&ctx, 64u);
    observed = &ctx;
    ctx.host_ud = &ctx;
    ctx.rel_read_nested_colour = paint;
    relational_bind_read_read_nested_colour(&ctx, tb_pinned_read_stamp);
    TbTerm a = tb_sym_intern(&ctx.S, "A"), end = tb_sym_intern(&ctx.S, "palette-end");
    uint16_t cons = relational_TAG_palette_cons_2;
    TbTerm members = tb_mk2(&ctx.S, cons, a, tb_mk2(&ctx.S, cons, a, end));
    TbTerm batches = tb_mk2(&ctx.S, cons, members, tb_mk2(&ctx.S, cons, members, end));
    const uint64_t allowances[] = {1, 2, 7};
    puts("(retained-returns");
    for (size_t i = 0; i < sizeof allowances / sizeof *allowances; ++i) {
        run(allowances[i], a, false);
        run(allowances[i], batches, true);
    }
    puts(")");
    relational_free(&ctx);
}
