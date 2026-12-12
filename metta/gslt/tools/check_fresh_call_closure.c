#include "fresh_close.h"

#include <assert.h>
#include <inttypes.h>

static TbTerm opening_frame;
static TbTerm openings[8];
static size_t opening_count;

static void record_opening(const TbStore *store, TbTerm frame, uint32_t slot, TbTerm word) {
    assert(slot <= opening_count && slot < sizeof openings / sizeof openings[0]);
    if (!opening_count) opening_frame = frame;
    assert(frame == opening_frame);
    assert(tb_has_tag_arity(store, word, TB_SCOPE_NAME, 3u));
    assert(tb_kid(store, word, 0u) == TB_INT(frame));
    assert(tb_kid(store, word, 1u) == TB_INT(frame >> 29));
    assert(tb_kid(store, word, 2u) == TB_INT(slot));
    if (slot == opening_count) openings[opening_count++] = word;
    else assert(openings[slot] == word);
    printf(" (acquire %" PRIu32 " %" PRIu32 " %" PRIu32 ")\n", frame, slot, word);
}

static void record_opening_use(TbTerm frame, uint32_t written, uint32_t prepared, uint32_t leaf, size_t count,
                               const uint32_t *slots, const TbTerm *words) {
    assert(opening_count && frame == opening_frame);
    printf(" (use %" PRIu32 " %" PRIu32 " %" PRIu32 " %" PRIu32, frame, written, prepared, leaf);
    for (size_t i = 0u; i < count; ++i) {
        assert(slots[i] < opening_count && openings[slots[i]] == words[i]);
        printf(" (binding %" PRIu32 " %" PRIu32 ")", slots[i], words[i]);
    }
    puts(")");
}

#define TB_CALL_FRESH(ctx, frame, slot, word) record_opening(&(ctx)->S, frame, slot, word)
#define TB_CALL_FRESH_USE(ctx, frame, written, prepared, leaf, count, slots, words) \
    record_opening_use(frame, written, prepared, leaf, count, slots, words)
#define TB_CALL_CLAUSE(ctx, label) printf(" (clause %s)\n", label)
#include "fresh_close.c"

static TbTerm name_word(const TbStore *store, TbTerm term) {
    assert(tb_has_tag_arity(store, term, fresh_close_TAG_fv_1, 1u));
    const TbTerm local = tb_kid(store, term, 0u);
    assert(tb_has_tag_arity(store, local, fresh_close_TAG_lv_1, 1u));
    const TbTerm name = tb_kid(store, local, 0u);
    assert(tb_has_tag_arity(store, name, TB_SCOPE_NAME, 3u));
    return name;
}

static void observe_owned(const TbStore *store, const TbCallTable *table, const char *label,
                          const char *schedule) {
    assert(table->count == 2u);
    const TbCallEntry *entry = NULL;
    for (size_t i = 0u; i < table->count; ++i) {
        if (table->entries[i]->mode != 0u) continue;
        assert(!entry);
        entry = table->entries[i];
    }
    assert(entry && entry->arity == 1u);
    const TbTerm context = entry->context;
    assert(tb_has_tag_arity(store, context, TB_SCOPE_CELL, 2u));
    assert(tb_kid(store, context, 1u) == TB_NONE);
    const TbTerm assumption = tb_kid(store, context, 0u);
    assert(tb_has_tag_arity(store, assumption, TB_SCOPE_ATOM, 4u));
    const TbTerm keys = tb_kid(store, assumption, 2u);
    assert(tb_has_tag_arity(store, keys, TB_SCOPE_INPUT, 2u));
    assert(tb_kid(store, keys, 1u) == TB_NONE);
    const TbTerm owner = name_word(store, tb_kid(store, keys, 0u));
    assert(opening_count == 2u && owner == openings[0]);
    printf("(scoped %s %s (binders %" PRIu32 " %" PRIu32 ")"
           " (request %" PRIu32 " (name %" PRIu32 ")"
           " (assume %" PRIu32 " %" PRIu32 " (name %" PRIu32 ") (name %" PRIu32 ")))"
           " (replies",
           label, schedule, openings[1], owner, entry->mode, name_word(store, entry->inputs[0]),
           TB_INT_VAL(tb_kid(store, assumption, 0u)), TB_INT_VAL(tb_kid(store, assumption, 1u)),
           owner, name_word(store, tb_kid(store, assumption, 3u)));
    for (uint32_t i = 0u; i < entry->answers.len; ++i)
        printf(" (name %" PRIu32 ")", name_word(store, entry->answers.items[i]));
    puts("))");
}

typedef struct {
    const char *label;
    bool answer, abstraction, scoped, single_slice;
} Fixture;

static uint64_t run(fresh_close_Ctx *ctx, const Fixture *fixture, uint64_t quantum, bool sliced) {
    TbStore *store = &ctx->S;
    TbTerm subject = tb_sym_intern(store, fixture->label);
    TbCallRun call = {0};
    ctx->context = TB_NONE;
    const TbTerm generation = TB_INT(sliced ? 1u : 0u);
    assert(fresh_close_start_ask_answer(ctx, &call, generation, subject));
    const TbTerm outer = TB_INT(42u);
    ctx->context = outer;
    opening_count = 0u;
    const char *schedule = sliced ? "sliced" : "wide";
    printf("(opening-trace %s %s\n", fixture->label, schedule);
    uint64_t paid = 0u;
    size_t slices = 0u;
    TbCallRunStatus status;
    do {
        store->work_limit = quantum;
        store->work_used = 0u;
        store->exhausted = false;
        status = fresh_close_advance(ctx, &call);
        paid += store->work_used > quantum ? quantum : store->work_used;
        assert(ctx->context == outer && !ctx->calls && ++slices < 256u);
    } while (status == TB_CALL_RUN_PENDING);
    puts(")");
    assert(status == TB_CALL_RUN_DONE);
    if (sliced) assert(fixture->single_slice ? slices == 1u : slices > 1u);
    if (fixture->single_slice) assert(call.table.count == 1u);
    TbList answers = {0};
    assert(tb_call_run_readback(&call, &answers) == TB_CALL_RUN_DONE);
    assert(answers.len == (fixture->answer ? 1u : 0u));
    if (fixture->abstraction) {
        TbTerm term = answers.items[0];
        assert(tb_has_tag_arity(store, term, TB_TAG_LAM, 1u) && tb_is_closed(store, term));
        TbTerm body = tb_kid(store, term, 0u);
        assert(TB_IS_NODE(body) && store->nodes[body].arity == 1u);
        assert(tb_kid(store, body, 0u) == TB_BVAR(0));
    } else if (fixture->answer) {
        assert(answers.items[0] == tb_sym_intern(store, "Yes"));
    }
    printf("(observation %s %s %" PRIu32 " %" PRIu64 ")\n", fixture->label, schedule, answers.len, paid);
    if (fixture->scoped) observe_owned(store, &call.table, fixture->label, schedule);
    tb_list_free(&answers);
    tb_call_run_free(&call);
    return paid;
}

int main(void) {
    fresh_close_Ctx ctx;
    fresh_close_init(&ctx, 64u);
    const Fixture fixtures[] = {
        {.label = "Same", .answer = true, .scoped = true},
        {.label = "Other", .scoped = true},
        {.label = "Escape"},
        {.label = "Abstracted", .answer = true, .abstraction = true},
        {.label = "Inner", .scoped = true},
        {.label = "GuardDistinct", .answer = true, .scoped = true},
        {.label = "GuardAlias", .single_slice = true},
        {.label = "Nonempty", .single_slice = true},
        {.label = "Cleared", .answer = true, .single_slice = true},
        {.label = "Siblings", .answer = true},
    };
    for (size_t i = 0; i < sizeof(fixtures) / sizeof(*fixtures); ++i) {
        const uint64_t wide = run(&ctx, &fixtures[i], UINT64_MAX, false);
        const uint64_t sliced = run(&ctx, &fixtures[i], 1u, true);
        assert(wide == sliced);
    }
    fresh_close_free(&ctx);
}
