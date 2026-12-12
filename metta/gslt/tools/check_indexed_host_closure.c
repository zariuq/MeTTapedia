#include "host_call_closure_journal.h"
#include "native/source_input_view_v1.h"
#include "src/library.h"
#include "src/native_handle.h"
#include "src/space.h"

typedef enum { DRAIN, KEEP_PREFIX, EDIT_PREFIX, STOP_READ, EDIT_BEFORE_DELIVERY } Action;

typedef struct {
    Space *space;
    TbStore *store;
    void *view, *projection;
    TbTerm key, value;
    Action action;
    size_t witnesses, pauses;
    bool complete, unavailable;
} Input;

static bool source_version(void *raw, uint64_t *version) {
    const Input *input = raw;
    if (input->unavailable) return false;
    *version = space_read_token(input->space).revision;
    return true;
}

static bool observe_witness(void *raw, const CettaSourceScalarV1 *values, size_t width,
                            const uint64_t *positions, size_t count) {
    Input *input = raw;
    assert(count == 1u && width == 1u && values[0].kind == CETTA_SOURCE_INTEGER_V1);
    assert(values[0].integer == 11);
    printf("(witness 2 %" PRIu32 " %" PRIu64 " %" PRId64 ")\n",
           TB_INT_VAL(input->key), positions[0], values[0].integer);
    ++input->witnesses;
    const TbTerm value = TB_INT((uint32_t)values[0].integer);
    if (input->action == STOP_READ || (input->value != TB_NONE && input->value != value))
        return false;
    input->value = value;
    return true;
}

static TbTerm read_seen(void *raw, TbTerm key) {
    Input *input = raw;
    const CettaSourceInputPortV2 *port = &cetta_source_input_port_v2;
    if (input->unavailable) return TB_NONE;
    if (input->complete) {
        assert(input->key == key);
        return input->value;
    }
    if (!input->projection) {
        assert(TB_IS_INT(key));
        input->key = key;
        demand(2u, key);
        const CettaSourceFieldV1 fields[] = {
            {.literal = {.kind = CETTA_SOURCE_INTEGER_V1, .integer = TB_INT_VAL(key)}},
            {.variable = true, .slot = 0u},
        };
        const uint64_t columns[] = {1u};
        const CettaSourcePatternV1 pattern = {
            .head = "seen", .fields = fields, .width = 2u, .columns = columns, .column_count = 1u,
        };
        const uint32_t variable = 0u;
        input->projection = port->base->open(input->view, &pattern, 1u, &variable, 1u);
        if (!input->projection) {
            input->unavailable = true;
            return TB_NONE;
        }
    }
    assert(input->key == key);
    TbStore *store = input->store;
    assert(store->work_used <= store->work_limit);
    uint64_t allowance = store->work_limit - store->work_used;
    uint64_t used = 0u;
    CettaSourceExecutionStatusV1 status = port->advance_witnesses(input->projection,
        allowance, observe_witness, input, &used);
    assert(used <= allowance);
    store->work_used += used;
    if (status == CETTA_SOURCE_PAUSED_V1) {
        assert(!tb_work_tick(store));
        ++input->pauses;
        return TB_NONE;
    }
    port->base->close(input->projection);
    input->projection = NULL;
    if (status != CETTA_SOURCE_DONE_V1) {
        input->unavailable = true;
        return TB_NONE;
    }
    input->complete = true;
    report_read(key, input->value);
    return input->value;
}

static void add_seen(Space *space, Arena *arena, int64_t key, int64_t value) {
    Atom *fields[] = {atom_symbol(arena, "seen"), atom_int(arena, key), atom_int(arena, value)};
    space_add(space, atom_expr(arena, fields, 3u));
}

/* A raw occurrence walk supplies the inventory independently of indexed
 * pattern selection. Both readers open before the fixture edits its store. */
static void capture_inventory(Space *space, Arena *arena) {
    SpaceOccurrenceCursor cursor;
    assert(space_occurrence_cursor_init_in_slot_order(space, atom_var(arena, "fact"), &cursor));
    fputs("(capture ", stdout);
    stamp(cursor.read.instance_id, cursor.read.revision);
    CettaIndex position;
    Atom *fact;
    SpaceOccurrenceCursorStep status;
    while ((status = space_occurrence_cursor_next(&cursor, &position, &fact)) == SPACE_OCCURRENCE_CURSOR_ITEM) {
        assert(fact->kind == ATOM_EXPR && fact->expr.len == 3u);
        assert(atom_is_symbol(fact->expr.elems[0], "seen"));
        const Atom *key = fact->expr.elems[1], *value = fact->expr.elems[2];
        assert(key->kind == ATOM_GROUNDED && key->ground.gkind == GV_INT);
        assert(value->kind == ATOM_GROUNDED && value->ground.gkind == GV_INT);
        printf(" (at %" PRIu64 " (seen %" PRId64 " %" PRId64 "))",
               (uint64_t)position, key->ground.ival, value->ground.ival);
    }
    assert(status == SPACE_OCCURRENCE_CURSOR_END);
    puts(")");
    space_occurrence_cursor_release(&cursor);
}

static uint64_t run(const char *label, bool present, Action action, uint64_t quantum) {
    Arena arena, persistent;
    arena_init_detached(&arena);
    arena_init_detached(&persistent);
    TermUniverse universe;
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &persistent);
    Space space;
    space_init_with_universe(&space, &universe);
    if (present) add_seen(&space, &arena, 7, 11);
    add_seen(&space, &arena, 3, 28);
    if (present) add_seen(&space, &arena, 7, 11);
    assert(space_length64(&space) == (present ? 3u : 1u));

    CettaLibraryContext *library = calloc(1u, sizeof(*library));
    assert(library);
    library->native_handle_next_id = 1u;
    Atom *args[] = {atom_space(&arena, &space)};
    Atom *owner = cetta_source_input_view_dispatch_v1(library, &arena,
        atom_symbol(&arena, "__cetta_lib_source_input_capture_v1"), args, 1u);
    assert(owner && owner->kind == ATOM_EXPR && owner->expr.len == 2u &&
        atom_is_symbol(owner->expr.elems[0], "SourceInputViewV1"));
    void *view = cetta_source_input_view_retain_v1(library, owner->expr.elems[1]);
    assert(view);

    closed_host_Ctx ctx;
    closed_host_init(&ctx, 64u);
    Input input = {.space = &space, .store = &ctx.S, .view = view, .action = action, .value = TB_NONE};
    ctx.host_ud = &input;
    ctx.rel_seen = read_seen;
    closed_host_bind_read_seen(&ctx, source_version);
    printf("(trial %s\n", label);
    capture_inventory(&space, &arena);

    TbCallRun call = {0};
    const TbTerm key = TB_INT(7u);
    assert(closed_host_start_ask_answer(&ctx, &call, key));
    demand(call.root->mode, key);

    TbCallRunStatus status;
    size_t slices = 0u;
    uint64_t spent = 0u;
    bool edited = false;
    do {
        ctx.S.work_limit = quantum;
        ctx.S.work_used = 0u;
        ctx.S.exhausted = false;
        status = closed_host_advance(&ctx, &call);
        spent += ctx.S.work_used > quantum ? quantum : ctx.S.work_used;
        assert(++slices < 128u);
        if (status == TB_CALL_RUN_PENDING && input.witnesses && !input.complete) {
            if (action == KEEP_PREFIX) break;
            if (action == EDIT_PREFIX && !edited) {
                add_seen(&space, &arena, 9, 41);
                edited = true;
            }
        }
    } while (status == TB_CALL_RUN_PENDING);

    if (action == EDIT_BEFORE_DELIVERY) {
        assert(status == TB_CALL_RUN_DONE);
        add_seen(&space, &arena, 9, 41);
    }
    TbList answers;
    assert(tb_call_run_readback(&call, &answers) ==
        (action == EDIT_BEFORE_DELIVERY ? TB_CALL_RUN_STALE : status));
    const char *terminal;
    switch (action) {
    case DRAIN:
        assert(status == TB_CALL_RUN_DONE && input.complete && input.witnesses == (present ? 2u : 0u));
        assert(answers.len == (present ? 1u : 0u));
        if (quantum == 1u) assert(input.pauses);
        terminal = "complete";
        break;
    case KEEP_PREFIX:
        assert(status == TB_CALL_RUN_PENDING && input.witnesses == 1u && !input.complete);
        terminal = "pending";
        break;
    case EDIT_PREFIX:
        assert(status == TB_CALL_RUN_STALE && edited && input.witnesses == 1u && !input.complete);
        terminal = "stale";
        break;
    case STOP_READ:
        assert(status == TB_CALL_RUN_UNAVAILABLE && input.witnesses == 1u && !input.complete);
        terminal = "unavailable";
        break;
    case EDIT_BEFORE_DELIVERY:
        assert(input.complete && input.witnesses == (present ? 2u : 0u));
        terminal = "stale";
        break;
    default:
        abort();
    }
    if (action != DRAIN) assert(answers.len == 0u);
    SpaceReadToken live = space_read_token(&space);
    printf("(%s ", terminal);
    stamp(live.instance_id, live.revision);
    puts("))");

    tb_list_free(&answers);
    tb_call_run_free(&call);
    closed_host_free(&ctx);
    cetta_source_input_port_v1.close(input.projection);
    cetta_source_input_view_release_v1(view);
    cetta_native_handle_cleanup_all(library);
    free(library);
    space_free(&space);
    term_universe_free(&universe);
    arena_free(&arena);
    arena_free(&persistent);
    return spent;
}

int main(void) {
    SymbolTable symbols;
    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    g_symbols = &symbols;
    uint64_t wide = run("space-present", true, DRAIN, UINT64_MAX);
    uint64_t sliced = run("space-sliced", true, DRAIN, 1u);
    assert(wide == sliced);
    (void)run("space-empty", false, DRAIN, 1u);
    (void)run("space-prefix", true, KEEP_PREFIX, 1u);
    (void)run("space-stale-prefix", true, EDIT_PREFIX, 1u);
    (void)run("space-stopped", true, STOP_READ, 1u);
    (void)run("space-stale-delivery", true, EDIT_BEFORE_DELIVERY, 1u);
    (void)run("space-stale-empty", false, EDIT_BEFORE_DELIVERY, 1u);
    symbol_table_free(&symbols);
}
