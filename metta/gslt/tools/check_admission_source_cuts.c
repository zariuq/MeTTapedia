#include "admission.h"

#include <assert.h>
#include <inttypes.h>
#include <stdio.h>
#include <string.h>

typedef enum {
    STABLE, SPARE, TICKET, PERMISSION, LATE, BACKING, REBOUND, ABSENT_AFTER_EDIT, OTHER_HINT, REENTER,
    DESTINATION, OPEN_OUTPUT
} Change;

typedef struct {
    admission_Ctx ctx;
    Change change;
    TbTerm key, ticket, hint, seal, other;
    uint64_t version;
    unsigned callbacks;
} Host;

static bool stamp(void *opaque, uint64_t *version) {
    Host *host = opaque;
    *version = host->version;
    return true;
}

static TbTerm set_of(void *opaque, TbTerm set) {
    Host *host = opaque;
    ++host->callbacks;
    if (host->change == BACKING) ++host->version;
    return set;
}

static uint16_t constructor(const char *name, uint32_t arity) {
    size_t count;
    const TbConstructor *entries = admission_constructors(&count);
    for (size_t i = 0; i < count; ++i)
        if (entries[i].arity == arity && !strcmp(entries[i].name, name)) return entries[i].tag;
    assert(false);
    return 0;
}

static TbTerm backing(void *opaque, TbTerm hint) {
    Host *host = opaque;
    assert(hint == host->hint);
    ++host->callbacks;
    switch (host->change) {
    case STABLE:
        break;
    case SPARE:
        tb_map_put(&host->ctx.map_spare, host->key, host->other);
        break;
    case TICKET:
        tb_map_put(&host->ctx.map_tickets, host->key, host->other);
        tb_map_put(&host->ctx.map_tickets, host->key, host->ticket);
        break;
    case PERMISSION:
        tb_map_put(&host->ctx.map_permissions, host->key, host->other);
        break;
    case LATE:
        tb_map_put(&host->ctx.map_late, host->seal, host->ticket);
        break;
    case BACKING:
        ++host->version;
        break;
    case REBOUND:
        admission_bind_read_backing(&host->ctx, stamp);
        break;
    case ABSENT_AFTER_EDIT:
        ++host->version;
        return TB_NONE;
    case OTHER_HINT:
        tb_map_put(&host->ctx.map_permissions, host->other, host->hint);
        break;
    case REENTER:
        assert(!admission_act_marker(&host->ctx, host->key, host->other));
        break;
    case DESTINATION:
        tb_map_put(&host->ctx.map_published, host->key, host->other);
        break;
    case OPEN_OUTPUT:
        return TB_BVAR(0u);
    }
    return host->seal;
}

static void setup(Host *host, Change change) {
    *host = (Host){.change = change, .version = 1u};
    admission_init(&host->ctx, 64u);
    host->key = TB_INT(0);
    host->ticket = tb_sym_intern(&host->ctx.S, "Ticket");
    host->hint = tb_sym_intern(&host->ctx.S, "Hint");
    host->seal = tb_sym_intern(&host->ctx.S, "Seal");
    host->other = tb_sym_intern(&host->ctx.S, "Other");
    tb_map_put(&host->ctx.map_tickets, host->key, host->ticket);
    tb_map_put(&host->ctx.map_permissions, host->key, host->hint);
    tb_map_put(&host->ctx.map_late, host->seal, host->ticket);
    host->ctx.host_ud = host;
    host->ctx.rel_backing = backing;
    admission_bind_read_backing(&host->ctx, stamp);
}

static const char *status_name(TbAdmissionStatus status) {
    switch (status) {
    case TB_ADMISSION_ADMITTED: return "admitted";
    case TB_ADMISSION_REFUSED: return "refused";
    case TB_ADMISSION_EXHAUSTED: return "exhausted";
    case TB_ADMISSION_STALE: return "stale";
    case TB_ADMISSION_UNAVAILABLE: return "unavailable";
    }
    assert(false);
    return NULL;
}

static void print_stamp(FILE *journal, bool available, const uint64_t version[2]) {
    if (available) fprintf(journal, " (stamp %" PRIu64 " %" PRIu64 ")", version[0], version[1]);
    else fputs(" missing", journal);
}

static void print_firing(const TbReadCut *receipt) {
    const admission_Ctx *ctx = receipt->sources.context;
    assert(tb_has_results(&ctx->S, receipt->arguments, 2));
    printf("  (firing %s %s (arguments %" PRIu32 " %" PRIu32 ") (projected",
           receipt->rule, receipt->command,
           TB_INT_VAL(tb_result_field(&ctx->S, receipt->arguments, 2, 0)),
           TB_INT_VAL(tb_result_field(&ctx->S, receipt->arguments, 2, 1)));
    for (size_t i = 0; i < receipt->nwrites; ++i) {
        const TbWrite *write = &receipt->writes[i];
        if (write->kind != TB_WRITE_PROJECTED) continue;
        assert(tb_has_results(&ctx->S, write->value, 2));
        printf(" (%s %" PRIu32 " %" PRIu32 ")", write->dst.predicate,
               TB_INT_VAL(tb_result_field(&ctx->S, write->value, 2, 0)),
               TB_INT_VAL(tb_result_field(&ctx->S, write->value, 2, 1)));
    }
    puts("))");
}

static void print_cut(const char *test, TbAdmissionStatus status, const TbReadCut *receipt) {
    assert(receipt->sealed);
    printf("(cut %s %s\n", test, status_name(status));
    if (receipt->retain_firing) print_firing(receipt);
    for (uint32_t order = 0; order < receipt->nused; ++order) {
        uint32_t i = receipt->used[order];
        const TbReadCutSource *source = &receipt->reads[i];
        assert(source->entry.used);
        printf("  (read %s", admission_admission_source(i));
        print_stamp(stdout, source->entry.captured, source->entry.versions);
        print_stamp(stdout, source->available, source->checked);
        puts(")");
    }
    puts(")");
}

static void check_projection(void) {
    Host host;
    setup(&host, STABLE);
    TbReadCut receipt = {.retain_firing = true};
    TbTerm marker = TB_INT(42);
    TbAdmissionStatus status = admission_act_checked_marker(&host.ctx, &receipt, host.key, marker);
    assert(status == TB_ADMISSION_ADMITTED && receipt.committed);
    assert(tb_map_get(&host.ctx.map_spare, host.key) == marker);
    print_cut("projected", status, &receipt);
    tb_read_cut_free(&receipt);
    admission_free(&host.ctx);
}

static bool revise_primary(void *opaque, TbTerm key) {
    Host *host = opaque;
    assert(key == host->key);
    tb_map_put(&host->ctx.map_primary, key, host->other);
    return true;
}

static void check_stale_memo_fill(void) {
    Host host;
    setup(&host, STABLE);
    host.ctx.rel_revise_primary = revise_primary;
    admission_bind_read_revise_primary(&host.ctx, stamp);
    tb_map_put(&host.ctx.map_primary, host.key, host.ticket);
    TbReadCut receipt = {0};
    TbAdmissionStatus status = admission_act_checked_check_revision(&host.ctx, &receipt, host.key);
    assert(status == TB_ADMISSION_STALE && !receipt.committed);
    assert(tb_map_get(&host.ctx.map_spare, host.key) == TB_NONE);
    assert(admission_fn_ask_value_at(&host.ctx, host.key) == host.other);
    assert(host.ctx.memo_ask_value_at.hits == 0);
    print_cut("no-stale-memo-fill", status, &receipt);
    tb_read_cut_free(&receipt);
    admission_free(&host.ctx);
}

static void check(const char *label, Change change, TbAdmissionStatus expected, bool warm) {
    Host host;
    setup(&host, change);
    if (warm) assert(admission_fn_ask_permit_for(&host.ctx, host.key) == host.hint);
    TbReadCut receipt = {0};
    TbAdmissionStatus status = admission_act_checked_publish(&host.ctx, &receipt, host.key);
    assert(status == expected && host.callbacks == 1u);
    if (warm) assert(host.ctx.memo_ask_permit_for.hits == 1u);
    assert(tb_map_get(&host.ctx.map_tickets, host.key) ==
        (status == TB_ADMISSION_ADMITTED ? TB_NONE : host.ticket));
    assert(tb_map_get(&host.ctx.map_published, host.key) ==
        (status == TB_ADMISSION_ADMITTED ? host.seal : TB_NONE));
    assert(!host.ctx.calls && !host.ctx.read_cut);
    if (status == TB_ADMISSION_ADMITTED) assert(tb_read_cut_seal(&receipt));
    print_cut(label, status, &receipt);
    tb_read_cut_free(&receipt);
    admission_free(&host.ctx);
}

static void immediate(const char *label, TbAdmissionStatus expected) {
    Host host;
    setup(&host, STABLE);
    if (expected == TB_ADMISSION_UNAVAILABLE) admission_bind_read_backing(&host.ctx, NULL);
    if (expected == TB_ADMISSION_EXHAUSTED) host.ctx.S.work_limit = 1u;
    if (expected == TB_ADMISSION_REFUSED) assert(tb_map_del(&host.ctx.map_tickets, host.key));
    TbReadCut receipt = {0};
    TbAdmissionStatus status = admission_act_checked_publish(&host.ctx, &receipt, host.key);
    assert(status == expected && !host.callbacks);
    assert(tb_map_get(&host.ctx.map_published, host.key) == TB_NONE);
    print_cut(label, status, &receipt);
    tb_read_cut_free(&receipt);
    admission_free(&host.ctx);
}

static void check_destination(void) {
    Host host;
    setup(&host, DESTINATION);
    TbReadCut receipt = {0};
    TbAdmissionStatus status = admission_act_checked_publish_over(&host.ctx, &receipt, host.key);
    assert(status == TB_ADMISSION_STALE && host.callbacks == 1u);
    assert(tb_map_get(&host.ctx.map_tickets, host.key) == host.ticket);
    assert(tb_map_get(&host.ctx.map_published, host.key) == host.other);
    print_cut("write-only-destination", status, &receipt);
    tb_read_cut_free(&receipt);
    admission_free(&host.ctx);
}

static void check_output(void) {
    Host host;
    setup(&host, OPEN_OUTPUT);
    TbReadCut receipt = {0};
    TbAdmissionStatus status = admission_act_checked_publish_direct(&host.ctx, &receipt, host.key);
    assert(status == TB_ADMISSION_REFUSED && host.callbacks == 1u);
    assert(tb_map_get(&host.ctx.map_tickets, host.key) == host.ticket);
    assert(tb_map_get(&host.ctx.map_published, host.key) == TB_NONE);
    print_cut("open-output", status, &receipt);
    tb_read_cut_free(&receipt);
    admission_free(&host.ctx);
}

static void check_entry_context(void) {
    Host host;
    setup(&host, STABLE);
    TbReadCut receipt = {0};
    host.ctx.context = host.hint;
    assert(admission_act_checked_publish(&host.ctx, &receipt, host.key) == TB_ADMISSION_UNAVAILABLE);
    host.ctx.context = TB_NONE;
    host.ctx.S.ap_canon = NULL;
    assert(admission_act_checked_publish(&host.ctx, &receipt, host.key) == TB_ADMISSION_UNAVAILABLE);
    assert(!receipt.nused && !host.callbacks && tb_map_get(&host.ctx.map_tickets, host.key) == host.ticket);
    tb_read_cut_free(&receipt);
    admission_free(&host.ctx);
}

static void check_scoped(void) {
    Host host;
    setup(&host, STABLE);
    admission_bind_read_backing(&host.ctx, NULL);
    TbReadCut receipt = {0};
    TbAdmissionStatus status = admission_act_checked_scoped_publish(&host.ctx, &receipt, host.key);
    assert(status == TB_ADMISSION_ADMITTED && !host.callbacks && host.ctx.context == TB_NONE);
    assert(tb_map_get(&host.ctx.map_tickets, host.key) == TB_NONE);
    assert(tb_map_get(&host.ctx.map_published, host.key) == host.seal);
    print_cut("lexical-proof", status, &receipt);
    tb_read_cut_free(&receipt);
    admission_free(&host.ctx);
}

static void check_set(const char *label, Change change, TbAdmissionStatus expected) {
    Host host;
    setup(&host, change);
    host.ctx.rel_set_of = set_of;
    admission_bind_read_set_of(&host.ctx, stamp);
    TbTerm end = tb_sym_intern(&host.ctx.S, "@collection-end");
    TbTerm item = tb_sym_intern(&host.ctx.S, "Allowed");
    TbTerm members = tb_mk2(&host.ctx.S, constructor("@collection-cell", 2u), item, end);
    TbTerm set = tb_mk1(&host.ctx.S, constructor("set", 1u), members);
    TbReadCut receipt = {0};
    TbAdmissionStatus status = admission_act_checked_check_set(&host.ctx, &receipt, host.key, set);
    assert(status == expected && host.callbacks == 1u);
    assert(tb_map_get(&host.ctx.map_published, host.key) ==
        (status == TB_ADMISSION_ADMITTED ? host.seal : TB_NONE));
    print_cut(label, status, &receipt);
    tb_read_cut_free(&receipt);
    admission_free(&host.ctx);
}

int main(void) {
    check_entry_context();
    puts("(publication-cuts");
    check("stable", STABLE, TB_ADMISSION_ADMITTED, false);
    check("unrelated", SPARE, TB_ADMISSION_ADMITTED, false);
    check("same-source", OTHER_HINT, TB_ADMISSION_STALE, false);
    check("restored-ticket", TICKET, TB_ADMISSION_STALE, false);
    check("memoized-premise", PERMISSION, TB_ADMISSION_STALE, true);
    check("later-read", LATE, TB_ADMISSION_STALE, false);
    check("provider-edit", BACKING, TB_ADMISSION_STALE, false);
    check("provider-rebound", REBOUND, TB_ADMISSION_STALE, false);
    check("missing-after-edit", ABSENT_AFTER_EDIT, TB_ADMISSION_STALE, false);
    check("nested-publication", REENTER, TB_ADMISSION_ADMITTED, false);
    check_scoped();
    check_destination();
    check_output();
    check_set("set-provider", STABLE, TB_ADMISSION_ADMITTED);
    check_set("changed-set-provider", BACKING, TB_ADMISSION_STALE);
    immediate("unavailable", TB_ADMISSION_UNAVAILABLE);
    immediate("exhausted", TB_ADMISSION_EXHAUSTED);
    immediate("refused", TB_ADMISSION_REFUSED);
    check_projection();
    check_stale_memo_fill();
    puts(")");
}
