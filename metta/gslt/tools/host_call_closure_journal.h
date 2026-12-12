#ifndef HOST_CALL_CLOSURE_JOURNAL_H
#define HOST_CALL_CLOSURE_JOURNAL_H

#include "closed_host.h"

#include <assert.h>
#include <inttypes.h>

static void stamp(uint64_t source, uint64_t revision) {
    printf("(stamp %" PRIu64 " %" PRIu64 ")", source, revision);
}

static void demand(uint32_t relation, TbTerm key) {
    assert(TB_IS_INT(key));
    printf("(demand %" PRIu32 " %" PRIu32 ")\n", relation, TB_INT_VAL(key));
}

static void publish(uint32_t relation, TbTerm key, TbTerm value) {
    assert(TB_IS_INT(key) && TB_IS_INT(value));
    printf("(publish %" PRIu32 " %" PRIu32 " %" PRIu32 ")\n",
           relation, TB_INT_VAL(key), TB_INT_VAL(value));
}

static void report_read(TbTerm key, TbTerm value) {
    printf("(read 2 %" PRIu32, TB_INT_VAL(key));
    if (value != TB_NONE) printf(" %" PRIu32, TB_INT_VAL(value));
    puts(")");
    if (value != TB_NONE) publish(2u, key, value);
}

static TbCallEntry *observe_demand(TbCallTable *table, uint32_t mode,
                                   uint32_t arity, const TbTerm *args, TbTerm context) {
    size_t before = table->count;
    TbCallEntry *entry = tb_call_request(table, mode, arity, args, context);
    assert(arity == 1u && context == TB_NONE);
    if (table->count != before) demand(mode, args[0]);
    return entry;
}

static void observe_publish(TbCallTable *table, TbCallEntry *entry, TbTerm value) {
    size_t before = entry->answers.len;
    tb_call_yield(table, entry, value);
    assert(entry->arity == 1u && entry->context == TB_NONE);
    if (entry->answers.len != before) publish(entry->mode, entry->inputs[0], value);
}

#define tb_call_request observe_demand
#define tb_call_yield observe_publish
#include "closed_host.c"
#undef tb_call_request
#undef tb_call_yield

#endif
