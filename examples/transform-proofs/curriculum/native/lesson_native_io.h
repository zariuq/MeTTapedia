#ifndef TRANSFORM_CURRICULUM_LESSON_NATIVE_IO_H
#define TRANSFORM_CURRICULUM_LESSON_NATIVE_IO_H

#include "lesson_io.h"
#include "native/rule_components/rc_tcalc_binder.h"

static inline TbTerm import_term(TbStore *store, tr_ctx *ctx, tr_term term,
                                 const TbConstructor *constructors, size_t count) {
    switch (tr_term_kind(ctx, term)) {
    case TR_LAM:
        return tb_mk_lam(store, import_term(store, ctx, tr_term_arg(ctx, term, 0), constructors, count));
    case TR_BVAR: {
        uint64_t index = tr_bvar_index(ctx, term);
        assert(index <= TB_IMM_PAY);
        return TB_BVAR(index);
    }
    case TR_CODE: {
        int64_t value = tr_term_code(ctx, term);
        assert(value >= 0 && value <= TB_IMM_PAY);
        return TB_INT(value);
    }
    case TR_APP: {
        uint32_t arity = tr_term_arity(ctx, term);
        const char *name = tr_symbol_name(ctx, tr_term_symbol(ctx, term));
        if (!arity) return tb_sym_intern(store, name);
        for (size_t i = 0; i < count; ++i) {
            if (constructors[i].arity != arity || strcmp(constructors[i].name, name)) continue;
            TbTerm fields[UINT8_MAX];
            for (uint32_t j = 0; j < arity; ++j)
                fields[j] = import_term(store, ctx, tr_term_arg(ctx, term, j), constructors, count);
            return tb_intern(store, constructors[i].tag, (uint8_t)arity, 0, 0, fields);
        }
        break;
    }
    default: break;
    }
    abort();
}

static inline tr_term export_term(const TbStore *store, tr_ctx *ctx, TbTerm term,
                                  const TbConstructor *constructors, size_t count) {
    if (TB_IS_SYM(term)) return tr_const(ctx, store->syms.names[term & TB_IMM_PAY]);
    if (TB_IS_BVAR(term)) return tr_bvar(ctx, TB_BVAR_VAL(term));
    if (TB_IS_INT(term)) return tr_code(ctx, TB_INT_VAL(term));
    assert(TB_IS_NODE(term));
    const TbNode *node = &store->nodes[term];
    if (node->tag == TB_TAG_LAM)
        return tr_lam(ctx, export_term(store, ctx, tb_kid(store, term, 0), constructors, count));
    for (size_t i = 0; i < count; ++i) {
        if (constructors[i].tag != node->tag || constructors[i].arity != node->arity) continue;
        tr_term fields[UINT8_MAX];
        for (uint32_t j = 0; j < node->arity; ++j)
            fields[j] = export_term(store, ctx, tb_kid(store, term, j), constructors, count);
        return form(ctx, constructors[i].name, node->arity, fields);
    }
    abort();
}

#endif
