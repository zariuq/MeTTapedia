/* Replay the source-generated root cases on both paper-rule backends. */
#include "scoped-roots.h"
#include "tcalc_calls.h"
#include "tcalc_engine.h"

#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern tc_call_rule *pc_reference(tr_ctx *, size_t *);
extern int pc_reference_judgment(const char *);

static TbTerm native_term(TbStore *store, tr_ctx *reference, tr_term term) {
    switch (tr_term_kind(reference, term)) {
    case TR_BVAR:
        return TB_BVAR(tr_bvar_index(reference, term));
    case TR_LAM:
        return tb_mk_lam(store, native_term(store, reference, tr_term_arg(reference, term, 0)));
    case TR_APP: {
        uint32_t arity = tr_term_arity(reference, term);
        const char *name = tr_symbol_name(reference, tr_term_symbol(reference, term));
        assert(arity <= UINT8_MAX);
        size_t count;
        const TbConstructor *constructors = pc_constructors(&count);
        for (size_t i = 0; i < count; ++i) {
            if (constructors[i].arity != arity || strcmp(constructors[i].name, name)) continue;
            TbTerm children[UINT8_MAX];
            for (uint32_t j = 0; j < arity; ++j)
                children[j] = native_term(store, reference, tr_term_arg(reference, term, j));
            return tb_intern(store, constructors[i].tag, (uint8_t)arity, 0, 0, children);
        }
        /* A declared constructor can occur inside a captured value without
         * appearing in any root rule. RuleC keeps it as an ordinary application. */
        TbTerm head = tb_sym_intern(store, name);
        if (!arity) return head;
        assert(TB_SYM_VAL(head) <= UINT16_MAX);
        TbTerm children[UINT8_MAX];
        for (uint32_t j = 0; j < arity; ++j)
            children[j] = native_term(store, reference, tr_term_arg(reference, term, j));
        return tb_mk_ap_dyn(store, head, children, (uint8_t)arity);
    }
    default:
        abort();
    }
}

static void check_case(pc_Ctx *native, tr_ctx *reference, tr_state *state,
                       const tc_call_rule *rules, size_t count, uint32_t judgment, char *line) {
    const char *label = strsep(&line, "\t");
    const char *source = strsep(&line, "\t");
    const char *target = strsep(&line, "\t");
    const char *evidence = strsep(&line, "\n");
    assert(label && source && target && evidence && (!line || !*line));
    tr_term input = tc_parse_sexpr(reference, source);
    assert(input != TR_NONE);
    tr_term query = tr_app(reference, tr_symbol(reference, "arguments", 1), &input);
    tc_call_report ref = tc_run_calls(state, rules, count, judgment, query, 256);
    TbList answers = pc_fn_ask_guest_step(native, native_term(&native->S, reference, input));
    assert(!native->S.exhausted);
    if (!strcmp(target, "-")) {
        assert(ref.verdict == TR_REFUSED && !ref.nanswers && !answers.len);
        puts(label);
    } else {
        const tr_term wanted[] = {tc_parse_sexpr(reference, target), tc_parse_sexpr(reference, evidence)};
        assert(wanted[0] != TR_NONE && wanted[1] != TR_NONE);
        assert(ref.verdict == TR_ADMITTED && ref.nanswers == 1 && answers.len == 1);
        assert(ref.evidence[ref.answers[0] - 1].output ==
               tr_app(reference, tr_symbol(reference, "arguments", 2), wanted));
        TbTerm answer = answers.items[0];
        assert(tb_has_results(&native->S, answer, 2));
        for (uint8_t field = 0; field < 2; ++field)
            assert(tb_result_field(&native->S, answer, 2, field) ==
                   native_term(&native->S, reference, wanted[field]));
        tc_call_report cut = tc_run_calls(state, rules, count, judgment, query, 0);
        assert(cut.verdict == TR_BUDGET_EXHAUSTED && !cut.nanswers);
        tc_call_report_free(&cut);
        puts(label);
    }
    tb_list_free(&answers);
    tc_call_report_free(&ref);
}

int main(int argc, char **argv) {
    assert(argc == 2);
    FILE *cases = fopen(argv[1], "r");
    assert(cases);
    pc_Ctx native;
    pc_init(&native, 64);
    tr_ctx *reference = tr_ctx_new();
    tr_state *state = tr_state_new(reference);
    size_t count, tested = 0;
    tc_call_rule *rules = pc_reference(reference, &count);
    int step = pc_reference_judgment("guest-step");
    assert(step >= 0 && count > 0);
    char *line = NULL;
    size_t capacity = 0;
    while (getline(&line, &capacity, cases) >= 0) {
        check_case(&native, reference, state, rules, count, (uint32_t)step, line);
        ++tested;
    }
    assert(!ferror(cases) && tested > 0);
    free(line);
    for (size_t i = 0; i < count; ++i) free((void *)rules[i].goals);
    free(rules);
    tr_state_free(state);
    tr_ctx_free(reference);
    pc_free(&native);
    fclose(cases);
}
