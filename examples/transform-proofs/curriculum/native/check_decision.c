#include "tcalc_calls.h"
#include "lesson_native_io.h"
#include "decision-native.h"

extern tc_call_rule *lesson_decision_reference(tr_ctx *, size_t *);
extern int lesson_decision_reference_judgment(const char *);

int main(int argc, char **argv) {
    assert(argc == 3 || argc == 4);
    bool accept = strcmp(argv[2], "accepted") == 0;
    assert(accept || strcmp(argv[2], "refused") == 0);

    tr_ctx *ctx = tr_ctx_new();
    tr_state *state = tr_state_new(ctx);
    tr_term lesson = read_lesson(ctx, argv[1]);
    assert(lesson && tr_term_arity(ctx, lesson));
    size_t count, tag_count;
    tc_call_rule *rules = lesson_decision_reference(ctx, &count);
    const TbConstructor *tags = lesson_decision_constructors(&tag_count);
    int show = lesson_decision_reference_judgment("show");
    assert(show >= 0);
    lesson_decision_Ctx compiled;
    lesson_decision_init(&compiled, 64);
    if (argc == 4) {
        assert(!strcmp(argv[3], "excluded-middle"));
        tr_term key = tr_const(ctx, argv[3]), yes = tr_const(ctx, "yes");
        seed(state, form(ctx, "licensed", 2, (tr_term[]){key, yes}));
        tb_map_put(&compiled.map_licensed, tb_sym_intern(&compiled.S, argv[3]),
                   tb_sym_intern(&compiled.S, "yes"));
    }
    size_t claims = 0;

    for (uint32_t i = 0; i < tr_term_arity(ctx, lesson); ++i) {
        tr_term item = tr_term_arg(ctx, lesson, i);
        if (is_form(ctx, item, "prop", 1)) {
            tr_term symbol = tr_term_arg(ctx, item, 0);
            assert(tr_term_kind(ctx, symbol) == TR_APP && !tr_term_arity(ctx, symbol));
            const char *name = tr_symbol_name(ctx, tr_term_symbol(ctx, symbol));
            assert(strcmp(name, "bottom"));
            tr_term fields[] = {symbol, tr_const(ctx, "declared")};
            seed(state, form(ctx, "prop", 2, fields));
            tb_map_put(&compiled.map_prop, tb_sym_intern(&compiled.S, name),
                       tb_sym_intern(&compiled.S, "declared"));
            continue;
        }
        assert(is_form(ctx, item, "show", 3));
        ++claims;
        tr_term fields[3];
        TbTerm args[3];
        for (uint32_t j = 0; j < 3; ++j) {
            fields[j] = tr_term_arg(ctx, item, j);
            args[j] = import_term(&compiled.S, ctx, fields[j], tags, tag_count);
        }
        uint64_t revision = tr_state_revision(state);
        tc_call_report report = tc_run_admission(state, rules, count, (uint32_t)show,
            form(ctx, "arguments", 3, fields), 30000, NULL);
        assert(report.verdict == (accept ? TR_ADMITTED : TR_REFUSED));
        compiled.S.work_used = 0;
        compiled.S.work_limit = 30000;
        assert(lesson_decision_act_show(&compiled, args[0], args[1], args[2]) == accept);
        assert(!compiled.S.exhausted);
        TbTerm stored = tb_map_get(&compiled.map_proved, args[0]);
        if (accept) {
            assert(report.nanswers == 1 && stored != TB_NONE);
            const tc_call_evidence *root = &report.evidence[report.answers[0] - 1];
            tr_term result = tr_term_arg(ctx, root->output, 0);
            assert(export_term(&compiled.S, ctx, stored, tags, tag_count) == tr_term_arg(ctx, result, 1));
            tc_print_sexpr(stdout, ctx, result);
            putchar('\n');
        } else {
            assert(!report.nanswers && tr_state_revision(state) == revision && stored == TB_NONE);
        }
        tc_call_report_free(&report);
    }

    assert(claims);
    lesson_decision_free(&compiled);
    for (size_t i = 0; i < count; ++i) free((void *)rules[i].goals);
    free(rules);
    tr_state_free(state);
    tr_ctx_free(ctx);
}
