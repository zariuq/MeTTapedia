#include "tcalc_calls.h"
#include "lesson_native_io.h"
#include "typed-transformations-native.h"

extern tc_call_rule *lesson_typed_reference(tr_ctx *, size_t *);
extern void lesson_typed_reference_free(tc_call_rule *, size_t);
extern int lesson_typed_reference_judgment(const char *);

int main(int argc, char **argv) {
    assert(argc == 3);
    bool accept = strcmp(argv[2], "accepted") == 0;
    assert(accept || strcmp(argv[2], "refused") == 0);

    tr_ctx *ctx = tr_ctx_new();
    tr_state *state = tr_state_new(ctx);
    tr_term lesson = read_lesson(ctx, argv[1]);
    assert(lesson && tr_term_arity(ctx, lesson));
    size_t count, tag_count;
    tc_call_rule *rules = lesson_typed_reference(ctx, &count);
    const TbConstructor *tags = lesson_typed_constructors(&tag_count);
    int show = lesson_typed_reference_judgment("show");
    assert(show >= 0);
    lesson_typed_Ctx compiled;
    lesson_typed_init(&compiled, 64);

    for (uint32_t i = 0; i < tr_term_arity(ctx, lesson); ++i) {
        tr_term item = tr_term_arg(ctx, lesson, i);
        assert(is_form(ctx, item, "show", 3));
        tr_term fields[3];
        TbTerm args[3];
        for (uint32_t j = 0; j < 3; ++j) {
            fields[j] = tr_term_arg(ctx, item, j);
            args[j] = import_term(&compiled.S, ctx, fields[j], tags, tag_count);
        }
        uint64_t revision = tr_state_revision(state);
        tc_call_report report = tc_run_admission(state, rules, count, (uint32_t)show,
            form(ctx, "arguments", 3, fields), 20000, NULL);
        if (report.verdict != (accept ? TR_ADMITTED : TR_REFUSED)) {
            fprintf(stderr, "Reference verdict %d for ", report.verdict);
            tc_print_sexpr(stderr, ctx, item);
            fputc('\n', stderr);
        }
        assert(report.verdict == (accept ? TR_ADMITTED : TR_REFUSED));
        compiled.S.work_used = 0;
        compiled.S.work_limit = 20000;
        assert(lesson_typed_act_show(&compiled, args[0], args[1], args[2]) == accept);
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

    lesson_typed_free(&compiled);
    lesson_typed_reference_free(rules, count);
    tr_state_free(state);
    tr_ctx_free(ctx);
}
