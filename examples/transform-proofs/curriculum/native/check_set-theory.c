#include "tcalc_calls.h"
#include "lesson_native_io.h"
#include "set-theory-native.h"

extern tc_call_rule *lesson_sets_reference(tr_ctx *, size_t *);
extern int lesson_sets_reference_judgment(const char *);

int main(int argc, char **argv) {
    assert(argc >= 3);
    bool accept = strcmp(argv[2], "accepted") == 0;
    assert(accept || strcmp(argv[2], "refused") == 0);

    tr_ctx *ctx = tr_ctx_new();
    tr_state *state = tr_state_new(ctx);
    tr_term lesson = read_lesson(ctx, argv[1]);
    assert(lesson && tr_term_kind(ctx, lesson) == TR_APP);
    lesson_sets_Ctx compiled;
    lesson_sets_init(&compiled, 64);
    size_t count, tag_count;
    tc_call_rule *rules = lesson_sets_reference(ctx, &count);
    const TbConstructor *tags = lesson_sets_constructors(&tag_count);
    int show = lesson_sets_reference_judgment("show");
    assert(show >= 0);

    tr_term yes = tr_const(ctx, "yes");
    for (int i = 3; i < argc; ++i) {
        tr_term key = tr_const(ctx, argv[i]);
        seed(state, form(ctx, "licensed", 2, (tr_term[]){key, yes}));
        tb_map_put(&compiled.map_licensed, tb_sym_intern(&compiled.S, argv[i]),
                   tb_sym_intern(&compiled.S, "yes"));
    }

    tr_term claim = TR_NONE;
    for (uint32_t i = 0; i < tr_term_arity(ctx, lesson); ++i) {
        tr_term atom = tr_term_arg(ctx, lesson, i);
        TbMap *space;
        if (is_form(ctx, atom, "given", 2)) space = &compiled.map_given;
        else if (is_form(ctx, atom, "hyp", 2)) {
            atom = form(ctx, "hypothesis", 2,
                        (tr_term[]){tr_term_arg(ctx, atom, 0), tr_term_arg(ctx, atom, 1)});
            space = &compiled.map_hypothesis;
        } else {
            assert(claim == TR_NONE && is_form(ctx, atom, "show", 3));
            claim = atom;
            continue;
        }
        tr_term key = tr_term_arg(ctx, atom, 0), value = tr_term_arg(ctx, atom, 1);
        TbTerm native_key = import_term(&compiled.S, ctx, key, tags, tag_count);
        TbTerm native_value = import_term(&compiled.S, ctx, value, tags, tag_count);
        assert(tb_map_get(space, native_key) == TB_NONE);
        seed(state, atom);
        tb_map_put(space, native_key, native_value);
    }
    assert(claim != TR_NONE);

    tr_term fields[3];
    TbTerm args[3];
    for (uint32_t i = 0; i < 3; ++i) {
        fields[i] = tr_term_arg(ctx, claim, i);
        args[i] = import_term(&compiled.S, ctx, fields[i], tags, tag_count);
    }
    uint64_t revision = tr_state_revision(state);
    tc_call_report report = tc_run_admission(state, rules, count, (uint32_t)show,
        form(ctx, "arguments", 3, fields), 30000, NULL);
    assert(report.verdict == (accept ? TR_ADMITTED : TR_REFUSED));
    compiled.S.work_limit = 30000;
    assert(lesson_sets_act_show(&compiled, args[0], args[1], args[2]) == accept);
    assert(!compiled.S.exhausted);
    TbTerm stored = tb_map_get(&compiled.map_proved, args[0]);
    if (accept) {
        assert(report.nanswers == 1 && stored != TB_NONE);
        const tc_call_evidence *root = &report.evidence[report.answers[0] - 1];
        tr_term result = tr_term_arg(ctx, root->output, 0);
        assert(export_term(&compiled.S, ctx, stored, tags, tag_count) == tr_term_arg(ctx, result, 1));
        if (is_form(ctx, fields[2], "ext", 2) &&
            tr_term_arg(ctx, fields[2], 0) == tr_term_arg(ctx, fields[2], 1)) {
            assert(root->nparents == 1 && root->parents[0]);
            const tc_call_evidence *ext = &report.evidence[root->parents[0] - 1];
            assert(ext->nparents == 2 && ext->parents[0] == ext->parents[1]);
        }
        tc_print_sexpr(stdout, ctx, result);
        putchar('\n');
    } else {
        assert(!report.nanswers && tr_state_revision(state) == revision && stored == TB_NONE);
    }
    tc_call_report_free(&report);
    lesson_sets_free(&compiled);
    for (size_t i = 0; i < count; ++i) free((void *)rules[i].goals);
    free(rules);
    tr_state_free(state);
    tr_ctx_free(ctx);
}
