#include "tcalc_calls.h"
#include "lesson_native_io.h"
#include "program-evaluation-native.h"

extern tc_call_rule *lesson_program_reference(tr_ctx *, size_t *);
extern int lesson_program_reference_judgment(const char *);

static TbTerm add_words(void *data, TbTerm a, TbTerm b) {
    (void)data;
    if (!TB_IS_INT(a) || !TB_IS_INT(b)) return TB_NONE;
    uint64_t sum = (uint64_t)TB_INT_VAL(a) + TB_INT_VAL(b);
    return sum <= TB_IMM_PAY ? TB_INT(sum) : TB_NONE;
}

static TbTerm order_words(void *data, TbTerm a, TbTerm b) {
    if (!TB_IS_INT(a) || !TB_IS_INT(b)) return TB_NONE;
    return tb_sym_intern(data, TB_INT_VAL(a) <= TB_INT_VAL(b) ? "true" : "false");
}

static tr_verdict arithmetic_reference(const tr_state *state, tr_term input, tr_term *out,
                                       tr_term *receipt, size_t *work, const tr_firing_ext *authority,
                                       void *order) {
    (void)authority;
    tr_ctx *ctx = tr_state_ctx(state);
    if (!*work) return TR_BUDGET_EXHAUSTED;
    --*work;
    if (!is_form(ctx, input, "arguments", 2)) return TR_REFUSED;
    TbTerm operands[2];
    for (uint32_t i = 0; i < 2; ++i) {
        tr_term field = tr_term_arg(ctx, input, i);
        if (tr_term_kind(ctx, field) != TR_CODE) return TR_REFUSED;
        int64_t n = tr_term_code(ctx, field);
        if (n < 0 || n > TB_IMM_PAY) return TR_REFUSED;
        operands[i] = TB_INT(n);
    }
    tr_term result;
    if (order) {
        result = tr_const(ctx, TB_INT_VAL(operands[0]) <= TB_INT_VAL(operands[1]) ? "true" : "false");
    } else {
        TbTerm sum = add_words(NULL, operands[0], operands[1]);
        if (sum == TB_NONE) return TR_REFUSED;
        result = tr_code(ctx, TB_INT_VAL(sum));
    }
    *out = form(ctx, "arguments", 1, &result);
    const tr_term evidence[] = {tr_term_arg(ctx, input, 0), tr_term_arg(ctx, input, 1), result};
    *receipt = form(ctx, order ? "Nat.ble" : "Nat.add", 3, evidence);
    return TR_ADMITTED;
}

int main(int argc, char **argv) {
    assert(argc == 3);
    bool accept = strcmp(argv[2], "accepted") == 0;
    assert(accept || strcmp(argv[2], "refused") == 0);
    tr_ctx *ctx = tr_ctx_new();
    tr_state *state = tr_state_new(ctx);
    tr_term lesson = read_lesson(ctx, argv[1]);
    assert(lesson && tr_term_kind(ctx, lesson) == TR_APP);
    size_t count, tag_count;
    tc_call_rule *rules = lesson_program_reference(ctx, &count);
    const TbConstructor *tags = lesson_program_constructors(&tag_count);
    int show = lesson_program_reference_judgment("show");
    assert(show >= 0);
    bool order = true;
    const tc_call_provider operations[] = {
        {"Nat.add", arithmetic_reference, NULL}, {"Nat.ble", arithmetic_reference, &order}
    };
    lesson_program_Ctx compiled;
    lesson_program_init(&compiled, 64);
    compiled.rel_Nat_add = add_words;
    compiled.rel_Nat_ble = order_words;
    compiled.host_ud = &compiled.S;
    size_t goals = 0;

    for (uint32_t i = 0; i < tr_term_arity(ctx, lesson); ++i) {
        tr_term item = tr_term_arg(ctx, lesson, i);
        if (is_form(ctx, item, "program", 2)) {
            seed(state, item);
            TbTerm key = import_term(&compiled.S, ctx, tr_term_arg(ctx, item, 0), tags, tag_count);
            TbTerm command = import_term(&compiled.S, ctx, tr_term_arg(ctx, item, 1), tags, tag_count);
            assert(tb_map_get(&compiled.map_program, key) == TB_NONE);
            tb_map_put(&compiled.map_program, key, command);
            continue;
        }
        assert(is_form(ctx, item, "show", 3));
        ++goals;
        tr_term fields[3];
        TbTerm args[3];
        for (uint32_t j = 0; j < 3; ++j) {
            fields[j] = tr_term_arg(ctx, item, j);
            args[j] = import_term(&compiled.S, ctx, fields[j], tags, tag_count);
        }
        uint64_t revision = tr_state_revision(state);
        tc_call_report report = tc_run_admission_with(state, rules, count, (uint32_t)show,
            form(ctx, "arguments", 3, fields), 10000, NULL, operations, 2);
        assert(report.verdict == (accept ? TR_ADMITTED : TR_REFUSED));
        compiled.S.work_used = 0;
        compiled.S.work_limit = 10000;
        bool checked = lesson_program_act_show(&compiled, args[0], args[1], args[2]);
        assert(!compiled.S.exhausted && checked == accept);
        TbTerm stored = tb_map_get(&compiled.map_proved, args[0]);
        if (accept) {
            assert(report.nanswers == 1 && stored != TB_NONE);
            const tc_call_evidence *root = &report.evidence[report.answers[0] - 1];
            tr_term result = tr_term_arg(ctx, root->output, 0);
            assert(export_term(&compiled.S, ctx, stored, tags, tag_count) == tr_term_arg(ctx, result, 1));
            tc_print_sexpr(stdout, ctx, result);
            putchar('\n');
            fprintf(stderr, "%zu private requests and %zu checked evidence nodes\n",
                    report.nrequests, report.nevidence);
        } else {
            assert(!report.nanswers && tr_state_revision(state) == revision && stored == TB_NONE);
        }
        tc_call_report_free(&report);
    }
    assert(goals);
    lesson_program_free(&compiled);
    for (size_t i = 0; i < count; ++i) free((void *)rules[i].goals);
    free(rules);
    tr_state_free(state);
    tr_ctx_free(ctx);
}
