#include "tcalc_calls.h"
#include "lesson_io.h"

extern tc_call_rule *lesson_propositions_reference(tr_ctx *, size_t *);
extern int lesson_propositions_reference_judgment(const char *);

static tc_call_report query(tr_state *state, const tc_call_rule *rules, size_t count,
                            const char *head, const tr_term *fields, uint32_t arity) {
    int judgment = lesson_propositions_reference_judgment(head);
    assert(judgment >= 0);
    tr_ctx *ctx = tr_state_ctx(state);
    return tc_run_admission(state, rules, count, (uint32_t)judgment,
                            form(ctx, "arguments", arity, fields), 10000, NULL);
}

static void verdict(tr_ctx *ctx, const tc_call_report *report) {
    assert(report->verdict == TR_ADMITTED && report->nanswers == 1);
    const tc_call_evidence *root = &report->evidence[report->answers[0] - 1];
    tr_term label = tr_term_arg(ctx, root->output, 0);
    assert(is_form(ctx, label, "proved", 2));
    tr_term pair = tr_term_arg(ctx, label, 1);
    const tr_term fields[] = {tr_term_arg(ctx, label, 0), tr_term_arg(ctx, pair, 0), tr_term_arg(ctx, pair, 1)};
    tc_print_sexpr(stdout, ctx, form(ctx, "proved", 3, fields));
    putchar('\n');
    uint32_t synth = (uint32_t)lesson_propositions_reference_judgment("synth");
    for (size_t i = 0; i < report->nevidence; ++i) {
        const tc_call_evidence *evidence = &report->evidence[i];
        if (evidence->judgment != synth) continue;
        const tr_term readback[] = {tr_term_arg(ctx, evidence->input, 0),
            tr_term_arg(ctx, evidence->input, 1), tr_term_arg(ctx, evidence->output, 0)};
        tc_print_sexpr(stdout, ctx, form(ctx, "synth", 3, readback));
        putchar('\n');
    }
}

static void declarations(tr_state *state, tr_term lesson, bool proposition_only) {
    tr_ctx *ctx = tr_state_ctx(state);
    for (uint32_t i = 0; i < tr_term_arity(ctx, lesson); ++i) {
        tr_term item = tr_term_arg(ctx, lesson, i);
        if (is_form(ctx, item, "prop", 1)) {
            const tr_term fields[] = {tr_term_arg(ctx, item, 0), tr_const(ctx, "declared")};
            seed(state, form(ctx, "prop", 2, fields));
        } else if (is_form(ctx, item, "input", 2)) {
            tr_term type = tr_term_arg(ctx, item, 1);
            if (proposition_only && is_form(ctx, type, "sumbool", 2)) {
                const tr_term args[] = {tr_term_arg(ctx, type, 0), tr_term_arg(ctx, type, 1)};
                const tr_term fields[] = {tr_term_arg(ctx, item, 0), form(ctx, "or", 2, args)};
                item = form(ctx, "input", 2, fields);
            }
            seed(state, item);
        }
    }
    seed(state, tc_parse_sexpr(ctx, "(prop Other declared)"));
    seed(state, tc_parse_sexpr(ctx, "(literal 0 Nat)"));
    seed(state, tc_parse_sexpr(ctx, "(literal 1 Nat)"));
    seed(state, tc_parse_sexpr(ctx, "(allows sumbool eliminate-to-data)"));
}

int main(int argc, char **argv) {
    assert(argc == 2);
    tr_ctx *ctx = tr_ctx_new();
    tr_term lesson = read_lesson(ctx, argv[1]);
    assert(lesson && tr_term_kind(ctx, lesson) == TR_APP);
    size_t count;
    tc_call_rule *rules = lesson_propositions_reference(ctx, &count);
    tr_state *accepted = tr_state_new(ctx), *refused = tr_state_new(ctx);
    declarations(accepted, lesson, false);
    declarations(refused, lesson, true);
    const tr_term scope[] = {tr_const(ctx, "scope"),
        tc_parse_sexpr(ctx, "(implies P (implies Other P))"), tc_parse_sexpr(ctx, "(intro h (intro h h))")};
    tc_call_report shadowed = query(refused, rules, count, "claim", scope, 3);
    assert(shadowed.verdict == TR_REFUSED && !shadowed.nanswers);
    tc_call_report_free(&shadowed);
    for (uint32_t i = 0; i < tr_term_arity(ctx, lesson); ++i) {
        tr_term item = tr_term_arg(ctx, lesson, i);
        if (is_form(ctx, item, "claim", 3)) {
            tr_term fields[] = {tr_term_arg(ctx, item, 0), tr_term_arg(ctx, item, 1), tr_term_arg(ctx, item, 2)};
            tc_call_report report = query(accepted, rules, count, "claim", fields, 3);
            verdict(ctx, &report);
            tc_call_report_free(&report);
            assert(is_form(ctx, fields[1], "implies", 2));
            const tr_term wrong[] = {tr_term_arg(ctx, fields[1], 0), tr_const(ctx, "Other")};
            fields[1] = form(ctx, "implies", 2, wrong);
            report = query(refused, rules, count, "claim", fields, 3);
            assert(report.verdict == TR_REFUSED && !report.nanswers);
            tc_call_report_free(&report);
        } else if (is_form(ctx, item, "pick", 5)) {
            tr_term fields[5];
            for (unsigned j = 0; j < 5; j++) fields[j] = tr_term_arg(ctx, item, j);
            tc_call_report report = query(accepted, rules, count, "pick", fields, 5);
            verdict(ctx, &report);
            tc_call_report_free(&report);
            report = query(refused, rules, count, "pick", fields, 5);
            assert(report.verdict == TR_REFUSED && !report.nanswers);
            tc_call_report_free(&report);
        } else assert(is_form(ctx, item, "prop", 1) || is_form(ctx, item, "input", 2));
    }
    for (size_t i = 0; i < count; ++i) free((void *)rules[i].goals);
    free(rules);
    tr_state_free(refused);
    tr_state_free(accepted);
    tr_ctx_free(ctx);
}
