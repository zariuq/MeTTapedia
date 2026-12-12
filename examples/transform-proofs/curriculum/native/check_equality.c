#include "tcalc_calls.h"
#include "lesson_io.h"

extern tc_call_rule *lesson_equality_reference(tr_ctx *, size_t *);
extern int lesson_equality_reference_judgment(const char *);

static void check(tr_state *state, const tc_call_rule *rules, size_t count,
                  const tr_term fields[3], tr_verdict expected) {
    tr_ctx *ctx = tr_state_ctx(state);
    tr_term input = form(ctx, "arguments", 3, fields);
    int judgment = lesson_equality_reference_judgment("prove");
    assert(judgment >= 0);
    tc_call_report answer = tc_run_admission(state, rules, count, (uint32_t)judgment, input, 100, NULL);
    assert(answer.verdict == expected);
    if (expected == TR_ADMITTED) {
        tr_term method = fields[2];
        if (is_form(ctx, method, "trans", 2) &&
            tr_term_arg(ctx, method, 0) == tr_term_arg(ctx, method, 1)) {
            bool shared = false;
            for (size_t i = 0; i < answer.nevidence; ++i) {
                const tc_call_evidence *evidence = &answer.evidence[i];
                if (evidence->nparents == 2 && evidence->parents[0] == evidence->parents[1]) shared = true;
            }
            assert(shared);
        }
        const tc_call_evidence *proof = &answer.evidence[answer.answers[0] - 1];
        tc_print_sexpr(stdout, ctx, tr_term_arg(ctx, proof->output, 0));
        putchar('\n');
    }
    tc_call_report_free(&answer);
}

int main(int argc, char **argv) {
    assert(argc == 2);
    tr_ctx *ctx = tr_ctx_new();
    tr_term lesson = read_lesson(ctx, argv[1]);
    assert(lesson && tr_term_kind(ctx, lesson) == TR_APP);
    tr_state *state = tr_state_new(ctx);
    size_t count;
    tc_call_rule *rules = lesson_equality_reference(ctx, &count);
    tr_term law = tc_parse_sexpr(ctx, "(law symmetry allowed)");
    tr_term wrong[] = {tr_const(ctx, "incorrect"), tc_parse_sexpr(ctx, "(= x y)"), tr_const(ctx, "refl")};
    tr_term reversed[] = {tr_const(ctx, "reversed"), tc_parse_sexpr(ctx, "(= x z)"),
        tc_parse_sexpr(ctx, "(trans yz xy)")};
    unsigned queries = 0;
    for (uint32_t i = 0; i < tr_term_arity(ctx, lesson); ++i) {
        tr_term item = tr_term_arg(ctx, lesson, i);
        assert(tr_term_kind(ctx, item) == TR_APP);
        const char *name = tr_symbol_name(ctx, tr_term_symbol(ctx, item));
        if (!strcmp(name, "given") || !strcmp(name, "premise")) {
            assert(tr_term_arity(ctx, item) == 2);
            seed(state, item);
        } else {
            assert(!strcmp(name, "prove") && tr_term_arity(ctx, item) == 3);
            tr_term fields[3];
            for (unsigned j = 0; j < 3; ++j) fields[j] = tr_term_arg(ctx, item, j);
            tr_term method = fields[2];
            if (is_form(ctx, method, "symm", 1)) {
                check(state, rules, count, fields, TR_REFUSED);
                seed(state, law);
            }
            check(state, rules, count, fields, TR_ADMITTED);
            if (is_form(ctx, fields[2], "trans", 2)) {
                const tr_term citations[] = {tr_term_arg(ctx, fields[2], 0), tr_const(ctx, "missing")};
                const tr_term bad[] = {tr_const(ctx, "missing-proof"), fields[1], form(ctx, "trans", 2, citations)};
                check(state, rules, count, bad, TR_REFUSED);
            }
            ++queries;
        }
    }
    assert(queries == 3);
    check(state, rules, count, wrong, TR_REFUSED);
    check(state, rules, count, reversed, TR_REFUSED);
    for (size_t i = 0; i < count; ++i) free((void *)rules[i].goals);
    free(rules);
    tr_state_free(state);
    tr_ctx_free(ctx);
    fprintf(stderr, "%u authored proofs accepted and refusal controls passed.\n", queries);
}
