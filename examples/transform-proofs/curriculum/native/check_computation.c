#include "tcalc_calls.h"
#include "lesson_io.h"

extern tc_call_rule *lesson_computation_reference(tr_ctx *, size_t *);
extern int lesson_computation_reference_judgment(const char *);

/* The decimal token and its binary numeral denote the same natural. This
 * elaborates literals, and leaves each authored operation to Transform. */
static tr_term binary(tr_ctx *ctx, uint64_t n) {
    if (n == 0) return tr_const(ctx, "zero");
    const tr_term fields[] = {tr_const(ctx, n % 2 ? "true" : "false"), binary(ctx, n / 2)};
    return form(ctx, "bit", 2, fields);
}

static tr_term numerals(tr_ctx *ctx, tr_term atom) {
    if (tr_term_kind(ctx, atom) == TR_CODE) {
        int64_t n = tr_term_code(ctx, atom);
        assert(n >= 0);
        return binary(ctx, (uint64_t)n);
    }
    assert(tr_term_kind(ctx, atom) == TR_APP);
    uint32_t arity = tr_term_arity(ctx, atom);
    if (!arity) return atom;
    tr_term *fields = malloc(arity * sizeof *fields);
    if (!fields) abort();
    for (uint32_t i = 0; i < arity; ++i) fields[i] = numerals(ctx, tr_term_arg(ctx, atom, i));
    tr_term written = tr_app(ctx, tr_term_symbol(ctx, atom), fields);
    free(fields);
    return written;
}

static tc_call_report query(tr_state *state, const tc_call_rule *rules, size_t count,
                            const tr_term fields[3]) {
    int judgment = lesson_computation_reference_judgment("prove");
    assert(judgment >= 0);
    tr_ctx *ctx = tr_state_ctx(state);
    return tc_run_admission(state, rules, count, (uint32_t)judgment,
                            form(ctx, "arguments", 3, fields), 10000, NULL);
}

int main(int argc, char **argv) {
    assert(argc == 2);
    tr_ctx *ctx = tr_ctx_new();
    tr_term source = read_lesson(ctx, argv[1]);
    assert(source != TR_NONE && tr_term_kind(ctx, source) == TR_APP);
    size_t count;
    tc_call_rule *rules = lesson_computation_reference(ctx, &count);
    tr_state *state = tr_state_new(ctx);
    for (uint32_t i = 0; i < tr_term_arity(ctx, source); ++i) {
        tr_term item = tr_term_arg(ctx, source, i);
        if (is_form(ctx, item, "given", 2)) {
            seed(state, item);
            continue;
        }
        assert(is_form(ctx, item, "prove", 3));
        tr_term goal = numerals(ctx, tr_term_arg(ctx, item, 1));
        tr_term fields[] = {tr_term_arg(ctx, item, 0), goal, numerals(ctx, tr_term_arg(ctx, item, 2))};
        tc_call_report valid = query(state, rules, count, fields);
        assert(valid.verdict == TR_ADMITTED && valid.nanswers == 1);
        const tc_call_evidence *root = &valid.evidence[valid.answers[0] - 1];
        tr_term result = tr_term_arg(ctx, tr_term_arg(ctx, root->output, 0), 1);
        const tr_term observed[] = {fields[0], tr_term_arg(ctx, result, 0), tr_term_arg(ctx, result, 1)};
        tc_print_sexpr(stdout, ctx, form(ctx, "proved", 3, observed));
        putchar('\n');
        tc_print_sexpr(stdout, ctx, tr_term_arg(ctx, result, 2));
        putchar('\n');
        fprintf(stderr, "%zu private requests and %zu checked evidence nodes\n", valid.nrequests, valid.nevidence);
        tc_call_report_free(&valid);

        if (is_form(ctx, goal, "sigma", 3) || is_form(ctx, goal, "even", 1)) {
            const tr_term written[] = {tr_const(ctx, "written"), goal, observed[2]};
            tc_call_report explicit = query(state, rules, count, written);
            assert(explicit.verdict == TR_ADMITTED && explicit.nanswers == 1);
            tc_call_report_free(&explicit);
        }
        fields[0] = tr_const(ctx, "incorrect");
        tr_term five = binary(ctx, 5);
        if (is_form(ctx, goal, "even", 1)) {
            fields[1] = form(ctx, "even", 1, &five);
        } else if (is_form(ctx, goal, "sigma", 3)) {
            tr_term predicate = tr_term_arg(ctx, goal, 2);
            const tr_term wrong[] = {tr_term_arg(ctx, predicate, 0), five};
            const tr_term sigma[] = {tr_term_arg(ctx, goal, 0), tr_term_arg(ctx, goal, 1),
                form(ctx, "=", 2, wrong)};
            fields[1] = form(ctx, "sigma", 3, sigma);
        } else {
            assert(is_form(ctx, goal, "=", 2));
            tr_term rhs = is_form(ctx, fields[2], "cases", 1) ? tc_parse_sexpr(ctx, "(not b)") : five;
            const tr_term wrong[] = {tr_term_arg(ctx, goal, 0), rhs};
            fields[1] = form(ctx, "=", 2, wrong);
        }
        uint64_t revision = tr_state_revision(state);
        tc_call_report invalid = query(state, rules, count, fields);
        assert(invalid.verdict == TR_REFUSED && !invalid.nanswers && tr_state_revision(state) == revision);
        tc_call_report_free(&invalid);
    }
    for (size_t i = 0; i < count; ++i) free((void *)rules[i].goals);
    free(rules);
    tr_state_free(state);
    tr_ctx_free(ctx);
}
