#include "tcalc_calls.h"
#include "lesson_io.h"

extern tc_call_rule *lesson_induction_reference(tr_ctx *, size_t *);
extern int lesson_induction_reference_judgment(const char *);

static tc_call_report query(tr_state *state, const tc_call_rule *rules, size_t count,
                            const tr_term fields[3]) {
    int judgment = lesson_induction_reference_judgment("prove");
    assert(judgment >= 0);
    tr_ctx *ctx = tr_state_ctx(state);
    return tc_run_admission(state, rules, count, (uint32_t)judgment,
                            form(ctx, "arguments", 3, fields), 10000, NULL);
}

static void post_signature(tr_state *state, tr_term source, bool changed) {
    tr_ctx *ctx = tr_state_ctx(state);
    for (uint32_t i = 0; i < tr_term_arity(ctx, source); ++i) {
        tr_term item = tr_term_arg(ctx, source, i);
        if (is_form(ctx, item, "inference", 4)) {
            tr_term name = tr_term_arg(ctx, item, 0);
            tr_term schema[] = {tr_term_arg(ctx, item, 1), tr_term_arg(ctx, item, 2), tr_term_arg(ctx, item, 3)};
            if (changed && is_form(ctx, name, "orI2", 0)) schema[2] = tr_const(ctx, "P");
            tr_term declared[] = {name, form(ctx, "schema", 3, schema)};
            seed(state, form(ctx, "inference", 2, declared));
        } else if (is_form(ctx, item, "prop", 1)) {
            tr_term p = tr_term_arg(ctx, item, 0);
            assert(tr_term_kind(ctx, p) == TR_APP && tr_term_arity(ctx, p) == 0);
            assert(!is_form(ctx, p, "bottom", 0));
            const tr_term declared[] = {p, tr_const(ctx, "declared")};
            seed(state, form(ctx, "prop", 2, declared));
        } else {
            assert(is_form(ctx, item, "signature", 2));
            seed(state, item);
        }
    }
}

int main(int argc, char **argv) {
    assert(argc == 3);
    tr_ctx *ctx = tr_ctx_new();
    tr_term source = read_lesson(ctx, argv[1]), declaration = read_lesson(ctx, argv[2]);
    assert(source != TR_NONE && is_form(ctx, declaration, "lesson", 1));
    tr_term proof = tr_term_arg(ctx, declaration, 0);
    assert(is_form(ctx, proof, "prove", 3));
    tr_term fields[] = {tr_term_arg(ctx, proof, 0), tr_term_arg(ctx, proof, 1), tr_term_arg(ctx, proof, 2)};
    size_t count;
    tc_call_rule *rules = lesson_induction_reference(ctx, &count);
    tr_state *accepted = tr_state_new(ctx);
    post_signature(accepted, source, false);
    tc_call_report result = query(accepted, rules, count, fields);
    assert(result.verdict == TR_ADMITTED && result.nanswers == 1);
    const tc_call_evidence *root = &result.evidence[result.answers[0] - 1];
    tr_term published = tr_term_arg(ctx, root->output, 0);
    assert(is_form(ctx, published, "proved", 2));
    tr_term certificate = tr_term_arg(ctx, tr_term_arg(ctx, published, 1), 1);
    assert(is_form(ctx, certificate, "induct", 2));

    tr_state *refused = tr_state_new(ctx);
    post_signature(refused, source, true);
    uint64_t revision = tr_state_revision(refused);
    tc_call_report bad = query(refused, rules, count, fields);
    assert(bad.verdict == TR_REFUSED && !bad.nanswers && tr_state_revision(refused) == revision);
    tc_call_report_free(&bad);
    tr_state_free(refused);

    fields[0] = tr_const(ctx, "written");
    fields[2] = certificate;
    tc_call_report written = query(accepted, rules, count, fields);
    assert(written.verdict == TR_ADMITTED && written.nanswers == 1);
    tc_call_report_free(&written);
    fields[0] = tr_const(ctx, "omitted");
    fields[2] = tc_parse_sexpr(ctx, "(induct derivation end)");
    revision = tr_state_revision(accepted);
    tc_call_report omitted = query(accepted, rules, count, fields);
    assert(omitted.verdict == TR_REFUSED && !omitted.nanswers && tr_state_revision(accepted) == revision);
    tc_call_report_free(&omitted);
    tc_print_sexpr(stdout, ctx, certificate);
    putchar('\n');
    fprintf(stderr, "%zu private requests and %zu checked evidence nodes\n", result.nrequests, result.nevidence);
    tc_call_report_free(&result);
    for (size_t i = 0; i < count; ++i) free((void *)rules[i].goals);
    free(rules);
    tr_state_free(accepted);
    tr_ctx_free(ctx);
}
