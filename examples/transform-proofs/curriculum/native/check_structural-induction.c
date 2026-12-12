#include "tcalc_calls.h"
#include "lesson_native_io.h"
#include "structural-induction-native.h"

extern tc_call_rule *lesson_structural_reference(tr_ctx *, size_t *);
extern int lesson_structural_reference_judgment(const char *);
extern void lesson_structural_reference_free(tc_call_rule *, size_t);

static tr_term bind_motive(tr_ctx *ctx, tr_term name, tr_term goal) {
    assert(tr_term_kind(ctx, name) == TR_APP && !tr_term_arity(ctx, name));
    char *text = NULL;
    size_t size = 0;
    FILE *source = open_memstream(&text, &size);
    if (!source) abort();
    fprintf(source, "(%s. ", tr_symbol_name(ctx, tr_term_symbol(ctx, name)));
    tc_print_sexpr(source, ctx, goal);
    fputc(')', source);
    if (fclose(source) != 0) abort();
    tr_term motive = tc_parse_sexpr(ctx, text);
    free(text);
    assert(motive && tr_term_kind(ctx, motive) == TR_LAM);
    assert(tr_subst_bvar(ctx, tr_term_arg(ctx, motive, 0), 0, name) == goal);
    return motive;
}

static void check_proof(tr_ctx *ctx, tr_state *state, lesson_structural_Ctx *compiled,
                        tr_term lesson, tr_term claim, const tc_call_rule *rules, size_t count,
                        bool accept) {
    tr_term method = tr_term_arg(ctx, claim, 2);
    tr_term fields[] = {tr_term_arg(ctx, claim, 0), tr_term_arg(ctx, claim, 1), TR_NONE};
    bool induct = is_form(ctx, method, "induct", 1) || is_form(ctx, method, "cases", 1);
    bool compute = is_form(ctx, method, "refl", 0);
    if (induct) {
        tr_term name = tr_term_arg(ctx, method, 0), sort = TR_NONE;
        for (uint32_t i = 0; i < tr_term_arity(ctx, lesson); ++i) {
            tr_term item = tr_term_arg(ctx, lesson, i);
            if (!is_form(ctx, item, "given", 2) || tr_term_arg(ctx, item, 0) != name) continue;
            assert(sort == TR_NONE);
            sort = tr_term_arg(ctx, item, 1);
        }
        assert(sort != TR_NONE);
        fields[2] = bind_motive(ctx, name, fields[1]);
        fields[1] = sort;
    } else if (!compute) {
        assert(is_form(ctx, method, "rewrite", 1));
        fields[2] = tr_term_arg(ctx, method, 0);
    }
    const char *entry = induct ? "prove" : compute ? "compute" : "rewrite";
    int command = lesson_structural_reference_judgment(entry);
    assert(command >= 0);
    uint64_t revision = tr_state_revision(state);
    tc_call_report report = tc_run_admission(state, rules, count, (uint32_t)command,
        form(ctx, "arguments", compute ? 2 : 3, fields), 20000, NULL);
    if (report.verdict != (accept ? TR_ADMITTED : TR_REFUSED))
        fprintf(stderr, "proof verdict %d with %zu requests and %zu answers\n",
                report.verdict, report.nrequests, report.nanswers);
    assert(report.verdict == (accept ? TR_ADMITTED : TR_REFUSED));
    size_t tag_count;
    const TbConstructor *tags = lesson_structural_constructors(&tag_count);
    TbTerm id = import_term(&compiled->S, ctx, fields[0], tags, tag_count);
    TbTerm arg = import_term(&compiled->S, ctx, fields[1], tags, tag_count);
    TbTerm last = compute ? TB_NONE : import_term(&compiled->S, ctx, fields[2], tags, tag_count);
    compiled->S.work_limit = 20000;
    bool checked;
    if (induct) checked = lesson_structural_act_prove(compiled, id, arg, last);
    else if (compute) checked = lesson_structural_act_compute(compiled, id, arg);
    else checked = lesson_structural_act_rewrite(compiled, id, arg, last);
    assert(!compiled->S.exhausted && checked == accept);
    TbTerm native_result = tb_map_get(&compiled->map_proved, id);
    if (accept) {
        assert(report.nanswers == 1);
        const tc_call_evidence *root = &report.evidence[report.answers[0] - 1];
        tr_term publication = tr_term_arg(ctx, root->output, 0);
        assert(native_result != TB_NONE);
        assert(export_term(&compiled->S, ctx, native_result, tags, tag_count) == tr_term_arg(ctx, publication, 1));
        tc_print_sexpr(stdout, ctx, publication);
        putchar('\n');
        fprintf(stderr, "%zu private requests and %zu checked evidence nodes\n",
                report.nrequests, report.nevidence);
    } else assert(tr_state_revision(state) == revision && report.nanswers == 0 && native_result == TB_NONE);
    tc_call_report_free(&report);
}

int main(int argc, char **argv) {
    assert(argc == 3);
    bool accept = strcmp(argv[2], "accepted") == 0;
    assert(accept || strcmp(argv[2], "refused") == 0);
    tr_ctx *ctx = tr_ctx_new();
    tc_notations notations = {0};
    const char *why;
    assert(tc_declare_notation(ctx, &notations, "(notation (s $x) (succ $x))", &why));
    tr_term lesson = read_lesson_with(ctx, &notations, argv[1]);
    tc_notations_free(&notations);
    assert(lesson && tr_term_kind(ctx, lesson) == TR_APP);

    tr_state *state = tr_state_new(ctx);
    lesson_structural_Ctx compiled;
    lesson_structural_init(&compiled, 64);
    size_t count;
    tc_call_rule *rules = lesson_structural_reference(ctx, &count);
    size_t tag_count;
    const TbConstructor *tags = lesson_structural_constructors(&tag_count);
    size_t claims = 0;
    for (uint32_t i = 0; i < tr_term_arity(ctx, lesson); ++i) {
        tr_term item = tr_term_arg(ctx, lesson, i);
        TbMap *space;
        if (is_form(ctx, item, "given", 2)) space = &compiled.map_given;
        else if (is_form(ctx, item, "premise", 2)) space = &compiled.map_premise;
        else {
            assert(is_form(ctx, item, "prove", 3));
            ++claims;
            continue;
        }
        seed(state, item);
        TbTerm key = import_term(&compiled.S, ctx, tr_term_arg(ctx, item, 0), tags, tag_count);
        TbTerm value = import_term(&compiled.S, ctx, tr_term_arg(ctx, item, 1), tags, tag_count);
        tb_map_put(space, key, value);
    }
    assert(claims > 0);
    for (uint32_t i = 0; i < tr_term_arity(ctx, lesson); ++i) {
        tr_term item = tr_term_arg(ctx, lesson, i);
        if (!is_form(ctx, item, "prove", 3)) continue;
        --claims;
        compiled.S.work_used = 0;
        check_proof(ctx, state, &compiled, lesson, item, rules, count, claims != 0 || accept);
    }
    lesson_structural_free(&compiled);
    lesson_structural_reference_free(rules, count);
    tr_state_free(state);
    tr_ctx_free(ctx);
}
