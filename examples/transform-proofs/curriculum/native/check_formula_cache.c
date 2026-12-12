/* Calibration at the read-only, scope-free formula judgment of the authored
 * propositional evaluator. The reference engine produces the certificates.
 * The selector below only decides whether a previously completed certificate
 * is eligible for reuse on this exact cut and recursive judgment closure. */
#include "tcalc_calls.h"
#include "tcalc_engine.h"

#include <assert.h>
#include <stdio.h>
#include <stdlib.h>

#define TABLE(prefix) \
    extern tc_call_rule *prefix##_reference(tr_ctx *, size_t *); \
    extern int prefix##_reference_judgment(const char *)
TABLE(memo_base);
TABLE(memo_irrelevant);
TABLE(memo_matching);

typedef struct { tc_call_rule *rules; size_t count; uint32_t formula; } table;

static bool supported(const tc_call_rule *r, uint32_t formula) {
    if (r->admission || r->fresh || r->ntakes || r->nmap_makes) return false;
    for (size_t i = 0; i < r->ngoals; ++i) {
        const tc_call_goal *g = r->goals + i;
        if (g->kind == TC_CALL_READ) continue;
        if (g->kind != TC_CALL_PREMISE || g->as.call.judgment != formula ||
            g->as.call.nscope) return false;
    }
    return true;
}

static bool same_rule(const tc_call_rule *a, const tc_call_rule *b, uint32_t formula) {
    if (!supported(a, formula) || !supported(b, formula)) return false;
    if (a->locals != b->locals || a->input != b->input || a->output != b->output ||
        a->ngoals != b->ngoals || a->reads_from_entry != b->reads_from_entry) return false;
    for (size_t i = 0; i < a->locals; ++i)
        if ((a->local_depths ? a->local_depths[i] : 0) !=
            (b->local_depths ? b->local_depths[i] : 0)) return false;
    for (size_t i = 0; i < a->ngoals; ++i) {
        const tc_call_goal *x = a->goals + i, *y = b->goals + i;
        if (x->kind != y->kind) return false;
        if (x->kind == TC_CALL_READ) {
            if (x->as.read.space != y->as.read.space ||
                x->as.read.pattern != y->as.read.pattern) return false;
        } else if (x->as.call.input != y->as.call.input ||
                   x->as.call.output != y->as.call.output) return false;
    }
    return true;
}

/* Evidence stores rule ordinals. Preserve them in this calibration, rather
 * than silently reusing a matching row after a table reorder. */
static bool same_formula_rules(table a, table b) {
    if (a.formula != b.formula) return false;
    const size_t count = a.count > b.count ? a.count : b.count;
    for (size_t i = 0; i < count; ++i) {
        const bool selected_a = i < a.count && a.rules[i].judgment == a.formula;
        const bool selected_b = i < b.count && b.rules[i].judgment == b.formula;
        if (selected_a != selected_b ||
            (selected_a && !same_rule(a.rules + i, b.rules + i, a.formula))) return false;
    }
    return true;
}

static bool cache_usable(const tr_state *state, tr_state_cut before, table baseline,
                         table changed, tr_term query, tr_term original,
                         const tc_call_report *certificate) {
    const tr_state_cut now = tr_state_capture(state);
    return !tr_state_has_theory(state) && query == original && now.lifetime == before.lifetime &&
        now.revision == before.revision && now.settings == before.settings &&
        (certificate->verdict == TR_ADMITTED || certificate->verdict == TR_REFUSED) &&
        same_formula_rules(baseline, changed);
}

static tc_call_report compute(const tr_state *state, table t, tr_term input) {
    return tc_run_calls(state, t.rules, t.count, t.formula, input, 1000);
}

static void same_result(const tc_call_report *expected, const tc_call_report *actual) {
    assert(expected->verdict == actual->verdict && expected->nanswers == actual->nanswers);
    for (size_t i = 0; i < expected->nanswers; ++i) {
        const tc_call_evidence x = expected->evidence[expected->answers[i]-1];
        const tc_call_evidence y = actual->evidence[actual->answers[i]-1];
        assert(x.rule == y.rule && x.input == y.input && x.output == y.output);
        assert(x.judgment == y.judgment && x.nreads == y.nreads);
        for (size_t j = 0; j < x.nreads; ++j) assert(x.reads[j] == y.reads[j]);
        /* The positive fixture is the declared-atom rule, with no call
         * premises, evidence providers or root assumptions. */
        assert(!x.nparents && !y.nparents && !x.ncontext && !y.ncontext);
        assert(!x.ncomputations && !y.ncomputations);
    }
}

static void free_table(table t) {
    for (size_t i = 0; i < t.count; ++i) free((void *) t.rules[i].goals);
    free(t.rules);
}

int main(void) {
    tr_ctx *ctx = tr_ctx_new();
    tr_state *state = tr_state_new(ctx);
    const tr_term seed = tc_parse_sexpr(ctx, "(prop P declared)");
    tr_make make = {.label = seed};
    tr_firing post = {.makes = &make, .nmakes = 1};
    assert(tr_fire(state, &post, NULL) == TR_ADMITTED);
    const tr_state_cut before = tr_state_capture(state);
    int base = memo_base_reference_judgment("formula");
    int irrelevant = memo_irrelevant_reference_judgment("formula");
    int matching = memo_matching_reference_judgment("formula");
    assert(base >= 0 && irrelevant >= 0 && matching >= 0);
    table normal = {.formula = (uint32_t)base}, other = {.formula = (uint32_t)irrelevant},
          extended = {.formula = (uint32_t)matching};
    normal.rules = memo_base_reference(ctx, &normal.count);
    other.rules = memo_irrelevant_reference(ctx, &other.count);
    extended.rules = memo_matching_reference(ctx, &extended.count);

    tr_term present = tc_parse_sexpr(ctx, "(arguments P)");
    tr_term missing = tc_parse_sexpr(ctx, "(arguments Truth)");
    tc_call_report positive = compute(state, normal, present);
    assert(positive.verdict == TR_ADMITTED && positive.nanswers == 1);
    tc_call_report negative = compute(state, normal, missing);
    assert(negative.verdict == TR_REFUSED && !negative.nanswers && !negative.nevidence);

    assert(cache_usable(state, before, normal, other, present, present, &positive));
    assert(cache_usable(state, before, normal, other, missing, missing, &negative));
    tc_call_report other_yes = compute(state, other, present);
    tc_call_report other_no = compute(state, other, missing);
    same_result(&positive, &other_yes);
    same_result(&negative, &other_no);
    puts("unchanged consulted rules: reused evidence and completed empty observation match fresh calls");

    assert(!cache_usable(state, before, normal, extended, missing, missing, &negative));
    tc_call_report now_yes = compute(state, extended, missing);
    assert(now_yes.verdict == TR_ADMITTED && now_yes.nanswers == 1);
    puts("new matching formula rule: refused old empty receipt; fresh call returns evidence");

    assert(!cache_usable(state, before, normal, other, missing, present, &positive));
    tc_call_report cutoff = tc_run_calls(state, normal.rules, normal.count, normal.formula, present, 0);
    assert(cutoff.verdict == TR_BUDGET_EXHAUSTED && !cutoff.nanswers);
    assert(!cache_usable(state, before, normal, other, present, present, &cutoff));
    tc_call_report_free(&cutoff);
    const tr_term unrelated_row = tc_parse_sexpr(ctx, "(prop Other declared)");
    tr_make later = {.label = unrelated_row};
    tr_firing changed_cut = {.makes = &later, .nmakes = 1};
    assert(tr_fire(state, &changed_cut, NULL) == TR_ADMITTED);
    assert(!cache_usable(state, before, normal, other, present, present, &positive));
    puts("changed subject, budget cutoff and changed store cut: refused cache reuse");
    tc_call_report_free(&positive); tc_call_report_free(&negative);
    tc_call_report_free(&other_yes); tc_call_report_free(&other_no); tc_call_report_free(&now_yes);
    free_table(normal); free_table(other); free_table(extended);
    tr_state_free(state); tr_ctx_free(ctx);
}
