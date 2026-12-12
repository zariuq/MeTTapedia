#include "tcalc_calls.h"
#include "tcalc_engine.h"
#include "native/megalodon/mg_reference_conversion.h"
#include "native/megalodon/mg_session.h"
#include "megalodon_positioned_packet.h"

#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern tc_call_rule *pc_reference_authored(tr_ctx *, size_t *);
extern int pc_reference_judgment(const char *);
extern const char *pc_reference_rule_label(size_t);
extern const CettaGsltReferenceLayout *pc_reference_layout(void);

static tc_notations spelling;

static tr_term fixture_term(tr_ctx *ctx, const char *text) {
    return tc_parse_sexpr_n(ctx, &spelling, text);
}

/* Write fixture terms in the receiving order. The source layout can put
 * the same named arguments in different positions. */
static void notation(tr_ctx *ctx, const char *source, const char *generated,
                     size_t arity, const size_t *slots) {
    char *text = NULL;
    size_t length = 0;
    FILE *stream = open_memstream(&text, &length);
    assert(stream);
    if (arity) {
        fprintf(stream, "(notation (%s", source);
        for (size_t i = 0; i < arity; ++i) fprintf(stream, " $a%zu", i);
        fprintf(stream, ") (%s", generated);
        for (size_t i = 0; i < arity; ++i) fprintf(stream, " $a%zu", slots ? slots[i] : i);
        fputs("))", stream);
    } else fprintf(stream, "(notation %s %s)", source, generated);
    assert(fclose(stream) == 0);
    const char *why;
    if (!tc_declare_notation(ctx, &spelling, text, &why)) {
        fprintf(stderr, "%s: %s\n", text, why);
        abort();
    }
    free(text);
}

static void read_layout(tr_ctx *ctx, const CettaGsltReferenceLayout *layout) {
    for (size_t i = 0; i < layout->sort_count; ++i) {
        const CettaGsltReferenceName *sort = &layout->sorts[i];
        char name[64];
        int length = snprintf(name, sizeof name, "%sSort", sort->name);
        assert(length > 0 && (size_t)length < sizeof name);
        notation(ctx, name, sort->code, 0, NULL);
    }
    for (size_t i = 0; i < layout->constructor_count; ++i) {
        const CettaGsltReferenceConstructor *ctor = &layout->constructors[i];
        size_t slots[2];
        assert(ctor->arity <= sizeof slots / sizeof *slots);
        for (size_t j = 0; j < ctor->arity; ++j)
            assert(mg_comparison_slot(ctor->name, ctor->ports[j].name, &slots[j]));
        notation(ctx, ctor->name, ctor->code, ctor->arity, slots);
    }
    for (size_t i = 0; i < layout->visit_count; ++i) {
        const CettaGsltReferenceVisit *visit = &layout->visits[i];
        const CettaGsltReferenceConstructor *ctor = &layout->constructors[visit->constructor];
        if (strcmp(ctor->ports[visit->port].name, "function")) continue;
        char name[64];
        int length = snprintf(name, sizeof name, "%sFunction", ctor->name);
        assert(length > 0 && (size_t)length < sizeof name);
        notation(ctx, name, visit->stage, 0, NULL);
    }
}

static const char *rewrite_name(const char *label) {
    const CettaGsltReferenceLayout *layout = pc_reference_layout();
    for (size_t i = 0; i < layout->rewrite_count; ++i)
        if (label && !strcmp(layout->rewrites[i].rule, label)) return layout->rewrites[i].name;
    return NULL;
}

typedef struct {
    tc_call_rule *rules;
    size_t count;
    uint32_t guest;
} Rules;

static tr_verdict closed_miss(const tr_state *state, tr_term input, tr_term *output, tr_term *receipt,
                              size_t *work, const tr_firing_ext *authority, void *data) {
    (void)authority;
    Rules *rules = data;
    size_t reserve = 1024;
    if (*work < reserve) return TR_BUDGET_EXHAUSTED;
    *work -= reserve;
    tc_call_report result = tc_run_calls(state, rules->rules, rules->count, rules->guest, input, reserve);
    tr_verdict verdict = result.verdict;
    const bool empty = result.nanswers == 0;
    tc_call_report_free(&result);
    if (verdict == TR_ADMITTED && !empty) return TR_REFUSED;
    if (verdict != TR_REFUSED || !empty) return verdict == TR_ADMITTED ? TR_NO_VERDICT : verdict;
    tr_ctx *ctx = tr_state_ctx(state);
    *output = tr_const(ctx, "arguments");
    *receipt = tr_const(ctx, "closed-miss");
    return TR_ADMITTED;
}

static bool canonical_natural(const char *text, size_t length) {
    if (!text || !length || (length > 1 && text[0] == '0')) return false;
    for (size_t i = 0; i < length; ++i)
        if (text[i] < '0' || text[i] > '9') return false;
    return true;
}

static tr_verdict natural_before(const tr_state *state, tr_term input, tr_term *output, tr_term *receipt,
                                  size_t *work, const tr_firing_ext *authority, void *data) {
    (void)data;
    (void)authority;
    tr_ctx *ctx = tr_state_ctx(state);
    if (!*work) return TR_BUDGET_EXHAUSTED;
    --*work;
    if (tr_term_arity(ctx, input) != 2) return TR_REFUSED;
    tr_term a = tr_term_arg(ctx, input, 0), b = tr_term_arg(ctx, input, 1);
    if (tr_term_kind(ctx, a) != TR_STRING || tr_term_kind(ctx, b) != TR_STRING) return TR_REFUSED;
    size_t alen, blen;
    const char *x = tr_term_string(ctx, a, &alen), *y = tr_term_string(ctx, b, &blen);
    if (!canonical_natural(x, alen) || !canonical_natural(y, blen)) return TR_REFUSED;
    if (alen > blen || (alen == blen && memcmp(x, y, alen) >= 0)) return TR_REFUSED;
    *output = tr_const(ctx, "arguments");
    *receipt = tr_const(ctx, "natural-before");
    return TR_ADMITTED;
}

static tr_verdict waiting_entry(const tr_state *state, tr_term input, tr_term *output, tr_term *receipt,
                                 size_t *work, const tr_firing_ext *authority, void *data) {
    (void)data;
    (void)authority;
    tr_ctx *ctx = tr_state_ctx(state);
    if (tr_term_arity(ctx, input) != 1) return TR_REFUSED;
    if (!*work) return TR_BUDGET_EXHAUSTED;
    --*work;
    tr_term key = tr_term_arg(ctx, input, 0), found = TR_NONE, label;
    uint32_t relation = tr_symbol(ctx, "waiting-entries", 2);
    tr_term pattern = tr_app(ctx, relation, (tr_term[]){key, tr_var(ctx, 0)});
    for (tr_occ at = 0; (at = tr_next_candidate(state, pattern, at, &label));) {
        if (tr_term_kind(ctx, label) != TR_APP || tr_term_symbol(ctx, label) != relation ||
            tr_term_arg(ctx, label, 0) != key) continue;
        if (found != TR_NONE) return TR_NO_VERDICT;
        found = label;
    }
    if (found == TR_NONE) return TR_NO_VERDICT;
    *output = tr_app(ctx, tr_symbol(ctx, "arguments", 1), (tr_term[]){tr_term_arg(ctx, found, 1)});
    *receipt = found;
    return TR_ADMITTED;
}

#define O "(Named (PcFree \"6f\"))"
#define D "(Named (PcFree \"64\"))"
#define CONSTANT "(Named (PcFree \"6b\"))"
#define P "(All Prop (lam (Imp ^0 ^0)))"
#define Q "(Imp " O " " O ")"
#define ID "(Lam Prop (lam ^0))"
#define VALUE "(PcHeadValue TmSort " P ")"
#define FRAME(head) "(PcHeadFrame (PcCallFrame AppFunction (App " head " " P ")) PcHeadHalt)"

typedef struct {
    const char *rule;
    tr_term before, after;
    size_t functions;
} HeadFiring;

/* In these specimens every suspended visit selects the function field.
 * Read the chosen contraction from its premise and the saved positions
 * from the continuation. */
static size_t head_firings(tr_ctx *ctx, const tc_call_report *report, size_t id,
                            HeadFiring *firings, size_t used, size_t capacity) {
    assert(id && id <= report->nevidence);
    const tc_call_evidence *call = &report->evidence[id - 1];
    const char *label = pc_reference_rule_label(call->rule);
    assert(label);
    if (!strcmp(label, "head-contract")) {
        assert(used < capacity && call->nparents == 2 && call->parents[0] && call->parents[0] < id);
        const tc_call_evidence *offer = &report->evidence[call->parents[0] - 1];
        assert(offer->nparents == 1 && offer->parents[0] && offer->parents[0] < call->parents[0]);
        const tc_call_evidence *rewrite = &report->evidence[offer->parents[0] - 1];
        tr_term frames = tr_term_arg(ctx, call->input, 1);
        size_t functions = 0;
        while (frames != tr_const(ctx, "PcHeadHalt")) {
            assert(tr_term_symbol(ctx, frames) == tr_symbol(ctx, "PcHeadFrame", 2));
            tr_term frame = tr_term_arg(ctx, frames, 0);
            assert(tr_term_symbol(ctx, frame) == tr_symbol(ctx, "PcCallFrame", 2));
            tr_term phase = tr_term_arg(ctx, frame, 0);
            assert(phase == fixture_term(ctx, "AppFunction") || phase == fixture_term(ctx, "TypeAppFunction"));
            frames = tr_term_arg(ctx, frames, 1);
            ++functions;
        }
        firings[used++] = (HeadFiring){rewrite_name(pc_reference_rule_label(rewrite->rule)),
            tr_term_arg(ctx, rewrite->input, 0), tr_term_arg(ctx, rewrite->output, 0), functions};
    }
    for (size_t i = 0; i < call->nparents; ++i) {
        assert(call->parents[i] < id);
        used = head_firings(ctx, report, call->parents[i], firings, used, capacity);
    }
    return used;
}

static bool same_firing(HeadFiring got, HeadFiring expected) {
    return got.rule && !strcmp(got.rule, expected.rule) && got.before == expected.before &&
           got.after == expected.after && got.functions == expected.functions;
}

static void check_head_firings(const tr_state *snapshot, const Rules *rules,
                               const tc_call_provider *providers, size_t count) {
    tr_ctx *ctx = tr_state_ctx(snapshot);
    const char *inner = "(App (Lam Prop (lam " ID ")) " P ")";
    const char *outer = "(arguments TmSort (App (App (Lam Prop (lam " ID ")) " P ") " P "))";
    const char *type_beta = "(TypeApp (TypeLam (lam (Lam ^0 (lam ^0)))) Prop)";
    const char *questions[] = {outer, "(arguments TmSort (TypeApp (TypeLam (lam (Lam ^0 (lam ^0)))) Prop))"};
    HeadFiring expected[][2] = {
        {{"Beta", fixture_term(ctx, inner), fixture_term(ctx, ID), 1},
         {"Beta", fixture_term(ctx, "(App " ID " " P ")"), fixture_term(ctx, P), 0}},
        {{"TypeBeta", fixture_term(ctx, type_beta), fixture_term(ctx, ID), 0}},
    };
    const size_t expected_count[] = {2, 1};
    int head = pc_reference_judgment("head-observe");
    assert(head >= 0 && !pc_reference_rule_label(rules->count));
    for (size_t i = 0; i < sizeof questions / sizeof *questions; ++i) {
        tr_term question = fixture_term(ctx, questions[i]);
        assert(question);
        tc_call_report answer = tc_run_calls_with(snapshot, rules->rules, rules->count,
            (uint32_t)head, question, NULL, 0, 100000, providers, count);
        assert(answer.verdict == TR_ADMITTED && answer.nanswers == 1);
        HeadFiring observed[2];
        size_t found = head_firings(ctx, &answer, answer.answers[0], observed, 0, 2);
        assert(found == expected_count[i]);
        for (size_t step = 0; step < found; ++step)
            assert(same_firing(observed[step], expected[i][step]));
        ++expected[i][0].functions;
        assert(!same_firing(observed[0], expected[i][0]));
        tc_call_report_free(&answer);
    }
}

static void check_comparison(const tr_state *snapshot, const Rules *rules,
                             const tc_call_provider *providers, size_t count) {
    tr_ctx *ctx = tr_state_ctx(snapshot);
    int comparison = pc_reference_judgment("compare-observe");
    assert(comparison >= 0);
    const char *queries[] = {
        "(arguments TmSort (Lam Prop (lam (App " O " ^0))) " O ")",
        "(arguments TmSort " O " (TypeLam (lam (TypeApp " O " ^0))))",
        "(arguments TmSort (App " CONSTANT " " P ") (App " CONSTANT " " Q "))",
        "(arguments TmSort (App " CONSTANT " (Named (PcFree \"61\")))"
        " (App " CONSTANT " (Named (PcFree \"62\"))))",
    };
    for (size_t i = 0; i < sizeof queries / sizeof *queries; ++i) {
        tr_term input = fixture_term(ctx, queries[i]);
        assert(input != TR_NONE);
        tc_call_report result = tc_run_calls_with(snapshot, rules->rules, rules->count,
            (uint32_t)comparison, input, NULL, 0, 100000, providers, count);
        if (i < 3) {
            assert(result.verdict == TR_ADMITTED && result.nanswers == 1);
            tr_term reply = result.evidence[result.answers[0] - 1].output;
            assert(tr_term_arg(ctx, reply, 0) == tr_const(ctx, "Yes"));
        } else {
            assert(result.verdict == TR_NO_VERDICT && !result.nanswers);
        }
        tc_call_report_free(&result);
    }
}

static void seed(tr_state *state, const char *text) {
    tr_make make = {.label = fixture_term(tr_state_ctx(state), text)};
    tr_firing write = {.makes = &make, .nmakes = 1};
    assert(make.label && tr_fire(state, &write, NULL) == TR_ADMITTED);
}

typedef struct Definition {
    MgEnv env;
    uint32_t name;
    MgTm *body;
    tr_term head, encoded_body, rank;
    uint64_t generation;
    const struct Definition *next;
} Definition;

static bool definition_version(void *opaque, uint64_t *version) {
    *version = ((const Definition *)opaque)->generation;
    return true;
}

static MgStatus receiving_definition(void *opaque, tr_term head, tr_term body, tr_term rank,
                                    uint64_t *name, uint64_t *receiving_rank) {
    const Definition *definition = opaque;
    while (definition && head != definition->head) definition = definition->next;
    if (!definition || body != definition->encoded_body || rank != definition->rank)
        return MG_REFUSED;
    const MgDecl *visible = mg_env_lookup_quiet(definition->env, definition->name, MG_NS_TERM);
    if (!visible || visible->kind != MG_DECL_DEFINITION || visible->def != definition->body) return MG_CONFLICT;
    *name = visible->name;
    *receiving_rank = visible->seq;
    return MG_OK;
}

typedef struct {
    MgReferenceConversion proof;
    size_t count;
    CettaRankedConversionStepV1 steps[64];
    size_t functions;
    bool wrong_rank, wrong_eta, wrong_binder;
    MgReceivePositioned receive;
    void *receiver;
} Replay;

static bool record_step(void *opaque, CettaRankedConversionStepV1 step) {
    Replay *replay = opaque;
    assert(replay->count < sizeof replay->steps / sizeof *replay->steps);
    replay->steps[replay->count++] = step;
    if (replay->wrong_rank && step.op == CETTA_RANKED_CONVERSION_HEAD_V1 &&
        step.action.head.step.rule == CETTA_RANKED_HEAD_UNFOLD_V1) ++step.action.head.step.rank;
    if (replay->wrong_eta && step.op == CETTA_RANKED_CONVERSION_ETA_V1)
        step.action.eta.right = !step.action.eta.right;
    if (replay->wrong_binder && step.op == CETTA_RANKED_CONVERSION_FIELD_V1 &&
        step.action.field.binder == CETTA_RANKED_TYPE_BINDER_V1)
        step.action.field.binder = CETTA_RANKED_TERM_BINDER_V1;
    return replay->receive(replay->receiver, step);
}

static MgStatus project(void *opaque, MgReceivePositioned receive, void *receiver) {
    Replay *replay = opaque;
    replay->count = 0;
    replay->receive = receive;
    replay->receiver = receiver;
    for (size_t i = 0; i < replay->functions; ++i)
        if (!record_step(replay, (CettaRankedConversionStepV1){.op = CETTA_RANKED_CONVERSION_FUNCTION_V1}))
            return MG_REFUSED;
    MgStatus status = mg_project_reference_conversion(&replay->proof, record_step, replay);
    if (status == MG_OK && replay->functions && !record_step(replay, (CettaRankedConversionStepV1){
        .op = CETTA_RANKED_CONVERSION_RETURN_V1, .action.return_count = replay->functions})) return MG_REFUSED;
    return status;
}

static size_t heads(const Replay *replay) {
    size_t count = 0;
    for (size_t i = 0; i < replay->count; ++i)
        count += replay->steps[i].op == CETTA_RANKED_CONVERSION_HEAD_V1;
    return count;
}

typedef struct {
    tr_term request;
    tr_state_cut cut;
    uint64_t generation;
    tc_call_report report;
} Call;

static Replay comparison(const tr_state *snapshot, const Call *call, MgBudget *budget, Definition *definition) {
    const tc_call_report *report = &call->report;
    return (Replay){.proof = {.snapshot = snapshot, .cut = call->cut, .report = report,
        .request = call->request, .selected = report->nanswers == 1 ? report->answers[0] : 0,
        .layout = pc_reference_layout(), .definition = receiving_definition,
        .definition_context = definition, .version = definition_version, .version_context = definition,
        .source_version = call->generation, .budget = budget}};
}

static Call run(const Rules *rules, const tr_state *state, const tc_call_provider *providers, size_t count,
                const Definition *definition, const char *name, const char *input, size_t work) {
    int judgment = pc_reference_judgment(name);
    Call call = {.request = fixture_term(tr_state_ctx(state), input), .cut = tr_state_capture(state),
                 .generation = definition->generation};
    assert(judgment >= 0 && call.request);
    call.report = tc_run_calls_with(state, rules->rules, rules->count, (uint32_t)judgment, call.request,
                                    NULL, 0, work, providers, count);
    return call;
}

static uint32_t declare(MgTheory *theory, const char *spelling, MgTp *type, MgTm *body) {
    uint32_t name = mg_name_intern(&theory->store, spelling, strlen(spelling));
    MgItem item = {.kind = body ? MG_ITEM_DEFINITION : MG_ITEM_PARAMETER, .name = name, .type = type, .body = body};
    MgBudget budget;
    mg_budget_init(&budget, 0);
    if (!body) assert(mg_theory_associate_parameter(theory, name, type) == MG_OK);
    assert(mg_theory_admit(theory, &budget, &item, theory->rev, NULL) == MG_OK);
    return name;
}

static void replay_only(MgEnv view, MgTm *a, MgTm *b, Replay *replay, bool head, MgStatus expected) {
    mg_budget_init(replay->proof.budget, 100000);
    MgCheck check;
    mg_check_init(&check, view, replay->proof.budget, NULL);
    assert(mg_replay_projected_comparison(&check, view.theory->store.ctx_empty, a, b,
                                          head, project, replay) == expected);
}

static void write_replay(FILE *out, const char *label, MgEnv view, MgTm *a, MgTm *b, const Replay *replay) {
    if (out) write_positioned_case(out, label, view, view.theory->store.ctx_empty, a, b,
                                   replay->steps, replay->count, replay->proof.budget->work_used);
}

#define RANK "\"4294967300\""
#define F "(Named (PcFree \"66\"))"
#define H "(Named (PcFree \"68\"))"
#define R "(Named (PcFree \"72\"))"
#define POLY "(Named (PcFree \"706f6c79\"))"
#define L "(Named (PcFree \"6c\"))"
#define M "(Named (PcFree \"6d\"))"
#define AP(f,x) "(App " f " " x ")"
#define TAP(f,a) "(TypeApp " f " " a ")"
#define IMP(a,b) "(Imp " a " " b ")"
#define LAM(body) "(Lam Prop (lam " body "))"
#define ALL(body) "(All Prop (lam " body "))"
#define TALL(body) "(TypeAll (lam " body "))"
#define TERM_BETA(term) AP(ID,term)
#define TYPE_BETA "(TypeApp (TypeLam (lam " ID ")) Prop)"
#define POLY_BODY "(TypeLam (lam (Lam ^0 (lam ^0))))"
#define COMPARE(a,b) "(arguments TmSort " a " " b ")"

static void check_receiving_publication(tr_ctx *ctx, const Rules *rules,
                                        const tc_call_provider *providers, size_t count, FILE *out) {
    MgStatus status;
    MgTheory *theory = mg_theory_new(MG_PROFILE_CUSTOM, "reference comparison", &status);
    assert(theory && status == MG_OK);
    pthread_mutex_lock(&theory->lock);
    MgStore *store = &theory->store;
    MgTp *prop = mg_tp_prop(store), *function = mg_tp_arr(store, prop, prop);
    MgTm *x = mg_tm_db(store, 0), *truth = mg_tm_all(store, prop, mg_tm_imp(store, x, x));
    MgTm *identity = mg_tm_lam(store, prop, x), *body = mg_tm_lam(store, prop, truth);
    uint32_t k = declare(theory, "k", function, body);
    MgTm *f = mg_tm_name(store, declare(theory, "f", function, NULL));
    MgTm *h = mg_tm_name(store, declare(theory, "h", mg_tp_arr(store, function, prop), NULL));
    MgTm *r = mg_tm_name(store, declare(theory, "r", mg_tp_arr(store, prop, function), NULL));

    tr_state *state = tr_state_new(ctx);
    seed(state, "(waiting-entries (PcWaiting TmSort " CONSTANT ") (PcFound " RANK " " LAM(P) "))");
    seed(state, "(waiting-entries (PcWaiting TmSort " F ") PcFolded)");
    seed(state, "(waiting-entries (PcWaiting TmSort " H ") PcFolded)");
    seed(state, "(waiting-entries (PcWaiting TmSort " R ") PcFolded)");
    Definition definition = {.env = mg_theory_snapshot(theory), .name = k, .body = body,
        .head = fixture_term(ctx, CONSTANT), .encoded_body = fixture_term(ctx, LAM(P)), .rank = fixture_term(ctx, RANK)};
    MgBudget budget;
    mg_budget_init(&budget, 100000);

    /* Two uses of one beta proof have distinct argument positions. */
    Call call = run(rules, state, providers, count, &definition, "compare-observe",
        COMPARE(AP(AP(R,TERM_BETA(P)),TERM_BETA(P)), AP(AP(R,P),P)), 100000);
    Replay replay = comparison(state, &call, &budget, &definition);
    MgTm *beta = mg_tm_ap(store, identity, truth);
    MgTm *twice = mg_tm_ap(store, mg_tm_ap(store, r, beta), beta);
    MgTm *stable = mg_tm_ap(store, mg_tm_ap(store, r, truth), truth);
    replay_only(definition.env, twice, stable, &replay, false, MG_OK);
    size_t functions = 0, producers = 0;
    for (size_t i = 0; i < replay.count; ++i)
        functions += replay.steps[i].op == CETTA_RANKED_CONVERSION_FUNCTION_V1;
    for (size_t i = 0; i < call.report.nevidence; ++i) {
        const char *label = pc_reference_rule_label(call.report.evidence[i].rule);
        producers += label && !strcmp(label, "head-contract");
    }
    assert(functions == 1 && producers == 1 && heads(&replay) == 2);
    write_replay(out, "reference-shared-argument", definition.env, twice, stable, &replay);
    tc_call_report_free(&call.report);

    call = run(rules, state, providers, count, &definition, "compare-observe",
        COMPARE(TALL(ALL(IMP(AP(TYPE_BETA,"^0"),"^0"))), TALL(ALL(IMP("^0","^0")))), 100000);
    replay = comparison(state, &call, &budget, &definition);
    MgTm *type_beta = mg_tm_tap(store, mg_tm_tlam(store, identity), prop);
    MgTm *scoped = mg_tm_tall(store, mg_tm_all(store, prop, mg_tm_imp(store, mg_tm_ap(store, type_beta, x), x)));
    MgTm *plain = mg_tm_tall(store, truth);
    replay_only(definition.env, scoped, plain, &replay, false, MG_OK);
    assert(replay.count >= 4 && replay.steps[0].action.field.binder == CETTA_RANKED_TYPE_BINDER_V1 &&
           replay.steps[1].action.field.binder == CETTA_RANKED_TERM_BINDER_V1);
    write_replay(out, "reference-term-and-type-scope", definition.env, scoped, plain, &replay);
    replay.wrong_binder = true;
    replay_only(definition.env, scoped, plain, &replay, false, MG_REFUSED);
    tc_call_report_free(&call.report);

    call = run(rules, state, providers, count, &definition, "compare-observe", COMPARE(AP(H,LAM(AP(F,"^0"))), AP(H,F)), 100000);
    replay = comparison(state, &call, &budget, &definition);
    MgTm *eta = mg_tm_lam(store, prop, mg_tm_ap(store, f, x));
    MgTm *expanded = mg_tm_ap(store, h, eta), *unexpanded = mg_tm_ap(store, h, f);
    replay_only(definition.env, expanded, unexpanded, &replay, false, MG_OK);
    assert(replay.count >= 2 && replay.steps[1].op == CETTA_RANKED_CONVERSION_ETA_V1 && replay.steps[1].action.eta.right);
    write_replay(out, "reference-term-eta", definition.env, expanded, unexpanded, &replay);
    replay.wrong_eta = true;
    replay_only(definition.env, expanded, unexpanded, &replay, false, MG_REFUSED);
    tc_call_report_free(&call.report);

    /* Different type instances put the same defined head at two depths. */
    MgTp *alpha = mg_tp_var(store, 0), *poly_type = mg_tp_all(store, mg_tp_arr(store, alpha, alpha));
    MgTm *poly_body = mg_tm_tlam(store, mg_tm_lam(store, alpha, x));
    uint32_t poly = declare(theory, "poly", poly_type, poly_body);
    definition.env = mg_theory_snapshot(theory);
    Definition polymorphic = {.env = definition.env, .name = poly, .body = poly_body,
        .head = fixture_term(ctx, POLY), .encoded_body = fixture_term(ctx, POLY_BODY), .rank = fixture_term(ctx, "\"99\"")};
    seed(state, "(waiting-entries (PcWaiting TmSort " POLY ") (PcFound \"99\" " POLY_BODY "))");
    call = run(rules, state, providers, count, &polymorphic, "compare-observe",
        COMPARE(AP(TAP(POLY,"Prop"),P), AP(AP(TAP(POLY,"(Arr Prop Prop)"),ID),P)), 100000);
    replay = comparison(state, &call, &budget, &polymorphic);
    MgTm *neutral = mg_tm_name(store, poly);
    MgTm *left = mg_tm_ap(store, mg_tm_tap(store, neutral, prop), truth);
    MgTm *right = mg_tm_ap(store, mg_tm_ap(store, mg_tm_tap(store, neutral, function), identity), truth);
    replay_only(definition.env, left, right, &replay, false, MG_OK);
    size_t depths[2] = {0, 0};
    for (size_t i = 0; i < replay.count; ++i) {
        CettaRankedConversionStepV1 step = replay.steps[i];
        if (step.op == CETTA_RANKED_CONVERSION_HEAD_V1 && step.action.head.step.rule == CETTA_RANKED_HEAD_UNFOLD_V1)
            depths[step.action.head.right] = step.action.head.step.spine_depth;
    }
    assert(depths[0] == 2 && depths[1] == 3);
    write_replay(out, "reference-mixed-spine-depths", definition.env, left, right, &replay);
    tc_call_report_free(&call.report);

    /* A type-eta proof for a polymorphic operand is used in the function
     * of a type application, inside a proposition. */
    call = run(rules, state, providers, count, &polymorphic, "compare-observe",
        COMPARE(POLY,"(TypeLam (lam " TAP(POLY,"^0") "))"), 100000);
    replay = comparison(state, &call, &budget, &polymorphic);
    MgTm *expanded_type = mg_tm_tlam(store, mg_tm_tap(store, neutral, alpha));
    replay_only(definition.env, neutral, expanded_type, &replay, false, MG_REFUSED);
    replay.functions = 2;
    left = mg_tm_ap(store, mg_tm_tap(store, neutral, prop), truth);
    right = mg_tm_ap(store, mg_tm_tap(store, expanded_type, prop), truth);
    replay_only(definition.env, left, right, &replay, false, MG_OK);
    assert(replay.count >= 5 && !heads(&replay) && replay.steps[2].op == CETTA_RANKED_CONVERSION_ETA_V1 &&
           replay.steps[2].action.eta.binder == CETTA_RANKED_TYPE_BINDER_V1 && !replay.steps[2].action.eta.right);
    write_replay(out, "reference-type-eta-under-application", definition.env, left, right, &replay);
    tc_call_report_free(&call.report);

    uint32_t l = declare(theory, "l", function, identity);
    uint32_t m = declare(theory, "m", function, identity);
    definition.env = mg_theory_snapshot(theory);
    Definition earlier = {.env = definition.env, .name = m, .body = identity,
        .head = fixture_term(ctx, M), .encoded_body = fixture_term(ctx, ID), .rank = fixture_term(ctx, "\"12\"")};
    Definition later = {.env = definition.env, .name = l, .body = identity, .next = &earlier,
        .head = fixture_term(ctx, L), .encoded_body = earlier.encoded_body, .rank = fixture_term(ctx, "\"5000\"")};
    seed(state, "(waiting-entries (PcWaiting TmSort " L ") (PcFound \"5000\" " ID "))");
    seed(state, "(waiting-entries (PcWaiting TmSort " M ") (PcFound \"12\" " ID "))");
    call = run(rules, state, providers, count, &later, "compare-observe", COMPARE(AP(L,P),AP(M,P)), 100000);
    replay = comparison(state, &call, &budget, &later);
    left = mg_tm_ap(store, mg_tm_name(store, l), truth);
    right = mg_tm_ap(store, mg_tm_name(store, m), truth);
    replay_only(definition.env, left, right, &replay, false, MG_OK);
    assert(heads(&replay) == 4 && replay.steps[0].op == CETTA_RANKED_CONVERSION_HEAD_V1 &&
           replay.steps[0].action.head.step.rule == CETTA_RANKED_HEAD_UNFOLD_V1 &&
           replay.steps[0].action.head.step.name == l && !replay.steps[0].action.head.right);
    write_replay(out, "reference-declaration-priority", definition.env, left, right, &replay);
    size_t rank_witnesses = 0;
    for (size_t i = 0; i < call.report.nevidence; ++i) {
        tc_call_evidence *proof = &call.report.evidence[i];
        const char *rule = pc_reference_rule_label(proof->rule);
        if (!rule || strcmp(rule, "lazy-left")) continue;
        assert(proof->ncomputations == 1);
        proof->computations[0] = tr_const(ctx, "wrong-order");
        ++rank_witnesses;
    }
    assert(rank_witnesses == 1);
    replay_only(definition.env, left, right, &replay, false, MG_MALFORMED);
    tc_call_report_free(&call.report);

    call = run(rules, state, providers, count, &definition, "compare-observe", COMPARE(P,IMP(P,P)), 100000);
    assert(call.report.verdict == TR_ADMITTED && call.report.nanswers == 1 &&
           tr_term_arg(ctx, call.report.evidence[call.report.answers[0] - 1].output, 0) == tr_const(ctx, "No"));
    replay = comparison(state, &call, &budget, &definition);
    replay_only(definition.env, truth, mg_tm_imp(store, truth, truth), &replay, false, MG_REFUSED);
    assert(replay.count == 0);
    tc_call_report_free(&call.report);

    MgTm *defined = mg_tm_name(store, k), *intermediate = mg_tm_ap(store, defined, beta);
    call = run(rules, state, providers, count, &definition, "head-evidence",
        "(arguments TmSort " AP(CONSTANT,TERM_BETA(P)) ")", 100000);
    replay = comparison(state, &call, &budget, &definition);
    replay_only(definition.env, intermediate, truth, &replay, true, MG_OK);
    assert(replay.count == 2 && !replay.steps[0].action.head.right &&
           replay.steps[0].action.head.step.rule == CETTA_RANKED_HEAD_UNFOLD_V1);
    write_replay(out, "reference-weak-head", definition.env, intermediate, truth, &replay);
    tc_call_report_free(&call.report);

    call = run(rules, state, providers, count, &definition, "head-evidence",
        "(arguments TmSort " AP(H,F) ")", 100000);
    replay = comparison(state, &call, &budget, &definition);
    replay_only(definition.env, unexpanded, unexpanded, &replay, true, MG_OK);
    assert(replay.count == 0);
    replay_only(definition.env, intermediate, intermediate, &replay, true, MG_REFUSED);
    tc_call_report_free(&call.report);

    /* First publish a checked identity theorem at an unfolded equivalent. */
    MgPf *term = mg_pf_tlam(store, prop, mg_pf_plam(store, x, mg_pf_hyp(store, 0)));
    MgThm *theorem = NULL;
    const char *reason = NULL;
    assert(mg_thm_check_tree(theory, store->ctx_empty, term, &budget, &reason, &theorem) == MG_OK);
    assert(theorem->judgment.prop == truth);
    uint32_t first = mg_name_intern(store, "first", 5);
    MgConversionCut cut = {definition.env, store->ctx_empty, truth, intermediate};
    call = run(rules, state, providers, count, &definition, "compare-observe", COMPARE(P,AP(CONSTANT,TERM_BETA(P))), 100000);
    replay = comparison(state, &call, &budget, &definition);
    assert(mg_thm_publish_positioned(theory, theorem, first, &cut, project, &replay, &budget, &reason, NULL) == MG_OK);
    assert(heads(&replay) == 2 && replay.steps[0].op == CETTA_RANKED_CONVERSION_HEAD_V1 && replay.steps[0].action.head.right &&
           replay.steps[0].action.head.step.rule == CETTA_RANKED_HEAD_UNFOLD_V1);
    tc_call_report_free(&call.report);
    mg_thm_release(theorem);

    /* Its next use tries an argument comparison, observes No, and unfolds
     * the shared definition. Publication uses the four chosen contractions. */
    assert(mg_thm_from_known(theory, first, &reason, &theorem) == MG_OK && theorem->judgment.prop == intermediate);
    definition.env = mg_theory_snapshot(theory);
    MgTm *claim = mg_tm_ap(store, defined, mg_tm_imp(store, truth, truth));
    cut = (MgConversionCut){definition.env, store->ctx_empty, intermediate, claim};
    const char *question = COMPARE(AP(CONSTANT,TERM_BETA(P)), AP(CONSTANT,IMP(P,P)));
    call = run(rules, state, providers, count, &definition, "compare-observe", question, 100000);
    replay = comparison(state, &call, &budget, &definition);
    uint32_t second = mg_name_intern(store, "second", 6);
    replay.wrong_rank = true;
    assert(mg_thm_publish_positioned(theory, theorem, second, &cut, project, &replay, &budget, &reason, NULL) == MG_REFUSED);
    assert(theory->rev == cut.view.rev && !mg_env_lookup_quiet(cut.view, second, MG_NS_KNOWN));
    replay.wrong_rank = false;
    MgConversionCut wrong = cut;
    wrong.source = truth;
    assert(mg_thm_publish_positioned(theory, theorem, second, &wrong, project, &replay, &budget, &reason, NULL) == MG_REFUSED);
    replay.proof.request = fixture_term(ctx, COMPARE(P,P));
    assert(mg_thm_publish_positioned(theory, theorem, second, &cut, project, &replay, &budget, &reason, NULL) == MG_MALFORMED);
    replay.proof.request = call.request;
    const CettaGsltReferenceLayout foreign = *pc_reference_layout();
    replay.proof.layout = &foreign;
    assert(mg_thm_publish_positioned(theory, theorem, second, &cut, project, &replay, &budget, &reason, NULL) == MG_MALFORMED);
    replay.proof.layout = pc_reference_layout();
    const MgDecl *published = NULL;
    mg_budget_init(&budget, 100000);
    assert(mg_thm_publish_positioned(theory, theorem, second, &cut, project, &replay, &budget, &reason, &published) == MG_OK);
    assert(heads(&replay) == 4 && replay.steps[0].op == CETTA_RANKED_CONVERSION_HEAD_V1 &&
           replay.steps[0].action.head.step.rule == CETTA_RANKED_HEAD_UNFOLD_V1 &&
           replay.steps[2].op == CETTA_RANKED_CONVERSION_HEAD_V1 &&
           replay.steps[2].action.head.step.rule == CETTA_RANKED_HEAD_UNFOLD_V1);
    assert(published->prop == claim && mg_footprint_has(&published->deps, k, MG_NS_TERM) &&
           mg_footprint_has(&published->deps, first, MG_NS_KNOWN) && !published->known_axiom_count && !published->known_hole_count);
    write_replay(out, "reference-checked-publication", cut.view, cut.source, cut.target, &replay);
    assert(mg_thm_publish_positioned(theory, theorem, second, &cut, project, &replay, &budget, &reason, NULL) == MG_REFUSED);

    Call cutoff = run(rules, state, providers, count, &definition, "compare-observe", question, 0);
    cut.view = definition.env = mg_theory_snapshot(theory);
    uint32_t third = mg_name_intern(store, "third", 5);
    Replay incomplete = comparison(state, &cutoff, &budget, &definition);
    assert(mg_thm_publish_positioned(theory, theorem, third, &cut, project, &incomplete, &budget, &reason, NULL) == MG_EXHAUSTED);
    tc_call_report_free(&cutoff.report);
    ++definition.generation;
    assert(mg_thm_publish_positioned(theory, theorem, third, &cut, project, &replay, &budget, &reason, NULL) == MG_CONFLICT);
    assert(tr_state_revision(state) == call.cut.revision);
    tc_call_report_free(&call.report);
    call = run(rules, state, providers, count, &definition, "compare-observe", question, 100000);
    replay = comparison(state, &call, &budget, &definition);
    seed(state, "(changed)");
    assert(mg_thm_publish_positioned(theory, theorem, third, &cut, project, &replay, &budget, &reason, NULL) == MG_CONFLICT);
    assert(theory->rev == cut.view.rev && !mg_env_lookup_quiet(cut.view, third, MG_NS_KNOWN));
    tc_call_report_free(&call.report);
    mg_thm_release(theorem);
    tr_state_free(state);
    pthread_mutex_unlock(&theory->lock);
    mg_theory_release(theory);
}

int main(int argc, char **argv) {
    assert(argc <= 2);
    FILE *positioned = argc == 2 ? fopen(argv[1], "w") : NULL;
    assert(argc == 1 || positioned);
    tr_ctx *ctx = tr_ctx_new();
    tr_state *snapshot = tr_state_new(ctx);
    Rules rules = {0};
    rules.rules = pc_reference_authored(ctx, &rules.count);
    read_layout(ctx, pc_reference_layout());
    int guest = pc_reference_judgment("guest-step"), compare = pc_reference_judgment("lazy-observe");
    assert(guest >= 0 && compare >= 0);
    rules.guest = (uint32_t)guest;
    const tc_call_provider providers[] = {{"closed-miss", closed_miss, &rules},
        {"natural-before", natural_before, NULL}, {"waiting-entries", waiting_entry, NULL}};
    const size_t count = sizeof providers / sizeof *providers;
    const char *entries[] = {"(waiting-entries (PcWaiting TmSort " O ") (PcFound \"4294967300\" " ID "))",
                             "(waiting-entries (PcWaiting TmSort " D ") (PcFound \"404\" " ID "))",
                             "(waiting-entries (PcWaiting TmSort " CONSTANT ")"
                             " (PcFound \"500\" (Lam Prop (lam " P "))))"};
    for (size_t i = 0; i < sizeof entries / sizeof *entries; ++i) seed(snapshot, entries[i]);
    const uint64_t revision = tr_state_revision(snapshot);
    const char *questions[] = {"(arguments TmSort " P " (App " O " " P "))",
                               "(arguments TmSort (App " D " " P ") (App " O " " P "))"};
    const char *replies[] = {"(PcLazyResumed Right " VALUE " " VALUE ")",
        "(PcLazyResumed Right (PcHeadStopped TmSort " D " " FRAME(D) ") " VALUE ")"};
    for (size_t i = 0; i < sizeof questions / sizeof *questions; ++i) {
        tr_term query = fixture_term(ctx, questions[i]);
        tr_term expected = fixture_term(ctx, replies[i]);
        assert(query != TR_NONE && expected != TR_NONE);
        tc_call_report r = tc_run_calls_with(snapshot, rules.rules, rules.count, (uint32_t)compare,
                                            query, NULL, 0, 100000, providers, count);
        assert(r.verdict == TR_ADMITTED && r.nanswers == 1);
        assert(tr_term_arg(ctx, r.evidence[r.answers[0] - 1].output, 0) == expected);
        tc_call_report_free(&r);
        r = tc_run_calls_with(snapshot, rules.rules, rules.count, (uint32_t)compare,
                              query, NULL, 0, 0, providers, count);
        assert(r.verdict == TR_BUDGET_EXHAUSTED && r.nanswers == 0);
        tc_call_report_free(&r);
    }
    check_comparison(snapshot, &rules, providers, count);
    check_head_firings(snapshot, &rules, providers, count);
    check_receiving_publication(ctx, &rules, providers, count, positioned);
    assert(tr_state_revision(snapshot) == revision);
    for (size_t i = 0; i < rules.count; ++i) free((void *)rules.rules[i].goals);
    free(rules.rules);
    tr_state_free(snapshot);
    tc_notations_free(&spelling);
    tr_ctx_free(ctx);
    if (positioned) assert(fclose(positioned) == 0);
    puts("Authored reference receipts checked scoped conversion and sealed publication in Megalodon");
}
