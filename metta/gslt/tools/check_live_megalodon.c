#include "tools/rulec/private_call_observer.c"
#include "tools/rulec/private_call_megalodon.inc"
#include "native/megalodon/mg_hash.h"
#include "native/megalodon/mg_library.h"
#include "native/megalodon/mg_run.h"
#include "native/megalodon/mg_session.h"

#include "megalodon_positioned_packet.h"

#include <assert.h>

static uint32_t name(MgStore *store, const char *text) {
    uint32_t result = mg_name_intern(store, text, strlen(text));
    assert(result);
    return result;
}

static const MgDecl *admit(MgTheory *theory, MgItemKind kind, uint32_t id,
                           MgTp *type, MgTm *body) {
    MgBudget budget;
    mg_budget_init(&budget, 0);
    MgItem item = {.kind = kind, .name = id, .type = type, .body = body};
    const MgDecl *declaration = NULL;
    assert(mg_theory_admit(theory, &budget, &item, theory->rev, &declaration) == MG_OK);
    assert(declaration);
    return declaration;
}

static MgTheory *open_theory(MgProfileTag profile) {
    MgStatus status;
    MgTheory *theory = mg_theory_new(profile, "authored comparison", &status);
    assert(theory && status == MG_OK);
    pthread_mutex_lock(&theory->lock);
    return theory;
}

static void release_theory(MgTheory *theory) {
    pthread_mutex_unlock(&theory->lock);
    mg_theory_release(theory);
}

static void compare(MgEnv read, MgTm *a, MgTm *b, bool expected, size_t count, FILE *trace) {
    MgBudget budget;
    mg_budget_init(&budget, 0);
    MgCheck check;
    mg_check_init(&check, read, &budget, NULL);
    assert(mg_check_proposition(&check, 0, NULL, a));
    assert(mg_check_proposition(&check, 0, NULL, b));
    bool reference, actual;
    assert(mg_conv(&check, a, b, &reference) == MG_OK && reference == expected);
    size_t probes = 0;
    assert(megalodon_compare(read, a, b, 100000, &actual, &probes, trace) == MG_OK);
    assert(actual == expected && probes == count);
}

#if defined(pc_TAG_PcCmpField_2) && defined(pc_TAG_PcCmpSpine_2)
static bool compare_positioned(FILE *out, const char *label, MgEnv env,
                               MgCtx *ctx, MgTm *source, MgTm *target);
#endif

static void identity_comparison(FILE *trace, FILE *positioned) {
    MgTheory *theory = open_theory(MG_PROFILE_CUSTOM);
    MgStore *store = &theory->store;
    MgTp *prop = mg_tp_prop(store);
    MgTm *x = mg_tm_db(store, 0);
    MgTm *truth = mg_tm_all(store, prop, mg_tm_imp(store, x, x));
    MgTm *other = mg_tm_all(store, prop, x);
    MgTm *identity = mg_tm_lam(store, prop, x);
    MgTp *type = mg_tp_arr(store, prop, prop);
    uint32_t id = name(store, "o");

    MgBudget budget;
    mg_budget_init(&budget, 0);
    MgThm *proof = NULL;
    const char *reason = NULL;
    MgPf *term = mg_pf_tlam(store, prop, mg_pf_plam(store, x, mg_pf_hyp(store, 0)));
    assert(mg_thm_check_tree(theory, store->ctx_empty, term, &budget, &reason, &proof) == MG_OK);
    MgConversionReceipt stale = {.revision = theory->rev};
    assert(stale.revision == 0);
    const MgDecl *decl = admit(theory, MG_ITEM_DEFINITION, id, type, identity);
    assert(decl->seq == 0 && decl->added_rev == 1);
    assert(mg_thm_publish_replayed(theory, proof, name(store, "stale"), truth, &stale,
                                   &budget, &reason, NULL) == MG_REFUSED);

    MgTm *application = mg_tm_ap(store, mg_tm_name(store, id), truth);
    MgEnv read = mg_theory_snapshot(theory);
    uint32_t before = store->name_len;
    if (trace) fprintf(trace, "{\"live-publication\":[7,%" PRIu64 ",", read.rev);
    compare(read, truth, application, true, 1, trace);
    if (trace) fputc(']', trace);
#if defined(pc_TAG_PcCmpField_2) && defined(pc_TAG_PcCmpSpine_2)
    if (positioned)
        assert(compare_positioned(positioned, "portable-publication", read,
                                  store->ctx_empty, truth, application));
#else
    (void)positioned;
#endif
    compare(read, other, application, false, 1, NULL);
    bool equal = false;
    assert(megalodon_compare(read, truth, application, 0, &equal, NULL, NULL) == MG_EXHAUSTED);
    assert(megalodon_compare(read, truth, application, 1, &equal, NULL, NULL) == MG_EXHAUSTED);
    assert(store->name_len == before && theory->rev == read.rev);

    uint32_t alias = name(store, "alias");
    const MgDecl *last = admit(theory, MG_ITEM_DEFINITION, alias, type, mg_tm_name(store, id));
    assert(last->seq > decl->seq);
    MgTm *applied_alias = mg_tm_ap(store, mg_tm_name(store, alias), truth);
    compare(mg_theory_snapshot(theory), applied_alias, application, true, 2, NULL);

    assert(mg_theory_withdraw(theory, id, MG_NS_TERM) == MG_OK);
    compare(read, truth, application, true, 1, NULL);
    assert(!mg_env_lookup_quiet(mg_theory_snapshot(theory), id, MG_NS_TERM));
    theory->closed = true;
    assert(megalodon_compare(read, truth, application, 100000, &equal, NULL, NULL) == MG_UNFINISHED);
    mg_thm_release(proof);
    release_theory(theory);
}

static void realization(FILE *trace) {
    MgTheory *theory = open_theory(MG_PROFILE_EGAL);
    MgStore *store = &theory->store;
    MgTp *prop = mg_tp_prop(store);
    MgTm *body = mg_tm_all(store, prop, mg_tm_db(store, 0));
    MgBudget budget;
    mg_budget_init(&budget, 0);
    MgCheck check;
    mg_check_init(&check, mg_theory_snapshot(theory), &budget, NULL);
    MgHash hash;
    char content[65];
    assert(mg_hash_identity(&check, body, 0, true, &hash) == MG_OK);
    mg_hash_hex(&hash, content);
    uint32_t id = name(store, content);
    assert(mg_theory_associate_parameter(theory, id, prop) == MG_OK);
    const MgDecl *parameter = admit(theory, MG_ITEM_PARAMETER, id, prop, NULL);
    MgEnv before = mg_theory_snapshot(theory);
    MgTm *term = mg_tm_name(store, id);
    compare(before, term, body, false, 1, NULL);
    const MgDecl *definition = admit(theory, MG_ITEM_DEFINITION, id, prop, body);
    MgEnv after = mg_theory_snapshot(theory);
    assert(definition->seq > parameter->seq);
    assert(mg_env_lookup_quiet(before, id, MG_NS_TERM) == parameter);
    assert(mg_env_lookup_quiet(after, id, MG_NS_TERM) == definition);
    fputs(",\"realized\":", trace);
    compare(after, term, body, true, 1, trace);
    fprintf(trace, ",\"realized-rank\":%" PRIu64, definition->seq);
    compare(before, term, body, false, 1, NULL);
    release_theory(theory);
}

static void open_comparison(void) {
    MgTheory *theory = open_theory(MG_PROFILE_CUSTOM);
    MgStore *store = &theory->store;
    MgTp *alpha = mg_tp_var(store, 0);
    MgTp *arrow = mg_tp_arr(store, alpha, mg_tp_prop(store));
    MgTpList *terms = mg_tplist_cons(store, alpha,
        mg_tplist_cons(store, alpha, mg_tplist_cons(store, arrow, NULL)));
    MgTm *x = mg_tm_db(store, 0);
    MgTm *f = mg_tm_db(store, 2);
    MgTm *plain = mg_tm_ap(store, f, x);
    MgTm *other = mg_tm_ap(store, f, mg_tm_db(store, 1));
    MgTm *body = mg_tm_ap(store, mg_tm_db(store, 3), x);
    MgTm *beta = mg_tm_ap(store, mg_tm_lam(store, alpha, body), x);
    MgCtx *ctx = mg_ctx(store, 1, terms, mg_tmlist_cons(store, plain, NULL));
    MgEnv env = mg_theory_snapshot(theory);
    MgBudget budget;
    MgCheck check;
    mg_budget_init(&budget, 100000);
    mg_check_init(&check, env, &budget, NULL);
    assert(mg_check_proposition(&check, ctx->depth, ctx->terms, other));
    MgConversionStep step = {.rule = MG_CONV_BETA, .backwards = true, .next = beta};
    assert(mg_replay_prop_conversion(&check, ctx, plain, beta, &step, 1) == MG_OK);
    bool equal = false;
    size_t probes = 0;
    assert(megalodon_compare(env, plain, beta, 100000, &equal, &probes, NULL) == MG_OK);
    assert(equal && probes == 0);
    assert(megalodon_compare(env, plain, other, 100000, &equal, &probes, NULL) == MG_OK);
    assert(!equal && probes == 0);

    MgPf *hyp = mg_pf_hyp(store, 0);
    MgPf *first = mg_pf_pfap(store, mg_pf_plam(store, beta, hyp), hyp);
    MgPf *proof = mg_pf_pfap(store, mg_pf_plam(store, plain, hyp), first);
    theory->kernel_mode = MG_KERNEL_DIFF;
    MgAuthoredComparison audit = {.provider = cetta_ranked_comparison_v2()};
    theory->authored = &audit;
    mg_budget_init(&budget, 100000);
    mg_check_init(&check, env, &budget, NULL);
    MgTm *result = NULL;
    assert(mg_infer_proof_lazy(&check, ctx, proof, &result) == MG_OK);
    assert(result == plain && audit.comparisons == 2 && audit.open == 2 && audit.agreed == 2);
    assert(audit.work && budget.work_used >= audit.work && !audit.deferred);

    uint64_t cut = audit.work - 1;
    audit = (MgAuthoredComparison){.provider = cetta_ranked_comparison_v2()};
    mg_budget_init(&budget, cut);
    mg_check_init(&check, env, &budget, NULL);
    assert(mg_infer_proof_lazy(&check, ctx, proof, &result) == MG_EXHAUSTED);
    assert(audit.comparisons == 2 && audit.agreed == 1 && budget.work_used <= cut);
    theory->authored = NULL;
    release_theory(theory);
}

#if PC_HEAD_EVIDENCE
typedef struct {
    CettaRankedHeadStepV1 steps[4];
    size_t count;
    uint64_t work;
} HeadReceipt;

static bool copy_head_receipt(void *raw, const CettaRankedHeadStepV1 *steps, size_t count, uint64_t work) {
    HeadReceipt *receipt = raw;
    assert(count == 4 && work);
    memcpy(receipt->steps, steps, sizeof receipt->steps);
    receipt->count = count;
    receipt->work = work;
    return true;
}

static void head_evidence(void) {
    MgTheory *theory = open_theory(MG_PROFILE_CUSTOM);
    MgStore *store = &theory->store;
    MgTp *alpha = mg_tp_var(store, 0), *prop = mg_tp_prop(store);
    MgTp *polytype = mg_tp_all(store, mg_tp_arr(store, alpha, alpha));
    MgTm *x = mg_tm_db(store, 0);
    uint32_t identity = name(store, "head-poly"), alias = name(store, "head-alias");
    const MgDecl *id = admit(theory, MG_ITEM_DEFINITION, identity, polytype,
                            mg_tm_tlam(store, mg_tm_lam(store, alpha, x)));
    const MgDecl *ref = admit(theory, MG_ITEM_DEFINITION, alias, polytype, mg_tm_name(store, identity));

    MgTpList *terms = mg_tplist_cons(store, alpha,
        mg_tplist_cons(store, mg_tp_arr(store, alpha, prop), NULL));
    MgTm *p = mg_tm_ap(store, mg_tm_db(store, 1), x);
    MgTm *implication = mg_tm_imp(store, p, p);
    MgTm *source = mg_tm_ap(store, mg_tm_tap(store, mg_tm_name(store, alias), prop), implication);
    MgCtx *ctx = mg_ctx(store, 1, terms,
        mg_tmlist_cons(store, source, mg_tmlist_cons(store, p, NULL)));
    MgEnv env = mg_theory_snapshot(theory);
    MgBudget budget;
    MgCheck check;
    MgComparisonView read = {.env = env};
    CettaRankedViewV1 view = mg_comparison_view(&read);
    const CettaRankedHeadProviderV1 *provider = cetta_ranked_head_v1();
    HeadReceipt receipt = {0};
    uint64_t work = 0;
    CettaRankedTermV1 input = {source, MG_VIEW_TM};
    assert(provider->observe(&view, "Tm", input, 100000, copy_head_receipt, &receipt, &work) ==
           CETTA_RANKED_READY_V1);
    assert(receipt.count == 4 && receipt.work == work);
    assert(receipt.steps[0].rule == CETTA_RANKED_HEAD_UNFOLD_V1 &&
           receipt.steps[0].spine_depth == 2 && receipt.steps[0].name == alias && receipt.steps[0].rank == ref->seq);
    assert(receipt.steps[1].rule == CETTA_RANKED_HEAD_UNFOLD_V1 &&
           receipt.steps[1].spine_depth == 2 && receipt.steps[1].name == identity && receipt.steps[1].rank == id->seq);
    assert(receipt.steps[2].rule == CETTA_RANKED_HEAD_TYPE_BETA_V1 && receipt.steps[2].spine_depth == 1);
    assert(receipt.steps[3].rule == CETTA_RANKED_HEAD_BETA_V1 && receipt.steps[3].spine_depth == 0);
    mg_budget_init(&budget, 100000);
    mg_check_init(&check, env, &budget, NULL);
    MgTm *result;
    assert(mg_replay_head_proposal(&check, ctx, source, receipt.steps, receipt.count, &result) == MG_OK);
    assert(result == implication && result == mg_whnf(&check, source));

    ++receipt.steps[0].rank;
    mg_check_init(&check, env, &budget, NULL);
    assert(mg_replay_head_proposal(&check, ctx, source, receipt.steps, receipt.count, &result) == MG_REFUSED);
    --receipt.steps[0].rank;
    ++receipt.steps[2].spine_depth;
    mg_check_init(&check, env, &budget, NULL);
    assert(mg_replay_head_proposal(&check, ctx, source, receipt.steps, receipt.count, &result) == MG_REFUSED);
    --receipt.steps[2].spine_depth;
    mg_check_init(&check, env, &budget, NULL);
    assert(mg_replay_head_proposal(&check, ctx, source, receipt.steps, 3, &result) == MG_REFUSED);
    HeadReceipt exhausted = {0};
    assert(provider->observe(&view, "Tm", input, 1, copy_head_receipt, &exhausted, &work) ==
           CETTA_RANKED_EXHAUSTED_V1 && !exhausted.count && work == 1);
    mg_budget_init(&budget, 1);
    mg_check_init(&check, env, &budget, NULL);
    assert(mg_replay_head_proposal(&check, ctx, source, receipt.steps, receipt.count, &result) ==
           MG_EXHAUSTED && !result && budget.work_used == 1);

    MgAuthoredComparison audit = {.provider = cetta_ranked_comparison_v2(), .head = provider};
    theory->kernel_mode = MG_KERNEL_DIFF;
    theory->authored = &audit;
    mg_budget_init(&budget, 100000);
    mg_check_init(&check, env, &budget, NULL);
    MgPf *use = mg_pf_pfap(store, mg_pf_hyp(store, 0), mg_pf_hyp(store, 1));
    assert(mg_infer_proof_lazy(&check, ctx, use, &result) == MG_OK && result == p);
    assert(audit.head_calls == 1 && audit.head_steps == 4 && !audit.head_deferred && audit.head_work);
    MgWitness apply = {.rule = MG_RULE_PROOF_APP};
    MgJudgment parents[] = {{.ctx = ctx, .prop = source}, {.ctx = ctx, .prop = p}}, concluded;
    assert(mg_step_lazy(&check, &apply, ctx, parents, 2, &concluded) == MG_OK);
    assert(concluded.ctx == ctx && concluded.prop == p && apply.domain == p);
    assert(audit.head_calls == 2 && audit.head_steps == 8 && !audit.head_deferred);

    mg_budget_init(&budget, receipt.work + 1);
    mg_check_init(&check, env, &budget, NULL);
    concluded = (MgJudgment){0};
    assert(mg_step_lazy(&check, &apply, ctx, parents, 2, &concluded) == MG_EXHAUSTED);
    assert(!concluded.prop && budget.work_used == budget.work_limit && theory->rev == env.rev);
    assert(audit.head_calls == 3 && audit.head_steps == 8 && audit.head_work == 3 * receipt.work);
    theory->authored = NULL;
    release_theory(theory);
}
#endif

static uint32_t identity_name(MgTheory *theory, MgTm *body) {
    MgCheck check;
    mg_check_init(&check, mg_theory_snapshot(theory), NULL, NULL);
    MgHash hash;
    char content[65];
    assert(mg_hash_identity(&check, body, 0, true, &hash) == MG_OK);
    mg_hash_hex(&hash, content);
    return name(&theory->store, content);
}

/* A valid pre-realization proof survives, while a later conversion through
 * the realized definition depends on the body it used. */
static void realization_withdrawal(void) {
    MgTheory *theory = open_theory(MG_PROFILE_EGAL);
    MgStore *store = &theory->store;
    MgTp *prop = mg_tp_prop(store);
    MgTm *x = mg_tm_db(store, 0);
    MgTm *truth = mg_tm_all(store, prop, mg_tm_imp(store, x, x));
    uint32_t base = identity_name(theory, truth);
    admit(theory, MG_ITEM_DEFINITION, base, prop, truth);
    MgTm *u = mg_tm_name(store, base);
    MgTm *body = mg_tm_imp(store, u, u);
    uint32_t parameter = identity_name(theory, body);
    assert(mg_theory_associate_parameter(theory, parameter, prop) == MG_OK);
    admit(theory, MG_ITEM_PARAMETER, parameter, prop, NULL);

    MgTm *p = mg_tm_name(store, parameter);
    MgPf *hyp = mg_pf_hyp(store, 0);
    MgItem old = {.kind = MG_ITEM_THEOREM, .name = name(store, "before"),
        .prop = mg_tm_imp(store, p, p), .proof = mg_pf_plam(store, p, hyp)};
    assert(mg_theory_admit(theory, NULL, &old, theory->rev, NULL) == MG_OK);
    const MgDecl *realized = admit(theory, MG_ITEM_DEFINITION, parameter, prop, body);

    MgItem later = {.kind = MG_ITEM_THEOREM, .name = name(store, "after"),
        .prop = p, .proof = mg_pf_plam(store, truth, hyp)};
    MgItem compiled = later;
    compiled.name = name(store, "after-native");
    theory->kernel_mode = MG_KERNEL_COMPILED;
    const MgDecl *compiled_decl;
    assert(mg_theory_admit(theory, NULL, &compiled, theory->rev, &compiled_decl) == MG_OK);
    assert(!mg_footprint_has(&compiled_decl->deps, base, MG_NS_TERM));

    theory->kernel_mode = MG_KERNEL_DIFF;
    MgAuthoredComparison audit = {.provider = cetta_ranked_comparison_v2()};
    theory->authored = &audit;
    const MgDecl *checked;
    assert(mg_theory_admit(theory, NULL, &later, theory->rev, &checked) == MG_OK);
    assert(audit.agreed && checked->known_axiom_count == 0 && checked->known_hole_count == 0);
    assert(mg_footprint_has(&checked->deps, base, MG_NS_TERM));
    theory->authored = NULL;

    MgEnv historical = mg_theory_snapshot(theory);
    assert(mg_theory_withdraw(theory, base, MG_NS_TERM) == MG_OK);
    MgEnv current = mg_theory_snapshot(theory);
    assert(mg_env_lookup_quiet(historical, later.name, MG_NS_KNOWN) == checked);
    assert(mg_env_lookup_quiet(historical, parameter, MG_NS_TERM) == realized);
    assert(mg_env_lookup_quiet(current, old.name, MG_NS_KNOWN));
    assert(mg_env_lookup_quiet(current, parameter, MG_NS_TERM)->kind == MG_DECL_PARAMETER);
    assert(!mg_env_lookup_quiet(current, later.name, MG_NS_KNOWN));
    assert(!mg_env_lookup_quiet(current, compiled.name, MG_NS_KNOWN));
    release_theory(theory);
}

/* Preserve the exact admitted prefix, including the source verdict. The
 * comparison uses the declaration view immediately before admission. */
static bool compare_document(FILE *out, const char *path, bool positioned) {
    MgLedger *ledger = mg_ledger_new();
    MgElabOptions options = {.theory = MG_PROFILE_EGAL, .kernel = true, .ledger = ledger,
        .theorem_work = 1000000000, .kernel_mode = MG_KERNEL_COMPILED};
    MgElab *elab = mg_elab_new(&options);
    assert(ledger && elab);
    char reason[1024] = {0}, summary[512] = {0};
    MgRunFile file = {path, false};
    MgRunStatus run = mg_run_files(elab, &file, 1, reason, sizeof reason);
    MgStatus finished = mg_elab_finish(elab, summary, sizeof summary);
    if (run != MG_RUN_OK || finished != MG_OK)
        fprintf(stderr, "%s admitted prefix: %s %s\n", path, reason, summary);

    MgTheory *theory = mg_elab_theory(elab);
    assert(theory);
    pthread_mutex_lock(&theory->lock);
    if (!positioned) {
        fputs("{\"document\":", out);
        write_string(out, path);
        fprintf(out, ",\"source-status\":%d,\"definitions\":[", run);
        size_t definitions = 0;
        for (uint64_t i = 0; i < theory->decl_len; ++i) {
            const MgDecl *d = theory->decls[i];
            if (d->ns != MG_NS_TERM || !d->def) continue;
            fprintf(out, "%s[%" PRIu64 ",%" PRIu64 ",%" PRIu64 ",", definitions++ ? "," : "",
                    d->seq, d->added_rev, d->removed_rev);
            quoted_name(out, &theory->store, d->name);
            fputc(',', out);
            write_term(out, &theory->store, d->type, NULL);
            fputc(',', out);
            write_term(out, &theory->store, NULL, d->def);
            fputc(']', out);
        }
        fputs("]}\n", out);
    }
    size_t theorems = 0, accepted = 0, nontrivial = 0;
    for (uint64_t i = 0; i < theory->decl_len; ++i) {
        const MgDecl *d = theory->decls[i];
        if (d->removed_rev != UINT64_MAX || d->kind != MG_DECL_THEOREM || !d->proof) continue;
        ++theorems;
        MgEnv snapshot = {theory, d->added_rev - 1};
        MgCheck check;
        MgBudget budget;
        mg_budget_init(&budget, 100000000);
        mg_check_init(&check, snapshot, &budget, NULL);
        MgTm *principal = NULL;
        MgStatus status = mg_infer_proof_lazy(&check, theory->store.ctx_empty, d->proof, &principal);
        if (status != MG_OK) {
            fprintf(stderr, "%s:%" PRIu64 " inference: %s\n", path, d->line, mg_status_name(status));
            continue;
        }
        if (positioned) {
#if defined(pc_TAG_PcCmpField_2) && defined(pc_TAG_PcCmpSpine_2)
            const MgName *name = mg_name_get(&theory->store, d->name);
            assert(name && name->len == strlen(name->text));
            if (compare_positioned(out, name->text, snapshot, theory->store.ctx_empty,
                                   principal, d->prop)) {
                ++accepted;
                nontrivial += principal != d->prop;
            }
#endif
            continue;
        }
        bool equal = false;
        size_t probes = 0;
        char *packet = NULL;
        size_t size = 0;
        FILE *observation = open_memstream(&packet, &size);
        assert(observation);
        status = megalodon_compare(snapshot, principal, d->prop, 10000000, &equal, &probes, observation);
        assert(fclose(observation) == 0);
        if (status == MG_OK && equal) {
            ++accepted;
            if (principal != d->prop) ++nontrivial;
        }
        fputs("{\"document\":", out);
        write_string(out, path);
        fputs(",\"name\":", out);
        quoted_name(out, &theory->store, d->name);
        fprintf(out, ",\"revision\":%" PRIu64 ",\"probes\":%zu,\"status\":", snapshot.rev, probes);
        write_string(out, mg_status_name(status));
        fputs(",\"source\":", out);
        write_term(out, &theory->store, NULL, principal);
        fputs(",\"claim\":", out);
        write_term(out, &theory->store, NULL, d->prop);
        fprintf(out, ",\"trace\":%s}\n", size ? packet : "null");
        free(packet);
    }
    pthread_mutex_unlock(&theory->lock);
    mg_elab_free(elab);
    mg_ledger_free(ledger);
    printf("%s: %zu/%zu authored comparisons, %zu distinct endpoints\n", path, accepted, theorems, nontrivial);
    return theorems && accepted == theorems;
}

#if defined(pc_TAG_PcCmpField_2) && defined(pc_TAG_PcCmpSpine_2)
typedef struct {
    FILE *out;
    const char *label;
    MgCheck *check;
    MgCtx *ctx;
    MgTm *source, *target;
    bool received;
} PositionedOutput;

#if PC_NAMED_SPINE
typedef struct {
    CettaRankedConversionReceiveV1 receive;
    void *receiver;
    CettaRankedConversionStepV1 *steps;
    size_t count, capacity;
    bool failed;
} PositionedExport;

static bool collect_export_step(void *raw, CettaRankedConversionStepV1 step, uint64_t work) {
    (void)work;
    PositionedExport *out = raw;
    if (out->count == out->capacity) {
        CettaRankedConversionStepV1 *larger = ranked_grow(out->steps, &out->capacity,
            out->count + 1, sizeof *out->steps);
        if (!larger) {
            out->failed = true;
            return false;
        }
        out->steps = larger;
    }
    out->steps[out->count++] = step;
    return true;
}

static bool export_positioned(void *raw, const CettaRankedStreamV1 *stream) {
    PositionedExport *out = raw;
    uint64_t work = 0;
    bool complete = stream->visit(stream->state, collect_export_step, raw, &work) ==
        CETTA_RANKED_READY_V1 && !out->failed && out->receive(out->receiver, out->steps, out->count, work);
    free(out->steps);
    return complete;
}
#endif

static CettaRankedStatusV1 observe_positioned(MgComparisonView *read, MgTm *a, MgTm *b,
        uint64_t allowance, CettaRankedConversionReceiveV1 receive, void *receiver,
        bool *equal, uint64_t *work) {
    CettaRankedTermV1 left = {a, MG_VIEW_TM}, right = {b, MG_VIEW_TM};
#if PC_NAMED_SPINE
    CettaRankedNamedViewV1 view = mg_comparison_named_view(read);
    PositionedExport out = {.receive = receive, .receiver = receiver};
    return cetta_ranked_stream_v1()->conversion(&view, "Tm", left, right, allowance,
                                                export_positioned, &out, equal, work);
#else
    CettaRankedViewV1 view = mg_comparison_view(read);
    return cetta_ranked_conversion_v1()->observe(&view, "Tm", left, right, allowance,
                                                receive, receiver, equal, work);
#endif
}

static bool receive_positioned(void *raw, const CettaRankedConversionStepV1 *steps,
                               size_t count, uint64_t work) {
    PositionedOutput *out = raw;
    if (out->received || mg_replay_scoped_comparison(
            out->check, out->ctx, out->source, out->target, steps, count) != MG_OK)
        return false;
    out->received = true;
    write_positioned_case(out->out, out->label, out->check->env, out->ctx,
                         out->source, out->target, steps, count, work);
    return true;
}

static bool compare_positioned(FILE *out, const char *label, MgEnv env,
                               MgCtx *ctx, MgTm *source, MgTm *target) {
    MgComparisonView read = {.env = env};
    MgBudget budget;
    mg_budget_init(&budget, 10000000u);
    MgCheck check;
    mg_check_init(&check, env, &budget, NULL);
    PositionedOutput proposal = {out, label, &check, ctx, source, target, false};
    MgStoreMark mark;
    if (!mg_store_mark(&env.theory->store, &mark)) return false;
    bool equal = false;
    uint64_t work = 0u;
    CettaRankedStatusV1 status = observe_positioned(&read, source, target, budget.work_limit,
        receive_positioned, &proposal, &equal, &work);
    if (!mg_store_release(&env.theory->store, &mark)) return false;
    return status == CETTA_RANKED_READY_V1 && equal && proposal.received;
}

typedef struct {
    CettaRankedConversionStepV1 steps[64];
    size_t count;
    uint64_t work;
} ScopedReceipt;

static bool copy_scoped_receipt(void *raw, const CettaRankedConversionStepV1 *steps,
                                 size_t count, uint64_t work) {
    ScopedReceipt *receipt = raw;
    assert(count <= sizeof receipt->steps / sizeof *receipt->steps && work && !receipt->work);
    if (count) memcpy(receipt->steps, steps, count * sizeof *steps);
    receipt->count = count;
    receipt->work = work;
    return true;
}

static CettaRankedStatusV1 observe_scoped(MgEnv read, MgTm *a, MgTm *b, uint64_t allowance,
                                         bool *equal, ScopedReceipt *receipt) {
    MgComparisonView source = {.env = read};
    uint64_t work = 0;
    *receipt = (ScopedReceipt){0};
    return observe_positioned(&source, a, b, allowance, copy_scoped_receipt, receipt, equal, &work);
}

static void check_scoped_receipt(MgEnv env, MgCtx *ctx, MgTm *a, MgTm *b,
                                 const ScopedReceipt *receipt, MgStatus expected) {
    MgBudget budget;
    mg_budget_init(&budget, 100000);
    MgCheck check;
    mg_check_init(&check, env, &budget, NULL);
    assert(mg_replay_scoped_comparison(&check, ctx, a, b, receipt->steps, receipt->count) == expected);
}

static void scoped_evidence(FILE *out) {
    MgTheory *theory = open_theory(MG_PROFILE_CUSTOM);
    MgStore *store = &theory->store;
    MgTp *prop = mg_tp_prop(store);
    MgTp *function = mg_tp_arr(store, prop, prop);
    MgTm *x = mg_tm_db(store, 0), *f = mg_tm_db(store, 1);
    MgTm *identity = mg_tm_lam(store, prop, x);
    MgTm *redex = mg_tm_ap(store, identity, x);
    MgTm *a = mg_tm_all(store, prop, mg_tm_ap(store, mg_tm_ap(store, f, redex), redex));
    MgTm *b = mg_tm_all(store, prop, mg_tm_ap(store, mg_tm_ap(store, f, x), x));
    MgCtx *ctx = mg_ctx(store, 0, mg_tplist_cons(store, mg_tp_arr(store, prop, function), NULL), NULL);
    MgEnv env = mg_theory_snapshot(theory);
    bool equal;
    ScopedReceipt receipt;
    assert(observe_scoped(env, a, b, 100000, &equal, &receipt) == CETTA_RANKED_READY_V1 && equal);
    size_t betas = 0, spine = 0;
    for (size_t i = 0; i < receipt.count; ++i) {
        const CettaRankedConversionStepV1 *step = &receipt.steps[i];
        betas += step->op == CETTA_RANKED_CONVERSION_HEAD_V1 &&
                 step->action.head.step.rule == CETTA_RANKED_HEAD_BETA_V1;
        spine += step->op == CETTA_RANKED_CONVERSION_FUNCTION_V1;
    }
    assert(betas == 2 && spine == 1);
    assert(receipt.steps[0].op == CETTA_RANKED_CONVERSION_FIELD_V1 &&
           receipt.steps[0].action.field.slot == 1 &&
           receipt.steps[0].action.field.binder == CETTA_RANKED_TERM_BINDER_V1);
    check_scoped_receipt(env, ctx, a, b, &receipt, MG_OK);
    if (out) write_positioned_case(out, "repeated-redex", env, ctx, a, b,
                                    receipt.steps, receipt.count, receipt.work);
    check_scoped_receipt(env, store->ctx_empty, a, b, &receipt, MG_REFUSED);
    receipt.steps[0].action.field.slot = 0;
    check_scoped_receipt(env, ctx, a, b, &receipt, MG_REFUSED);
    assert(observe_scoped(env, a, b, 1, &equal, &receipt) == CETTA_RANKED_EXHAUSTED_V1 && !receipt.work);

    MgTm *neutral_function = mg_tm_db(store, 0);
    a = mg_tm_ap(store, neutral_function, mg_tm_lam(store, prop, mg_tm_imp(store, redex, x)));
    b = mg_tm_ap(store, neutral_function, mg_tm_lam(store, prop, mg_tm_imp(store, x, x)));
    ctx = mg_ctx(store, 0, mg_tplist_cons(store, mg_tp_arr(store, function, prop), NULL), NULL);
    assert(observe_scoped(env, a, b, 100000, &equal, &receipt) == CETTA_RANKED_READY_V1 && equal);
    assert(receipt.count >= 2 && receipt.steps[0].op == CETTA_RANKED_CONVERSION_FIELD_V1 &&
           receipt.steps[0].action.field.slot == 1 && !receipt.steps[0].action.field.binder);
    assert(receipt.steps[1].op == CETTA_RANKED_CONVERSION_FIELD_V1 && receipt.steps[1].action.field.slot == 1 &&
           receipt.steps[1].action.field.binder == CETTA_RANKED_TERM_BINDER_V1);
    check_scoped_receipt(env, ctx, a, b, &receipt, MG_OK);
    if (out) write_positioned_case(out, "named-lambda-body", env, ctx, a, b,
                                    receipt.steps, receipt.count, receipt.work);

    ctx = mg_ctx(store, 0, mg_tplist_cons(store, function,
        mg_tplist_cons(store, mg_tp_arr(store, function, prop), NULL)), NULL);
    a = mg_tm_ap(store, f, x);
    b = mg_tm_ap(store, f, mg_tm_lam(store, prop, mg_tm_ap(store, f, x)));
    assert(observe_scoped(env, a, b, 100000, &equal, &receipt) == CETTA_RANKED_READY_V1 && equal);
    check_scoped_receipt(env, ctx, a, b, &receipt, MG_OK);
    size_t eta = 0;
    while (eta < receipt.count && receipt.steps[eta].op != CETTA_RANKED_CONVERSION_ETA_V1) ++eta;
    assert(eta < receipt.count && !receipt.steps[eta].action.eta.right);
    if (out) write_positioned_case(out, "term-eta", env, ctx, a, b,
                                    receipt.steps, receipt.count, receipt.work);
    receipt.steps[eta].action.eta.right = true;
    check_scoped_receipt(env, ctx, a, b, &receipt, MG_REFUSED);

    MgTm *p = mg_tm_all(store, prop, x), *q = mg_tm_all(store, prop, mg_tm_imp(store, x, x));
    MgTp *alpha = mg_tp_var(store, 0), *poly = mg_tp_all(store, mg_tp_arr(store, alpha, alpha));
    uint32_t parameter = name(store, "polymorphic-function");
    assert(mg_theory_associate_parameter(theory, parameter, poly) == MG_OK);
    admit(theory, MG_ITEM_PARAMETER, parameter, poly, NULL);
    MgTm *neutral = mg_tm_name(store, parameter);
    MgTm *expanded = mg_tm_tlam(store, mg_tm_tap(store, neutral, alpha));
    a = mg_tm_ap(store, mg_tm_tap(store, neutral, prop), p);
    b = mg_tm_ap(store, mg_tm_tap(store, expanded, prop), p);
    env = mg_theory_snapshot(theory);
    assert(observe_scoped(env, a, b, 100000, &equal, &receipt) == CETTA_RANKED_READY_V1 && equal);
    check_scoped_receipt(env, store->ctx_empty, a, b, &receipt, MG_OK);
    if (out) write_positioned_case(out, "type-application", env, store->ctx_empty, a, b,
                                    receipt.steps, receipt.count, receipt.work);
    /* A type-eta witness below an application accepts in the same context
     * as the generated type-beta witness. */
    receipt = (ScopedReceipt){.steps = {
        {.op = CETTA_RANKED_CONVERSION_FUNCTION_V1},
        {.op = CETTA_RANKED_CONVERSION_FUNCTION_V1},
        {.op = CETTA_RANKED_CONVERSION_ETA_V1, .action.eta = {.binder = CETTA_RANKED_TYPE_BINDER_V1}},
        {.op = CETTA_RANKED_CONVERSION_RETURN_V1, .action.return_count = 3},
    }, .count = 4};
    check_scoped_receipt(env, store->ctx_empty, a, b, &receipt, MG_OK);
    if (out) write_positioned_case(out, "type-eta", env, store->ctx_empty, a, b,
                                    receipt.steps, receipt.count, receipt.work);
    ctx = mg_ctx(store, 0, mg_tplist_cons(store, poly, NULL), NULL);
    check_scoped_receipt(env, ctx, a, b, &receipt, MG_REFUSED);
    MgTm *unprotected = mg_tm_tap(store, mg_tm_tlam(store, x), prop);
    ctx = mg_ctx(store, 0, mg_tplist_cons(store, prop, NULL), mg_tmlist_cons(store, unprotected, NULL));
    check_scoped_receipt(env, ctx, a, b, &receipt, MG_REFUSED);
    receipt.steps[3].action.return_count = 4;
    check_scoped_receipt(env, store->ctx_empty, a, b, &receipt, MG_REFUSED);
    receipt.count = 3;
    check_scoped_receipt(env, store->ctx_empty, a, b, &receipt, MG_REFUSED);

    uint32_t constant = name(store, "constant-proposition");
    admit(theory, MG_ITEM_DEFINITION, constant, function, mg_tm_lam(store, prop, p));
    MgTm *defined = mg_tm_name(store, constant);
    a = mg_tm_ap(store, defined, mg_tm_ap(store, identity, p));
    b = mg_tm_ap(store, defined, q);
    env = mg_theory_snapshot(theory);
    assert(observe_scoped(env, a, b, 100000, &equal, &receipt) == CETTA_RANKED_READY_V1 && equal);
    size_t firings = 0;
    for (size_t i = 0; i < receipt.count; ++i)
        firings += receipt.steps[i].op == CETTA_RANKED_CONVERSION_HEAD_V1;
    assert(firings == 4);
    check_scoped_receipt(env, store->ctx_empty, a, b, &receipt, MG_OK);
    if (out) write_positioned_case(out, "shared-head-retry", env, store->ctx_empty, a, b,
                                    receipt.steps, receipt.count, receipt.work);
    assert(receipt.steps[0].op == CETTA_RANKED_CONVERSION_HEAD_V1 &&
           receipt.steps[0].action.head.step.rule == CETTA_RANKED_HEAD_UNFOLD_V1);
    ++receipt.steps[0].action.head.step.rank;
    check_scoped_receipt(env, store->ctx_empty, a, b, &receipt, MG_REFUSED);
    assert(observe_scoped(env, p, q, 100000, &equal, &receipt) == CETTA_RANKED_READY_V1 &&
           !equal && !receipt.work);

    /* The same open type node occurs outside and inside a term binder.
     * Its type index is zero in both places, but its unified distance differs. */
    MgTp *endomorphism = mg_tp_arr(store, alpha, alpha);
    MgTp *predicate_type = mg_tp_all(store, mg_tp_arr(store, endomorphism, prop));
    MgTp *combine_type = mg_tp_all(store, mg_tp_arr(store, alpha, endomorphism));
    uint32_t predicate = name(store, "type-shared-predicate"), combine = name(store, "type-shared-combine");
    assert(mg_theory_associate_parameter(theory, predicate, predicate_type) == MG_OK);
    assert(mg_theory_associate_parameter(theory, combine, combine_type) == MG_OK);
    admit(theory, MG_ITEM_PARAMETER, predicate, predicate_type, NULL);
    admit(theory, MG_ITEM_PARAMETER, combine, combine_type, NULL);
    MgTm *test = mg_tm_tap(store, mg_tm_name(store, predicate), alpha);
    MgTm *binary = mg_tm_tap(store, mg_tm_name(store, combine), alpha);
    MgTm *redex_in_scope = mg_tm_ap(store, mg_tm_lam(store, alpha, x), x);
    MgTm *body_a = mg_tm_ap(store, mg_tm_ap(store, binary, redex_in_scope), x);
    MgTm *body_b = mg_tm_ap(store, mg_tm_ap(store, binary, x), x);
    a = mg_tm_tall(store, mg_tm_ap(store, test, mg_tm_lam(store, alpha, body_a)));
    b = mg_tm_tall(store, mg_tm_ap(store, test, mg_tm_lam(store, alpha, body_b)));
    env = mg_theory_snapshot(theory);
    assert(observe_scoped(env, a, b, 100000, &equal, &receipt) == CETTA_RANKED_READY_V1 && equal);
    check_scoped_receipt(env, store->ctx_empty, a, b, &receipt, MG_OK);
    if (out) write_positioned_case(out, "shared-type-below-binder", env, store->ctx_empty, a, b,
                                    receipt.steps, receipt.count, receipt.work);
    uint64_t threshold = receipt.work;
    assert(threshold > 1);
    assert(observe_scoped(env, a, b, threshold, &equal, &receipt) == CETTA_RANKED_READY_V1 && equal &&
           receipt.work == threshold);
    assert(observe_scoped(env, a, b, threshold - 1, &equal, &receipt) == CETTA_RANKED_EXHAUSTED_V1 &&
           !equal && !receipt.work);
    release_theory(theory);
}

#if PC_NAMED_SPINE
static bool aliased_port(const void *read, const char *sort, const char *ctor,
                         const char *name, CettaRankedPortV1 *out) {
    if (!mg_comparison_port(read, sort, ctor, name, out)) return false;
    if (!strcmp(ctor, "App")) out->slot = 0;
    return true;
}

static bool wrong_binder_port(const void *read, const char *sort, const char *ctor,
                              const char *name, CettaRankedPortV1 *out) {
    if (!mg_comparison_port(read, sort, ctor, name, out)) return false;
    if (!strcmp(ctor, "Lam") && !strcmp(name, "body")) out->binder_sort = "Tp";
    return true;
}

static bool missing_port(const void *read, const char *sort, const char *ctor,
                          const char *name, CettaRankedPortV1 *out) {
    return (strcmp(ctor, "Lam") || strcmp(name, "domain")) &&
        mg_comparison_port(read, sort, ctor, name, out);
}

static void named_port_controls(void) {
    MgTheory *theory = open_theory(MG_PROFILE_CUSTOM);
    MgStore *store = &theory->store;
    MgTp *prop = mg_tp_prop(store);
    MgTm *x = mg_tm_db(store, 0), *truth = mg_tm_all(store, prop, mg_tm_imp(store, x, x));
    MgTm *redex = mg_tm_ap(store, mg_tm_lam(store, prop, x), truth);
    MgComparisonView source = {.env = mg_theory_snapshot(theory)};
    CettaRankedNamedViewV1 view = mg_comparison_named_view(&source);
    CettaRankedTermV1 a = {redex, MG_VIEW_TM}, b = {truth, MG_VIEW_TM};
    const CettaRankedNamedProviderV1 *provider = cetta_ranked_named_v1();
    static const CettaRankedPortLookupV1 invalid[] = {aliased_port, wrong_binder_port, missing_port};
    for (size_t i = 0; i < sizeof invalid / sizeof *invalid; ++i) {
        view.port = invalid[i];
        bool equal = true;
        uint64_t work;
        ScopedReceipt receipt = {0};
        assert(provider->conversion(&view, "Tm", a, b, 100000, copy_scoped_receipt, &receipt,
                                    &equal, &work) == CETTA_RANKED_WRONG_LAYOUT_V1);
        assert(!equal && !receipt.work && work > 0);
    }
    release_theory(theory);
}

typedef struct {
    MgStatus status;
    uint64_t spent, producer;
    size_t checked, steps;
    bool equal, supported;
} ReceiptCheck;

static ReceiptCheck check_authored_budget(MgTheory *theory, MgTm *a, MgTm *b, uint32_t dependency,
    const CettaRankedStreamProviderV1 *stream, uint64_t allowance) {
    MgStore *store = &theory->store;
    MgStoreMark mark;
    assert(mg_store_mark(store, &mark));
    MgBudget budget;
    mg_budget_init(&budget, allowance);
    MgFootprint support;
    mg_footprint_init(&support);
    MgCheck check;
    mg_check_init(&check, mg_theory_snapshot(theory), &budget, &support);
    MgAuthoredComparison audit = {.named = cetta_ranked_named_v1(), .streams = stream};
    theory->authored = &audit;
    bool equal = false;
    MgStatus status = mg_conv_scoped(&check, store->ctx_empty, a, b, &equal);
    theory->authored = NULL;
    bool supported = mg_footprint_has(&support, dependency, MG_NS_TERM);
    mg_footprint_free(&support);
    assert(mg_store_release(store, &mark));
    return (ReceiptCheck){status, budget.work_used, audit.work, audit.conversion_checked,
                          audit.conversion_steps, equal, supported};
}

typedef struct {
    size_t delivered;
    uint64_t work;
    CettaRankedStatusV1 status;
} DeclinedProjection;

static bool decline_step(void *raw, CettaRankedConversionStepV1 step, uint64_t work) {
    (void)step;
    (void)work;
    DeclinedProjection *result = raw;
    ++result->delivered;
    return false;
}

static bool decline_projection(void *raw, const CettaRankedStreamV1 *stream) {
    DeclinedProjection *result = raw;
    result->status = stream->visit(stream->state, decline_step, raw, &result->work);
    return false;
}

typedef struct {
    CettaRankedStreamStepV1 receive;
    void *receiver;
    bool first;
} WrongPosition;

static bool misplace_step(void *raw, CettaRankedConversionStepV1 step, uint64_t work) {
    WrongPosition *control = raw;
    if (control->first) {
        control->first = false;
        step = (CettaRankedConversionStepV1){.op = CETTA_RANKED_CONVERSION_RETURN_V1,
                                             .action.return_count = 1};
    }
    return control->receive(control->receiver, step, work);
}

static CettaRankedStatusV1 visit_wrong_position(void *raw, CettaRankedStreamStepV1 receive,
                                                void *receiver, uint64_t *work) {
    const CettaRankedStreamV1 *source = raw;
    if (!receive) return source->visit(source->state, NULL, NULL, work);
    WrongPosition control = {.receive = receive, .receiver = receiver, .first = true};
    return source->visit(source->state, misplace_step, &control, work);
}

typedef struct {
    CettaRankedStreamReceiveV1 receive;
    void *receiver;
} WrongPositionReply;

static bool offer_wrong_position(void *raw, const CettaRankedStreamV1 *stream) {
    const WrongPositionReply *reply = raw;
    CettaRankedStreamV1 source = *stream;
    CettaRankedStreamV1 changed = {&source, source.search_work, visit_wrong_position};
    return reply->receive(reply->receiver, &changed);
}

static CettaRankedStatusV1 conversion_wrong_position(const CettaRankedNamedViewV1 *view,
    const char *sort, CettaRankedTermV1 left, CettaRankedTermV1 right, uint64_t limit,
    CettaRankedStreamReceiveV1 receive, void *receiver, bool *equal, uint64_t *work) {
    WrongPositionReply reply = {receive, receiver};
    return cetta_ranked_stream_v1()->conversion(view, sort, left, right, limit,
                                                offer_wrong_position, &reply, equal, work);
}

static void streamed_evidence_controls(void) {
    MgTheory *theory = open_theory(MG_PROFILE_CUSTOM);
    MgStore *store = &theory->store;
    MgTp *prop = mg_tp_prop(store);
    MgTm *x = mg_tm_db(store, 0), *truth = mg_tm_all(store, prop, mg_tm_imp(store, x, x));
    uint32_t def = name(store, "stream-identity");
    admit(theory, MG_ITEM_DEFINITION, def, mg_tp_arr(store, prop, prop), mg_tm_lam(store, prop, x));
    MgTm *redex = mg_tm_ap(store, mg_tm_name(store, def), truth);
    uint64_t revision = theory->rev;
    const CettaRankedStreamProviderV1 *stream = cetta_ranked_stream_v1();
    ReceiptCheck full = check_authored_budget(theory, redex, truth, def, NULL, 100000);
    assert(full.status == MG_OK && full.checked == 1 && full.steps >= 2 && full.supported && full.equal);
    assert(full.producer > 1 && full.spent > full.producer + 1);
    uint64_t bounds[] = {full.producer - 1, full.producer, full.spent - 1, full.spent};
    for (size_t i = 0; i < sizeof bounds / sizeof *bounds; ++i) {
        ReceiptCheck buffered = check_authored_budget(theory, redex, truth, def, NULL, bounds[i]);
        ReceiptCheck streamed = check_authored_budget(theory, redex, truth, def, stream, bounds[i]);
        bool success = bounds[i] == full.spent;
        assert(streamed.status == (success ? MG_OK : MG_EXHAUSTED));
        assert(streamed.status == buffered.status && streamed.spent == bounds[i] && streamed.spent == buffered.spent);
        assert(streamed.producer == buffered.producer && streamed.steps == buffered.steps);
        assert(streamed.checked == success && streamed.equal == success && streamed.supported == success);
        assert(theory->rev == revision);
    }

    MgComparisonView read = {.env = mg_theory_snapshot(theory)};
    CettaRankedNamedViewV1 view = mg_comparison_named_view(&read);
    CettaRankedTermV1 left = {redex, MG_VIEW_TM}, right = {truth, MG_VIEW_TM};
    DeclinedProjection refused = {0};
    bool equal;
    uint64_t work;
    assert(stream->conversion(&view, "Tm", left, right, full.producer, decline_projection, &refused,
                               &equal, &work) == CETTA_RANKED_UNAVAILABLE_V1);
    assert(refused.status == CETTA_RANKED_READY_V1 && refused.delivered == 1 && !equal && work == refused.work);
    refused = (DeclinedProjection){0};
    assert(stream->conversion(&view, "Tm", left, right, full.producer - 1, decline_projection, &refused,
                               &equal, &work) == CETTA_RANKED_EXHAUSTED_V1);
    assert(refused.status == CETTA_RANKED_EXHAUSTED_V1 && refused.delivered == 1 && !equal && work == refused.work);

    const CettaRankedStreamProviderV1 wrong = {.abi_version = 1u, .conversion = conversion_wrong_position};
    ReceiptCheck invalid = check_authored_budget(theory, redex, truth, def, &wrong, 100000);
    assert(invalid.status == MG_REFUSED && !invalid.equal && !invalid.supported && !invalid.checked);
    assert(invalid.producer == full.producer);
    for (size_t i = 0; i < 2; ++i) {
        ReceiptCheck cut = check_authored_budget(theory, redex, truth, def, &wrong, bounds[i]);
        assert(cut.status == MG_EXHAUSTED && cut.spent == bounds[i] && !cut.supported && !cut.checked);
    }
    release_theory(theory);
}
#endif
#endif

int main(int argc, char **argv) {
    if (argc >= 3 && !strcmp(argv[1], "--positioned")) {
#if defined(pc_TAG_PcCmpField_2) && defined(pc_TAG_PcCmpSpine_2)
#if PC_NAMED_SPINE
        named_port_controls();
        streamed_evidence_controls();
#endif
        FILE *out = fopen(argv[2], "w");
        assert(out);
        identity_comparison(NULL, out);
        scoped_evidence(out);
        bool passed = true;
        for (int i = 3; i < argc; ++i)
            if (!compare_document(out, argv[i], true)) passed = false;
        assert(fclose(out) == 0);
        return passed ? 0 : 1;
#else
        return 2;
#endif
    }
    if (argc >= 4 && !strcmp(argv[1], "--corpus")) {
        FILE *out = fopen(argv[2], "w");
        assert(out);
        bool passed = true;
        for (int i = 3; i < argc; ++i)
            if (!compare_document(out, argv[i], false)) passed = false;
        assert(fclose(out) == 0);
        return passed ? 0 : 1;
    }
    assert(argc == 2);
    FILE *trace = fopen(argv[1], "w");
    assert(trace);
    identity_comparison(trace, NULL);
    realization(trace);
    open_comparison();
#if PC_HEAD_EVIDENCE
    head_evidence();
#endif
#if defined(pc_TAG_PcCmpField_2) && defined(pc_TAG_PcCmpSpine_2)
    scoped_evidence(NULL);
#endif
    realization_withdrawal();
    fputs("}\n", trace);
    assert(fclose(trace) == 0);
    puts("Authored comparison read the live Megalodon store at the selected revision");
    return 0;
}
