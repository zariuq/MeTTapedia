#include "relational.h"
#include "tcalc_calls.h"
#include "tcalc_engine.h"

#include <assert.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

extern tc_call_rule *relational_reference(tr_ctx *, size_t *);
extern int relational_reference_judgment(const char *);

typedef struct {
    tr_ctx *terms;
    tr_state *state;
    tc_call_rule *rules;
    size_t nrules;
} Reference;

static tc_call_report run(Reference ref, const char *name, const char *input) {
    int judgment = relational_reference_judgment(name);
    assert(judgment >= 0);
    return tc_run_admission(ref.state, ref.rules, ref.nrules, (uint32_t)judgment,
                            tc_parse_sexpr(ref.terms, input), 400u, NULL);
}

static const tc_call_evidence *root(const tc_call_report *report) {
    assert(report->verdict == TR_ADMITTED && report->nanswers == 1u);
    return &report->evidence[report->answers[0] - 1u];
}

static tr_occ add(Reference ref, const char *label) {
    tr_make make = {.label = tc_parse_sexpr(ref.terms, label)};
    tr_firing post = {.makes = &make, .nmakes = 1u};
    tr_occ id;
    tr_result result = {.made = &id};
    assert(tr_fire(ref.state, &post, &result) == TR_ADMITTED);
    return id;
}

static size_t live_count(Reference ref, const char *label_text) {
    tr_term expected = tc_parse_sexpr(ref.terms, label_text), label;
    size_t count = 0;
    for (tr_occ id = 0; (id = tr_next_present(ref.state, id, &label));)
        count += label == expected;
    return count;
}

static tr_perm publish_only(uint32_t space, void *unused) {
    (void)space;
    (void)unused;
    tr_perm rights = tr_perm_all();
    rights.receive = false;
    return rights;
}

static bool save(relational_Ctx *native, Reference ref) {
    TbTerm a = tb_sym_intern(&native->S, "A");
    TbTerm first = tb_sym_intern(&native->S, "First");
    TbTerm second = tb_sym_intern(&native->S, "Second");
    tr_firing_ext denied = {.rights = publish_only};
    int judgment = relational_reference_judgment("save");
    assert(judgment >= 0);
    assert(relational_act_save(native, a, TB_INT(0), first));
    tc_call_report initial = tc_run_admission(ref.state, ref.rules, ref.nrules, (uint32_t)judgment,
        tc_parse_sexpr(ref.terms, "(arguments A 0 First)"), 400u, &denied);
    assert(root(&initial)->nparents == 1u && initial.commit.nmade == 1u);
    assert(initial.commit.nreplaced == 0u && initial.commit.before < initial.commit.after);
    tr_occ prior = initial.commit.made[0];
    uint64_t cut = initial.commit.after;
    tc_call_report_free(&initial);

    tc_call_report blocked = tc_run_admission(ref.state, ref.rules, ref.nrules, (uint32_t)judgment,
        tc_parse_sexpr(ref.terms, "(arguments A 0 Second)"), 400u, &denied);
    assert(blocked.verdict == TR_REFUSED && blocked.commit.nmade == 0u);
    assert(tr_state_revision(ref.state) == cut && tr_present(ref.state, prior, NULL));
    tc_call_report_free(&blocked);

    assert(relational_act_save(native, a, TB_INT(0), second));
    tc_call_report updated = run(ref, "save", "(arguments A 0 Second)");
    const tc_call_evidence *result = root(&updated);
    assert(result->nparents == 1u);
    const tc_call_evidence *child = &updated.evidence[result->parents[0] - 1u];
    assert(child->nparents == 2u && child->parents[0] == child->parents[1]);
    assert(updated.commit.before == cut && updated.commit.after > cut && updated.commit.nmade == 1u);
    assert(updated.commit.nreplaced == 1u && updated.commit.replaced[0] == prior);
    assert(!tr_present(ref.state, prior, NULL) && tr_present(ref.state, updated.commit.made[0], NULL));
    tc_call_report_free(&updated);

    assert(tb_map_get(&native->map_published, TB_INT(0)) == second);
    size_t obsolete = live_count(ref, "(published 0 First)");
    size_t current = live_count(ref, "(published 0 Second)");
    printf("Repeated save leaves %zu old and %zu new reference cells at the written map key.\n",
           obsolete, current);
    return obsolete == 0u && current == 1u;
}

static void replace_and_merge(relational_Ctx *native, Reference ref) {
    TbTerm first = tb_sym_intern(&native->S, "First");
    TbTerm second = tb_sym_intern(&native->S, "Second");
    TbTerm yes = tb_sym_intern(&native->S, "yes");
    tb_map_put(&native->map_slot, TB_INT(1), first);
    tb_map_put(&native->map_slot, TB_INT(2), first);
    tb_map_put(&native->map_permit, TB_INT(1), yes);
    tr_occ left = add(ref, "(slot 1 First)");
    tr_occ right = add(ref, "(slot 2 First)");
    tr_occ permit = add(ref, "(permit 1 yes)");

    assert(relational_act_cmd_replace(native, TB_INT(1), second));
    tc_call_report replaced = run(ref, "cmd-replace", "(arguments 1 Second)");
    const tc_call_evidence *proof = root(&replaced);
    assert(proof->nreads == 2u && proof->reads[0] == left && proof->reads[1] == permit);
    assert(!tr_present(ref.state, left, NULL) && tr_present(ref.state, permit, NULL));
    assert(replaced.commit.nreplaced == 0u && replaced.commit.nmade == 2u);
    tr_occ published_step = replaced.commit.made[1];
    tc_call_report_free(&replaced);

    /* Two reads of the same key cannot authorize two linear takes. */
    uint64_t before = tr_state_revision(ref.state);
    assert(!relational_act_cmd_merge(native, TB_INT(1), TB_INT(1), first));
    tc_call_report alias = run(ref, "cmd-merge", "(arguments 1 1 First)");
    assert(alias.verdict == TR_REFUSED && tr_state_revision(ref.state) == before);
    assert(alias.commit.nmade == 0u && alias.commit.nreplaced == 0u);
    tc_call_report_free(&alias);

    assert(relational_act_cmd_merge(native, TB_INT(1), TB_INT(2), first));
    tc_call_report merged = run(ref, "cmd-merge", "(arguments 1 2 First)");
    proof = root(&merged);
    assert(proof->nreads == 2u && proof->reads[0] != right && proof->reads[1] == right);
    assert(!tr_present(ref.state, proof->reads[0], NULL) && !tr_present(ref.state, right, NULL));
    assert(merged.commit.nreplaced == 1u && merged.commit.replaced[0] == published_step);
    tc_call_report_free(&merged);

    assert(live_count(ref, "(slot 1 First)") == 1u && live_count(ref, "(slot 2 First)") == 0u);
    assert(tb_map_get(&native->map_slot, TB_INT(1)) == first);
    assert(tb_map_get(&native->map_slot, TB_INT(2)) == TB_NONE);
    puts("Replace kept its permit and merge consumed two distinct occurrences in premise order.");
}

static void show_occ(FILE *journal, Reference ref, tr_occ id, tr_term atom) {
    uint32_t space;
    assert(tr_occ_space(ref.state, id, &space));
    fprintf(journal, " (occ %" PRIu64 " %u ", (uint64_t)id, space);
    tc_print_sexpr(journal, ref.terms, atom);
    fputc(')', journal);
}

static void show_state(FILE *journal, Reference ref, const char *label) {
    fprintf(journal, "(%s", label);
    tr_term atom;
    for (tr_occ id = 0; (id = tr_next_present(ref.state, id, &atom));)
        show_occ(journal, ref, id, atom);
    fputs(")\n", journal);
}

static void show_commit(FILE *journal, Reference ref, const tc_call_report *report) {
    const tc_call_evidence *proof = root(report);
    fprintf(journal, "(published-cut %" PRIu64 " %" PRIu64 ")\n", report->commit.before, report->commit.after);
    fputs("(command batch ", journal);
    tc_print_sexpr(journal, ref.terms, proof->input);
    fputs(")\n", journal);
    fputs("(reads", journal);
    for (size_t i = 0; i < proof->nreads; ++i) fprintf(journal, " %" PRIu64, (uint64_t)proof->reads[i]);
    fputs(")\n(proposal ", journal);
    tc_print_sexpr(journal, ref.terms, proof->output);
    fputs(")\n(replaced", journal);
    for (size_t i = 0; i < report->commit.nreplaced; ++i)
        fprintf(journal, " %" PRIu64, (uint64_t)report->commit.replaced[i]);
    fputs(")\n(made", journal);
    for (size_t i = 0; i < report->commit.nmade; ++i) {
        tr_term atom;
        assert(tr_present(ref.state, report->commit.made[i], &atom));
        show_occ(journal, ref, report->commit.made[i], atom);
    }
    fputs(")\n", journal);
    show_state(journal, ref, "exit");
}

static void check_batch(relational_Ctx *native, Reference ref, FILE *journal) {
    TbTerm last = tb_sym_intern(&native->S, "Third");
    tr_occ old = add(ref, "(slot 4 First)");
    tb_map_put(&native->map_slot, TB_INT(4), tb_sym_intern(&native->S, "First"));

    uint32_t other_space = 7u;
    tr_make make = {.label = tc_parse_sexpr(ref.terms, "(slot 4 Other)")};
    tr_firing post = {.makes = &make, .nmakes = 1u};
    tr_firing_ext elsewhere = {.make_spaces = &other_space};
    tr_occ neighbour;
    tr_result created = {.made = &neighbour};
    assert(tr_fire_ext(ref.state, &post, &elsewhere, &created) == TR_ADMITTED);

    if (journal) {
        fprintf(journal, "(captured-cut %" PRIu64 ")\n", tr_state_revision(ref.state));
        show_state(journal, ref, "entry");
    }

    assert(relational_act_batch(native, TB_INT(4)));
    tc_call_report report = run(ref, "batch", "(arguments 4)");
    assert(root(&report)->nreads == 1u && root(&report)->reads[0] == old);
    assert(report.commit.nreplaced == 1u && report.commit.replaced[0] == old && report.commit.nmade == 2u);
    assert(!tr_present(ref.state, old, NULL) && tr_present(ref.state, neighbour, NULL));
    assert(live_count(ref, "(slot 4 Third)") == 1u && live_count(ref, "(visited (tuple-2 4 Third) ok)") == 1u);
    assert(tb_map_get(&native->map_slot, TB_INT(4)) == last);
    TbTerm set_key = tb_mk2(&native->S, relational_TAG_tuple_2_2, TB_INT(4), last);
    assert(tb_map_get(&native->map_visited, set_key) == tb_sym_intern(&native->S, "ok"));
    if (journal) show_commit(journal, ref, &report);
    tc_call_report_free(&report);
    puts("A multi-write firing kept its last map value, one set fact, and the other space's cell.");

    const uint32_t destinations[] = {TR_SPACE_DEFAULT, 7u, TR_SPACE_DEFAULT, TR_SPACE_DEFAULT};
    tr_firing_ext across = {.make_spaces = destinations};
    int judgment = relational_reference_judgment("batch");
    assert(judgment >= 0);
    report = tc_run_admission(ref.state, ref.rules, ref.nrules, (uint32_t)judgment,
        tc_parse_sexpr(ref.terms, "(arguments 4)"), 400u, &across);
    (void)root(&report);
    assert(report.commit.nmade == 3u && report.commit.nreplaced == 3u);
    uint32_t selected;
    for (size_t i = 0; i < report.commit.nmade; ++i)
        assert(tr_occ_space(ref.state, report.commit.made[i], &selected) && selected == destinations[i]);
    assert(live_count(ref, "(slot 4 Third)") == 2u);
    tc_call_report_free(&report);
    puts("Same-key outputs stayed distinct when their destinations differed.");
}

static void check_invalid_store(Reference ref) {
    tr_occ first = add(ref, "(published 9 First)");
    tr_occ second = add(ref, "(published 9 Second)");
    uint64_t before = tr_state_revision(ref.state);
    tc_call_report report = run(ref, "save", "(arguments A 9 First)");
    assert(report.verdict == TR_REFUSED && tr_state_revision(ref.state) == before);
    assert(tr_present(ref.state, first, NULL) && tr_present(ref.state, second, NULL));
    assert(report.commit.nreplaced == 0u && report.commit.nmade == 0u);
    tc_call_report_free(&report);
}

static void check_entry_read(relational_Ctx *native, Reference ref) {
    TbTerm first = tb_sym_intern(&native->S, "First");
    TbTerm second = tb_sym_intern(&native->S, "Second");
    tr_occ old = add(ref, "(slot 6 First)");
    tb_map_put(&native->map_slot, TB_INT(6), first);
    assert(relational_act_consume_read(native, TB_INT(6), second));
    tc_call_report report = run(ref, "consume-read", "(arguments 6 Second)");
    const tc_call_evidence *proof = root(&report);
    assert(proof->nreads == 2u && proof->reads[0] == old && proof->reads[1] == old);
    assert(report.commit.nreplaced == 0u && report.commit.nmade == 1u);
    assert(!tr_present(ref.state, old, NULL) && live_count(ref, "(slot 6 Second)") == 1u);
    assert(tb_map_get(&native->map_slot, TB_INT(6)) == second);
    tc_call_report_free(&report);
    puts("A synchronous read cited the consumed occurrence without spending it twice.");
}

int main(int argc, char **argv) {
    assert(argc <= 2);
    FILE *journal = argc == 2 ? fopen(argv[1], "w") : NULL;
    if (argc == 2 && !journal) { perror("opening the command journal"); return EXIT_FAILURE; }
    relational_Ctx native;
    relational_init(&native, 64u);
    Reference ref = {.terms = tr_ctx_new()};
    ref.state = tr_state_new(ref.terms);
    ref.rules = relational_reference(ref.terms, &ref.nrules);
    bool agrees = save(&native, ref);
    replace_and_merge(&native, ref);
    check_batch(&native, ref, journal);
    check_invalid_store(ref);
    check_entry_read(&native, ref);
    for (size_t i = 0; i < ref.nrules; ++i) free((void *)ref.rules[i].goals);
    free(ref.rules);
    tr_state_free(ref.state);
    tr_ctx_free(ref.terms);
    relational_free(&native);
    bool recorded = !journal || fclose(journal) == 0;
    return agrees && recorded ? EXIT_SUCCESS : EXIT_FAILURE;
}
