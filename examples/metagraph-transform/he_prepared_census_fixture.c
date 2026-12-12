/* Original prepared compiles over real, edited stores. No answers are cached
 * by the fixture: every request compiles, opens, and drains a new cursor. */
#include "eval.h"
#include "parser.h"
#include "prepared_pure_machine.h"
#include "symbol.h"

#include <assert.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    Arena arena;
    TermUniverse terms;
    Space root, linked;
} Host;

static Atom *read_atom(Host *host, const char *syntax) {
    size_t off = 0u;
    Atom *value = parse_sexpr(&host->arena, syntax, &off);
    assert(value);
    return value;
}

static void add(Host *host, Space *target, const char *syntax) {
    assert(space_admit_atom(target, &host->arena, read_atom(host, syntax)));
}

static void remove_at(Space *target, CettaIndex index) {
    assert(space_remove_logical_positions(target, &index, 1u));
}

static void installed(Host *host, unsigned padding) {
    for (unsigned i = 0u; i < padding; ++i) {
        char text[64];
        int n = snprintf(text, sizeof(text), "(census-padding %u)", i);
        assert(n > 0 && (size_t)n < sizeof(text));
        add(host, &host->root, text);
    }
    add(host, &host->root, "(= (census-a $x) (seen $x))");
    add(host, &host->root, "(= (census-a $x) (seen $x))");
    add(host, &host->root, "(= (census-b $x) (other $x))");
    add(host, &host->root, "(= (census-c $x) (last $x))");
}

static void ask(Host *host, const char *call, const char *value_text, unsigned expected) {
    CettaPreparedPureProgram *program = cetta_prepared_pure_program_compile_closed_answers(
        &host->root, read_atom(host, call), CETTA_GSLT_PURE_CALL_EAGER,
        atom_bool, atom_expr, cetta_prepared_pure_constructs_expression_always, NULL,
        NULL, NULL, NULL, NULL, true, true, (CettaMatchDecisionSemanticIdentity){
            .language_id = CETTA_LANGUAGE_HE,
            .compiler_identity = cetta_match_decision_compiler_identity(),
        }, NULL);
    assert(program);
    CettaPreparedPureAnswerCursorOptions opts = {
        .limits = {.max_transitions = 256u, .max_scratch_bytes = 1024u * 1024u,
                   .construct_allocation_bound = atom_expr_allocation_bound},
        .unmatched_call = CETTA_PREPARED_PURE_UNMATCHED_REDUCES_TO_ITSELF,
        .allow_continuations = true,
    };
    CettaPreparedPureAnswerCursor *cursor = cetta_prepared_pure_answer_cursor_open(program, &opts);
    assert(cursor);
    cetta_prepared_pure_program_free(program);
    Atom *wanted = read_atom(host, value_text);
    Atom *found = NULL;
    for (unsigned i = 0u; i < expected; ++i)
        assert(cetta_prepared_pure_answer_cursor_next(cursor, &found) ==
            CETTA_PREPARED_PURE_CURSOR_ANSWER && atom_eq(found, wanted));
    assert(cetta_prepared_pure_answer_cursor_next(cursor, &found) ==
           CETTA_PREPARED_PURE_CURSOR_EXHAUSTED);
    cetta_prepared_pure_answer_cursor_close(cursor);
}

static void edits(Host *host, unsigned padding) {
    assert(padding > 0u);
    ask(host, "(census-a tag)", "(seen tag)", 2u);
    ask(host, "(census-b tag)", "(other tag)", 1u);
    ask(host, "(census-a tag)", "(seen tag)", 2u);
    remove_at(&host->root, 0u);
    ask(host, "(census-a tag)", "(seen tag)", 2u);
    ask(host, "(census-c tag)", "(last tag)", 1u);
    AtomId selected = space_get_atom_id_at64(&host->root, padding - 1u);
    assert(space_remove_atom_id(&host->root, selected));
    ask(host, "(census-a tag)", "(seen tag)", 1u);
    add(host, &host->root, "(= (census-a $x) (seen $x))");
    ask(host, "(census-a tag)", "(seen tag)", 2u);
    puts("unchanged projections retain duplicates; an actual equation removal removes one");
}

static void imported(Host *host) {
    space_init_with_universe(&host->linked, &host->terms);
    add(host, &host->linked, "(link-padding removable)");
    add(host, &host->linked, "(= (census-link $x) (linked $x))");
    assert(space_add_dependency(&host->root, &host->linked));
    ask(host, "(census-link tag)", "(linked tag)", 1u);
    ask(host, "(census-link tag)", "(linked tag)", 1u);
    remove_at(&host->linked, 0u);
    ask(host, "(census-link tag)", "(linked tag)", 1u);

    uint64_t old_id = space_instance_id(&host->linked);
    space_free(&host->linked);
    space_init_with_universe(&host->linked, &host->terms);
    assert(space_instance_id(&host->linked) != old_id);
    add(host, &host->linked, "(= (census-link $x) (linked $x))");
    assert(space_add_dependency(&host->root, &host->linked));
    ask(host, "(census-link tag)", "(linked tag)", 1u);
    ask(host, "(census-link tag)", "(linked tag)", 1u);
    uint64_t before_collection = host->terms.collection_epoch;
    assert(tu_intern_string(&host->terms, "unrooted-census-fixture-record") != CETTA_ATOM_ID_NONE);
    assert(term_universe_collect(&host->terms, NULL));
    assert(host->terms.collection_epoch != before_collection);
    ask(host, "(census-link tag)", "(linked tag)", 1u);
    puts("linked deletion, same-address member replacement and term collection preserve readback");
    space_free(&host->linked);
}

static void append_linked(Host *host) {
    Space tail;
    space_init_with_universe(&host->linked, &host->terms);
    space_init_with_universe(&tail, &host->terms);
    add(host, &host->linked, "(= (census-link $x) (linked $x))");
    add(host, &host->linked, "(= (census-link $x) (linked $x))");
    add(host, &tail, "(= (census-tail $x) (tail $x))");
    assert(space_add_dependency(&host->root, &host->linked));
    assert(space_add_dependency(&host->root, &tail));
    ask(host, "(census-tail tag)", "(tail tag)", 1u);
    SpaceReadToken root = space_read_token(&host->root);
    SpaceReadToken link = space_read_token(&host->linked);
    add(host, &host->root, "(root-appended data)");
    add(host, &host->linked, "(linked-appended data)");
    assert(space_read_token_prefix_intact(root) && space_read_token_prefix_intact(link));
    assert(!space_read_token_is_current(root) && !space_read_token_is_current(link));
    /* The tail member moved in the census buffer, not in its own space. */
    ask(host, "(census-tail tag)", "(tail tag)", 1u);
    ask(host, "(census-link tag)", "(linked tag)", 2u);
    add(host, &host->linked, "(= (census-link $x) (linked $x))");
    ask(host, "(census-link tag)", "(linked tag)", 3u);
    ask(host, "(census-a tag)", "(seen tag)", 2u);
    puts("two appended slices preserve other member ranks; a duplicate equation changes the word");
    space_free(&tail);
    space_free(&host->linked);
}

#ifdef HE_CENSUS_RECEIPT_FIXTURE
extern bool he_prepared_census_record_remove(const Space *, const SpaceStoreEffect *,
    const SpaceStoreReceipt *, SpaceStorePublishResult);

static void contract_recorded(Host *host, Space *target, CettaIndex first, bool second, CettaIndex last,
        bool declaration, bool deliver, bool covered) {
    SpaceStoreEffect write;
    SpaceStoreReceipt record;
    space_store_effect_init(&write);
    space_store_receipt_init(&record);
    if (declaration) {
        CettaCount size = space_length64(target);
        uint8_t *mask = calloc((size_t)size,1u);
        assert(mask && first < size && (!second || (first < last && last < size)));
        mask[first] = 1u;
        if (second) mask[last] = 1u;
        assert(space_store_effect_prepare_remove_mask(&write,target,mask,size,
                    1u+second,NULL,&record));
    } else {
        CettaIndex *slots = malloc((1u+second)*sizeof(*slots));
        assert(slots);
        slots[0] = first;
        if (second) slots[1] = last;
        assert(space_store_effect_prepare_remove_positions(&write,target,slots,
                    1u+second,NULL,&record));
    }
    CettaCount removed = 0;
    assert(!he_prepared_census_record_remove(&host->root,&write,&record,SPACE_STORE_PUBLISH_PUBLISHED));
    SpaceStorePublishResult result = space_store_effect_publish(&write,&record,&removed);
    assert(result == SPACE_STORE_PUBLISH_PUBLISHED && removed == 1u+second);
    if (deliver) {
        assert(he_prepared_census_record_remove(&host->root,&write,&record,result) == covered);
        assert(!he_prepared_census_record_remove(&host->root,&write,&record,result));
    }
    space_store_effect_dispose(&write);
    space_store_receipt_dispose(&record);
}

static void deletion_receipts(Host *host, unsigned padding, unsigned repeats, bool deliver,
        bool selected, bool record) {
    assert(padding > repeats+3u);
    ask(host,"(census-a tag)","(seen tag)",2u);
    for (unsigned i = 0u; i < repeats; ++i) {
        if (record)
            contract_recorded(host,&host->root,0u,false,0u,false,deliver,true);
        else
            remove_at(&host->root,0u);
        ask(host,"(census-a tag)","(seen tag)",2u);
    }
    if (selected) {
        contract_recorded(host,&host->root,0u,true,padding-repeats,true,deliver,true);
        ask(host,"(census-a tag)","(seen tag)",1u);
        ask(host,"(census-c tag)","(last tag)",1u);
        add(host,&host->root,"(appended data)");
        ask(host,"(census-a tag)","(seen tag)",1u);
        /* Adding an equal selected atom is a new occurrence. A no-longer
         * aligned raw snapshot is not the basis for append reuse. */
        add(host,&host->root,"(= (census-a $x) (seen $x))");
        ask(host,"(census-a tag)","(seen tag)",2u);
        /* A gap in the possible receipts makes this last update unusable. */
        contract_recorded(host,&host->root,0u,false,0u,false,false,false);
        contract_recorded(host,&host->root,0u,false,0u,false,deliver,false);
        ask(host,"(census-a tag)","(seen tag)",2u);
    }
    printf("%u positional deletions at %u padding atoms%s\n", repeats,padding,
           selected ? "; selected, appended and unwitnessed edits checked" : "");
}

static void linked_receipt(Host *host) {
    space_init_with_universe(&host->linked, &host->terms);
    add(host,&host->linked,"(linked-pad data)");
    add(host,&host->linked,"(= (census-link $x) (linked $x))");
    add(host,&host->linked,"(= (census-link $x) (linked $x))");
    assert(space_add_dependency(&host->root,&host->linked));
    ask(host,"(census-link tag)","(linked tag)",2u);
    /* A linked mutation also advances the importer's observation stamp.
     * The removal receipt does not attest that second observation. */
    contract_recorded(host,&host->linked,0u,true,1u,true,true,false);
    ask(host,"(census-link tag)","(linked tag)",1u);
    ask(host,"(census-a tag)","(seen tag)",2u);
    space_free(&host->linked);
    puts("linked deletion falls back after the importer stamp changes");
}
#endif

int main(int argc, char **argv) {
    const char *mode = argc > 1 ? argv[1] : "controls";
    unsigned padding = argc > 2 ? (unsigned)strtoul(argv[2], NULL, 10) : 64u;
    unsigned repeats = argc > 3 ? (unsigned)strtoul(argv[3], NULL, 10) : 96u;
    SymbolTable symbols;
    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    g_symbols = &symbols;
    Host host;
    arena_init(&host.arena);
    assert(term_universe_init_with_store_format(&host.terms, TERM_UNIVERSE_STORE_FORMAT_COMPACT32_V1));
    term_universe_set_persistent_arena(&host.terms, &host.arena);
    space_init_with_universe(&host.root, &host.terms);
    if (!strcmp(mode, "append-linked")) {
        add(&host, &host.root, "(preface data)");
        assert(space_mark_imported_prefix(&host.root));
    }
#ifdef HE_CENSUS_RECEIPT_FIXTURE
    if (!strcmp(mode,"receipt-import")) {
        add(&host,&host.root,"(= (census-a $x) (seen $x))");
        add(&host,&host.root,"(preface data)");
        assert(space_mark_imported_prefix(&host.root));
    }
#endif
    installed(&host, padding);
    if (!strcmp(mode, "controls")) {
        edits(&host, padding);
        imported(&host);
#ifdef HE_CENSUS_RECEIPT_FIXTURE
    } else if (!strcmp(mode,"receipt-import")) {
        assert(padding > 0u);
        ask(&host,"(census-a tag)","(seen tag)",3u);
        contract_recorded(&host,&host.root,2u,true,padding+2u,true,true,true);
        ask(&host,"(census-a tag)","(seen tag)",2u);
        puts("root's own suffix still precedes its imported prefix");
    } else if (!strcmp(mode,"receipt-linked")) {
        linked_receipt(&host);
    } else if (!strncmp(mode, "receipt-", 8u)) {
        assert(!strcmp(mode,"receipt-witness") || !strcmp(mode,"receipt-scan") ||
               !strcmp(mode,"receipt-mixed") || !strcmp(mode,"receipt-mixed-scan") ||
               !strcmp(mode,"receipt-none"));
        deletion_receipts(&host,padding,repeats,!strstr(mode,"scan"),strstr(mode,"mixed") != NULL,
                          strcmp(mode,"receipt-none") != 0);
#endif
    } else if (!strcmp(mode, "append-linked")) {
        append_linked(&host);
    } else if (!strcmp(mode, "append")) {
        ask(&host, "(census-a tag)", "(seen tag)", 2u);
        for (unsigned i = 0u; i < repeats; ++i) {
            add(&host, &host.root, "(appended data)");
            ask(&host, "(census-a tag)", "(seen tag)", 2u);
        }
        printf("%u data appends at %u padding atoms\n", repeats, padding);
    } else if (!strcmp(mode, "prefix-rewritten")) {
        assert(padding > 0u);
        ask(&host, "(census-a tag)", "(seen tag)", 2u);
        SpaceReadToken old = space_read_token(&host.root);
        remove_at(&host.root, 0u);
        add(&host, &host.root, "(first data)");
        add(&host, &host.root, "(second data)");
        assert(!space_read_token_prefix_intact(old));
        ask(&host, "(census-a tag)", "(seen tag)", 2u);
        puts("length grew but old source ranks moved");
    } else if (!strcmp(mode, "repair") || !strcmp(mode, "rebuild")) {
        ask(&host, "(census-a tag)", "(seen tag)", 2u);
        if (!strcmp(mode, "repair"))
            remove_at(&host.root, 0u);
        else
            add(&host, &host.root, "(= (census-a $x) (seen $x))");
        ask(&host, "(census-a tag)", "(seen tag)", !strcmp(mode, "repair") ? 2u : 3u);
        printf("%s at %u padding atoms\n", mode, padding);
    } else if (!strcmp(mode, "not-a-splice")) {
        assert(padding >= 2u);
        ask(&host, "(census-a tag)", "(seen tag)", 2u);
        remove_at(&host.root, 0u);
        remove_at(&host.root, 0u);
        add(&host, &host.root, "(= (census-a $x) (seen $x))");
        ask(&host, "(census-a tag)", "(seen tag)", 3u);
        puts("same net length as a deletion, but a newly selected equation");
    } else if (!strcmp(mode, "cold") || !strcmp(mode, "warm")) {
        if (!strcmp(mode, "cold"))
            repeats = 1u;
        for (unsigned i = 0u; i < repeats; ++i)
            if (i % 3u == 0u) ask(&host, "(census-a tag)", "(seen tag)", 2u);
            else if (i % 3u == 1u) ask(&host, "(census-b tag)", "(other tag)", 1u);
            else ask(&host, "(census-c tag)", "(last tag)", 1u);
        printf("%u original preparations at %u padding atoms\n", repeats, padding);
    } else {
        assert(!"unknown census fixture mode");
    }
    space_free(&host.root);
    term_universe_free(&host.terms);
    arena_free(&host.arena);
    symbol_table_free(&symbols);
    return 0;
}
