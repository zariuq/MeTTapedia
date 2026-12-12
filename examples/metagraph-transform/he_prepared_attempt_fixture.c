/* Drive the real prepared cursor over a space whose empty form is a primitive,
 * not a definition. The separate guest test keeps the authored HE stdlib. */
#include "eval.h"
#include "owned_execution.h"
#include "parser.h"
#include "prepared_pure_machine.h"
#include "symbol.h"

#include <assert.h>
#include <inttypes.h>
#include <stdio.h>
#include <string.h>

typedef struct {
    Arena arena;
    TermUniverse terms;
    Space space;
} Fixture;

static unsigned constructions;

static Atom *counted(Arena *owner, Atom **children, CettaExprLen count) {
    if (count && (atom_is_symbol(children[0], "kept") ||
                  atom_is_symbol(children[0], "other")))
        ++constructions;
    return atom_expr(owner, children, count);
}

static CettaPreparedPureExpressionViewState primitives(
        const Atom *source, const CettaComputationPlan *plan,
        CettaPreparedPureExpressionView *view) {
    (void)plan;
    (void)view;
    return source && source->kind == ATOM_EXPR && source->expr.len == 1u &&
        atom_is_symbol_id(source->expr.elems[0], g_builtin_syms.empty_form)
            ? CETTA_PREPARED_PURE_EXPRESSION_ZERO : CETTA_PREPARED_PURE_EXPRESSION_DEFAULT;
}

static Atom *read_atom(Fixture *f, const char *syntax) {
    size_t off = 0u;
    Atom *a = parse_sexpr(&f->arena, syntax, &off);
    assert(a);
    return a;
}

static void add(Fixture *f, const char *syntax) {
    assert(space_admit_atom(&f->space, &f->arena, read_atom(f, syntax)));
}

static void run(Fixture *f, const char *label, const char *call,
                const char *const *answers, unsigned count, bool defers) {
    CettaPreparedPureProgram *p = cetta_prepared_pure_program_compile_closed_answers(
        &f->space, read_atom(f, call), CETTA_GSLT_PURE_CALL_EAGER, atom_bool, counted,
        cetta_prepared_pure_constructs_expression_always, NULL, NULL, primitives, NULL, NULL,
        true, true, (CettaMatchDecisionSemanticIdentity){
            .language_id = CETTA_LANGUAGE_HE,
            .compiler_identity = cetta_match_decision_compiler_identity(),
        }, NULL);
    assert(p);
    CettaPreparedPureAnswerCursorOptions opts = {
        .limits = {.max_transitions = 256u, .max_scratch_bytes = 1024u * 1024u,
                   .construct_allocation_bound = atom_expr_allocation_bound},
        .unmatched_call = CETTA_PREPARED_PURE_UNMATCHED_REDUCES_TO_ITSELF,
        .allow_continuations = true,
    };
    CettaPreparedPureAnswerCursor *cursor = cetta_prepared_pure_answer_cursor_open(p, &opts);
    assert(cursor);
    cetta_prepared_pure_program_free(p);
    CettaOwnedExecution ex;
    cetta_prepared_pure_answer_cursor_own_execution(&ex, cursor);
    constructions = 0u;
    for (unsigned i = 0u; i < count; ++i) {
        const CettaOwnedReturn *item = NULL, *again = NULL;
        assert(cetta_owned_execution_loan(&ex, &item) == CETTA_OWNED_EXECUTION_RETURN);
        assert(item && item->outcome.kind == CETTA_CALL_VALUE);
        assert(atom_eq(item->outcome.term, read_atom(f, answers[i])));
        unsigned built = constructions;
        assert(cetta_owned_execution_loan(&ex, &again) == CETTA_OWNED_EXECUTION_RETURN);
        assert(again == item && constructions == built);
        assert(cetta_owned_execution_accept(&ex));
    }
    const CettaOwnedReturn *tail = NULL;
    assert(cetta_owned_execution_loan(&ex, &tail) ==
        (defers ? CETTA_OWNED_EXECUTION_HANDOFF : CETTA_OWNED_EXECUTION_COMPLETE));
    assert(!tail && ex.accepted == count && constructions == count);
    if (defers)
        assert(cetta_prepared_pure_answer_cursor_handoff_reason(cursor) ==
               CETTA_PREPARED_PURE_HANDOFF_UNSUPPORTED);
    printf("%s: %s after %" PRIu64 " loans and %u constructions\n",
           label, defers ? "defer" : "complete", ex.accepted, constructions);
    cetta_owned_execution_cancel(&ex);
}

static void matrix(Fixture *f, const char *path) {
    FILE *source = fopen(path, "r");
    assert(source);
    char row[256];
    unsigned seen = 0u;
    while (fgets(row, sizeof(row), source)) {
        char *end = strchr(row, '\n');
        assert(end);
        *end = 0;
        const char *label = strtok(row, "\t");
        const char *call = strtok(NULL, "\t");
        const char *answers[2];
        unsigned count = 0u;
        for (const char *answer = strtok(NULL, "\t"); answer; answer = strtok(NULL, "\t")) {
            assert(count < 2u);
            answers[count++] = answer;
        }
        assert(label && call);
        run(f, label, call, answers, count, false);
        ++seen;
    }
    assert(!ferror(source) && seen != 0u);
    fclose(source);
}

int main(int argc, char **argv) {
    assert(argc == 1 || argc == 2);
    SymbolTable symbols;
    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    g_symbols = &symbols;
    Fixture f;
    arena_init(&f.arena);
    assert(term_universe_init_with_store_format(&f.terms, TERM_UNIVERSE_STORE_FORMAT_COMPACT32_V1));
    term_universe_set_persistent_arena(&f.terms, &f.arena);
    space_init_with_universe(&f.space, &f.terms);
    add(&f, "(= (attempt-host miss $right) (wrong-first $right))");
    add(&f, "(= (attempt-host $left $right) (if (< $left $right) (kept $left $right) (empty)))");
    add(&f, "(= (attempt-host miss $right) (wrong-next $right))");
    add(&f, "(= (attempt-host $left $right) (if (> $left $right) (empty) (other $right $left)))");
    add(&f, "(= (attempt-nonstrict miss $right) (wrong-first $right))");
    add(&f, "(= (attempt-nonstrict $left $right) (if (<= $left $right) (kept $left $right) (empty)))");
    add(&f, "(= (attempt-nonstrict miss $right) (wrong-next $right))");
    add(&f, "(= (attempt-nonstrict $left $right) (if (>= $left $right) (empty) (other $right $left)))");
    const char *kept[] = {"(kept 2 7)", "(other 7 2)"};
    const char *large[] = {"(kept -9223372036854775808 9223372036854775807)",
        "(other 9223372036854775807 -9223372036854775808)"};
    const char *floating[] = {"(kept 2.5 7.0)", "(other 7.0 2.5)"};
    if (argc == 2)
        matrix(&f, argv[1]);
    else {
        run(&f,"kept","(attempt-host 2 7)",kept,2u,false);
        run(&f,"refuted","(attempt-host 8 7)",NULL,0u,false);
        run(&f,"int64","(attempt-host -9223372036854775808 9223372036854775807)",large,2u,false);
        run(&f,"non-integer","(attempt-host 2.5 7.0)",floating,2u,false);
        run(&f,"undecided","(attempt-host tag 7)",NULL,0u,true);
    }
    space_free(&f.space);
    term_universe_free(&f.terms);
    arena_free(&f.arena);
    symbol_table_free(&symbols);
    return 0;
}
