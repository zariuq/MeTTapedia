/* Drive the original prepared return and owned acceptance code. */
#include "eval.h"
#include "owned_execution.h"
#include "parser.h"
#include "prepared_pure_machine.h"
#include "symbol.h"

#ifdef HE_PREPARED_DELIVERY_FIXTURE
#include "he-prepared-delivery-port.h"
#define loan he_delivery_cetta_owned_execution_loan
#define accept he_delivery_cetta_owned_execution_accept
#define sequence he_delivery_cetta_owned_execution_sequence
#define cancel he_delivery_cetta_owned_execution_cancel
#else
#define loan cetta_owned_execution_loan
#define accept cetta_owned_execution_accept
#define sequence cetta_owned_execution_sequence
#define cancel cetta_owned_execution_cancel
#endif

#include <assert.h>
#include <inttypes.h>
#include <stdio.h>
#include <string.h>

typedef struct {
    Arena arena;
    TermUniverse terms;
    Space space;
} Host;

static unsigned constructed, final_reads;

static Atom *read_atom(Arena *arena, const char *syntax) {
    size_t off = 0u;
    Atom *value = parse_sexpr(arena, syntax, &off);
    assert(value);
    return value;
}

static void add(Host *host, const char *syntax) {
    assert(space_admit_atom(&host->space, &host->arena, read_atom(&host->arena, syntax)));
}

static Atom *construct(Arena *arena, Atom **children, CettaExprLen count) {
    if (count && atom_is_symbol(children[0], "seen"))
        ++constructed;
    return atom_expr(arena, children, count);
}

static void open_case(Host *host, const char *call,
                 const CettaPreparedPureSourceView *view, CettaOwnedExecution *ex) {
    CettaPreparedPureProgram *program = cetta_prepared_pure_program_compile_closed_answers(
        &host->space, read_atom(&host->arena, call), CETTA_GSLT_PURE_CALL_EAGER,
        atom_bool, construct, cetta_prepared_pure_constructs_expression_always, NULL,
        NULL, NULL, NULL, view, true, true, (CettaMatchDecisionSemanticIdentity){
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
    cetta_prepared_pure_answer_cursor_own_execution(ex, cursor);
}

typedef struct {
    Atom *want;
    CettaCallOutcomeKind kind;
    bool final, deliver;
    unsigned reads;
} Consumer;

static bool consume(void *opaque, const CettaOwnedReturn *item) {
    Consumer *state = opaque;
    assert(item && item->final == state->final && item->outcome.kind == state->kind &&
           (state->kind != CETTA_CALL_VALUE ||
            item->outcome.result_form == CETTA_CALL_RESULT_COMPLETED_VALUE) &&
           atom_eq(item->outcome.term, state->want));
    ++state->reads;
    return state->deliver;
}

static void duplicates(Host *host) {
    CettaOwnedExecution ex;
    open_case(host, "(custody-dup a)", NULL, &ex);
    Consumer check = {.want = read_atom(&host->arena, "(seen a)")};
    const CettaOwnedReturn *first = NULL, *same = NULL;
    constructed = 0u;
    assert(loan(&ex, &first) == CETTA_OWNED_EXECUTION_RETURN && first);
    assert(sequence(&ex, 1u, consume, &check) == CETTA_OWNED_EXECUTION_PAUSED);
    assert(check.reads == 1u && ex.accepted == 0u && ex.has_pending && constructed == 1u);
    assert(loan(&ex, &same) == CETTA_OWNED_EXECUTION_RETURN && same == first);
    check.deliver = true;
    assert(sequence(&ex, 1u, consume, &check) == CETTA_OWNED_EXECUTION_PAUSED);
    assert(check.reads == 2u && ex.accepted == 1u && !ex.has_pending && constructed == 1u);
    check.final = true;
    assert(sequence(&ex, 1u, consume, &check) == CETTA_OWNED_EXECUTION_COMPLETE);
    assert(check.reads == 3u && ex.accepted == 2u && constructed == 2u && !accept(&ex));
    puts("duplicate result: retained 1, accepted 2, constructed 2");
    cancel(&ex);
}

static bool veto_final(void *cursor) {
    assert(cursor && cetta_prepared_pure_answer_cursor_frontier_is_complete(cursor));
    ++final_reads;
    return false;
}

static void denied_final(Host *host) {
    CettaOwnedExecution ex;
    open_case(host, "(custody-one b)", NULL, &ex);
    ex.final_is_current = veto_final;
    Consumer check = {.want = read_atom(&host->arena, "(seen b)"), .final = true, .deliver = true};
    final_reads = constructed = 0u;
    assert(sequence(&ex, 1u, consume, &check) == CETTA_OWNED_EXECUTION_PAUSED);
    assert(ex.accepted == 1u && !ex.has_pending && !ex.terminal && final_reads == 1u);
    const CettaOwnedReturn *none = NULL;
    assert(loan(&ex, &none) == CETTA_OWNED_EXECUTION_COMPLETE && !none);
    assert(check.reads == 1u && constructed == 1u && final_reads == 1u);
    puts("offered final: vetoed at acceptance, later inspected complete, no replay");
    cancel(&ex);
}

static void stale_suffix(Host *host) {
    CettaOwnedExecution ex;
    open_case(host, "(custody-edit c)", NULL, &ex);
    constructed = 0u;
    const CettaOwnedReturn *item = NULL;
    assert(loan(&ex, &item) == CETTA_OWNED_EXECUTION_RETURN && item && !item->final);
    assert(atom_eq(item->outcome.term, read_atom(&host->arena, "(seen c)")) && accept(&ex));
    add(host, "(= (custody-edit c) (seen added))");
    assert(loan(&ex, &item) == CETTA_OWNED_EXECUTION_HANDOFF && !item &&
           ex.completion == CETTA_EVAL_INCOMPLETE_INVALIDATED);
    assert(ex.accepted == 1u && constructed == 1u);
    puts("edited suffix: handoff, not exhaustion");
    cancel(&ex);
}

typedef struct {
    CettaCallOutcomeKind kind;
    unsigned entered;
} Native;

static bool native(void *opaque, Space *space, Arena *arena, const CettaInvocation *call,
                   CettaCallOutcome *result, CettaEvalCompletion *completion) {
    Native *probe = opaque;
    CettaExprLen arity;
    (void)space;
    assert(cetta_invocation_arity(call, &arity) && arity == 1u &&
           atom_is_symbol(call->head.skeleton, "__cetta_lib_json_parse_v1") &&
           *completion == CETTA_EVAL_COMPLETE && ++probe->entered == 1u);
    Atom *payload = read_atom(arena, "(Error marker custody-error)");
    *result = probe->kind == CETTA_CALL_RAISED ? cetta_call_raised(payload)
        : cetta_call_completed_value(payload);
    return true;
}

static void same_spelling(Host *host, CettaCallOutcomeKind kind) {
    CettaOwnedExecution ex;
    Native probe = {.kind = kind};
    CettaPreparedPureSourceView view = {.native_context = &probe, .native_call = native};
    open_case(host, "(custody-native \"null\")", &view, &ex);
    const CettaOwnedReturn *item = NULL, *again = NULL;
    assert(loan(&ex, &item) == CETTA_OWNED_EXECUTION_RETURN && item && item->outcome.kind == kind);
    assert(atom_eq(item->outcome.term, read_atom(&host->arena, "(Error marker custody-error)")));
    assert(loan(&ex, &again) == CETTA_OWNED_EXECUTION_RETURN && item == again);
    assert(accept(&ex) && ex.accepted == 1u && probe.entered == 1u);
    puts(kind == CETTA_CALL_RAISED ? "Error-shaped raised: one native entry"
                                 : "Error-shaped completed value: one native entry");
    cancel(&ex);
}

typedef struct {
    char word[4];
    unsigned taken;
    bool take;
} Demand;

static bool consume_letter(void *opaque, const CettaOwnedReturn *item) {
    Demand *demand = opaque;
    assert(item && item->outcome.kind == CETTA_CALL_VALUE &&
           item->outcome.result_form == CETTA_CALL_RESULT_COMPLETED_VALUE);
    Atom *value = item->outcome.term;
    assert(value->kind == ATOM_EXPR && value->expr.len == 2u &&
           atom_is_symbol(value->expr.elems[0], "seen"));
    Atom *label = value->expr.elems[1];
    assert(atom_is_symbol(label, "d") || atom_is_symbol(label, "z"));
    if (!demand->take)
        return false;
    assert(demand->taken < 3u);
    demand->word[demand->taken++] = atom_is_symbol(label, "d") ? 'd' : 'z';
    return true;
}

static void matrix(Host *host) {
    add(host, "(= (custody-multi $left $right) (seen $left))");
    add(host, "(= (custody-multi $left $right) (seen $left))");
    add(host, "(= (custody-multi $left $right) (seen $right))");
    for (unsigned mask = 0u; mask < 64u; ++mask) {
        Demand demand = {0};
        CettaOwnedExecution ex;
        open_case(host, "(custody-multi d z)", NULL, &ex);
        constructed = 0u;
        for (unsigned bit = 0u; bit < 6u; ++bit) {
            demand.take = (mask & (1u << bit)) != 0u;
            CettaOwnedExecutionStep stop = sequence(&ex, 1u, consume_letter, &demand);
            assert(stop == CETTA_OWNED_EXECUTION_PAUSED || stop == CETTA_OWNED_EXECUTION_COMPLETE);
        }
        assert(ex.accepted == demand.taken);
        printf("%u\t%u\t%" PRIu64 "\t%u\t%u\t%s\n", mask, constructed, ex.accepted,
               (unsigned)ex.has_pending,
               (unsigned)(ex.terminal && ex.stop == CETTA_OWNED_EXECUTION_COMPLETE), demand.word);
        cancel(&ex);
    }
}

int main(int argc, char **argv) {
    assert(argc == 1 || (argc == 2 && !strcmp(argv[1], "demand-history")));
    SymbolTable symbols;
    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    g_symbols = &symbols;
    Host host;
    arena_init(&host.arena);
    assert(term_universe_init_with_store_format(&host.terms, TERM_UNIVERSE_STORE_FORMAT_COMPACT32_V1));
    term_universe_set_persistent_arena(&host.terms, &host.arena);
    space_init_with_universe(&host.space, &host.terms);
    if (argc == 2) {
        matrix(&host);
    } else {
        add(&host, "(= (custody-dup $x) (seen $x))");
        add(&host, "(= (custody-dup $x) (seen $x))");
        add(&host, "(= (custody-one $x) (seen $x))");
        add(&host, "(= (custody-edit $x) (seen $x))");
        add(&host, "(= (custody-edit $x) (seen (later $x)))");
        add(&host, "(= (custody-native $arg) (__cetta_lib_json_parse_v1 $arg))");
        duplicates(&host);
        denied_final(&host);
        stale_suffix(&host);
        same_spelling(&host, CETTA_CALL_VALUE);
        same_spelling(&host, CETTA_CALL_RAISED);
    }
    space_free(&host.space);
    term_universe_free(&host.terms);
    arena_free(&host.arena);
    symbol_table_free(&symbols);
    return 0;
}
