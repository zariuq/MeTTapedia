/* Drive the same prepared producer through the actual owned-return API. */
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
    Arena source;
    TermUniverse terms;
    Space space;
} Fixture;

static unsigned constructions;

static Atom *counted_value(Arena *owner, Atom **children, CettaExprLen count) {
    if (count && atom_is_symbol(children[0],"seen"))
        ++constructions;
    return atom_expr(owner,children,count);
}

static Atom *read_term(Arena *arena, const char *text) {
    size_t off = 0u;
    Atom *out = parse_sexpr(arena,text,&off);
    assert(out);
    return out;
}

static void add(Fixture *f, const char *text) {
    assert(space_admit_atom(&f->space,&f->source,read_term(&f->source,text)));
}

static void initialize(Fixture *f, const char *source) {
    arena_init(&f->source);
    assert(term_universe_init_with_store_format(&f->terms,TERM_UNIVERSE_STORE_FORMAT_COMPACT32_V1));
    term_universe_set_persistent_arena(&f->terms,&f->source);
    space_init_with_universe(&f->space,&f->terms);
    FILE *file = fopen(source,"r");
    assert(file);
    char text[1024];
    unsigned n = 0u;
    while (fgets(text,sizeof(text),file)) {
        if (text[0] == '(') {
            assert(strchr(text,'\n'));
            add(f,text);
            ++n;
        }
    }
    assert(!ferror(file) && n == 10u);
    fclose(file);
}

static CettaPreparedPureProgram *make_program(Fixture *f, const char *call,
                                               const CettaPreparedPureSourceView *view) {
    return cetta_prepared_pure_program_compile_closed_answers(
        &f->space,read_term(&f->source,call),
        CETTA_GSLT_PURE_CALL_EAGER,atom_bool,counted_value,
        cetta_prepared_pure_constructs_expression_always,NULL,NULL,NULL,NULL,view,true,true,
        (CettaMatchDecisionSemanticIdentity){
            .language_id=CETTA_LANGUAGE_HE,
            .compiler_identity=cetta_match_decision_compiler_identity(),
        },NULL);
}

static CettaPreparedPureAnswerCursor *create_cursor_view(Fixture *f, const char *call,
        uint64_t transitions, const CettaPreparedPureSourceView *view) {
    CettaPreparedPureProgram *program = make_program(f,call,view);
    assert(program);
    CettaPreparedPureAnswerCursorOptions opts = {
        .limits = {.max_transitions=transitions,.max_scratch_bytes=1024u*1024u,
                   .construct_allocation_bound=atom_expr_allocation_bound},
        .unmatched_call=CETTA_PREPARED_PURE_UNMATCHED_REDUCES_TO_ITSELF,
        .allow_continuations=true,
    };
    CettaPreparedPureAnswerCursor *cursor = cetta_prepared_pure_answer_cursor_open(program,&opts);
    cetta_prepared_pure_program_free(program); /* the cursor holds its own reference */
    assert(cursor);
    return cursor;
}

static CettaPreparedPureAnswerCursor *create_cursor(Fixture *f, const char *call,
                                                    uint64_t transitions) {
    return create_cursor_view(f,call,transitions,NULL);
}

static void take(Fixture *f, CettaOwnedExecution *ex,
                 CettaPreparedPureAnswerCursor *cursor,
                 const char *word, uint64_t ordinal, bool final) {
    const CettaOwnedReturn *first = NULL, *same = NULL;
    assert(cetta_owned_execution_loan(ex,&first) == CETTA_OWNED_EXECUTION_RETURN);
    assert(first && first->final == final && first->outcome.kind == CETTA_CALL_VALUE &&
           first->outcome.result_form == CETTA_CALL_RESULT_COMPLETED_VALUE &&
           atom_eq(first->outcome.term,read_term(&f->source,word)));
    unsigned already = constructions;
    assert(cetta_owned_execution_loan(ex,&same) == CETTA_OWNED_EXECUTION_RETURN && same == first);
    assert(constructions == already && cetta_prepared_pure_answer_cursor_answer_count(cursor) == ordinal);
    assert(ex->accepted + 1u == ordinal && cetta_owned_execution_accept(ex) && ex->accepted == ordinal);
}

static void full(Fixture *f, const char *tag, const char *query, unsigned count,
                 const char *same, const char *last, unsigned first_frames, unsigned last_frames) {
    printf("case %s\n",tag);
    constructions = 0u;
    CettaPreparedPureAnswerCursor *cursor = create_cursor(f,query,256u);
    CettaOwnedExecution ex;
    cetta_prepared_pure_answer_cursor_own_execution(&ex,cursor);
    for (unsigned i = 0u; i < count; ++i) {
        take(f,&ex,cursor,i+1u == count ? last : same,(uint64_t)i+1u,i+1u == count);
        if (i == 0u && first_frames)
            assert(cetta_prepared_pure_answer_cursor_frame_count(cursor) == first_frames);
        if (i+1u == count && last_frames)
            assert(cetta_prepared_pure_answer_cursor_frame_count(cursor) == last_frames);
    }
    const CettaOwnedReturn *extra = NULL;
    unsigned already = constructions;
    assert(cetta_owned_execution_loan(&ex,&extra) == CETTA_OWNED_EXECUTION_COMPLETE);
    assert(!extra && constructions == already && ex.accepted == count);
    printf("accepted %" PRIu64 " built %u\n",ex.accepted,constructions);
    cetta_owned_execution_cancel(&ex);
}

static void cut(Fixture *f, bool stale) {
    printf("case %s\n",stale ? "stale" : "limit");
    constructions = 0u;
    CettaPreparedPureAnswerCursor *cursor = create_cursor(f,"(trail-start tag)",stale ? 256u : 1u);
    CettaOwnedExecution ex;
    cetta_prepared_pure_answer_cursor_own_execution(&ex,cursor);
    if (stale) {
        take(f,&ex,cursor,"(seen tag)",1u,false);
        add(f,"(= (trail-leaf $x) (seen (new $x)))");
    }
    const CettaOwnedReturn *none = NULL;
    unsigned already = constructions;
    assert(cetta_owned_execution_loan(&ex,&none) == CETTA_OWNED_EXECUTION_HANDOFF);
    assert(!none && constructions == already && ex.accepted == (uint64_t)stale);
    assert(ex.completion == (stale ? CETTA_EVAL_INCOMPLETE_INVALIDATED : CETTA_EVAL_INCOMPLETE_CAPACITY));
    assert(cetta_prepared_pure_answer_cursor_handoff_reason(cursor) ==
           (stale ? CETTA_PREPARED_PURE_HANDOFF_STALE : CETTA_PREPARED_PURE_HANDOFF_LIMIT));
    assert(cetta_prepared_pure_answer_cursor_frame_count(cursor) == 1u);
    CettaPreparedPureAnswerFrame pending;
    assert(cetta_prepared_pure_answer_cursor_frame(cursor,0u,&pending));
    assert(pending.head == symbol_intern_cstr(g_symbols,stale ? "trail-leaf" : "trail-hop") &&
           pending.next_ordinal == (uint32_t)stale && pending.next_equation);
    printf("not-finished %s accepted %" PRIu64 " built %u\n",
           stale ? "edited" : "bounded",ex.accepted,constructions);
    cetta_owned_execution_cancel(&ex);
}

typedef struct {
    bool enter, invalidate;
    Fixture *fixture;
    unsigned attempts, entries, completions;
    CettaCallReturnCursor replacement;
} HostProbe;

static bool original_native(void *data, Space *space, Arena *arena,
                            const CettaInvocation *call, CettaCallOutcome *result,
                            CettaEvalCompletion *completion) {
    HostProbe *probe = data;
    (void)space;
    assert(*completion == CETTA_EVAL_COMPLETE && ++probe->attempts == 1u);
    CettaExprLen arity;
    assert(cetta_invocation_arity(call,&arity) && arity == 1u &&
           atom_is_symbol(call->head.skeleton,"__cetta_lib_json_parse_v1"));
    if (!probe->enter)
        return false;
    ++probe->entries;
    Atom *held = atom_var(arena,"pending-native-value");
    Atom *delayed = atom_expr3(arena,atom_symbol(arena,"resolve-held"),held,held);
    *result = cetta_call_suspended(held,delayed);
    if (probe->invalidate) {
        assert(space == &probe->fixture->space);
        add(probe->fixture,"(= (trail-native other-input) (seen unused))");
    }
    return true;
}

static CettaOwnedExecutionStep complete_once(void *data,CettaOwnedReturn *out,
                                             CettaEvalCompletion *completion) {
    HostProbe *probe = data;
    CettaOwnedExecutionStep step = cetta_call_return_next(&probe->replacement,out,completion);
    if (step == CETTA_OWNED_EXECUTION_RETURN)
        assert(++probe->completions == 1u);
    return step;
}

static void native_transfer(Fixture *f, bool entered, bool invalidate) {
    printf("case %s\n",invalidate ? "native-stale" : entered ? "native-entered" : "native-ready");
    constructions = 0u;
    HostProbe probe = {.enter=entered,.invalidate=invalidate,.fixture=f};
    CettaPreparedPureSourceView view = {.native_context=&probe,.native_call=original_native};
    CettaPreparedPureAnswerCursor *cursor =
        create_cursor_view(f,"(trail-native \"null\")",256u,&view);
    CettaOwnedReturn output = {0}, packet = {0};
    CettaEvalCompletion completion = CETTA_EVAL_COMPLETE;
    assert(cetta_prepared_pure_answer_cursor_return(cursor,&output,&completion) ==
           CETTA_OWNED_EXECUTION_HANDOFF &&
           completion == (invalidate ? CETTA_EVAL_INCOMPLETE_INVALIDATED : CETTA_EVAL_COMPLETE));
    assert(output.outcome.term == NULL && probe.entries == (unsigned)entered);
    CettaInvocation invocation;
    bool seen_entered = false;
    assert(cetta_prepared_pure_answer_cursor_native_boundary(cursor,&invocation,&seen_entered,&packet));
    assert(seen_entered == entered && atom_is_symbol(invocation.head.skeleton,"__cetta_lib_json_parse_v1"));
    Atom *decoded = atom_symbol(&f->source,"decoded");
    Bindings caller;
    bindings_init(&caller);
    if (entered) {
        assert(packet.outcome.kind == CETTA_CALL_SUSPENDED && packet.outcome.term->kind == ATOM_VAR);
        const Atom *goals = packet.outcome.delayed;
        assert(goals->kind == ATOM_EXPR && goals->expr.len == 3u &&
               var_id_eq(goals->expr.elems[1]->var_id,packet.outcome.term->var_id) &&
               var_id_eq(goals->expr.elems[2]->var_id,packet.outcome.term->var_id));
        assert(bindings_add_var(&caller,packet.outcome.term,decoded));
        probe.replacement = (CettaCallReturnCursor){
            .outcome=cetta_call_completed_value(packet.outcome.term),.environment=&caller};
    } else {
        probe.replacement = (CettaCallReturnCursor){.outcome=cetta_call_completed_value(decoded)};
    }
    CettaOwnedExecution body;
    cetta_owned_execution_init(&body,&probe,complete_once,NULL);
    if (invalidate) {
        assert(!cetta_prepared_pure_answer_cursor_complete_native(cursor,&body,false) &&
               body.computation == &probe);
        cetta_owned_execution_cancel(&body);
        cetta_prepared_pure_answer_cursor_close(cursor);
        assert(probe.attempts == 1u && probe.entries == 1u && probe.completions == 0u &&
               constructions == 0u);
        puts("native stale packet retained; replacement not entered");
        bindings_free(&caller);
        return;
    }
    assert(cetta_prepared_pure_answer_cursor_complete_native(cursor,&body,false) && !body.computation);
    CettaOwnedExecution outer;
    cetta_prepared_pure_answer_cursor_own_execution(&outer,cursor);
    take(f,&outer,cursor,"(seen decoded)",1u,false);
    const CettaOwnedReturn *none = NULL;
    assert(cetta_owned_execution_loan(&outer,&none) == CETTA_OWNED_EXECUTION_COMPLETE && !none);
    assert(probe.attempts == 1u && probe.entries == (unsigned)entered &&
           probe.completions == 1u && outer.accepted == 1u && constructions == 1u);
    printf("native entries %u completions %u accepted %" PRIu64 " built %u\n",
           probe.entries,probe.completions,outer.accepted,constructions);
    cetta_owned_execution_cancel(&outer);
    bindings_free(&caller);
}

int main(int argc, char **argv) {
    assert(argc == 2 || argc == 3);
    SymbolTable symbols;
    symbol_table_init(&symbols); symbol_table_init_builtins(&symbols,&g_builtin_syms);
    g_symbols = &symbols;
    Fixture f;
    initialize(&f,argv[1]);
    full(&f,"branches","(trail-root tag)",2u,"(seen tag)","(seen tag)",2u,1u);
    full(&f,"resumptions","(trail-join tag)",4u,"(bundle (seen tag) (seen tag))",
         "(bundle (seen tag) (seen tag))",0u,0u);
    cut(&f,false);
    cut(&f,true);
    full(&f,"fresh","(trail-start tag)",3u,"(seen tag)","(seen (new tag))",1u,1u);
    if (argc == 3) {
        FILE *source = fopen(argv[2],"r");
        assert(source);
        char declaration[1024];
        assert(fgets(declaration,sizeof(declaration),source) && strchr(declaration,'\n'));
        assert(fgetc(source) == EOF && !ferror(source));
        fclose(source);
        add(&f,declaration);
        native_transfer(&f,false,false);
        native_transfer(&f,true,false);
        native_transfer(&f,true,true);
    }
    space_free(&f.space);
    term_universe_free(&f.terms);
    arena_free(&f.source);
    symbol_table_free(&symbols);
    return 0;
}
