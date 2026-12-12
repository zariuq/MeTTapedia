"""Private trace of original prepared HE value returns, pinned to its source."""
import argparse
from pathlib import Path
import subprocess

from build_he_equation_check_pair import HERE
from build_petta_application_observer import digest
from build_petta_open_origin_observer import insert

SOURCE = "src/prepared_pure_machine.c"
PIN = "ec045ab6b92bfdd19d41b43a52a3827a2d49f80e988962744f92445a33e05472"


def instrument(text):
    text = insert(text, "} PreparedPureEquation;",
                  "    uint64_t port_occurrence;\n} PreparedPureEquation;")
    cursor = "struct CettaPreparedPureAnswerCursor {\n"
    text = insert(text, cursor, cursor + "    uint64_t port_invocation;\n")
    compiled = """        prepared_pure_compile_context_reads(
            program, &program->equations[program->equation_len - 1u]);"""
    text = insert(text, compiled, """        if (atom_is_symbol(occurrence.lhs->expr.elems[0], "pure-origin")) {
            PreparedPureEquation *kept = &program->equations[program->equation_len - 1u];
            kept->port_occurrence = atomic_fetch_add_explicit(&port_origins, 1u, memory_order_relaxed);
            fprintf(stderr, "[pure-origin]\\tcompile\\t%" PRIu64 "\\t%" PRIu64 "\\t%" PRIu64 "\\t%" PRIu64 "\\t%" PRIu64 "\\n",
                    kept->port_occurrence, occurrence.id.read.instance_id, occurrence.id.read.revision,
                    (uint64_t)occurrence.id.logical_index,
                    (uint64_t)space_imported_length(occurrence.id.read.space));
        }
""" + compiled)
    value = """            *answer_out = answer;
            return CETTA_PREPARED_PURE_CURSOR_ANSWER;
        }

        enum { PREPARED_PURE_INLINE_TAIL_ARGUMENTS"""
    text = insert(text, value, value.replace("            *answer_out = answer;",
        """            /* This is the branch's original value return, not its next alternative. */
            if (equation->port_occurrence) {
                if (!cursor->port_invocation)
                    cursor->port_invocation = atomic_fetch_add_explicit(&port_calls, 1u, memory_order_relaxed);
                fprintf(stderr, "[pure-origin]\\tvalue\\t%" PRIu64 "\\t%" PRIu64 "\\t%" PRIu64 "\\t",
                        cursor->port_invocation, equation->port_occurrence, cursor->answers);
                atom_print(answer, stderr);
                fputc('\\n', stderr);
            }
            *answer_out = answer;"""))
    end = """        if (returned->final)
            *completion = CETTA_EVAL_COMPLETE;
        return CETTA_OWNED_EXECUTION_RETURN;
    }
    if (step == CETTA_PREPARED_PURE_CURSOR_EXHAUSTED) {
        *completion = CETTA_EVAL_COMPLETE;"""
    text = insert(text, end, """
        if (returned->final && cursor->port_invocation)
            fprintf(stderr, "[pure-origin]\\tend\\t%" PRIu64 "\\t%" PRIu64 "\\tfinal-value\\n",
                    cursor->port_invocation, cursor->answers);
        if (returned->final)
            *completion = CETTA_EVAL_COMPLETE;
        return CETTA_OWNED_EXECUTION_RETURN;
    }
    if (step == CETTA_PREPARED_PURE_CURSOR_EXHAUSTED) {
        if (cursor && cursor->port_invocation)
            fprintf(stderr, "[pure-origin]\\tend\\t%" PRIu64 "\\t%" PRIu64 "\\texhausted\\n",
                    cursor->port_invocation, cursor->answers);
        *completion = CETTA_EVAL_COMPLETE;""".lstrip("\n"))
    return ("#include <inttypes.h>\n#include <stdatomic.h>\n"
            "static _Atomic uint64_t port_origins = 1u, port_calls = 1u;\n" + text)


def instrument_trails(text, *, registry=False, attempts=False, census=False):
    def guarded(code):
        return "#ifndef CETTA_CHECKED_EXECUTION_OFF\n" + code + "#endif\n"

    # Keep both the shipped layout and the compiled-out tokens unchanged.
    # The detached observer alone owns the extra state.
    compile_head = "static bool prepared_pure_compile_head(\n    CettaPreparedPureProgram *program, uint32_t head_index) {"
    requested = ("#define trail_requested cetta_private_prepared_trace_requested\n"
                 "bool trail_requested;\n" if registry else "static bool trail_requested;\n")
    text = insert(text, compile_head, guarded(requested + """
static inline bool trail_source_checking(void) {
#ifdef CETTA_PREPARED_TRAIL_REGISTRY
    return CETTA_CHECK_ACTIVE(CETTA_CHECK_EVALUATOR_HE_PREPARED_SOURCE);
#else
    return false;
#endif
}
static inline bool trail_attempts_checking(void) {
#ifdef HE_PREPARED_ATTEMPTS
    return CETTA_CHECK_ACTIVE(CETTA_CHECK_EVALUATOR_HE_PREPARED_ATTEMPTS);
#else
    return false;
#endif
}
static inline bool trail_census_checking(void) {
#ifdef HE_PREPARED_CENSUS
    return CETTA_CHECK_ACTIVE(CETTA_CHECK_EVALUATOR_HE_PREPARED_CENSUS);
#else
    return false;
#endif
}
static inline bool trail_checking(void) {
    return trail_source_checking() || trail_attempts_checking() || trail_census_checking();
}
static void trail_remember(const CettaPreparedPureProgram *, size_t,
                           const SpaceEquationOccurrence *, const char *);
static void trail_verify_head(const CettaPreparedPureProgram *, uint32_t, SpaceReadToken);
#define TRAIL(call) do { if (__builtin_expect(trail_requested, 0)) { call; } } while (0)
#define SOURCE_TRAIL(call) do { if (__builtin_expect(trail_requested, 0) || trail_checking()) { call; } } while (0)
""") + compile_head)
    after_cursor = """    size_t collection_floor_bytes;
};
"""
    text = insert(text, after_cursor, after_cursor + "\n" + guarded(
                  (HERE / "he-prepared-trail-port.inc").read_text()))
    compiled = """        prepared_pure_compile_context_reads(
            program, &program->equations[program->equation_len - 1u]);"""
    text = insert(text, compiled, guarded("""        SOURCE_TRAIL(trail_remember(program, program->equation_len - 1u,
                             &occurrence, symbol_bytes(g_symbols, head->head)));
""") + compiled)
    verified = """        return prepared_pure_reject(
            program, "empty or invalidated user head", NULL);
    bool has_scalar_guard = false;"""
    text = insert(text, verified, verified.replace("    bool has_scalar_guard", guarded(
                  "    SOURCE_TRAIL(trail_verify_head(program, head_index, cursor.read));\n") +
                  "    bool has_scalar_guard"))
    push = """    cursor->frames[cursor->frame_len++] = (PreparedPureAnswerFrame){
        .head_index = head_index,"""
    text = insert(text, push, guarded("    TRAIL(trail_push(cursor));\n") + push)
    # A new attempt starts from its call's saved entry, not the last loan.
    retry = """        size_t frame_index = cursor->frame_len - 1u;
        PreparedPureAnswerFrame *frame = &cursor->frames[frame_index];
        if (frame->head_index == PREPARED_PURE_NATIVE_FRAME) {"""
    text = insert(text, retry, retry.replace("        if (frame->head_index", guarded(
                  "        TRAIL(trail_reset(cursor, frame_index));\n") + "        if (frame->head_index"))
    restore = """    frame->next_equation = next_equation;
    frame->matched_equation = matched_equation;
    if (cursor->owns_arena)
        arena_reset(cursor->arena, step_mark);"""
    text = insert(text, restore, restore.replace("    if (cursor->owns_arena)", guarded(
                  "    TRAIL(trail_reset(cursor, frame_index));\n") + "    if (cursor->owns_arena)"))
    enter = """        if (!equation->body.tail_only) {
            PreparedPureRunResult run = prepared_pure_answer_cursor_run("""
    text = insert(text, enter, guarded(
                  "        SOURCE_TRAIL(trail_select(cursor, head->first_equation + ordinal));\n") + enter)
    if attempts:
        begin = text.index("static void prepared_pure_skip_refuted(")
        end = text.index("bool cetta_prepared_pure_answer_cursor_frontier_is_complete(",begin)
        cursor_loop = text[begin:end]
        prune = """                prepared_pure_count_match(PREPARED_PURE_MATCH_MISMATCH,
                                          mismatch);
                frame->next_equation++;"""
        cursor_loop = insert(cursor_loop, prune, guarded(
            """                if (trail_attempts_checking())
                    trail_attempt(program, head->first_equation + frame->next_equation,
                                  arguments, frame->arity, PREPARED_PURE_MATCH_MISMATCH,
                                  PREPARED_PURE_GUARD_DECLINED, true);
""") + prune)
        found = """        if (matched == PREPARED_PURE_MATCH_MISMATCH)
            continue;"""
        cursor_loop = insert(cursor_loop, found, guarded(
            """        if (matched != PREPARED_PURE_MATCH_MATCHED && trail_attempts_checking())
            trail_attempt(program, head->first_equation + ordinal,
                          &cursor->arguments[frame->argument_base], frame->arity, matched,
                          PREPARED_PURE_GUARD_DECLINED, false);
""") + found)
        guard = """        if (guard == PREPARED_PURE_GUARD_REFUTED)
            continue;"""
        cursor_loop = insert(cursor_loop, guard, guarded(
            """        if (trail_attempts_checking())
            trail_attempt(program, head->first_equation + ordinal,
                          &cursor->arguments[frame->argument_base], frame->arity, matched,
                          guard, false);
""") + guard)
        text = text[:begin] + cursor_loop + text[end:]
    outgoing = """    cetta_eval_completion_record(completion, cursor ? cursor->completion
        : CETTA_EVAL_INCOMPLETE_HOST_FAILURE);"""
    text = insert(text, outgoing,
                  guarded("    if (cursor && step == CETTA_PREPARED_PURE_CURSOR_HANDOFF)\n"
                          "        TRAIL(trail_cut(cursor, cursor->handoff));\n") + outgoing)
    b0 = text.index("bool cetta_prepared_pure_answer_cursor_native_boundary(")
    b1 = text.index("bool cetta_prepared_pure_answer_cursor_complete_native(", b0)
    boundary = text[b0:b1]
    ready = """    if (!native->entered)
        return true;"""
    boundary = insert(boundary, ready, guarded("""    if (!native->entered)
        TRAIL(trail_native_state(cursor, "packet", false, returned));
""") + ready)
    received = "    if (pending) {\n        *returned = *pending;\n"
    boundary = insert(boundary, received, received + guarded(
                      '        TRAIL(trail_native_state(cursor, "packet", true, returned));\n'))
    saved = """        *returned = (CettaOwnedReturn){.outcome = native->returns.outcome,
            .environment = native->returns.environment, .final = true};
"""
    boundary = insert(boundary, saved, saved + guarded(
                      '        TRAIL(trail_native_state(cursor, "packet", true, returned));\n'))
    text = text[:b0] + boundary + text[b1:]
    resumed = """    if (completes_callers && cetta_prepared_pure_answer_cursor_native_frontier_complete(cursor))
        cursor->native_frontier_owned = true;
    cursor->handoff = CETTA_PREPARED_PURE_HANDOFF_NONE;"""
    text = insert(text, resumed, resumed + '\n' + guarded(
                  '    TRAIL(trail_native_state(cursor, "resume", entered, &returned));\n').rstrip('\n'))
    loan = """        returned->final =
            cetta_prepared_pure_answer_cursor_frontier_is_complete(cursor);
        if (returned->final)
            *completion = CETTA_EVAL_COMPLETE;
        return CETTA_OWNED_EXECUTION_RETURN;
    }
    if (step == CETTA_PREPARED_PURE_CURSOR_EXHAUSTED) {
        *completion = CETTA_EVAL_COMPLETE;"""
    text = insert(text, loan, loan.replace("        if (returned->final)",
        guarded('        TRAIL(trail_loan(cursor, returned));\n'
                '        if (returned->final)\n            TRAIL(trail_end(cursor, "final-value"));\n') +
        "        if (returned->final)").replace(
        "    if (step == CETTA_PREPARED_PURE_CURSOR_EXHAUSTED) {\n",
        "    if (step == CETTA_PREPARED_PURE_CURSOR_EXHAUSTED) {\n" + guarded(
        '        TRAIL(trail_end(cursor, "exhausted"));\n')))
    close = """void cetta_prepared_pure_answer_cursor_close(
    CettaPreparedPureAnswerCursor *cursor) {
    if (!cursor)
        return;
"""
    text = insert(text, close, close + guarded("    TRAIL(trail_close(cursor));\n"))
    free = "    ppn_free(program->native);\n    free(program->native_guard_heads);"
    text = insert(text, free, guarded("    SOURCE_TRAIL(trail_forget(program));\n") + free)
    include = "#include <inttypes.h>\n#include <pthread.h>\n"
    if registry:
        include += ('#define CETTA_PREPARED_TRAIL_REGISTRY 1\n#include "checked.h"\n'
                    '#include "prepared-observed-symbols.h"\n')
    if attempts:
        include += '#define HE_PREPARED_ATTEMPTS 1\n'
    if census:
        include += ('#define HE_PREPARED_CENSUS 1\n'
                    'void cetta_private_prepared_family_refresh(void);\n')
    return guarded(include) + text


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("provider", type=Path)
    parser.add_argument("frozen", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--trails", action="store_true", help="observe the fixture's branch and frontier histories")
    parser.add_argument("--trail-fault", action="store_true", help="also build a false-source-coordinate control")
    a = parser.parse_args()
    if a.trail_fault and not a.trails:
        parser.error("--trail-fault requires --trails")
    provider = a.provider.resolve(strict=True)
    frozen = a.frozen.resolve(strict=True)
    out = a.output.resolve()
    if out.exists() or out.is_relative_to(provider) or out.is_relative_to(frozen) or frozen.is_relative_to(provider):
        parser.error("output and frozen inputs must stay separate from the provider")
    source = provider / SOURCE
    if digest(source) != PIN:
        parser.error("review the changed prepared HE compilation and return boundaries")
    manifest = dict((line.split("  ",1)[1],line.split("  ",1)[0])
                    for line in (frozen / "inputs.sha256").read_text().splitlines())
    cmd = ["make", "--no-print-directory", "-s", "-f", "Makefile",
           "-f", HERE / "he-application-origin.mk", f"FROZEN={frozen}", f"OUTPUT={out}"]
    names = subprocess.check_output([*cmd, "he-origin-inputs"], cwd=provider, text=True).splitlines()
    if not names or any(Path(n).is_absolute() or ".." in Path(n).parts or
                        manifest.get(n) != digest(frozen / "inputs" / n) for n in names):
        parser.error("the configured link is not the frozen input set")
    if manifest.get("control") != digest(frozen / "control"):
        parser.error("changed frozen guest control")
    out.mkdir()
    bake = instrument_trails if a.trails else instrument
    (out / "prepared_pure_machine.c").write_text(bake(source.read_text()))
    targets = ["he-prepared-origin-observer"]
    if a.trails:
        targets += ["he-prepared-trail-fixture", "he-prepared-trail-compiled-out"]
    if a.trail_fault:
        targets += ["he-prepared-trail-fault"]
    subprocess.run([*cmd, *targets], cwd=provider, check=True)
    if digest(source) != PIN:
        raise ValueError("provider changed during the private build")
    names = ("observer","plain-prepared.o","prepared.o","prepared_pure_machine.c")
    if a.trails:
        names += ("trail-control","trail-observed","prepared-base.i","prepared-out.i")
    if a.trail_fault:
        names += ("observer-fault","prepared-fault.o")
    evidence = [f"{digest(out / part)}  {part}" for part in names]
    evidence += [f"{PIN}  original-prepared-source",
                 f"{digest(frozen / 'inputs.sha256')}  frozen-manifest",
                 f"{manifest['control']}  guest-control"]
    (out / "inputs.sha256").write_text("\n".join(evidence) + "\n")
    print("prepared HE return observer", digest(out / "observer"))


if __name__ == "__main__":
    main()
