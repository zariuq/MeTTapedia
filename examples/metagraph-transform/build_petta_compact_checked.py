"""Private relink with stock and checked compiled entries."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess

from build_he_checked_visit import append_rows, before
from build_petta_compiled_checked import REGISTRY, ROUTE, build_registry, registry
from build_petta_compiled_origin_observer import HERE, OPEN_PIN, SEARCH_PIN, insert
from build_petta_application_observer import digest
from build_petta_ordinary_checked import ALIAS_PROVIDER_OBJECTS, retained_registry, retained_search
from petta_selector_source import bindings, selector


def combined_registry(src):
    source = retained_registry(src)
    source = append_rows(source, "(Row 4 PETTA_ORIGIN_RETIRED",
        '      (Row 5 PETTA_CHANGED "changed-read" "the owner changed during the reference scan")')
    source = append_rows(source, "(Row 5 PETTA_ORDINARY_OPENING",
        '      (Row 6 PETTA_COMPILED_ORIGIN "petta-compiled-origin" sequence fresh identity '
        '"source occurrences, reached activations and one-shot loans; no body execution")')
    source = append_rows(source, "(Row PETTA_ORDINARY_OPENING PETTA_ORIGIN_RETIRED",
        "      (Row PETTA_COMPILED_ORIGIN RESOURCE)\n"
        "      (Row PETTA_COMPILED_ORIGIN PETTA_ORDINARY_SHAPE)\n"
        "      (Row PETTA_COMPILED_ORIGIN PETTA_CHANGED)")
    source = append_rows(source, "PETTA_ORDINARY_OPENING fast fast true false true true flag",
        f'      (Row 6 EVALUATOR_PETTA_COMPILED_ORIGIN "{ROUTE}" evaluator\n'
        '        "the original compiled PeTTa clause and host-delivery ports"\n'
        '        "raw occurrence scan and correspondence of the native issue and accept records"\n'
        '        "PeTTaOpenEquationOrigins and NativeCallAncestry; equal-copy and live-transfer controls"\n'
        '        PETTA_COMPILED_ORIGIN fast fast true false true true flag)')
    return append_rows(source, "(Row 26 PETTA_ORDINARY_ALIAS_CACHE_WORD",
        '      (Row 27 PETTA_COMPILED_SOURCES EVALUATOR_PETTA_COMPILED_ORIGIN "sources" '
        '"ordered compiled clauses of a named arity at compilation")\n'
        '      (Row 28 PETTA_COMPILED_ACTIVATION EVALUATOR_PETTA_COMPILED_ORIGIN "activation" '
        '"source of a reached activation; may have left the live space")\n'
        '      (Row 29 PETTA_COMPILED_LOAN EVALUATOR_PETTA_COMPILED_ORIGIN "loan" '
        '"an issued packet and the accepting host boundary; no exhaustion claim after a cut")')


def compact_open(src):
    shapes = "typedef struct {\n    uint32_t first_op;\n    uint32_t op_count;\n    uint32_t register_count;"
    src = before(src, shapes, '#include "petta-compiled-checked-sources.inc"\n'
                              '#include "petta-compiled-compact-program.inc"\n\n')
    src = before(src, "    free(program->host_reads);", "    oem_port_program_forget(program);\n")
    src = before(src, "        program->equation_len = first;",
                 "        oem_port_program_trim(program, first);\n")
    src = before(src, "static bool oem_compile_relation(CettaOpenEquationProgram *program,",
                 '#include "petta-compiled-compact-word.inc"\n\n')
    src = before(src, "    SymbolId algebraic_nil = SYMBOL_ID_NONE;\n    SymbolId algebraic_cons = SYMBOL_ID_NONE;",
                 """    bool port_sampled = cetta_check_sample(PE_CHECK_ROUTE);
    SpaceReadToken port_before = port_sampled ? space_read_token(program->space) : (SpaceReadToken){0};
""")
    compiled = """                                  lhs, equation->expr.elems[2], rhs_plan,
                                  NULL, reason);"""
    src = insert(src, compiled, compiled + """
        if (ok)
            oem_port_record_source(program, program->equation_len - 1u,
                                   program->space, head, &candidates[index], port_sampled);""")
    src = before(src, "    program->compiling_trusted = false;\n    free(candidates);",
                 """    if (port_sampled && ok && program->equation_len > first)
        pe_checked_word(program, head, arity, first, program->equation_len - first, port_before);
""")
    src = insert(src, "    };\n    return true;\n}\n\nstatic inline bool oem_frame_is_match",
                 "    };\n    oem_port_push(cursor);\n    return true;\n}\n\nstatic inline bool oem_frame_is_match")
    src = insert(src, "    cursor->frame_len = len;",
                 "    cursor->frame_len = len;\n    oem_port_cut_marks(cursor, len);")
    if src.count("oem_restore(cursor, frame);") != 4:
        raise ValueError("review native frame restores")
    src = re.sub(r"(?m)^( +)oem_restore\(cursor, frame\);$",
                 r"\1oem_port_restore(cursor, (uint32_t)(frame - cursor->frames));\n\1oem_restore(cursor, frame);",
                 src)
    src = before(src, "        oem_restore(cursor, &mark);", "        oem_port_restore(cursor, frame);\n")
    src = before(src, "/* Imported variables are the cursor's own globally named cells.",
                 '#include "petta-compiled-compact-state.inc"\n'
                 '#include "petta-compiled-compact-cell.inc"\n'
                 '#include "petta-compiled-compact-loans.inc"\n'
                 '#include "petta-compiled-compact-events.inc"\n\n')
    eq = "    bool own_frame, OemEntry *entry) {\n    const OemEquation *eq = &program->equations[equation];"
    src = insert(src, eq, eq + """
    OemPortSource port_source = oem_port_original(program, equation);
    OemPortCell port_cell = {0};
    if (pe_checked_trace && port_source.id)
        port_cell = oem_port_cell(cursor, &port_source, args, arity);""")
    src = before(src, "    cursor->stats.activations++;\n    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_OPEN_EQUATION_ACTIVATION);",
                 "    oem_port_activate(cursor, &port_source, port_cell, program->space);\n")
    src = before(src, "    if (copy && box->promoted) {", "    Atom *port_value = copy;\n")
    src = before(src, "    box->count++;\n    if (box->limit == 0u || box->count < box->limit)",
                 "    oem_port_item(cursor, port_value);\n")
    promoted = """        *cut_out = true;
    }
    return true;
}

bool cetta_open_equation_cursor_abort_collection"""
    src = insert(src, promoted, promoted.replace("    return true;", "    oem_port_item(cursor, answer);\n    return true;"))
    src = before(src, "    oem_truncate_frames(cursor, index - 1u);", "    oem_port_stop(cursor, index - 1u);\n")
    src = before(src, "    oem_truncate_frames(cursor, floor);\n    *height_out = height;",
                 "    oem_port_stop(cursor, floor);\n")
    src = before(src, "    cursor->host_goal = NULL;", "    oem_port_reset_return(cursor);\n")
    src = before(src, "        if (!oem_settle(cursor, base)) {",
                 "        uint64_t returned_branch = oem_port_branch(cursor);\n")
    value = """        if (query_values_out)
            *query_values_out = cursor->query_values;
        return CETTA_OPEN_EQUATION_ANSWER;
    }
}

static __attribute__((noinline)) CettaOpenEquationStep oem_cursor_run_plain"""
    src = before(src, value, "        oem_port_returned(cursor, returned_branch);\n")
    src = before(src, "    if (step == CETTA_OPEN_EQUATION_HANDOFF &&\n        cursor->effected &&",
                 "    oem_port_outcome(cursor, step, value);\n")
    open_cursor = """    CettaOpenEquationCursor *cursor = calloc(1u, sizeof(*cursor));
    if (!cursor)
        return NULL;
"""
    src = insert(src, open_cursor, open_cursor + """    if (!pe_checked_fault("no-cursor-witness"))
        (void)oem_port_state(cursor, true);
""")
    free_cursor = """void cetta_open_equation_cursor_close(CettaOpenEquationCursor *cursor) {
    if (!cursor)
        return;
"""
    src = insert(src, free_cursor, free_cursor + "    oem_port_cursor_forget(cursor);\n")
    return "#include <inttypes.h>\n#include <pthread.h>\n" + src


def compact_search(src):
    def optional(code):
        return "#ifndef CETTA_CHECKED_EXECUTION_OFF\n" + code + "#endif\n"

    def select(stock, checked):
        return "#ifndef CETTA_CHECKED_EXECUTION_OFF\n" + checked + "\n#else\n" + stock + "\n#endif"

    defs = """#include "checked.h"
#define OEM_CHECK_ENTRY CETTA_CHECK_ACTIVE(CETTA_CHECK_EVALUATOR_PETTA_COMPILED_ORIGIN)
extern bool port_oem_trace_enabled(void);
extern bool port_oem_read(const CettaOpenEquationCursor *, uint64_t [4]);
extern void port_oem_accept(const uint64_t [4], const char *, bool);
extern void port_oem_accepted(const CettaOpenEquationCursor *, const char *);
extern void port_oem_host_stop(const CettaOpenEquationCursor *, uint32_t);
"""
    src = insert(src, "} PettaChoice;\n", "} PettaChoice;\n" + optional(defs))
    unify = """    petta_open_answer_meet_range(machine, open);
    return true;"""
    src = insert(src, unify, unify.replace("    return true;",
        optional('    if (OEM_CHECK_ENTRY) port_oem_accepted(open->cursor, "unify");\n') +
        "    return true;"))
    push = """    return !vars || petta_push_unify(machine, bound, vars, barrier);
}

/* Plans and exported literals"""
    original_push = "    return !vars || petta_push_unify(machine, bound, vars, barrier);"
    src = insert(src, push, push.replace(original_push, select(original_push,
        '    bool port_pushed = !vars || petta_push_unify(machine, bound, vars, barrier);\n'
        '    if (port_pushed && OEM_CHECK_ENTRY) port_oem_accepted(open->cursor, "queued");\n'
        '    return port_pushed;')))
    transfer = "    bool terminal = holder + 1u == machine->choice_len &&"
    src = before(src, transfer, optional("""    uint64_t port_host_ids[4];
    bool port_borrowed = OEM_CHECK_ENTRY && port_oem_read(open->cursor, port_host_ids);
    bool port_owned_top = machine->choice_len == holder + 1u &&
        !machine->choices[holder].as.answers.open_borrowed;
"""))
    issued = "    return pushed && (!query_vars ||\n        petta_push_unify(machine, query_bound, query_vars, barrier));"
    src = insert(src, issued, select(issued, """    bool port_issued = pushed && (!query_vars ||
        petta_push_unify(machine, query_bound, query_vars, barrier));
    if (port_issued && port_borrowed)
        port_oem_accept(port_host_ids, terminal ? "transfer" : "host", port_owned_top);
    return port_issued;"""))
    helper = """static __attribute__((cold, noinline)) void port_open_prune(
    const PettaChoice *choices, size_t lo, size_t hi) {
    if (!port_oem_trace_enabled())
        return;
    for (size_t i = lo; i < hi; ++i) {
        const PettaChoice *choice = &choices[i];
        if (choice->kind == PETTA_CHOICE_ANSWERS && choice->as.answers.open &&
            !choice->as.answers.open_borrowed)
            port_oem_host_stop(choice->as.answers.open->cursor, choice->as.answers.open_base);
    }
}
"""
    src = insert(src, optional(defs), optional(defs + helper))
    cut = """        petta_choice_truncate(machine, barrier);
        return petta_machine_boolean(machine, true, first);
    }

    if (goal.kind == PETTA_GOAL_OPEN_RESUME)"""
    src = before(src, cut, optional(
        "        if (OEM_CHECK_ENTRY) port_open_prune(machine->choices, barrier, machine->choice_len);\n"))
    once = """        petta_choice_truncate(machine, goal.choice_index);
        return true;
    }

    if (goal.kind == PETTA_GOAL_TRANSACTION_COMMIT)"""
    src = before(src, once, optional(
        "        if (OEM_CHECK_ENTRY) port_open_prune(machine->choices, goal.choice_index, machine->choice_len);\n"))
    empty = "    bool selected = equation_len > 0u &&\n        petta_machine_advance_choice("
    return optional("#include <inttypes.h>\n") + before(src, empty, optional("""    if (OEM_CHECK_ENTRY && !equation_len && port_oem_trace_enabled()) {
        const char *port_head = symbol_bytes(g_symbols, head);
        if (port_head && strcmp(port_head, "open-resume") == 0) {
            SpaceReadToken port_live = space_read_token(machine->space);
            fprintf(stderr, "[open-origin]\\tbegin\\t1\\t%s\\t0\\t%" PRIu64 "\\t%" PRIu64 "\\n",
                    port_head, port_live.instance_id, port_live.revision);
            fputs("[open-origin]\\tprefilter-empty\\t1\\t0\\t0\\n", stderr);
        }
    }
"""))


def exports(path):
    rows = subprocess.check_output(["nm", "-g", "--defined-only", path], text=True).splitlines()
    parts = [row.split() for row in rows if row.strip()]
    names = {p[-1] for p in parts if len(p) == 3 and p[-1].startswith("cetta_open_equation_")}
    if any(p[-2] != "T" for p in parts if p[-1] in names):
        raise ValueError("unexpected native symbol kind")
    return sorted(names)


def layouts(src, rewritten, records, objects=()):
    def record(text, end):
        hi = text.index("} " + end + ";") + len(end) + 3
        begin = text.rfind("typedef struct", 0, hi)
        if begin < 0:
            raise ValueError(f"unknown record definition {end}")
        return text[begin:hi]

    def object_fields(text, name):
        begin = text.index("struct " + name + " {")
        return text[begin:text.index("\n};", begin)]

    if any(record(src, key) != record(rewritten, key) for key in records) or any(
            object_fields(src, key) != object_fields(rewritten, key) for key in objects):
        raise ValueError("the diagnostic must keep the original layouts")


def tail_entries(names, route):
    # x86-64 local qualification only. No argument register or stack slot is
    # touched. Inside each copy of the object, calls name their own symbols.
    result = [".text"]
    for sym in names:
        result += [".p2align 4", f".globl {sym}", f".type {sym}, @function", f"{sym}:",
                   "endbr64", f"cmpb $0, cetta_check_state+{route}(%rip)",
                   f"jne audited_{sym}", f"jmp stock_{sym}", f".size {sym}, .-{sym}"]
    return "\n".join(result + ['.section .note.GNU-stack,"",@progbits', ""])


def audit_entries(directory, names):
    want = set(names)
    if set(exports(directory / "checked")) != want or set(exports(directory / "fault")) != want:
        raise ValueError("the linked shim has a different native entry set")
    for own, other, object_file in (
            ("stock", "audited", "stock-open.o"),
            ("audited", "stock", "audited-open.o"),
            ("audited", "stock", "audited-fault-open.o")):
        path = directory / object_file
        prefix = own + "_"
        defined = subprocess.check_output(["nm", "-g", "--defined-only", path], text=True)
        actual = {row.split()[-1].removeprefix(prefix) for row in defined.splitlines()
                  if row.strip() and row.split()[-1].startswith(prefix + "cetta_open_equation_")}
        undefined = subprocess.check_output(["nm", "-u", path], text=True)
        links = {row.split()[-1] for row in undefined.splitlines() if row.strip()}
        if actual != want or any(link in want or link.startswith(other + "_cetta_open_equation_")
                                 for link in links):
            raise ValueError(f"{object_file} walks through the shim or the other machine")
        if own == "stock" and any(link.startswith("cetta_check_") or link.startswith("port_oem_")
                                  for link in links):
            raise ValueError("the stock loop depends on the diagnostic")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("provider", type=Path)
    p.add_argument("frozen", type=Path)
    p.add_argument("output", type=Path)
    p.add_argument("--with-ordinary", type=Path, help="qualified retained ordinary build to add")
    p.add_argument("--selector", choices=("assembly", "typed"), default="assembly",
                   help="select the handwritten x86-64 trampoline or the C11 source-level splice")
    a = p.parse_args()
    provider, frozen, out = a.provider.resolve(strict=True), a.frozen.resolve(strict=True), a.output.resolve()
    if out.exists() or any(out.is_relative_to(path) or path.is_relative_to(out)
                           for path in (provider, frozen)) or frozen.is_relative_to(provider):
        p.error("output, frozen input, and provider must stay separate")
    if a.selector == "assembly" and os.uname().machine != "x86_64":
        p.error("the assembly selector requires x86-64")
    inputs = dict(line.split("  ", 1)[::-1] for line in (frozen / "inputs.sha256").read_text().splitlines())
    pinned = {part: digest(provider / part) for part in REGISTRY}
    for part, pin in (("src/petta_search_machine.c", SEARCH_PIN), ("src/open_equation_machine.c", OPEN_PIN)):
        if digest(provider / part) != pin:
            p.error(f"review changed event ports: {part}")
        pinned[part] = pin
    cmd = ["make", "--no-print-directory", "-s", "-f", "Makefile",
           "-f", HERE / "petta-application-origin.mk", f"FROZEN={frozen}", f"OUTPUT={out}",
           f"PETTA_SELECTOR={a.selector}"]
    reuse = ("program.o", "fault-program.o", "retained-book.o", "retained-book-control", "out-program.text", "out-plain-program.text",
             "space-landings.o", "out-space.text", "out-plain-space.text",
             "alias.o", "alias-origin.o", "fault-alias-origin.o", "out-alias.text", "out-plain-alias.text",
             "alias-overlay-control", "fault-alias-overlay-control",
             "alias-mask-cache-control",
             "src/petta-ordinary-symbolic-opening.inc",
             "src/petta-ordinary-source-word.inc", "src/petta-retained-opening-book.h",
             "src/petta-ordinary-retained-read.inc")
    provider_mode = "dynamic"
    if a.with_ordinary:
        ordinary = a.with_ordinary.resolve(strict=True)
        if ordinary.is_relative_to(provider) or out.is_relative_to(ordinary):
            p.error("the qualified ordinary artifact must be private and separate")
        previous = dict(line.split("  ", 1)[::-1] for line in (ordinary / "inputs.sha256").read_text().splitlines())
        present = [mode for mode, files in ALIAS_PROVIDER_OBJECTS.items() if any(file in previous for file in files)]
        if len(present) != 1:
            p.error("the ordinary manifest must identify one alias provider binding")
        provider_mode, = present
        reuse += ALIAS_PROVIDER_OBJECTS[provider_mode]
        if previous.get("frozen-manifest") != digest(frozen / "inputs.sha256") or any(
                previous.get(leaf) != digest(ordinary / leaf) for leaf in reuse):
            p.error("changed ordinary inputs or frozen link")
        cmd += ["COMPACT_REUSE_ORDINARY=1", f"PEO_ALIAS_PROVIDER={provider_mode}"]
    names = subprocess.check_output([*cmd, "application-objects"], cwd=provider, text=True).splitlines()
    if not names or any(Path(n).is_absolute() or ".." in Path(n).parts or
                        inputs.get(n) != digest(frozen / "inputs" / n) for n in names):
        p.error("the configured inputs have changed")
    unit, = [name for name in names if name.startswith("src/open_equation_machine.")]
    original = frozen / "inputs" / unit
    syms = exports(original)
    if len(syms) != 57 or inputs["control"] != digest(frozen / "control"):
        p.error("review the provider's external ABI or changed frozen control")
    cesta = (provider / subprocess.check_output([*cmd, "petta-checked-tool"], cwd=provider,
                                                text=True).strip()).resolve(strict=True)
    open_original = (provider / "src/open_equation_machine.c").read_text()
    public_header = "src/open_equation_machine.h"
    pinned[public_header] = digest(provider / public_header)
    search_original = (provider / "src/petta_search_machine.c").read_text()
    open_src = compact_open(open_original)
    search_src = compact_search(retained_search(search_original) if a.with_ordinary else search_original)
    if a.with_ordinary:
        open_src = "#define CETTA_CHECK_CAUSE_PETTA_SHAPE CETTA_CHECK_CAUSE_PETTA_ORDINARY_SHAPE\n" + open_src
    layouts(open_original, open_src, ("OemFrame", "OemTrial", "OemEquation"),
            ("CettaOpenEquationProgram", "CettaOpenEquationCursor"))
    layouts(search_original, search_src, ("PettaChoice",))
    (out / "src/generated").mkdir(parents=True)
    (out / "lib").mkdir()
    build_registry(provider, out, cesta, render=combined_registry if a.with_ordinary else registry)
    enum = (out / REGISTRY[4]).read_text()
    route = int(re.search(r"CETTA_CHECK_EVALUATOR_PETTA_COMPILED_ORIGIN = (\d+),", enum)[1])
    for name in ("petta-compiled-checked-sources.inc", "petta-compiled-compact-program.inc",
                 "petta-compiled-compact-state.inc", "petta-compiled-compact-events.inc"):
        shutil.copyfile(HERE / name, out / "src" / name)
    cursor = (HERE / "petta-compiled-origin-cursor.inc").read_text()
    (out / "src/petta-compiled-compact-cell.inc").write_text(cursor.split("static void oem_port_activate(", 1)[0])
    word = (HERE / "petta-compiled-checked-word.inc").read_text()
    word = insert(word, "static void pe_checked_word(Space *space, SymbolId head, uint32_t arity,\n"
                       "                            OemEquation *compiled, uint32_t count,\n"
                       "                            SpaceReadToken before) {",
                  "static void pe_checked_word(const CettaOpenEquationProgram *program, SymbolId head,\n"
                  "                            uint32_t arity, uint32_t first, uint32_t count, SpaceReadToken before) {\n"
                  "    Space *space = program->space;")
    word = insert(word, "        const PeCheckedSource *s = &compiled[seen++].port_source.checked;",
                  "        OemPortSource entry = oem_port_original(program, first + seen++);\n"
                  "        const PeCheckedSource *s = &entry.checked;")
    word = insert(word, "        compiled[i].port_source.checked.word = status;",
                  "        oem_port_change_word(program, first + i, status);")
    (out / "src/petta-compiled-compact-word.inc").write_text(word)
    loans = (HERE / "petta-compiled-checked-loans.inc").read_text()
    loans = insert(loans, "static uint64_t pe_checked_loan_issue(const CettaOpenEquationCursor *cursor,",
                   "static uint64_t pe_checked_loan_issue(const CettaOpenEquationCursor *cursor, OemPortState *s,")
    for field in ("loan_branch", "loan", "id"):
        loans = loans.replace("cursor->port_" + field, "s->" + field)
    (out / "src/petta-compiled-compact-loans.inc").write_text(loans)
    (out / "src/open.c").write_text(open_src)
    (out / "src/observed.c").write_text(search_src)
    if a.selector == "typed":
        selector_inputs = ["src/selector.c", "src/stock-bindings.h", "src/audited-bindings.h"]
        (out / selector_inputs[0]).write_text(selector((provider / public_header).read_text(), syms))
        for stage, name in zip(("stock", "audited"), selector_inputs[1:]):
            (out / name).write_text(bindings(syms, stage))
    else:
        selector_inputs = ["src/tail.S", "stock.symbols", "audited.symbols"]
        (out / selector_inputs[0]).write_text(tail_entries(syms, route))
        for stage, name in zip(("stock", "audited"), selector_inputs[1:]):
            (out / name).write_text("".join(f"{symbol} {stage}_{symbol}\n" for symbol in syms))
    if a.with_ordinary:
        for leaf in reuse:
            shutil.copyfile(ordinary / leaf, out / leaf)
            if leaf in ("retained-book-control", "alias-overlay-control", "fault-alias-overlay-control", "alias-mask-cache-control"):
                shutil.copymode(ordinary / leaf, out / leaf)
            if digest(out / leaf) != previous[leaf]:
                raise ValueError(f"changed ordinary artifact: {leaf}")
    subprocess.run([*cmd, "petta-compact-checked", "petta-compact-check-out"], cwd=provider, check=True)
    if any(pin != digest(provider / part) for part, pin in pinned.items()):
        raise ValueError("provider changed during the private build")
    if exports(original) != syms or (a.selector == "assembly" and
            any(exports(out / leaf) != syms for leaf in ("open.o", "fault-open.o"))):
        raise ValueError("mismatch between original and diagnostic entry sets")
    audit_entries(out, syms)
    paths = ["checked", "fault", "stock.text", "stock-entry.text", "out-plain.text", "out-ordinary.text", *selector_inputs,
             "tail.o", "stock-open.o", "audited-open.o", "audited-fault-open.o",
             "src/open.c", "src/observed.c", *REGISTRY]
    if a.with_ordinary:
        paths += list(reuse)
        if provider_mode == "linked":
            paths += ["without-alias-provider"]
    (out / "inputs.sha256").write_text(
        "".join(f"{digest(out / part)}  {part}\n" for part in paths) +
        f"{inputs['control']}  stock-control\n{digest(frozen / 'inputs.sha256')}  frozen-manifest\n"
        f"{pinned[public_header]}  provider-open-equation-header\n")
    print("compiled compact check", digest(out / "checked"), ";", len(syms), "stock entries")


if __name__ == "__main__":
    main()
