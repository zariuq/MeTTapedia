"""Observe the selected branch at compiled PeTTa return and yield ports."""
import argparse
from pathlib import Path
import subprocess

from build_petta_application_observer import digest
from build_petta_open_origin_observer import PIN as SEARCH_PIN, insert

OPEN_PIN = "d76dcca53e73d116ec98f13e5277e8458fae2d74aaae1b85cde032bca8821a6a"
HERE = Path(__file__).resolve().parent


def instrument_open(text):
    eq = "typedef struct {\n    uint32_t first_op;\n    uint32_t op_count;\n    uint32_t register_count;"
    source = (HERE / "petta-compiled-origin-source.inc").read_text()
    text = insert(text, eq, source + "\ntypedef struct {\n    OemPortSource port_source;" +
                  eq.removeprefix("typedef struct {"))
    source_end = """                                  lhs, equation->expr.elems[2], rhs_plan,
                                  NULL, reason);"""
    text = insert(text, source_end, source_end + """
        if (ok)
            program->equations[program->equation_len - 1u].port_source =
                oem_port_source(head, &candidates[index]);""")
    text = insert(text, "    uint32_t path_depth;\n} OemFrame;",
                  "    uint32_t path_depth;\n    uint64_t port_branch;\n} OemFrame;")
    cursor = "struct CettaOpenEquationCursor {"
    text = insert(text, cursor, cursor + """
    uint64_t port_id, port_branch, port_answer, port_loan, port_loan_branch;""")
    helpers = (HERE / "petta-compiled-origin-cursor.inc").read_text()
    after_deref = "/* Imported variables are the cursor's own globally named cells."
    text = insert(text, after_deref, helpers + "\n" + after_deref)
    restore = "    cursor->path_depth = frame->path_depth;"
    text = insert(text, restore, restore + "\n    cursor->port_branch = frame->port_branch;")
    trial = "    trial->marks.path_depth = cursor->path_depth;"
    text = insert(text, trial, trial + "\n    trial->marks.port_branch = cursor->port_branch;")
    push = "        .path_depth = cursor->path_depth,"
    text = insert(text, push, push + "\n        .port_branch = cursor->port_branch,")
    equation = "    bool own_frame, OemEntry *entry) {\n    const OemEquation *eq = &program->equations[equation];"
    text = insert(text, equation, equation + """
    OemPortCell port_cell = {0};
    if (eq->port_source.id)
        port_cell = oem_port_cell(cursor, &eq->port_source, args, arity);""")
    activation = "    cursor->stats.activations++;\n    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_OPEN_EQUATION_ACTIVATION);"
    text = insert(text, activation,
                  "    oem_port_activate(cursor, &eq->port_source, port_cell, program->space);\n" + activation)
    promotion = "    if (copy && box->promoted) {"
    text = insert(text, promotion, "    Atom *port_value = copy;\n" + promotion)
    first_item = "    box->count++;\n    if (box->limit == 0u || box->count < box->limit)"
    text = insert(text, first_item, "    oem_port_item(cursor, port_value);\n" + first_item)
    # A host-promoted collection reports an item only after successful acceptance.
    promoted_item = """        *cut_out = true;
    }
    return true;
}

bool cetta_open_equation_cursor_abort_collection"""
    text = insert(text, promoted_item, promoted_item.replace(
        "    return true;", "    oem_port_item(cursor, answer);\n    return true;"))
    stop = "    oem_truncate_frames(cursor, index - 1u);"
    text = insert(text, stop, "    oem_port_stop(cursor, index - 1u);\n" + stop)
    prefix = "    oem_truncate_frames(cursor, floor);\n    *height_out = height;"
    text = insert(text, prefix, "    oem_port_stop(cursor, floor);\n" + prefix)
    enter = "    cursor->host_goal = NULL;"
    text = insert(text, enter, "    cursor->port_answer = cursor->port_loan = 0u;\n" + enter)
    settle = "        if (!oem_settle(cursor, base)) {"
    text = insert(text, settle, "        uint64_t returned_branch = cursor->port_branch;\n" + settle)
    returned = """        if (query_values_out)
            *query_values_out = cursor->query_values;
        return CETTA_OPEN_EQUATION_ANSWER;
    }
}

static __attribute__((noinline)) CettaOpenEquationStep oem_cursor_run_plain"""
    text = insert(text, returned, "        cursor->port_answer = returned_branch;\n" + returned)
    wrap = "    if (step == CETTA_OPEN_EQUATION_HANDOFF &&\n        cursor->effected &&"
    text = insert(text, wrap, "    oem_port_outcome(cursor, step, value);\n" + wrap)
    return "#include <inttypes.h>\n" + text


def instrument_search(text):
    unify = """    petta_open_answer_meet_range(machine, open);
    return true;"""
    text = insert(text, unify, unify.replace("    return true;",
        '    port_oem_accepted(open->cursor, "unify");\n    return true;'))
    push = """    return !vars || petta_push_unify(machine, bound, vars, barrier);
}

/* Plans and exported literals"""
    text = insert(text, push, push.replace("    return !vars || petta_push_unify(machine, bound, vars, barrier);",
        '    bool port_pushed = !vars || petta_push_unify(machine, bound, vars, barrier);\n'
        '    if (port_pushed) port_oem_accepted(open->cursor, "queued");\n'
        '    return port_pushed;'))
    transfer = "    bool terminal = holder + 1u == machine->choice_len &&"
    text = insert(text, transfer, """    uint64_t port_host_ids[3];
    bool port_borrowed = port_oem_read(open->cursor, port_host_ids);
""" + transfer)
    issued = "    return pushed && (!query_vars ||\n        petta_push_unify(machine, query_bound, query_vars, barrier));"
    text = insert(text, issued, """    bool port_issued = pushed && (!query_vars ||
        petta_push_unify(machine, query_bound, query_vars, barrier));
    if (port_issued && port_borrowed)
        port_oem_accept(port_host_ids, terminal ? "transfer" : "host");
    return port_issued;""")
    defs = """extern bool port_oem_read(const CettaOpenEquationCursor *, uint64_t [3]);
extern void port_oem_accept(const uint64_t [3], const char *);
extern void port_oem_accepted(const CettaOpenEquationCursor *, const char *);
extern void port_oem_host_stop(const CettaOpenEquationCursor *, uint32_t);
"""
    text = insert(text, "} PettaChoice;", "} PettaChoice;\n" + defs)
    ordinary = '''    for (size_t i = lo; i < hi; ++i)
        port_open_boundary("stop", &choices[i]);'''
    return insert(text, ordinary, '''    for (size_t i = lo; i < hi; ++i) {
        const PettaChoice *choice = &choices[i];
        port_open_boundary("stop", choice);
        if (choice->kind == PETTA_CHOICE_ANSWERS && choice->as.answers.open &&
            !choice->as.answers.open_borrowed)
            port_oem_host_stop(choice->as.answers.open->cursor, choice->as.answers.open_base);
    }''')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("provider", type=Path)
    parser.add_argument("frozen", type=Path, help="qualified ordinary-open-origin build")
    parser.add_argument("output", type=Path, help="new directory outside provider and frozen inputs")
    a = parser.parse_args()
    provider = a.provider.resolve(strict=True)
    frozen = a.frozen.resolve(strict=True)
    out = a.output.resolve()
    if out.exists() or out.is_relative_to(provider) or out.is_relative_to(frozen):
        parser.error("output must be new and separate from the provider and frozen inputs")
    if frozen.is_relative_to(provider):
        parser.error("expected a private frozen comparison")
    search = provider / "src/petta_search_machine.c"
    unit = provider / "src/open_equation_machine.c"
    if digest(search) != SEARCH_PIN or digest(unit) != OPEN_PIN:
        parser.error("review the changed activation, frame and return boundaries")
    manifest = dict((line.split("  ", 1)[1], line.split("  ", 1)[0])
                    for line in (frozen / "inputs.sha256").read_text().splitlines())
    cmd = ["make", "--no-print-directory", "-s", "-f", "Makefile",
           "-f", HERE / "petta-application-origin.mk", f"FROZEN={frozen}", f"OUTPUT={out}"]
    names = subprocess.check_output([*cmd, "application-objects"], cwd=provider, text=True).splitlines()
    if not names or any(Path(n).is_absolute() or ".." in Path(n).parts
                        or manifest.get(n) != digest(frozen / "inputs" / n) for n in names):
        parser.error("configured objects do not match the saved inputs")
    for n in ("control", "observed.c", "observer"):
        if manifest.get(n) != digest(frozen / n):
            parser.error(f"changed frozen {n}")
    out.mkdir()
    (out / "open.c").write_text(instrument_open(unit.read_text()))
    (out / "observed.c").write_text(instrument_search((frozen / "observed.c").read_text()))
    subprocess.run([*cmd, "compiled-open-observer"], cwd=provider, check=True)
    if digest(search) != SEARCH_PIN or digest(unit) != OPEN_PIN:
        raise ValueError("provider changed during the private build")
    (out / "inputs.sha256").write_text(
        f"{digest(frozen / 'inputs.sha256')}  frozen-manifest\n"
        f"{manifest['control']}  control\n"
        f"{digest(out / 'observer')}  observer\n"
        f"{digest(out / 'open.c')}  open.c\n"
        f"{digest(out / 'observed.c')}  observed.c\n"
        f"{OPEN_PIN}  src/open_equation_machine.c\n")
    print("control", manifest["control"], "compiled observer", digest(out / "observer"))


if __name__ == "__main__":
    main()
